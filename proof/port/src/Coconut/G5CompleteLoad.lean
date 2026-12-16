import Coconut.NoPERationalRecognition
import Coconut.G5SingleClock
import Coconut.G5FixedPrice
import Coconut.F4UniformMomentRun
import Coconut.F6CallerWired

/-!
# One post-C.7 load on the installed WAIT table

The launch and the exit in §§G.4–5 use the release passed by the
recognizer. `StartWork` is the remaining local installation at C+1.
`FeedbackStep` is the physical round contract, including the final
advance into the decoder. Neither needs to supply a completed clock.
-/

namespace Coconut.G5CompleteLoad
noncomputable section
open NoPERecognition145 NoPERecognition145.Gate
open C7FixedTrialToRecords
open G2DeployedParameters (gain gain_bos execute LowIdle)
open G5SharpLoadTime G5SingleClock
open ReferenceLoaderCost
open NoPEPostload145
open F4UniformMomentRun
open C7R7BinaryPublish (nativeBody rawWidth radius)
open G5DeployedSetup
open F6PhysicalDecodeEntry.CounterTape
set_option maxHeartbeats 305000
set_option maxRecDepth 12000
set_option quotPrecheck false

open DecodePrecisionSchedule (accumulatorBits)
open C7R9Tap (base)
open F4ReciprocalBitStream (frame)
open ConstantParserPrefixCost (binary)
open G5FixedPrice (Paid)

theorem fixed_le {P : Program} {p L : ℕ}
    (paid : Paid P p (G3SetupTape.factor p) L) :
    G3SetupTape.fixedFactor p P.sigma + 2 ≤ P.rate := by
  have h := paid.allow.1
  unfold G3SetupTape.fixedFactor
  omega

/-- The two values required by the physical decoder come from the one
accumulator carrying exactly the preceding readings. -/
theorem sum_bounds {p n : ℕ} {word : Fin (n+1) → Bool} {eps : ℚ} {x : ℝ}
    (L : BosRead.Layout p) (he : 0 < eps)
    (h : Bus.PartialSum p eps (gain eps) word (n+1) x) :
    |x| ≤ 1/4 ∧ |(2:ℝ)^accumulatorBits p (n+1) * x -
      BaseFourCodeInit.bitCode word| < BaseFourCodeInit.codeTolerance (n+1) := by
  have hk := gain_bos eps he
  refine ⟨?_,(Bus.end_sum L he hk h).2⟩
  obtain ⟨ys,eq,ok⟩ := h
  obtain ⟨_,_,bounds⟩ := generated_bounds n L eps (gain eps) he hk
  rw [eq]
  exact (ComputedMomentAccumulator.accPrefix_spec (by have := L.room; omega)
    bounds ys (n+1) le_rfl (fun i hi => (ok i hi).1)).2

variable {F : Publisher} {eps : ℚ} {S : Source} (X : Table F eps S)
local notation "src" => nativeBody F.program F.entry F.pin F.pout
local notation "bus" => C7R6Recirculate.ports src
local notation "ops" => C7R8Retire.rows src radius
local notation "d₀" => (rawWidth F.Q F.k X.sz+4)
local notation "K" => (gain eps : ℚ)
variable {w : Word} {t j L : ℕ} {b c : Bool} {v z : Word}

theorem published (ok : F.Confirmed) (rel : X.Release w t b c v z) :
    Published X.schedule w.length t :=
  ⟨rel.pub.start,X.parse_bound ok rel⟩

theorem clock_of_receipt {s : ℕ} {nodes : Fin w.length → ℤ}
    {num bits : Fin w.length → ℕ} {a : Timing w.length}
    (h : Receipt X.schedule X.p s nodes num bits a j) : X.clock w j :=
  ⟨⟨s,nodes,num,bits,a,h.clocks,h.parse,h.index⟩⟩

theorem box : 1 ≤ X.B := le_max_of_le_left (by
  have h : (1:ℝ) ≤ 4 := by norm_num
  exact h.trans (le_add_of_nonneg_right (abs_nonneg _)))

def legal (w : Word) : ℕ → Prop :=
  G2ExitCarrierBound.Legal X.sample.base X.fg X.cm eps K X.he X.fs 0 w.get X.B

/-- The current row has yet to run. Its prefix includes the release at
t+2 and excludes the current row. -/
structure Prefix (w : Word) (t j : ℕ) : Prop where
  order : t+2 ≤ j
  early : G2WaitCommit.Before X.ts X.room X.fit X.pr eps K X.he X.fs 0 w.get j
  prior : ∀ u, t+2 ≤ u → u < j → legal X w u

theorem extend {i : ℕ} (h : Prefix X w t j) (inc : j ≤ i)
    (early : G2WaitCommit.Before X.ts X.room X.fit X.pr eps K X.he X.fs 0 w.get i)
    (localRows : ∀ u, j ≤ u → u < i → legal X w u) : Prefix X w t i := by
  refine ⟨h.order.trans inc,early,?_⟩
  intro u start stop
  rcases lt_or_ge u j with hu|hu
  · exact h.prior u start hu
  · exact localRows u hu stop

section Nonempty
variable (a : Bool) (tail : Word)
local notation "word" => (a::tail)
local notation "dim" => base d₀

/-- Physical ports at entry to the counter. The shrinking stack, stop
time, proposal and pulse are constructed by the installed decoder. -/
structure Ports (D : Plan (base (rawWidth F.Q F.k X.sz+4))) (prior : Block (base (rawWidth F.Q F.k X.sz+4))) (j : ℕ) (x : Vec dim) : Prop where
  wire : Wired D X.pr S.m prior x
  here : current X.fit eps K X.he X.fs 0 (List.get word) X.fg X.cm j x
  live : C7R9Network.Live d₀ x
  idle : LowIdle d₀ x
  unit : x (pins D).one = 1
  on_ : x (enable D) = 1
  blank : Unused D x
  record : x (pins D).src = Stack.encode (frame (binary (accumulatorBits X.p (tail.length+1))))
  tally : x D.Q = Bus.tally (tail.length+1)
  sum : Bus.PartialSum X.p eps K (List.get word) (tail.length+1) (x (low D 187 (by decide)))
  accept : x (low D 21 (by decide)) = 0
  left : x (low D 22 (by decide)) = 0
  target : x (low D 24 (by decide)) = 0
  pulse : x (low D 205 (by decide)) = 0

/-- The exit predicate used internally by the clock induction. -/
def Handoff (w : Word) (t i : ℕ) : Prop :=
  t+2+w.length ≤ i ∧ (∀ u, t+2 ≤ u → u ≤ i → legal X w u) ∧ X.Check w i

variable (D : Plan (base (rawWidth F.Q F.k X.sz+4))) (prior : Block (base (rawWidth F.Q F.k X.sz+4)))
def Terminal (j : ℕ) : Prop := ∃ x : Vec dim, Ports X a tail D prior j x

theorem finish (fit : D.tail ≤ C7SameNetworkBoot.readerWidth d₀)
    (sep : D.Q.val ≠ 23) (old : Prefix X word t j) (endAt : Terminal X a tail D prior j) :
    ∃ r ≤ limit (accumulatorBits X.p (word).length),
      Handoff X word t (j+(r+1+F6PhysicalDecodeEntry.elapsed
        (accumulatorBits X.p (word).length) (word).length)) := by
  obtain ⟨x,h⟩ := endAt
  obtain ⟨small,err⟩ := sum_bounds X.sample.base.base.reader.base X.he h.sum
  obtain ⟨r,le,_,_,join,_,_,cp,_⟩ := Gated.wait_handoff
    X.places.slots X.places.left X.places.right X.passive old.early
    D (box X) X.p S.hm (Nat.succ_pos _) prior (C7R9Handoff.high bus ops X.sz X.next)
    fit h.wire h.here h.live h.idle h.unit h.on_ h.blank h.record h.tally sep small err
    h.accept h.left h.target h.pulse
  obtain ⟨count,close⟩ := join _ old.order
  exact ⟨r,le,count,close old.prior,cp⟩

end Nonempty

section Induction
variable (a : Bool) (tail : Word)
local notation "word" => (a :: tail)
variable (D : Plan (base (rawWidth F.Q F.k X.sz+4))) (prior : Block (base (rawWidth F.Q F.k X.sz+4)))
  (live : ℕ → ℕ → Prop)

/-- The last index does not denote another pending query. It carries
the physical accumulator, tally and the installed counter's start ports. -/
def Stage (t r j : ℕ) : Prop :=
  Prefix X word t j ∧
    if r = tail.length+1 then Terminal X a tail D prior j else live r j

/-- Advance only the new half-open interval. Until the final advance the
consumer exports its own invariant. The very last one exports the
counter's raw input row on the same prefix. -/
theorem advance {r i : ℕ} (h : Stage X a tail D prior live t r j)
    (inc : j ≤ i)
    (early : G2WaitCommit.Before X.ts X.room X.fit X.pr eps K X.he X.fs 0 (List.get word) i)
    (steps : ∀ u, j ≤ u → u < i → legal X word u)
    (next : r+1 ≠ tail.length+1 → live (r+1) i)
    (final : r+1 = tail.length+1 → Terminal X a tail D prior i) :
    Stage X a tail D prior live t (r+1) i := by
  refine ⟨extend X h.1 inc early steps,?_⟩
  split
  · exact final ‹_›
  · exact next ‹_›

theorem last (t : ℕ) (fit : D.tail ≤ C7SameNetworkBoot.readerWidth d₀)
    (sep : D.Q.val ≠ 23) :
    Last X.p (word).length (Stage X a tail D prior live t) (Handoff X word t) := by
  intro i h
  apply finish X a tail D prior fit sep h.1
  have endAt := h.2
  rw [if_pos (show (a::tail).length = tail.length+1 from rfl)] at endAt
  exact endAt

variable (s : ℕ) (nodes : Fin (a::tail).length → ℤ) (num bits : Fin (a::tail).length → ℕ)
  (Z : ℕ → ℕ → MomentTiming → Prop)

theorem positive {k T R rest : ℕ}
    (ok : F.Confirmed) (rel : X.Release word t b c v z)
    (paid : Paid X.schedule X.p (G3SetupTape.factor X.p) L)
    (fit : D.tail ≤ C7SameNetworkBoot.readerWidth d₀) (sep : D.Q.val ≠ 23)
    (write : k+1 ≤ 6000*(X.schedule.sigma+logN (word).length+2)^2)
    (first : T ≤ G3SetupTape.ticks X.p (word).length X.schedule.sigma)
    (second : R ≤ G3SetupTape.Ratio.ticks X.p (word).length X.schedule.sigma)
    (later : rest ≤ L*(X.schedule.sigma+1)^3*((word).length+2)^6*logN (word).length)
    (ready : Stage X a tail D prior live t 0 (t+2+(k+3+T)+(R+rest)))
    (step : FeedbackStep X.schedule X.p s nodes num bits (Stage X a tail D prior live t) Z) :
    ∃ (i : ℕ) (bill : Timing (word).length),
      Receipt X.schedule X.p s nodes num bits bill i ∧
      Reads X.schedule X.p s nodes (Stage X a tail D prior live t) Z
        (t+2+(k+3+T)+(R+rest)) bill.moments ∧
      bill.writeBudget = k+2 ∧ bill.setup = 2+T+(R+rest) ∧ X.Finish word t i := by
  obtain ⟨bill,i,h,reads,⟨count,closed,cp⟩,_,_,written,setup,_⟩ :=
    from_entry X.schedule X.p s nodes num bits (Stage X a tail D prior live t) Z
      (Handoff X word t) (Nat.succ_pos _) (published X ok rel)
      paid.1 paid.2.2.2.2.2.2 paid.2.2.2.2.1 write (paid.setup_cost first second later)
      ready step (last X a tail D prior live t fit sep)
  exact ⟨i,bill,h,reads,written,setup,clock_of_receipt X (w:=word) h,
    (Nat.le_add_right _ _).trans count,Nat.le_succ_of_le count,closed,cp⟩

end Induction

open G2WaitCommit (Passive)
open C7DeployedLayout (Fits)
open C7R7Loader (publicationCoefficient)
open C7SameNetworkBoot (readerWidth)
open Successor (lane Enabled)
open F3CoefficientRun.SharedLength (State)
open G3SetupTape (output resultPort)
open Groups (Group)

/-- The equality below is between the actual programs, not their actions
on a speculative domain of states. In particular it retains every width. -/
def code {d r : ℕ} (P : Caller.Plan d G3SetupTape.a)
    (later : List (Group (base d) r)) :=
  Caller.route P 3 (fullTable (Successor.capacity (Caller.space P))
    G3SetupTape.stopPort G3SetupTape.rows (Successor.table (Caller.space P) later))

def Choice {d r s : ℕ} (P : Caller.Plan d G3SetupTape.a)
    (later : List (Group (base d) r)) (next : List (Group (base d) s)) : Prop :=
  (⟨s,next⟩ : Σ i, List (Group (base d) i)) = ⟨_,code P later⟩

theorem choose {d r : ℕ} (P : Caller.Plan d G3SetupTape.a)
    (later : List (Group (base d) r)) : Choice P later (code P later) := rfl

/-- Narrow-row fields exported to the first real instruction after the copy. -/
structure CopiedFields {d : ℕ} (P : Caller.Plan d G3SetupTape.a) (p n σ : ℕ)
    (z : Word) (x : Vec (base d)) : Prop where
  live : C7R9Network.Live d x
  idle : LowIdle d x
  state : State (lane (Caller.space P)) x (true::z) (frame n.bits.reverse) 1
  gate : Enabled (Caller.space P) x
  request : Caller.RequestInputs P p n 0 (Caller.source P) x
  record : ∀ y, x (localAt (Successor.capacity (Caller.space P)) (resultPort y)) =
    Stack.encode (frame (binary (output p n σ y)))
  free : ∀ h : Fin (base d), Successor.C G3SetupTape.a + 2 ≤ h.val → x h=0

section Attach
variable {q h m p U N s r : ℕ} {A : C7R6SearchBank.Ports q}
    {work : List (Group q h)} {B : NoPELayout.Layout p}
    (P : Caller.Plan (C7R4CommonRead.w m q+4) G3SetupTape.a)
    (later : List (Group (base (C7R4CommonRead.w m q+4)) r))
    {next : List (Group (base (C7R4CommonRead.w m q+4)) s)}
    {fit : Fits (C7R4CommonRead.w m q+4) B} {hp : 0 < eps}
    (params : Program) (ts : List (Group p U))
    (room : G2WaitCommit.Room (C7R4CommonRead.w m q+4) N B)

local notation "net" => (C7R9Handoff.program A work m next)
local notation "path" => (G2WaitCommit.frontRows ts fit net room)
local notation "cm" => (G2WaitCommit.commit U fit net room)
local notation "ev" => (G2DeployedParameters.Execution A work m next fit eps K hp
  params.payloads 0 0 w.get rfl publicationCoefficient t b c v z)

theorem clear (choice : Choice P later next) (pass : Passive room ts)
    (e : G2DeployedParameters.Execution A work m next fit eps K hp
      params.payloads 0 0 (([] : Word).get) rfl publicationCoefficient t b c v z) :
    OnWait.Bypass (D:=A) («work»:=work) (m:=m) («code»:=next) (fit:=fit) (eps:=eps)
      («K»:=gain eps) (hp:=hp) params (start:=0) (raw:=([] : Word).get)
      (t:=t) (b:=b) (c:=c) (v:=v) (z:=z) ts room := by
  obtain ⟨width,eq⟩ := Sigma.mk.inj choice
  subst s
  have hh := eq_of_heq eq
  subst next
  exact OnWait.routed_zero params ts room (Successor.capacity (Caller.space P))
    (Successor.table (Caller.space P) later) pass (gain_bos eps hp).1 e
      (fun x => Caller.route_other P 3 _ (x:=x)) rfl

theorem copied (choice : Choice P later next) (pass : Passive room ts)
    (e : ev) (pos : c = true) (hn : 0 < w.length)
    (wide : 0 < params.fields.width)
    (paid : Paid params params.fields.width (G3SetupTape.factor params.fields.width) L)
    (pub : t+3 ≤ ConstantParserPrefixCost.parserTicks params.payloads +
      (publicationCoefficient+2)*C7R5Sizes.L (w.length+2)^5) :
    ∃ k T, k+1 ≤ 6000*(params.sigma+logN w.length+2)^2 ∧
      T ≤ G3SetupTape.ticks params.fields.width w.length params.sigma ∧
      4*(w.length+2+(t+2+(k+3+T))) ≤ LoaderPrefixBudget.positionBudget (w.length+2) params.sigma ∧
      let j := t+2+(k+3+T)+2
      G2WaitCommit.Before ts room fit net eps K hp params.payloads 0 w.get j ∧
      (∀ R : ℝ, 1 ≤ R → ∀ u, t+2 ≤ u → u < j →
        G2ExitCarrierBound.Legal B path cm eps K hp params.payloads 0 w.get R u) ∧
      ∃ x, current fit eps K hp params.payloads 0 w.get path cm j x ∧
        CopiedFields P params.fields.width w.length params.sigma z x := by
  obtain ⟨width,eq⟩ := Sigma.mk.inj choice
  subst s
  have hh := eq_of_heq eq
  subst next
  subst c
  obtain ⟨k,y,T,kw,_,_,_,_,tb,_,_,margin,_,cost,seg,here,st,g,req,words,free,_⟩ :=
    Caller.routed_copy P 3 later params ts room pass (gain_bos eps hp).1 e rfl hn
      wide paid.2.1.ge paid.2.2.1 paid.2.2.2.1.ge (fixed_le paid) pub
  refine ⟨k,T,kw,tb,margin,?_⟩
  have enough := seg.1.1 _ le_rfl
  have index : t+2+(k+3+T)+2 = t+2+(k+3+T+F3CoefficientRun.SharedLength.ticks (true::z)) := by
    rw [cost,Nat.add_assoc (t+2)]
  rw [index]
  exact ⟨seg.2.1,seg.2.2.2.1,_,here,enough.1,enough.2.1,st,g,req,words,free⟩

end Attach

section Routed
variable {r : ℕ} (P : Caller.Plan (rawWidth F.Q F.k X.sz+4) G3SetupTape.a)
    (later : List (Group (base (rawWidth F.Q F.k X.sz+4)) r))

theorem empty (ok : F.Confirmed) (choice : Choice P later X.next)
    (rel : X.Release [] t b c v z)
    (paid : Paid X.schedule X.p (G3SetupTape.factor X.p) L) :
    X.Finish [] t (t+3) ∧
    ∃ u : Timing 0, Receipt X.schedule X.p 0 Fin.elim0 Fin.elim0 Fin.elim0 u (t+3) ∧
      u.writeBudget = 0 ∧ u.setup = 0 ∧ u.emptyCleanup = 2 := by
  have e := execute bus ops X.sz X.next X.fit eps K X.he X.fs
    0 0 (([] : Word).get) rfl publicationCoefficient t b c v z (gain_bos eps X.he).1 rel.pub.reference
  have bypass := clear P later X.schedule X.ts X.room choice X.passive e
  obtain ⟨u,h,_,z₁,z₂,two,_⟩ :=
    G5SingleClock.empty X.schedule X.p 0 X.Empty (published X ok rel)
      ((by decide : 2 ≤ 6001).trans paid.2.2.2.2.1) paid.1 bypass.2.2.2.1
  exact ⟨X.finish_bypass bypass (clock_of_receipt X (w:=[]) h),u,h,z₁,z₂,two⟩

structure Inlet (w : Word) (t i : ℕ) (z : Word) (x : Vec (base d₀)) : Prop where
  past : Prefix X w t i
  here : current X.fit eps K X.he X.fs 0 w.get X.fg X.cm i x
  fields : CopiedFields P X.p w.length X.schedule.sigma z x

theorem inlet (choice : Choice P later X.next) (rel : X.Release w t b c v z)
    (hn : 0 < w.length) (paid : Paid X.schedule X.p (G3SetupTape.factor X.p) L) :
    ∃ k T, k+1 ≤ 6000*(X.schedule.sigma+logN w.length+2)^2 ∧
      T ≤ G3SetupTape.ticks X.p w.length X.schedule.sigma ∧
      4*(w.length+2+(t+2+(k+3+T))) ≤ LoaderPrefixBudget.positionBudget
        (w.length+2) X.schedule.sigma ∧
      ∃ x, Inlet X P w t (t+2+(k+3+T)+2) z x := by
  have hk := (gain_bos eps X.he).1
  have e := execute bus ops X.sz X.next X.fit eps K X.he X.fs
    0 0 w.get rfl publicationCoefficient t b c v z hk rel.pub.reference
  have first : c=true := by
    have reference := G2TargetPrefix.publish X.ts.length hk e (G2TargetPrefix.release_path e)
    apply native_head reference rel.short _ hn
    intro two
    obtain ⟨tr,e₀,clock,walk,count⟩ := rel.long two
    refine ⟨tr,e₀,clock,?_,count⟩
    apply walk.congr_on
    intro j _ hj
    have cut : j ≤ t := by omega
    exact (reference.bank_eq j cut).trans (rel.pub.bank_eq j cut).symm
  obtain ⟨k,T,kw,tb,margin,pre,early,x,here,fields⟩ :=
    copied P later X.schedule X.ts X.room choice X.passive e first hn X.install.hp paid rel.pub.cost
  exact ⟨k,T,kw,tb,margin,x,⟨⟨(Nat.le_add_right _ _).trans (Nat.le_add_right _ _),
    pre,early _ (box X)⟩,here,fields⟩⟩

section Positive
variable (a : Bool) (tail : Word)
local notation "word" => (a::tail)
variable (D : Plan (base (rawWidth F.Q F.k X.sz + 4)))
  (prior : Block (base (rawWidth F.Q F.k X.sz + 4))) (live : ℕ → ℕ → Prop)


local notation "addr" => (fun y => localAt (Successor.capacity (Caller.space P))
  (G3SetupTape.resultPort y))

/-- Local trace obtained by projecting the real input row. It has not
yet been embedded on the caller's physical wires. -/
def RatioStop (x : Vec (base d₀)) (R : ℕ) : Prop :=
  let input : Vec 3 := fun y => x (addr (Fin.castAdd 5 y))
  let run := Coupled.logical G3SetupTape.Ratio.rows (G3SetupTape.Ratio.entry input)
  let f := G3SetupTape.output X.p (word).length X.schedule.sigma
  0 < R ∧ (∀ u < R, run u G3SetupTape.Ratio.stopPort = 0) ∧
    run R G3SetupTape.Ratio.stopPort = 1 ∧
    (∀ u ≤ R, ScaleBounds.Bounded 1 (run u)) ∧
    run R G3SetupTape.Ratio.uPort =
      EncodedConstantParser.bitStack (binary (F4ClippedRatio.workBits (word).length (f 1) (f 2))) ∧
    run R G3SetupTape.Ratio.lPort =
      EncodedConstantParser.bitStack (binary (F4ClippedRatio.rounds (f 1) (f 2))) ∧
    (∀ u, run u G3SetupTape.Ratio.unitPort = 1 ∧
      ∀ l, run u (G3SetupTape.Ratio.inputPort l) = input l)

theorem ratio {i : ℕ} {x : Vec (base d₀)} (h : Inlet X P word t i z x) :
    ∃ R, RatioStop X P a tail x R ∧
      R ≤ G3SetupTape.Ratio.ticks X.p (word).length X.schedule.sigma := by
  obtain ⟨R,h₀,h₁,h₂,h₃,h₄,h₅,h₆,_,_,hb,_⟩ :=
    G3SetupTape.Ratio.at_row X.p (word).length X.schedule.sigma X.install.hp
      (Nat.succ_pos _) x addr h.fields.record
  exact ⟨R,⟨h₀,h₁,h₂,h₃,h₄,h₅,h₆⟩,hb⟩

/-- Only the not-yet-installed portion from the copy to round zero.
The caller pays the local ratio tape once, and separately reports real
launch, extraction and routing passes. No obligations before i occur
in the postcondition. -/
def StartWork (L t : ℕ) : Prop :=
  ∀ i z x, Inlet X P word t i z x →
    ∀ R, RatioStop X P a tail x R → ∃ e,
      2+e ≤ L*(X.schedule.sigma+1)^3*((word).length+2)^6*logN (word).length ∧
      let j := i+(R+e)
      (∀ u, i ≤ u → u < j → legal X word u) ∧
      G2WaitCommit.Before X.ts X.room X.fit X.pr eps K X.he X.fs 0 (List.get word) j ∧
      live 0 j

/-- Two copy passes and two wrapper passes fit the price of the
remaining setup even for the smallest positive allowance. -/
theorem four_passes (n σ : ℕ) {l : ℕ} (hl : 1 ≤ l) :
    2+2 ≤ l * (σ+1)^3 * (n+2)^6 * logN n := by
  have h : 1 ≤ logN n := Nat.clog_pos (by decide : 1 < 2) (by omega : 2 ≤ n+2)
  have a : 1 ≤ l*(σ+1)^3 := Nat.mul_pos hl (pow_pos (Nat.succ_pos _) _)
  have b : 2^6 ≤ (n+2)^6 := Nat.pow_le_pow_left (by omega) _
  exact (by decide : 2+2 ≤ 1 * 2^6 * 1).trans (Nat.mul_le_mul (Nat.mul_le_mul a b) h)

/-- For a physical embedding with one load and one export pass,
there is no additional rate obligation for the caller. -/
theorem startWork_of_install (hl : 1 ≤ L)
    (run : ∀ i z x, Inlet X P word t i z x →
      ∀ R, RatioStop X P a tail x R →
      let j := i+(R+2)
      (∀ u, i ≤ u → u < j → legal X word u) ∧
      G2WaitCommit.Before X.ts X.room X.fit X.pr eps K X.he X.fs 0 (List.get word) j ∧
      live 0 j) :
    StartWork X P a tail live L t := by
  intro i z x h R stop
  exact ⟨2,four_passes _ _ hl,run i z x h R stop⟩

/-- Count a separate unary countdown conversion only when it really
runs. The coefficient can be picked independently of the input and
of the exponent selected by the budget search. -/
theorem countdown_cost {n c k u l : ℕ} (σ : ℕ)
    (fee : c+4 ≤ l) (degree : k ≤ 6) (ticks : u ≤ c*(n+2)^k) :
    2+(2+u) ≤ l * (σ+1)^3 * (n+2)^6 * logN n := by
  have h : 1 ≤ logN n := Nat.clog_pos (by decide : 1 < 2) (by omega : 2 ≤ n+2)
  have a := Nat.le_mul_of_pos_right l (show 0 < (σ+1)^3 from pow_pos (Nat.succ_pos _) _)
  have b := Nat.le_mul_of_pos_right 4 (show 0 < (n+2)^6 from pow_pos (Nat.succ_pos _) _)
  have d := ticks.trans (Nat.mul_le_mul_left c (Nat.pow_le_pow_right (by omega) degree))
  apply le_trans _ (Nat.le_mul_of_pos_right _ h)
  apply le_trans _ (Nat.mul_le_mul_right _ (fee.trans a))
  rw [Nat.add_mul]
  omega

theorem startWork_of_countdown {coef k : ℕ}
    (fee : coef+4 ≤ L) (degree : k ≤ 6)
    (run : ∀ i z x, Inlet X P word t i z x →
      ∀ R, RatioStop X P a tail x R → ∃ u, u ≤ coef*((word).length+2)^k ∧
      let j := i+(R+2)+u
      (∀ v, i ≤ v → v < j → legal X word v) ∧
      G2WaitCommit.Before X.ts X.room X.fit X.pr eps K X.he X.fs 0 (List.get word) j ∧
      live 0 j) :
    StartWork X P a tail live L t := by
  intro i z x h R stop
  obtain ⟨u,time,rest⟩ := run i z x h R stop
  refine ⟨2+u,countdown_cost _ fee degree time,?_⟩
  simpa only [Nat.add_assoc] using rest

theorem start (choice : Choice P later X.next) (rel : X.Release word t b c v z)
    (paid : Paid X.schedule X.p (G3SetupTape.factor X.p) L)
    (run : StartWork X P a tail live L t) :
    ∃ k T R e, k+1 ≤ 6000*(X.schedule.sigma+logN (word).length+2)^2 ∧
      T ≤ G3SetupTape.ticks X.p (word).length X.schedule.sigma ∧
      R ≤ G3SetupTape.Ratio.ticks X.p (word).length X.schedule.sigma ∧
      2+e ≤ L*(X.schedule.sigma+1)^3*((word).length+2)^6*logN (word).length ∧
      Stage X a tail D prior live t 0 (t+2+(k+3+T)+(R+(2+e))) := by
  obtain ⟨k,T,kw,tb,_,x,h⟩ := inlet X P later choice rel (Nat.succ_pos _) paid
  obtain ⟨R,stop,rb⟩ := ratio X P a tail h
  obtain ⟨e,eb,loc,win,init⟩ := run _ _ _ h R stop
  refine ⟨k,T,R,e,kw,tb,rb,eb,?_⟩
  have pos := extend X h.past (Nat.le_add_right _ _) win loc
  rw [show t+2+(k+3+T)+(R+(2+e)) = t+2+(k+3+T)+2+(R+e) by omega]
  exact ⟨pos,by rw [if_neg (Ne.symm (Nat.succ_ne_zero _))]; exact init⟩

end Positive

section Decode
open F6CallerWired (Gates selected phase_eq_enable_iff)

theorem action {d r h : ℕ} {P : Caller.Plan d G3SetupTape.a}
    {idle : List (Group (base d) r)} {next : List (Group (base d) h)}
    (installed : Choice P idle next) (y : Vec (base d)) :
    Groups.run next y = Groups.run (code P idle) y := by
  obtain ⟨width,eq⟩ := Sigma.mk.inj installed
  subst h
  rw [eq_of_heq eq]

set_option maxHeartbeats 900000 in
theorem wired_branch {d r f h : ℕ} {P : Caller.Plan d G3SetupTape.a}
    (old : List (Group (base d) r))
    (D : Plan (base d)) (m : ℕ) (prior : Block (base d))
    (M : C7R9Network.Program d f h) (B : D.B = Successor.B) (A : D.a = G3SetupTape.a)
    (installed : Choice P (Caller.completion (Caller.phase P 7) old
      (route D m prior (request D)).2) M.next)
    {x : Vec (base d)} (gates : Gates P D x) : Wired D M m prior x := by
  intro y live _ same
  apply (action installed y).trans
  have switch := (phase_eq_enable_iff P D B A 7).2 rfl
  generalize (Caller.phase P 7) = sel at switch ⊢
  subst sel
  exact selected P D 3 G3SetupTape.stopPort G3SetupTape.rows old
    m prior B A gates live same

/-- Use the actual installed engine as the decoder's program. This is
a local selector fact on the final phase, including preservation of
the external controls while the counter occupies its private cells. -/
theorem wired_engine {d p r f h : ℕ} {P : Caller.Plan d G3SetupTape.a}
    (Q : Caller.PulseSpace P) (size : Q.w = 28) (R : ReadySlots.Layout p)
    (fit : Fits d R.base.base) (G : ℕ) (eps gainValue : ℚ)
    (old : List (Group (base d) r))
    (D : Plan (base d)) (m : ℕ) (prior : Block (base d))
    (M : C7R9Network.Program d f h) (B : D.B = Successor.B) (A : D.a = G3SetupTape.a)
    (installed : Choice P (Q.later size R fit G eps gainValue old
      (route D m prior (request D)).2) M.next)
    {x : Vec (base d)} (gates : Gates P D x) : Wired D M m prior x := by
  exact wired_branch (P:=P)
    (Q.arms (Q.prior size old (Q.attachGate size p)) (Q.firstGate p G eps gainValue)
      (Q.secondGate p G eps gainValue) (Relaxation.PrivatePC.finish R fit Q.cell))
    D m prior M B A installed gates

end Decode


variable (D : Plan (base (rawWidth F.Q F.k X.sz+4)))
    (prior : Block (base (rawWidth F.Q F.k X.sz+4)))

/-- The two local obligations of the installed consumer. Each round must
supply its front before it may use the position bound in its second half.
The last transition writes the counter inputs, not the decoder output. -/
def Rounds (L : ℕ) : Prop :=
  ∀ a tail t b c v z, X.Release (a::tail) t b c v z →
    ∃ (live : ℕ → ℕ → Prop) (s : ℕ) (nodes : Fin (a::tail).length → ℤ)
      (num bits : Fin (a::tail).length → ℕ) (Z : ℕ → ℕ → MomentTiming → Prop),
      StartWork X P a tail live L t ∧
      FeedbackStep X.schedule X.p s nodes num bits (Stage X a tail D prior live t) Z

/-- Same table, publication time, input, allocation, and clock through
the exit. The branch for the empty word uses no counter or query. -/
theorem completes (ok : F.Confirmed) (choice : Choice P later X.next)
    (paid : Paid X.schedule X.p (G3SetupTape.factor X.p) L)
    (fit : D.tail ≤ readerWidth d₀) (sep : D.Q.val ≠ 23)
    (steps : Rounds X P D prior L) : X.Completes := by
  intro w t b c v z rel
  cases w with
  | nil => exact ⟨t+3,(empty X P later ok choice rel paid).1⟩
  | cons a tail =>
    obtain ⟨live,s,nodes,num,bits,Z,run,step⟩ := steps a tail t b c v z rel
    obtain ⟨k,T,R,e,write,first,second,laterFee,ready⟩ :=
      start X P later a tail D prior live choice rel paid run
    obtain ⟨i,_,_,_,_,_,out⟩ :=
      positive X a tail D prior live s nodes num bits Z ok rel paid fit sep
        write first second laterFee ready step
    exact ⟨i,out⟩

end Routed

/-- The priority branches and the fallback program of the actual query
engine have precisely the ordering used in the launch proof. -/
theorem engine {d p r f : ℕ} {P : Caller.Plan d G3SetupTape.a}
    (Q : Caller.PulseSpace P) (size : Q.w = 28) (R : ReadySlots.Layout p)
    (fit : Fits d R.base.base) (G : ℕ) (eps gainValue : ℚ)
    (old : List (Group (base d) r)) (leaf : Group (base d) f) :
    Choice P (Q.later size R fit G eps gainValue old leaf)
      (Q.engine size R fit G eps gainValue old leaf) := rfl

section Design
open NoPERationalRecognition
variable (A : Design) (machine : Source) {u r : ℕ}
    (next : List (Group (base A.R.d) u))
    (P : Caller.Plan A.R.d G3SetupTape.a)
    (later : List (Group (base A.R.d) r))
    (D : Plan (base A.R.d)) (prior : Block (base A.R.d))

local notation "fee" => G5FixedPrice.allowance A.costs (A.p machine.q machine.m) A.G

/-- Pricing precedes the input word. No additional choice of clock
constants, multiplier or decoder gain is made here. -/
theorem fee_pos : 1 ≤ fee := Nat.pow_pos (by decide : 0 < 2)

theorem fee_covers {c : ℕ} (h : c+4 ≤ 2^(A.costs.b * 5)) : c+4 ≤ fee :=
  h.trans (Nat.pow_le_pow_right (by decide)
    (Nat.mul_le_mul_left _ (G5FixedPrice.bits_five _ _)))

theorem design (ok : A.R.F.Confirmed) (len : next.length = max 10 A.z.after)
    (choice : Choice P later next)
    (fit : D.tail ≤ readerWidth A.R.d) (sep : D.Q.val ≠ 23)
    (steps : Rounds (A.table machine next) P D prior fee) :
    (A.table machine next).Completes :=
  completes (A.table machine next) P later D prior ok choice
    (A.paid machine next len).1 fit sep steps

/-- One possible spelling of the endpoint for the assembler: the input
layout is fixed before `old` and `leaf`, and the total depth is recovered
from the actual engine list. No appeal to a second installation. -/
theorem engine_design {f : ℕ} (Q : Caller.PulseSpace P) (size : Q.w = 28)
    (old : List (Group (base A.R.d) r)) (leaf : Group (base A.R.d) f)
    (ok : A.R.F.Confirmed) (length : max 10 old.length = max 10 A.z.after)
    (fit : D.tail ≤ readerWidth A.R.d) (sep : D.Q.val ≠ 23) :
    let profile := A.profile machine.q machine.m
    let R := Ready.squareLayout machine profile (A.width machine.q machine.m)
    let place : Fits A.R.d R.base.base := G2WaitCommit.readySquare_fits A.R.d
      (MachineCircuit.width machine.q machine.m) (Ready.baseShape machine.q)
      (Effective.root profile machine.q machine.m)
      (Ready.enough machine profile (A.width machine.q machine.m))
    let rows := Q.engine size R place A.G A.eps (gain A.eps) old leaf
    let target := A.table machine rows
    Rounds target P D prior fee → target.Completes := by
  intro profile R place rows target steps
  exact design A machine rows P (Q.later size R place A.G A.eps (gain A.eps) old leaf)
    D prior ok ((Q.engine_length size R place A.G A.eps (gain A.eps) old leaf).trans length)
    (engine Q size R place A.G A.eps (gain A.eps) old leaf) fit sep steps

end Design

section Settled
open F4FixedFeedbackSchedule

/-- The launch and final accumulator write already occur in the duration
returned by PulseSpace.settle. Only the subsequent phase transition is new. -/
theorem settle_resume {u l ticks overhead : ℕ} {bs : List Bool}
    (time : 1+ticks = overhead + Joined.totalPasses u l + (bs.length+1))
    (cap adv : ℕ) :
    resume cap (overhead + Joined.totalPasses u l) bs.length adv =
      cap+3+1+ticks+adv := by
  unfold resume
  omega

/-- Use with `Stage` and `advance`. The caller first returns the front
costs. The actual ratio run, accumulator bits and one phase change are
only requested once this capture has been proved in budget. -/
theorem feedback_of_settle {n : ℕ} (price : Program) (p s : ℕ)
    (nodes : Fin n → ℤ) (num bits : Fin n → ℕ)
    (st : ℕ → ℕ → Prop) (Z : ℕ → ℕ → MomentTiming → Prop)
    (run : ∀ (r : Fin n) j, st r.val j →
      ∃ pre, Front price p s nodes num bits r pre ∧
        (let cap := G5SingleClock.capture p s nodes j pre
         n+2+cap ≤ LoaderPrefixBudget.positionBudget (n+2) price.sigma →
         ∃ (bs : List Bool) (ticks overhead : ℕ),
           let u := ratioBits p price.sigma n
           let l := ratioRounds p price.sigma n
           let div := overhead + Joined.totalPasses u l
           1+ticks = div + (bs.length+1) ∧
           overhead ≤ (l+1)*(u+1)*scan price n ∧
           bs.length + pre.roundCounter + 1 ≤ extra price n ∧
           Z r.val j {pre with ratio := div, accumulatorInput := bs.length, roundAdvance := 1} ∧
           st (r.val+1) (cap+3+1+ticks+1))) :
    FeedbackStep price p s nodes num bits st Z := by
  intro r j entry
  obtain ⟨pre,front,back⟩ := run r j entry
  refine ⟨pre,front,?_⟩
  intro cap margin
  obtain ⟨bs,ticks,overhead,time,fee,small,observed,after⟩ := back margin
  refine ⟨overhead,bs.length,1,fee,small,observed,?_⟩
  exact (settle_resume (bs:=bs) time cap 1).symm ▸ after

end Settled

end
end Coconut.G5CompleteLoad
