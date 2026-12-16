import Coconut.G5CompleteLoad
import Coconut.NoPEFamily145
import Coconut.F4UniformCycle
import Coconut.G3FirstLaunch

/-! # Feedback accounting for the assembled loader

Use the actual G.3 tapes, publication clock and installed return path.
Only the coefficient front and the in-budget call are delegated per
moment. The count, return, advance and final decoder run are internal.
-/

namespace Coconut.G5FamilyLoad
open G5CompleteLoad
noncomputable section
open NoPERecognition145 NoPERecognition145.Gate NoPERationalRecognition
open NoPEFamily145 G5SharpLoadTime G5FixedPrice
open G5SingleClock ReferenceLoaderCost
open DecodePrecisionSchedule (accumulatorBits)
open NoPEPostload145 F4UniformMomentRun
open C7R9Tap (base)
open Groups (Group)
open G2DeployedParameters (gain)
open F6PhysicalDecodeEntry.CounterTape
open C7SameNetworkBoot (readerWidth)
set_option maxHeartbeats 530000
set_option maxRecDepth 14000
set_option quotPrecheck false

theorem separate {d : ℕ} {P : Caller.Plan d G3SetupTape.a}
    (Q : Caller.PulseSpace P) : (G6DecodeWeights.layout Q).Q.val ≠ 23 := by
  rw [(G6DecodeWeights.slots_agree Q).2.2.2.2.1]
  have h : 206 ≤ Successor.C G3SetupTape.a := by
    unfold Successor.C Successor.B
    omega
  exact Nat.ne_of_gt ((by decide : 23 < 206).trans_le (h.trans (Nat.le_add_right _ _)))

variable (s : Spec) (eps : ℚ) (he : 0 < eps) (S : Source)
variable {r : ℕ} (old : List (Group (base (d s.J)) r))
local notation "dp" => (s.design eps he)
local notation "net" => (s.next eps he S old)
local notation "X₀" => ((dp).table S (net))
local notation "M₀" => (P s.J)
local notation "Q₀" => (Q s.J)
local notation "D₀" => (G6DecodeWeights.layout (Q₀))
local notation "prior₀" => (G6DecodeWeights.unused (base (d s.J)))
local notation "L₀" => allowance (dp).costs ((dp).p S.q S.m) (dp).G

theorem nine : 5 + 4 ≤ L₀ := by
  apply fee_covers (dp) S
  have lb : 9 ≤ (dp).costs.b :=
    ((Nat.le_add_left 9 s.cost).trans (le_max_right _ _)).trans (s.cut_price eps he)
  exact (by decide : 5+4 ≤ 2^(9*5)).trans
    (Nat.pow_le_pow_right (by decide : 0<2) (Nat.mul_le_mul_right _ lb))

theorem bounded : (X₀).B = 5 :=
  Ready.box (F:=(dp).R.F) S he ((dp).profile S.q S.m) ((dp).width S.q S.m) (dp).h (net)

theorem pull {d r u : ℕ} {P : Caller.Plan d G3SetupTape.a}
    {later : List (Group (base d) r)} {left right : List (Group (base d) u)}
    (eq : left = right) (h : Choice P later right) : Choice P later left :=
  eq.symm ▸ h

theorem ratio_rate {price : Program} {p f L : ℕ} (paid : Paid price p f L) :
    F4ReciprocalTape.rate p price.sigma ≤ price.rate := by
  exact paid.2.2.2.2.2.2

theorem table_choice (A : Design) (S : Source) {g z : ℕ}
    {P : Caller.Plan A.R.d G3SetupTape.a}
    {later : List (Group (base A.R.d) g)}
    {next : List (Group (base A.R.d) z)}
    (h : Choice P later next) :
    Choice P later (A.table S next).pr.next :=
  pull (A.same_caller S next) h

theorem useInstalled (A : Design) (S : Source) {g h : ℕ}
    {P : Caller.Plan A.R.d G3SetupTape.a} (Q : Caller.PulseSpace P) (size : Q.w = 28)
    (R : ReadySlots.Layout h) (place : C7DeployedLayout.Fits A.R.d R.base.base)
    (old : List (Group (base A.R.d) g))
    {x : Vec (base A.R.d)} (gates : F6CallerWired.Gates P (G6DecodeWeights.layout Q) x) :
    let y := Q.engine size R place A.G A.eps (gain A.eps) old (G6DecodeWeights.leaf Q S.m)
    Wired (G6DecodeWeights.layout Q) (A.table S y).pr S.m
      (G6DecodeWeights.unused (base A.R.d)) x := by
  intro y
  have installed := engine Q size R place A.G A.eps (gain A.eps) old (G6DecodeWeights.leaf Q S.m)
  have installed' := table_choice A S installed
  exact wired_engine Q size R place A.G A.eps (gain A.eps) old
    (G6DecodeWeights.layout Q) S.m (G6DecodeWeights.unused (base A.R.d))
    (A.table S y).pr rfl rfl installed' gates

theorem useWiring {x : Vec (base (d s.J))} (gates : F6CallerWired.Gates (M₀) (D₀) x) :
    Wired (D₀) (X₀).pr S.m (prior₀) x :=
  useInstalled (dp) S (Q₀) (size s.J) (s.layout eps he S) (s.fit eps he S) old gates

open C7R7BinaryPublish (rawWidth)
open F4ReciprocalBitStream (frame)
open ConstantParserPrefixCost (binary)


section Narrow
variable {d : ℕ} {P : Caller.Plan d G3SetupTape.a} (Q : Caller.PulseSpace P)
local notation "D" => (G6DecodeWeights.layout Q)

theorem final_gates {x : Vec (base d)} (st : Q.Stepped x)
    (on : x (Caller.phase P 7) = 1) : F6CallerWired.Gates P D x :=
  ⟨st.one,st.six,st.c,st.r₀,st.dispatch,st.outer,st.sent,st.shared,
    (congrArg x (G6DecodeWeights.slots_agree Q).1).trans on⟩

theorem unused {x : Vec (base d)} (st : Q.Stepped x) : Unused D x := by
  intro i hi
  apply st.clear
  change Q.E ≤ (D).U + i
  rw [(G6DecodeWeights.slots_agree Q).2.2.2.2.2]
  have := Q.high
  omega


local notation "src" => (Caller.source P)

structure LastRow (p : ℕ) (ε : ℚ) {n : ℕ} (w : Fin (n+1) → Bool) (x : Vec (base d)) : Prop where
  stepped : Q.Stepped x
  on : x (Caller.phase P 7) = 1
  key : x (src ⟨16,by omega⟩) = Stack.encode (frame (binary (accumulatorBits p (n+1))))
  inputs : Caller.RequestInputs P p (n+1) (n+1) src x
  sum : Bus.PartialSum p ε (gain ε) w (n+1) (x (src ⟨6,by omega⟩))

theorem final_slots {p n : ℕ} {ε : ℚ} {w : Fin (n+1) → Bool} {x : Vec (base d)}
    (raw : LastRow Q p ε w x) :
    x (enable D)=1 ∧ x (pins D).src = Stack.encode (frame (binary (accumulatorBits p (n+1)))) ∧
    x (D).Q=Bus.tally (n+1) ∧ Bus.PartialSum p ε (gain ε) w (n+1) (x (low D 187 (by decide))) := by
  obtain ⟨en,word,acc,ct,_⟩ := G6DecodeWeights.slots_agree Q
  rw [en,word,ct,acc]
  exact ⟨raw.on,raw.key,raw.inputs.counter,raw.sum⟩

end Narrow


section Endpoint
variable (a : Bool) (tail : Word)
local notation "word" => (a::tail)

/-- The last physical phase chooses the installed counter. -/
theorem terminal {j : ℕ} {x : Vec (base (d s.J))}
    (hit : current (X₀).fit eps (gain eps) he (X₀).fs 0 (List.get word) (X₀).fg (X₀).cm j x)
    (raw : LastRow (Q₀) (X₀).p eps (List.get word) x) :
    Terminal (X₀) a tail (D₀) (prior₀) j := by
  have st := raw.stepped
  obtain ⟨on,record,tally,part⟩ := final_slots (Q₀) raw
  have wired := useWiring s eps he S old (final_gates (Q₀) st raw.on)
  exact ⟨x,wired,hit,st.live,st.low,st.six,on,unused (Q₀) st,
    record,tally,part,st.dark.1,st.dark.2.2.2,st.dark.2.1,st.dark.2.2.1⟩
end Endpoint

open Caller.PulseSpace (Frames)
section Frames
variable {d : ℕ} (P : Caller.Plan d G3SetupTape.a)
variable (Q : Caller.PulseSpace P) (size : Q.w=28) (saved : Caller.Idx P)

structure Pending (p σ : ℕ) (ε : ℚ) {n : ℕ} (w : Fin (n+1) → Bool)
    (r : ℕ) (stack : List (Fin 4)) (x : Vec (base d)) : Prop where
  ready : Q.Producing size saved p σ (n+1) r (x (Caller.source P ⟨6,by omega⟩)) stack x
  all : Frames P p (n+1) σ x
  partialSum : Bus.PartialSum p ε (gain ε) w r (x (Caller.source P ⟨6,by omega⟩))
  clear : ∀ i : Fin (base d), P.Z + P.extra ≤ i.val → x i=0

end Frames

section Retire
open Caller (Location Delivered)
open G2WaitCommit (Before fullRows frontRows)
open F4FixedFeedbackSchedule
open F4FixedFeedbackSchedule.CallerBank
open F1ReturnToNextRequest (coefficientInteger magnitudeBits)
open GeneratedLoaderMomentRecords (records)
open F4ReciprocalTape (Sources)
open Reciprocal (addr)
variable {d : ℕ} {P : Caller.Plan d G3SetupTape.a} (Q : Caller.PulseSpace P) (size : Q.w=28)
    {p n r₀ s₀ k₀ h₀ : ℕ} (R : ReadySlots.Layout p) (fit : C7DeployedLayout.Fits d R.base.base)
    (ε : ℚ) (pos : 0<ε) (fs : List (List Bool)) (ts : List (Group p h₀))
    (M : C7R9Network.Program d r₀ s₀) (res : G2WaitCommit.Room d k₀ R.base.base)
    (w : Fin (n+1) → Bool)
    {g f : ℕ} (stop : Fin G3SetupTape.a) (core : List (Group G3SetupTape.a g))
    (leaf : Group (base d) f)
    {u b : ℕ} {e : F4ReciprocalTape.Layout u} {V : Sources e}
    {F : Layout u} {T : Term.Layout u} {count flag : Fin u}
    (slot : Fin (u+2+2+2) ↪ Fin (base d)) (fallback : List (Group (base d) b))
    (saved : Caller.Idx P)

local notation "K" => (gain ε : ℚ)
local notation "N" => (n+1)
local notation "row" => fullRows ts fit M res
local notation "pre" => Before ts res fit M ε K pos fs 0 w
local notation "here" => Location R fit ε K pos fs (row) 0 w
local notation "domain" => G2ExitCarrierBound.Legal R.base.base
  (frontRows ts fit M res) (G2WaitCommit.commit h₀ fit M res) ε K pos fs 0 w 5
local notation "G₀" => (ts.length+G2DeployedParameters.groups M)
local notation "ar₀" => Reciprocal.table V F T count flag
local notation "stop₀" => addr (F (.pc 13))
local notation "init₀" => addr (e (.pc .start))
local notation "arm₀" => Q.ratioArm slot ar₀ stop₀ init₀ (Q.middle fallback saved)
local notation "installed" => Q.Installed size M stop core arm₀ (Q.attachGate size p)
  (Q.firstGate p G₀ ε K) (Q.secondGate p G₀ ε K)
  (Relaxation.PrivatePC.finish R fit Q.cell) leaf

/-- Execute the return on the actual clock, carrying all eight G.3 records
across it. Phase 6 resumes only when the counter still has a successor. -/
theorem retire
    (silent : G2WaitCommit.Passive res ts) (high : C7R9Network.HighRow M)
    (pins : Reciprocal.Pins V F T count flag) (wires : Bus.Wiring F T count)
    (maps : Q.RatioMap V F T count slot) (lenSafe : Bus.Protected F T count V.len)
    (start : Q.Loader V F T count flag slot) (inst : installed)
    (price : Program) {L : ℕ} (paid : Paid price p (G3SetupTape.factor p) L)
    {r cut t m : ℕ} {buf : Vec p} {stack : List (Fin 4)} {x : Vec (base d)}
    {acc : ℝ} {bs : List Bool} {neg : Bool} (prev : pre t)
    (hold : Frames P p N price.sigma x)
    (cargo : Caller.PulseSpace.Tapes saved p price.sigma N r acc stack x)
    (words : Caller.PulseSpace.RatioWords P p price.sigma N bs neg acc x)
    (reserve : 26 ≤ saved.val)
    (receipt : Delivered P R fit ε K pos fs ts M res 0 w cut t m r price.sigma buf x 3 stack)
    (hr : r<N) (part : Bus.PartialSum p ε K w r acc)
    (sg : neg = decide (coefficientInteger (records p ε K n) r < 0))
    (tape : bs = magnitudeBits (F3CoefficientRun.slots p N)
      (coefficientInteger (records p ε K n) r).natAbs) :
    let cap := t+(m+1)
    let u₀ := ratioBits p price.sigma N
    let l₀ := ratioRounds p price.sigma N
    ∃ (y : Vec (base d)) (ticks overhead : ℕ),
      let endAt := cap+3+1+ticks+1
      1+ticks=overhead+Joined.totalPasses u₀ l₀+(bs.length+1) ∧
      overhead ≤ (l₀+1)*(u₀+1)*scan price N ∧
      here endAt y ∧ pre endAt ∧ (∀ l, cut≤l → l<endAt → domain l) ∧
      Frames P p N price.sigma y ∧
      (r+1<N → Pending P Q size saved p price.sigma ε w (r+1) stack y) ∧
      (r+1=N → LastRow Q p ε w y) := by
  intro cap u₀ l₀
  obtain ⟨y,ticks,o,time,fee,loc,early,legal,st,rem,length,ks,width,loops,
    request,ret,sum,_,more,last,blank,keep⟩ :=
    Q.next_moment size R fit ε K pos fs ts M res 0 w stop core leaf slot fallback saved
      silent high (G2DeployedParameters.gain_bos ε pos) pins wires maps lenSafe start inst
      price (ratio_rate paid) rfl prev cargo.request words reserve cargo.remaining
      cargo.precision receipt hr part sg tape
  have fresh := hold.across keep
  refine ⟨y,ticks,o,time,fee,loc,early,legal,fresh,?_,?_⟩
  · intro h
    obtain ⟨ok,on,_⟩ := more h
    exact ⟨⟨ok,on,st.drop,st.idle,st.advanced,
      ⟨request,rem,length,ks,width,loops,rfl,ret⟩⟩,fresh,sum,blank⟩
  · intro h
    obtain ⟨_,on,_⟩ := last h
    rw [h] at request sum
    exact ⟨st,on,ks,request,sum⟩
end Retire

section Startup
open G2DeployedParameters (execute gain_bos)
open C7DeployedLayout (Fits)
open C7R7Loader (publicationCoefficient)
open Caller.PulseSpace (fullDepth)
open G2WaitCommit (Before fullRows frontRows Passive)
open C7R7BinaryPublish (nativeBody radius)
open C7FixedTrialToRecords

variable {p q h m n U u f g b₀ N : ℕ} {A : C7R6SearchBank.Ports q}
    {work : List (Group q h)}
variable {P : Caller.Plan (C7R4CommonRead.w m q+4) G3SetupTape.a}
    (Q : Caller.PulseSpace P)
    (gap : Successor.C G3SetupTape.a+31+G3SetupTape.Ratio.a+2 ≤ Q.E)
    (size : Q.w=28) (R : ReadySlots.Layout p) (fit : Fits (C7R4CommonRead.w m q+4) R.base.base)
    {ε : ℚ} {pos : 0 < ε} (params : Program) (ts : List (Group p U))
    (res : G2WaitCommit.Room (C7R4CommonRead.w m q+4) u R.base.base)
    (slot : Fin N ↪ Fin (base (C7R4CommonRead.w m q+4))) (arithmetic : List (Group N f)) (done initial : Fin N)
    (j : Caller.Idx P) (coeff : List (Group (base (C7R4CommonRead.w m q+4)) b₀)) (outlet : Group (base (C7R4CommonRead.w m q+4)) g)

local notation "front₁" => Q.frontRows₀ j (G3RatioInstall.rows (Q.launchLayout gap)) coeff
local notation "lower₁" => Q.ordinary slot arithmetic done initial front₁ j
local notation "K" => (gain ε : ℚ)
local notation "fs" => params.payloads

theorem same_depth {v : ℕ} (lo : List (Group (base (C7R4CommonRead.w m q+4)) v)) (G : ℕ)
    (depth : ts.length + G2DeployedParameters.groups
      (C7R9Handoff.program A work m (Q.engine size R fit G ε K lo outlet)) = G) :
    fullDepth A work m ts lo = G := by
  rw [G5DeployedSetup.Effective.caller_depth,Q.engine_length] at depth
  exact depth

variable {b c : Bool} {v z : List Bool} {t L : ℕ} (w : Fin (n+1) → Bool)
local notation "goal₁" => Q.engine size R fit (fullDepth A work m ts lower₁) ε K lower₁ outlet

/-- Count each real interval once. The two copy feedbacks precede the
ratio installation; the last delay is the conversion of the countdown. -/
theorem launch_rows {r : ℕ} {next : List (Group (base (C7R4CommonRead.w m q+4)) r)}
    (shape : (⟨_,next⟩ : Σ i, List (Group (base (C7R4CommonRead.w m q+4)) i)) = ⟨_,goal₁⟩)
    (hj : j.val=26) (hz : P.Z=Successor.C G3SetupTape.a+30) (ex : P.extra=1)
    (silent : Passive res ts)
    (e : G2DeployedParameters.Execution A work m next fit ε K pos fs 0 0 w rfl
      publicationCoefficient t b c v z)
    (first : c=true) (wide : 0<params.fields.width)
    (paid : Paid params params.fields.width (G3SetupTape.factor params.fields.width) L)
    (pub : t+3 ≤ ConstantParserPrefixCost.parserTicks fs +
      (publicationCoefficient+2)*C7R5Sizes.L (n+1+2)^5) :
    let M := C7R9Handoff.program A work m next
    ∃ (k T r₀ u₀ : ℕ) (y : Vec (base (C7R4CommonRead.w m q+4))),
      k+1 ≤ 6000*(params.sigma+logN (n+1)+2)^2 ∧
      0<T ∧ T ≤ G3SetupTape.ticks params.fields.width (n+1) params.sigma ∧
      0<r₀ ∧ r₀ ≤ G3SetupTape.Ratio.ticks params.fields.width (n+1) params.sigma ∧
      0<u₀ ∧ u₀ ≤ 5*(n+1+1) ∧
      let i := t+2+(k+3+T)+(r₀+(2+(2+u₀)))
      Caller.Location R fit ε K pos fs (fullRows ts fit M res) 0 w i y ∧
      Before ts res fit M ε K pos fs 0 w i ∧
      (∀ v, t+2 ≤ v → v < i → G2ExitCarrierBound.Legal R.base.base (frontRows ts fit M res)
        (G2WaitCommit.commit U fit M res) ε K pos fs 0 w 5 v) ∧
      Pending P Q size j params.fields.width params.sigma ε w 0 [] y := by
  obtain ⟨width,eq⟩ := Sigma.mk.inj shape
  subst r
  have hh := eq_of_heq eq
  subst next
  obtain ⟨k,xs,T,kw,_,tp,tb,_,_,_,_,_,prior,_,_,_,_,_,ret,_,_,launch⟩ :=
    Q.first_launch gap size R fit params ts res slot arithmetic done initial j coeff outlet hj hz
      silent (gain_bos ε pos) e first (Nat.succ_pos _) wide paid.2.1.ge paid.2.2.1
        paid.2.2.2.1.ge (fixed_le paid) pub
  have ⟨r₀,stop,_,_,rp,rb,_⟩ := launch
  obtain ⟨u₀,y,up,ub,hit,early,path,init,_,_,_,records,blank,_⟩ :=
    Q.first_producing gap size R fit ε K pos fs ts _ res 0 w j launch stop ret
  refine ⟨k,T,r₀,u₀,y,kw,tp,tb,rp,rb,up,ub,?_⟩
  dsimp only
  rw [show t+2+(k+3+T)+(r₀+(2+(2+u₀))) = t+2+(k+3+T)+2+(r₀+2)+u₀ by omega]
  refine ⟨hit,early,?_,?_,records,?_,?_⟩
  · intro i lo hi
    by_cases h : i<t+2+(k+3+T)+2
    · exact prior 5 (by norm_num) i lo h
    exact path i (le_of_not_gt h) hi
  · rw [init.tapes.sum]
    exact init
  · rw [init.tapes.sum]
    exact Bus.empty_sum
  · rw [hz,ex]
    exact blank
end Startup

section Published
open G2DeployedParameters (execute gain_bos)
open C7R7Loader (publicationCoefficient)
open C7R7BinaryPublish (nativeBody radius)
open C7FixedTrialToRecords
open Caller.PulseSpace (fullDepth)
variable {t L : ℕ} {b c : Bool} {v z : Word}

theorem leading {F : Publisher} {ε : ℚ} {S : Source} (X : Table F ε S)
    {w : Word} (rel : X.Release w t b c v z) (hn : 0<w.length) : c=true := by
  let src := nativeBody F.program F.entry F.pin F.pout
  have hk := (gain_bos ε X.he).1
  have e := execute (C7R6Recirculate.ports src) (C7R8Retire.rows src radius)
    X.sz X.next X.fit ε (gain ε) X.he X.fs 0 0 w.get rfl
    publicationCoefficient t b c v z hk rel.pub.reference
  have reference := G2TargetPrefix.publish X.ts.length hk e (G2TargetPrefix.release_path e)
  apply G5DeployedSetup.native_head reference rel.short _ hn
  intro two
  obtain ⟨tr,e₀,clock,walk,count⟩ := rel.long two
  refine ⟨tr,e₀,clock,?_,count⟩
  apply walk.congr_on
  intro j _ hj
  have cut : j ≤ t := by omega
  exact (reference.bank_eq j cut).trans (rel.pub.bank_eq j cut).symm


theorem at_depth (A : Design) (S : Source) {r : ℕ}
    (xs : List (Group (base A.R.d) r)) (len : xs.length=max 10 A.z.after) :
    let F := A.R.F
    let src := nativeBody F.program F.entry F.pin F.pout
    let X := A.table S xs
    X.ts.length + G2DeployedParameters.groups
      (C7R9Handoff.program (C7R6Recirculate.ports src) (C7R8Retire.rows src radius) X.sz xs) =
      A.G := A.depth S xs len

theorem pullForm (A : Design) (S : Source) {v : ℕ} (xs : List (Group (base A.R.d) v))
    {ys : Σ i, List (Group (base A.R.d) i)} (e : ⟨v,xs⟩ = ys) :
    (⟨_,(A.table S xs).next⟩ : Σ i, List (Group (base A.R.d) i)) = ys := e

section Link
variable {p q h m U f g b₀ N r : ℕ} {A : C7R6SearchBank.Ports q}
    {work : List (Group q h)}
    {P : Caller.Plan (C7R4CommonRead.w m q+4) G3SetupTape.a}
    (Q : Caller.PulseSpace P)
    (gap : Successor.C G3SetupTape.a+31+G3SetupTape.Ratio.a+2 ≤ Q.E)
    (size : Q.w=28) (R : ReadySlots.Layout p)
    (fit : C7DeployedLayout.Fits (C7R4CommonRead.w m q+4) R.base.base)
    (ε : ℚ) (ts : List (Group p U))
    (slot : Fin N ↪ Fin (base (C7R4CommonRead.w m q+4)))
    (arithmetic : List (Group N f)) (done initial : Fin N)
    (j : Caller.Idx P) (coeff : List (Group (base (C7R4CommonRead.w m q+4)) b₀))
    (outlet : Group (base (C7R4CommonRead.w m q+4)) g)
    (lo : List (Group (base (C7R4CommonRead.w m q+4)) r))
local notation "front₁" => Q.frontRows₀ j (G3RatioInstall.rows (Q.launchLayout gap)) coeff
local notation "lower₁" => Q.ordinary slot arithmetic done initial front₁ j
local notation "list₁" => (Σ i, List (Group (base (C7R4CommonRead.w m q+4)) i))
local notation "K" => (gain ε : ℚ)

theorem linked (G : ℕ)
    (depth : ts.length + G2DeployedParameters.groups
      (C7R9Handoff.program A work m (Q.engine size R fit G ε K lo outlet)) = G)
    (law : (⟨_,lo⟩ : list₁) = ⟨_,lower₁⟩) :
    (⟨_,Q.engine size R fit G ε K lo outlet⟩ : list₁) =
      ⟨_,Q.engine size R fit (fullDepth A work m ts lower₁) ε K lower₁ outlet⟩ := by
  have equality := same_depth Q size R fit ts outlet lo G depth
  obtain ⟨width,eq⟩ := Sigma.mk.inj law
  subst r
  have hh := eq_of_heq eq
  subst lo
  rw [equality]
end Link

variable (a : Bool) (tail : Word)
local notation "word" => (a::tail)
local notation "N" => (tail.length+1)
local notation "src" => nativeBody (dp).R.F.program (dp).R.F.entry (dp).R.F.pin (dp).R.F.pout
local notation "bus" => C7R6Recirculate.ports src
local notation "ops" => C7R8Retire.rows src radius
local notation "keep" => saved s.J
local notation "rate₁" => (X₀).schedule
local notation "K" => (gain eps : ℚ)
local notation "leaf₁" => G6DecodeWeights.leaf (Q₀) S.m

def live (i j : ℕ) : Prop :=
  ∃ x, current (X₀).fit eps K he (X₀).fs 0 (List.get word) (X₀).fg (X₀).cm j x ∧
    Pending (M₀) (Q₀) (size s.J) keep (X₀).p (rate₁).sigma eps (List.get word) i [] x

local notation "st" => Stage (X₀) a tail (D₀) (prior₀) (live s eps he S old a tail)

variable (gap : Successor.C G3SetupTape.a+31+G3SetupTape.Ratio.a+2 ≤ (Q s.J).E)
    {N₀ g₀ b₀ : ℕ} (slot : Fin N₀ ↪ Fin (base (d s.J)))
    (arithmetic : List (Group N₀ g₀)) (done initial : Fin N₀)
    (coeff : List (Group (base (d s.J)) b₀))
local notation "front₁" => (Q₀).frontRows₀ keep (G3RatioInstall.rows ((Q₀).launchLayout gap)) coeff
local notation "lower₁" => (Q₀).ordinary slot arithmetic done initial front₁ keep
local notation "list₁" => (Σ i, List (Group (base (d s.J)) i))

def Matches : Prop :=
  (⟨_,old⟩ : list₁) = ⟨_,lower₁⟩

theorem form (len : (net).length = max 10 (dp).z.after)
    (law : Matches s old gap slot arithmetic done initial coeff) :
    (⟨_,net⟩ : list₁) = ⟨_,(Q₀).engine (size s.J) (s.layout eps he S) (s.fit eps he S)
       (fullDepth bus ops (X₀).sz (X₀).ts lower₁) eps K lower₁ leaf₁⟩ := by
  have clock := at_depth dp S net len
  exact linked (A:=bus) (work:=ops) (m:=(X₀).sz)
    (Q₀) gap (size s.J) (s.layout eps he S) (s.fit eps he S) eps (X₀).ts
    slot arithmetic done initial keep coeff leaf₁ old (dp).G clock law

/-- The first live coefficient input is obtained from the actual
publication, with both tape halts and the countdown charged. -/
theorem first (len : (net).length = max 10 (dp).z.after)
    (law : Matches s old gap slot arithmetic done initial coeff)
    (rel : (X₀).Release word t b c v z) :
    ∃ k T R u, k+1 ≤ 6000*((rate₁).sigma+logN N+2)^2 ∧
      0<T ∧ T ≤ G3SetupTape.ticks (X₀).p N (rate₁).sigma ∧
      0<R ∧ R ≤ G3SetupTape.Ratio.ticks (X₀).p N (rate₁).sigma ∧
      0<u ∧ u ≤ 5*(N+1) ∧
      (st) t 0 (t+2+(k+3+T)+(R+(2+(2+u)))) := by
  have e := execute bus ops (X₀).sz (X₀).next (X₀).fit eps K he (X₀).fs
    0 0 (List.get word) rfl publicationCoefficient t b c v z (gain_bos eps he).1 rel.pub.reference
  have raw := form s eps he S old gap slot arithmetic done initial coeff len law
  have hw := pullForm dp S net raw
  obtain ⟨k,T,R,u,y,kw,tp,tb,rp,rb,up,ub,hit,early,path,init⟩ :=
    launch_rows (A:=bus) (work:=ops) (m:=(X₀).sz) (next:=(X₀).next) (pos:=he) (Q₀) gap (size s.J) (s.layout eps he S) (s.fit eps he S) rate₁
      (X₀).ts (X₀).room slot arithmetic done initial keep coeff leaf₁ (List.get word) hw
      rfl rfl rfl (X₀).passive e (leading (X₀) rel (Nat.succ_pos _)) (X₀).install.hp
      ((dp).paid S net len).1 rel.pub.cost
  refine ⟨k,T,R,u,kw,tp,tb,rp,rb,up,ub,⟨(Nat.le_add_right _ _).trans
    (Nat.le_add_right _ _),early,?_⟩,?_⟩
  · unfold legal
    rw [bounded]
    exact path
  · rw [if_neg (Ne.symm (Nat.succ_ne_zero _))]
    exact ⟨y,hit,init⟩
end Published

section Bind
open Caller (Location Delivered)
open G2WaitCommit (Before fullRows frontRows)
open F4FixedFeedbackSchedule
open F4FixedFeedbackSchedule.CallerBank
open F1ReturnToNextRequest (coefficientInteger magnitudeBits)
open GeneratedLoaderMomentRecords (records)
open F4ReciprocalTape (Sources)
open Reciprocal (addr)
variable {d : ℕ} {P : Caller.Plan d G3SetupTape.a} (Q : Caller.PulseSpace P) (size : Q.w=28)
    {p n r₀ s₀ k₀ h₀ : ℕ} (R : ReadySlots.Layout p) (fit : C7DeployedLayout.Fits d R.base.base)
    (ε : ℚ) (pos : 0<ε) (fs : List (List Bool)) (ts : List (Group p h₀))
    (M : C7R9Network.Program d r₀ s₀) (res : G2WaitCommit.Room d k₀ R.base.base)
    (w : Fin (n+1) → Bool)
    (saved : Caller.Idx P)

local notation "K" => (gain ε : ℚ)
local notation "N" => (n+1)
local notation "row" => fullRows ts fit M res
local notation "pre" => Before ts res fit M ε K pos fs 0 w
local notation "here" => Location R fit ε K pos fs (row) 0 w
local notation "domain" => G2ExitCarrierBound.Legal R.base.base
  (frontRows ts fit M res) (G2WaitCommit.commit h₀ fit M res) ε K pos fs 0 w 5
local notation "G₀" => (ts.length+G2DeployedParameters.groups M)

/-- Static wiring for a single physical table. None of the choices
below depends on a word, a clock index or a captured value. -/
def Backend : Prop :=
  C7R9Network.HighRow M ∧
  ∃ (u b f : ℕ) (e : F4ReciprocalTape.Layout u) (V : Sources e)
    (F : Layout u) (T : Term.Layout u) (count flag : Fin u)
    (slot : Fin (u+2+2+2) ↪ Fin (base d))
    (fallback : List (Group (base d) b)) (leaf : Group (base d) f),
    let ar := Reciprocal.table V F T count flag
    let arm := Q.ordinary slot ar (addr (F (.pc 13))) (addr (e (.pc .start))) fallback saved
    Reciprocal.Pins V F T count flag ∧ Bus.Wiring F T count ∧
    Q.RatioMap V F T count slot ∧ Bus.Protected F T count V.len ∧
    Q.Loader V F T count flag slot ∧
    Q.Installed size M G3SetupTape.stopPort G3SetupTape.rows arm
      (Q.attachGate size p) (Q.firstGate p G₀ ε K) (Q.secondGate p G₀ ε K)
      (Relaxation.PrivatePC.finish R fit Q.cell) leaf

variable (price : Program)

/-- This local obligation ends at the physical return. The arithmetic
and phase transition that follow are executed by `returned`. -/
def Arrival (cut t m r : ℕ) (bs : List Bool) : Prop :=
  ∃ (x : Vec (base d)) (buf : Vec p) (acc : ℝ) (neg : Bool),
    pre t ∧ Frames P p N price.sigma x ∧
    Caller.PulseSpace.Tapes saved p price.sigma N r acc [] x ∧
    Caller.PulseSpace.RatioWords P p price.sigma N bs neg acc x ∧
    Delivered P R fit ε K pos fs ts M res 0 w cut t m r price.sigma buf x 3 [] ∧
    Bus.PartialSum p ε K w r acc ∧
    neg = decide (coefficientInteger (records p ε K n) r < 0) ∧
    bs = magnitudeBits (F3CoefficientRun.slots p N)
      (coefficientInteger (records p ε K n) r).natAbs

theorem returned (silent : G2WaitCommit.Passive res ts) (reserve : 26 ≤ saved.val)
    (wiring : Backend Q size R fit ε ts M saved)
    {L : ℕ} (paid : Paid price p (G3SetupTape.factor p) L)
    {r cut t m : ℕ} {bs : List Bool} (hr : r<N)
    (actual : Arrival R fit ε pos fs ts M res w saved price cut t m r bs) :
    let cap := t+(m+1)
    let u₀ := ratioBits p price.sigma N
    let l₀ := ratioRounds p price.sigma N
    ∃ (y : Vec (base d)) (ticks overhead : ℕ),
      let endAt := cap+3+1+ticks+1
      1+ticks=overhead+Joined.totalPasses u₀ l₀+(bs.length+1) ∧
      overhead ≤ (l₀+1)*(u₀+1)*scan price N ∧
      here endAt y ∧ pre endAt ∧ (∀ l, cut≤l → l<endAt → domain l) ∧
      Frames P p N price.sigma y ∧
      (r+1<N → Pending P Q size saved p price.sigma ε w (r+1) [] y) ∧
      (r+1=N → LastRow Q p ε w y) := by
  obtain ⟨high,_,_,_,_,_,_,_,_,_,slot,fall,leaf,pins,wires,maps,lenSafe,start,inst⟩ := wiring
  obtain ⟨_,_,_,_,prev,hold,cargo,words,receipt,part,sg,tape⟩ := actual
  exact retire Q size R fit ε pos fs ts M res w G3SetupTape.stopPort G3SetupTape.rows leaf
    slot fall saved silent high pins wires maps lenSafe start inst price paid prev hold
    cargo words reserve receipt hr part sg tape
end Bind

section Static
open Caller.PulseSpace (fullDepth mounted)
open F4FixedFeedbackSchedule
open F4FixedFeedbackSchedule.CallerBank
open F4ReciprocalTape (Sources)
open Reciprocal (addr)
variable {p q h m U g b₀ u : ℕ} {A : C7R6SearchBank.Ports q}
    {work : List (Group q h)}
    {P : Caller.Plan (C7R4CommonRead.w m q+4) G3SetupTape.a}
    (Q : Caller.PulseSpace P) (size : Q.w=28)
    (R : ReadySlots.Layout p) (fit : C7DeployedLayout.Fits (C7R4CommonRead.w m q+4) R.base.base)
    (ε : ℚ) (ts : List (Group p U))
    {e : F4ReciprocalTape.Layout u} {V : Sources e}
    {F : Layout u} {T : Term.Layout u} {count flag : Fin u}
    (slot : Fin (u+2+2+2) ↪ Fin (base (C7R4CommonRead.w m q+4)))
    (j : Caller.Idx P) (fallback : List (Group (base (C7R4CommonRead.w m q+4)) b₀))
    (outlet : Group (base (C7R4CommonRead.w m q+4)) g)
local notation "lower₁" => Q.ordinary slot (Reciprocal.table V F T count flag)
  (addr (F (.pc 13))) (addr (e (.pc .start))) fallback j
local notation "K" => (gain ε : ℚ)
local notation "list₁" => (Σ i, List (Group (base (C7R4CommonRead.w m q+4)) i))

/-- Recover the physical installation from the very same program
equality as the startup, with only the reciprocal device pins left. -/
theorem mounted_return {r : ℕ} {next : List (Group (base (C7R4CommonRead.w m q+4)) r)}
    (shape : (⟨_,next⟩ : list₁) =
      ⟨_,Q.engine size R fit (fullDepth A work m ts lower₁) ε K lower₁ outlet⟩)
    (pins : Reciprocal.Pins V F T count flag) (wires : Bus.Wiring F T count)
    (maps : Q.RatioMap V F T count slot) (lenSafe : Bus.Protected F T count V.len)
    (start : Q.Loader V F T count flag slot) :
    Backend Q size R fit ε ts (C7R9Handoff.program A work m next) j := by
  obtain ⟨width,eq⟩ := Sigma.mk.inj shape
  subst r
  have hh := eq_of_heq eq
  subst next
  exact ⟨C7R9Handoff.high A work m _,u,b₀,g,e,V,F,T,count,flag,slot,fallback,outlet,
    pins,wires,maps,lenSafe,start,(mounted A work m Q size R fit ε K ts lower₁ outlet).2⟩
end Static

section Induction
variable (a : Bool) (tail : Word)
local notation "word" => (a::tail)
local notation "N" => (tail.length+1)
local notation "keep" => saved s.J
local notation "rate₁" => (X₀).schedule
local notation "p₁" => (X₀).p
local notation "K" => (gain eps : ℚ)
local notation "st" => Stage (X₀) a tail (D₀) (prior₀) (live s eps he S old a tail)
local notation "hw" => Backend (Q₀) (size s.J) (s.layout eps he S) (s.fit eps he S) eps
  (X₀).ts (X₀).pr keep
local notation "seen" => Arrival (s.layout eps he S) (s.fit eps he S) eps he
  (X₀).fs (X₀).ts (X₀).pr (X₀).room (List.get word) keep rate₁
variable (scale : ℕ) (nodes : Fin (a::tail).length → ℤ)
    (num bits : Fin (a::tail).length → ℕ)

/-- A local obligation on an actual live row. The front is charged
before the caller is given its capture bound. The return time,
successor, final decoder inputs and global timing are not premises. -/
def LocalReads (t : ℕ) : Prop :=
  ∀ (i : Fin N) j, Prefix (X₀) word t j → live s eps he S old a tail i.val j →
    ∃ c, Front rate₁ p₁ scale nodes num bits i c ∧
      (let cap := G5SingleClock.capture p₁ scale nodes j c
       N+2+cap ≤ LoaderPrefixBudget.positionBudget (N+2) (rate₁).sigma →
       ∃ bs : List Bool, bs.length+c.roundCounter+1 ≤ G5SharpLoadTime.extra rate₁ N ∧
         seen (t+2) (j+preWait scale nodes c) (waitCount p₁ N) i.val bs)

/-- Preserve the physical evidence for every read in the induction. -/
def Log (t i j : ℕ) (cost : MomentTiming) : Prop :=
  ∃ bs : List Bool, cost.accumulatorInput=bs.length ∧ cost.roundAdvance=1 ∧
    seen (t+2) (j+preWait scale nodes cost) (waitCount p₁ N) i bs

-- The RESET index is unchanged when filling in the actual ratio duration.
private theorem log_update (t i j : ℕ) (c : MomentTiming) (div : ℕ) (bs : List Bool)
    (actual : seen (t+2) (j+preWait scale nodes c) (waitCount p₁ N) i bs) :
    Log s eps he S old a tail scale nodes t i j
      {c with ratio := div, accumulatorInput := bs.length, roundAdvance := 1} :=
  ⟨bs,rfl,rfl,actual⟩

theorem step {t : ℕ} (wiring : hw)
    (paid : Paid rate₁ p₁ (G3SetupTape.factor p₁) L₀)
    (run : LocalReads s eps he S old a tail scale nodes num bits t) :
    FeedbackStep rate₁ p₁ scale nodes num bits ((st) t)
      (Log s eps he S old a tail scale nodes t) := by
  apply feedback_of_settle
  intro i j atRow
  have input := atRow.2
  rw [if_neg (ne_of_lt (show i.val < tail.length+1 from i.isLt))] at input
  obtain ⟨c,front,after⟩ := run i j atRow.1 input
  refine ⟨c,front,?_⟩
  intro cap margin
  obtain ⟨bs,small,actual⟩ := after margin
  obtain ⟨y,ticks,o,time,fee,hit,prior,path,_,more,last⟩ :=
    returned (Q₀) (size s.J) (s.layout eps he S) (s.fit eps he S) eps he
      (X₀).fs (X₀).ts (X₀).pr (X₀).room (List.get word) keep rate₁
      (X₀).passive (le_refl _) wiring paid i.isLt actual
  refine ⟨bs,ticks,o,time,fee,small,log_update s eps he S old a tail scale nodes t i.val j c _ bs actual,?_⟩
  refine advance (X₀) a tail (D₀) (prior₀) _ atRow ?_ prior ?_ ?_ ?_
  · have h : j ≤ cap := (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
    exact h.trans (((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)).trans
      ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)))
  · intro k lo hi
    unfold legal
    rw [bounded]
    exact path k (atRow.1.order.trans lo) hi
  · intro ne
    exact ⟨y,hit,more (lt_of_le_of_ne i.isLt ne)⟩
  · intro eq
    exact terminal s eps he S old a tail hit (last eq)
end Induction

section Whole
local notation "rate₁" => (X₀).schedule
local notation "keep" => saved s.J
local notation "hw" => Backend (Q₀) (size s.J) (s.layout eps he S) (s.fit eps he S) eps
  (X₀).ts (X₀).pr keep
variable {t : ℕ} {b c : Bool} {v z : Word}

theorem empty_design (A : Design) (mach : Source) {r g : ℕ}
    (xs : List (Group (base A.R.d) r))
    (plan : Caller.Plan A.R.d G3SetupTape.a)
    (later : List (Group (base A.R.d) g)) (ok : A.R.F.Confirmed)
    (len : xs.length=max 10 A.z.after) (h : Choice plan later xs)
    (rel : (A.table mach xs).Release [] t b c v z) :
    let X := A.table mach xs
    X.Finish [] t (t+3) ∧
    ∃ bill : Timing 0, Receipt X.schedule X.p 0 Fin.elim0 Fin.elim0 Fin.elim0 bill (t+3) ∧
      bill.writeBudget=0 ∧ bill.setup=0 ∧ bill.emptyCleanup=2 :=
  G5CompleteLoad.empty (A.table mach xs) plan later ok h rel (A.paid mach xs len).1

/-- Empty publication pulses at t+3. No coefficient bank, countdown,
budget write, or installation needs to run on this branch. -/
theorem zero (len : (net).length = max 10 (dp).z.after)
    (rel : (X₀).Release [] t b c v z) :
    (X₀).Finish [] t (t+3) ∧
    ∃ bill : Timing 0, Receipt rate₁ (X₀).p 0 Fin.elim0 Fin.elim0 Fin.elim0 bill (t+3) ∧
      bill.writeBudget=0 ∧ bill.setup=0 ∧ bill.emptyCleanup=2 :=
  empty_design dp S net (M₀) _ confirmed len
    (engine (Q₀) (size s.J) (s.layout eps he S) (s.fit eps he S) (dp).G eps (gain eps)
      old (G6DecodeWeights.leaf (Q₀) S.m)) rel

variable (gap : Successor.C G3SetupTape.a+31+G3SetupTape.Ratio.a+2 ≤ (Q s.J).E)
    {N₀ g₀ b₀ : ℕ} (slot : Fin N₀ ↪ Fin (base (d s.J)))
    (arithmetic : List (Group N₀ g₀)) (done initial : Fin N₀)
    (coeff : List (Group (base (d s.J)) b₀))
    (a : Bool) (tail : Word)
local notation "word" => (a::tail)
local notation "N" => (tail.length+1)
local notation "st" => Stage (X₀) a tail (D₀) (prior₀) (live s eps he S old a tail)

/-- One feedback ledger from publication to the handoff. The accumulator
input, one ACCUMULATE and one advance are paid on each real iteration. -/
theorem nonempty (len : (net).length = max 10 (dp).z.after)
    (law : Matches s old gap slot arithmetic done initial coeff)
    (wiring : hw) (rel : (X₀).Release word t b c v z)
    {scale : ℕ} {nodes : Fin (a::tail).length → ℤ} {num bits : Fin (a::tail).length → ℕ}
    (run : LocalReads s eps he S old a tail scale nodes num bits t) :
    ∃ (k T R u i : ℕ) (bill : Timing N),
      k+1 ≤ 6000*((rate₁).sigma+logN N+2)^2 ∧
      0<T ∧ T ≤ G3SetupTape.ticks (X₀).p N (rate₁).sigma ∧
      0<R ∧ R ≤ G3SetupTape.Ratio.ticks (X₀).p N (rate₁).sigma ∧
      0<u ∧ u ≤ 5*(N+1) ∧
      Receipt rate₁ (X₀).p scale nodes num bits bill i ∧
      Reads rate₁ (X₀).p scale nodes ((st) t) (Log s eps he S old a tail scale nodes t)
        (t+2+(k+3+T)+(R+(2+(2+u)))) bill.moments ∧
      bill.writeBudget=k+2 ∧ bill.setup=2+T+(R+(2+(2+u))) ∧ (X₀).Finish word t i := by
  obtain ⟨k,T,R,u,kw,tp,tb,rp,rb,up,ub,ready⟩ :=
    first s eps he S old a tail gap slot arithmetic done initial coeff len law rel
  have paid := ((dp).paid S net len).1
  have cost := countdown_cost (n:=N) (rate₁).sigma (nine s eps he S) (k:=1)
    (by decide) (u:=u) (by rw [pow_one]; exact ub.trans (Nat.mul_le_mul_left 5
      (Nat.le_succ _)))
  have single := step s eps he S old a tail scale nodes num bits wiring paid run
  obtain ⟨i,bill,result⟩ := positive (X₀) a tail (D₀) (prior₀)
    (live s eps he S old a tail) scale nodes num bits (Log s eps he S old a tail scale nodes t)
    confirmed rel paid le_rfl (separate (Q₀)) kw tb rb cost ready single
  exact ⟨k,T,R,u,i,bill,kw,tp,tb,rp,rb,up,ub,result⟩

/-- The lower arm is fixed before the word. The only remaining dynamic
input is a single local front and its in-budget physical capture. -/
theorem complete (len : (net).length = max 10 (dp).z.after)
    (law : Matches s old gap slot arithmetic done initial coeff)
    (wiring : hw)
    (calls : ∀ a tail t b c v z, (X₀).Release (a::tail) t b c v z →
      ∃ scale nodes num bits, LocalReads s eps he S old a tail scale nodes num bits t) :
    (X₀).Completes := by
  intro w t b c v z rel
  cases w with
  | nil => exact ⟨t+3,(zero s eps he S old len rel).1⟩
  | cons a tail =>
    obtain ⟨_,_,_,_,run⟩ := calls a tail t b c v z rel
    obtain ⟨_,_,_,_,i,_,_,_,_,_,_,_,_,_,_,_,_,finish⟩ :=
      nonempty s eps he S old gap slot arithmetic done initial coeff a tail len law wiring rel run
    exact ⟨i,finish⟩
end Whole

section Assembly
open C7R7BinaryPublish (nativeBody radius)
open F4FixedFeedbackSchedule
open F4FixedFeedbackSchedule.CallerBank
open F4ReciprocalTape (Sources)
open Reciprocal (addr)
variable (gap : Successor.C G3SetupTape.a+31+G3SetupTape.Ratio.a+2 ≤ (Q s.J).E)
    {u b₀ : ℕ} {e : F4ReciprocalTape.Layout u} {V : Sources e}
    {F : Layout u} {T : Term.Layout u} {count flag : Fin u}
    (slot : Fin (u+2+2+2) ↪ Fin (base (d s.J)))
    (coeff : List (Group (base (d s.J)) b₀))
local notation "src" => nativeBody (dp).R.F.program (dp).R.F.entry (dp).R.F.pin (dp).R.F.pout
local notation "bus" => C7R6Recirculate.ports src
local notation "ops" => C7R8Retire.rows src radius
local notation "keep" => saved s.J
local notation "leaf₁" => G6DecodeWeights.leaf (Q₀) S.m
local notation "front₁" => (Q₀).frontRows₀ keep (G3RatioInstall.rows ((Q₀).launchLayout gap)) coeff
local notation "ar₁" => Reciprocal.table V F T count flag
local notation "stop₁" => addr (F (.pc 13))
local notation "init₁" => addr (e (.pc .start))

/-- Concrete assembly interface. The lower arm must be the very
program priced by the family. The installation and high row are
recovered here; only the reciprocal layout facts and local calls remain. -/
theorem from_pins {den exp : ℕ} (lower : s.Lower eps he S old den exp)
    (law : Matches s old gap slot ar₁ stop₁ init₁ coeff)
    (pins : Reciprocal.Pins V F T count flag) (wires : Bus.Wiring F T count)
    (maps : (Q₀).RatioMap V F T count slot)
    (lenSafe : Bus.Protected F T count V.len)
    (start : (Q₀).Loader V F T count flag slot)
    (calls : ∀ a tail t b c v z, (X₀).Release (a::tail) t b c v z →
      ∃ scale nodes num bits, LocalReads s eps he S old a tail scale nodes num bits t) :
    (X₀).Completes := by
  have len := (s.assembled eps he S old lower).1
  have raw := form s eps he S old gap slot ar₁ stop₁ init₁ coeff len law
  have align := pullForm dp S net raw
  have inst := mounted_return (A:=bus) (work:=ops) (m:=(X₀).sz) (next:=(X₀).next)
    (Q₀) (size s.J) (s.layout eps he S) (s.fit eps he S) eps (X₀).ts
    slot keep front₁ leaf₁ align pins wires maps lenSafe start
  exact complete s eps he S old gap slot ar₁ stop₁ init₁ coeff len law inst calls
end Assembly

end
end Coconut.G5FamilyLoad
