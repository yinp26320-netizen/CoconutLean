import Coconut.F4UniformMomentRun

/-! # Same-run feedback after coefficient dispatch

The lower caller consumes the post-RETURN reading, keeps both budget
stacks across the physical arithmetic pass and selects the continuation
by the caller's unary counter. The initial counter is obtained from the
copied length. The coefficient table and the initial G.3 installer enter
through their own embeddings in the same caller.
-/

namespace Coconut.F4UniformMomentRun.Caller.PulseSpace
noncomputable section
open C7R9Tap (base)
open C7R9ReadyLayout (fixedSlot control)
open C7SameNetworkBoot (readerWidth)
open Successor (B C tag ready lane)
open PostC7BudgetSetup.BudgetTape (W)
open E3RequestWord (Addr gridBits)
open Relaxation.PrivatePC (Window Segment sources)
open Relaxation
open C7R9Network (Live HighRow)
open G2DeployedParameters (LowIdle)
open C7DeployedLayout (Fits callerAt push)
open Successor (physical exitCell)
open Groups (Group)
open DecodePrecisionSchedule (queryBits)
open ScaleBounds (Bounded)
set_option maxRecDepth 12000
set_option maxHeartbeats 1850000
set_option quotPrecheck false

variable {d a : ℕ} {P : Plan d a} (Q : PulseSpace P) (size : Q.w=28)
local notation "hu" => fixedSlot d 0
local notation "fin₀" => phase P 7

local notation "layout₀" => Q.layout size
local notation "e₀" => Q.bank size
variable {x y : Vec (base d)}
open C7DeployedLayout (Fits run callerAt)
open G2WaitCommit (fullRows frontRows Before Passive)
open G2DeployedParameters (LowIdle)
open G2ExitCarrierBound (Legal)
open G2TerminalTransport (silent_stored)
open Successor (physical Frame)
open Groups (Group)

variable {p n r₀ s₀ k₀ h₀ : ℕ} (R : ReadySlots.Layout p) (fit : Fits d R.base.base)
    (eps K : ℚ) (he : 0<eps) (fs : List (List Bool)) (ts : List (Group p h₀))
    (M : C7R9Network.Program d r₀ s₀) (res : G2WaitCommit.Room d k₀ R.base.base)
    (seed : Phys p) (word : Fin (n+1) → Bool)
local notation "L" => R.base.base
local notation "gs" => frontRows ts fit M res
local notation "last" => G2WaitCommit.commit h₀ fit M res
local notation "row" => fullRows ts fit M res
local notation "live" => run L (row) eps K he fs seed word
local notation "here" => Location R fit eps K he fs (row) seed word
local notation "domain" => Legal L gs last eps K he fs seed word
local notation "pre" => Before ts res fit M eps K he fs seed word



open G5SharpLoadTime

variable {g s : ℕ} (stop : Fin a) (core : List (Group a g))
    (leaf : Group (base d) s)
local notation "win" => Q.window
local notation "G₀" => (ts.length+G2DeployedParameters.groups M)

local notation "probe₀" => Q.firstGate p G₀ eps K
local notation "update₀" => Q.secondGate p G₀ eps K
local notation "attach₀" => Q.attachGate size p
local notation "final₀" => PrivatePC.finish R fit Q.cell
open FiniteCircuit (basis dot_basis dot_zero)
open Bus.Wide (project place project_at unchanged)
local notation "pc₃" => phase P 3
local notation "pc₄" => phase P 4
local notation "pc₅" => phase P 5
local notation "pc₂" => phase P 2
local notation "pc₇" => phase P 7
local notation "unitₛ" => Q.cell 359


open F4FixedFeedbackSchedule
open F4FixedFeedbackSchedule.CallerBank
open F4ClippedRatio (workBits rounds)
open F4ReciprocalTape (Sources digits)
open F4ReciprocalBitStream (frame)
open DecodePrecisionSchedule (accumulatorBits)
open ComputedMomentAccumulator (computedCoeff)
open GeneratedLoaderMomentRecords (records)
open F1ReturnToNextRequest (coefficientInteger magnitudeBits)
open BaseFourCodeInit (bitCode codeTolerance)
open Reciprocal (addr wrap wrap_read)
variable {u b : ℕ} {e : F4ReciprocalTape.Layout u} {S : Sources e}
    {F : Layout u} {T : Term.Layout u} {count flag : Fin u}
    (slot : Fin (u+2+2+2) ↪ Fin (base d)) (fallback : List (Group (base d) b))
    {v : Vec u} {r σ : ℕ} {bs : List Bool} {neg : Bool} {acc : ℝ}

local notation "N" => (n+1)
local notation "b₀" => Bus.budget p σ N
local notation "t₀" => queryBits p N
local notation "u₀" => ratioBits p σ N
local notation "ds" => digits N u₀
local notation "κ₀" => accumulatorBits p N
local notation "cost₀" => Bus.duration p σ N ds bs
local notation "ar₀" => Reciprocal.table S F T count flag
local notation "stop₀" => addr (F (.pc 13))
local notation "init₀" => addr (e (.pc .start))
local notation "car₀" => addr (F .carrier)
local notation "col₀" => Q.ratioArm slot ar₀ stop₀ init₀ fallback
local notation "wired" => Q.Installed size M stop core col₀ attach₀ probe₀ update₀ final₀ leaf
local notation "act₀" => Q.launch (slot init₀)
local notation "stage₀" => Groups.eval act₀ x
local notation "B₀" => x (fixedSlot d 20)
local notation "A₀" => x (fixedSlot d 19)
local notation "out₀" => slot (addr (T .acc))
local notation "steps" => Reciprocal.run S F T count flag v



open EncodedConstantParser (bitStack)
open ConstantParserPrefixCost (binary)

variable (silent : Passive res ts) (high : HighRow M) (hk : BosBounds.GainBudget eps K)
include silent high hk
local notation "qinput" => Sample.readInput L eps K he fs (row) seed word
local notation "obs" => Sample.readings L eps K he fs (row) seed word
local notation "sum₀" => source P ⟨6,lt_of_lt_of_le (by decide : 6<26) (Nat.le_add_right _ _)⟩
local notation "round₀" => source P ⟨21,lt_of_lt_of_le (by decide : 21<26) (Nat.le_add_right _ _)⟩
local notation "len₀" => source P ⟨20,lt_of_lt_of_le (by decide : 20<26) (Nat.le_add_right _ _)⟩
local notation "coef₀" => computedCoeff (records p eps K n) r

/-- Feedback rows for Horner initialization, division and accumulation
on the same return. The observations and duration are outputs. -/
theorem settle_saved
    (pins : Reciprocal.Pins S F T count flag) (wires : Bus.Wiring F T count)
    (maps : Q.RatioMap S F T count slot) (lenSafe : Bus.Protected F T count S.len)
    (start : Q.Loader S F T count flag slot) (inst : wired)
    (price : G5SharpLoadTime.Program) (rate : F4ReciprocalTape.rate p price.sigma ≤ price.rate)
    (fixed : price.sigma=σ)
    {cut t m : ℕ} {buf : Vec p} {stack : List (Fin 4)}
    (prev : pre t) (inp : RequestInputs P p N r (source P) x)
    (words : RatioWords P p σ N bs neg acc x)
    (receipt : Delivered P R fit eps K he fs ts M res seed word cut t m r σ buf x 3 stack)
    (hr : r<N) (old : Bus.PartialSum p eps K word r acc)
    (sg : neg = decide (coefficientInteger (records p eps K n) r < 0))
    (tape : bs = magnitudeBits (F3CoefficientRun.slots p N)
      (coefficientInteger (records p eps K n) r).natAbs) :
    let cap := t+(m+1)
    let cur := cap+3
    let q := qinput cap (EosRead.pos R.base.base.base.reader 8)
    ∃ (back : Vec (base d)) (c : ℝ) (k overhead : ℕ) (load div y : Vec (base d)),
      let A := back (fixedSlot d 19)
      let B₁ := back (fixedSlot d 20)
      let ys := slot (addr (F .y))
      let elapsed := k+2+cost₀
      let ls := k+2+((ds).length+1)
      let li := k+2+((ds).length+1+Bus.ticks N b₀ t₀)
      let endAt := cur+1+elapsed
      here cur back ∧ 0<c ∧ A=(obs cap).1/c ∧ B₁=(obs cap).2/c ∧
      Bus.Read p σ r (N+2+cap) eps K word q A B₁ ∧
      here (cur+1+ls) load ∧ load ys=F4RealRatioLoop.truncatedStart N u₀ A ∧
      (N=1 → ds=[] ∧ load ys=A) ∧
      here (cur+1+li) div ∧ div ys=Bus.sample p σ N A B₁ ∧
      Bus.ReadingError p eps K word r (div ys) ∧
      here endAt y ∧ pre endAt ∧ (∀ l, cut≤l → l<endAt → domain 5 l) ∧
      Q.Available size y ∧ y pc₃=0 ∧ y pc₄=0 ∧ y pc₅=1 ∧ y (slot stop₀)=1 ∧
      y len₀=Stack.encode (frame (N).bits.reverse) ∧ y round₀=Bus.tally (r+1) ∧
      y sum₀=acc + (coef₀ : ℝ) * div ys / (2:ℝ)^κ₀ ∧
      Bus.PartialSum p eps K word (r+1) (y sum₀) ∧ |y sum₀| ≤ 1/4 ∧
      (r+1=N → |(2:ℝ)^κ₀ * y sum₀ - bitCode word| < codeTolerance N) ∧
      1+elapsed=overhead+Joined.totalPasses u₀ (ratioRounds p σ N)+(bs.length+1) ∧
      overhead ≤ (ratioRounds p σ N+1)*(u₀+1)*scan price N ∧
      back (source P ⟨1,lt_of_lt_of_le (by decide : 1<26) (Nat.le_add_right _ _)⟩)=Stack.encode stack ∧
      (∀ i : Idx P, 7 ≤ i.val → i.val < 20 → y (source P i)=x (source P i)) ∧
      (∀ l : Fin (base d), P.Z+P.extra ≤ l.val → back l=0) ∧
      (∀ l : Idx P, l.val≠1 → back (source P l)=x (source P l)) ∧
      (∀ l, (∀ h, slot h≠l) → ¬band (P:=P) l → y l=back l) ∧
      y (source P ⟨22,lt_of_lt_of_le (by decide : 22<26) (Nat.le_add_right _ _)⟩)=bitStack (binary u₀) ∧
      y (source P ⟨23,lt_of_lt_of_le (by decide : 23<26) (Nat.le_add_right _ _)⟩)=bitStack (binary (ratioRounds p σ N)) := by
  intro cap cur q
  -- The recovery theorem reads only the retained sources. Its lower
  -- limit for the cleared suffix can therefore be instantiated at the
  -- first free address, before the temporary coefficient registers.
  let afterSaved : PulseSpace P := ⟨P.Z+P.extra,Q.w,Q.U,le_rfl,Q.converter,
    (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right Q.low Q.w) 1) 512).trans Q.high,Q.fit⟩
  obtain ⟨back,c,pos,loc,before₀,paid,ready₀,on,off,dest,wiped,data,ret,held,obsA,obsB,ha,hb,huB,read⟩ :=
    afterSaved.resume_operands R fit eps K he fs ts M res seed word prev inp receipt
  have clear (l : Fin (base d)) (le : Q.E ≤ l.val) := wiped l (Q.low.trans le)
  have ready : Q.ReadyRow back := ⟨ready₀.route,ready₀.live,ready₀.low,ready₀.dark,
    clear _ (Nat.le_add_right Q.E Q.w)⟩
  have inv : Q.Available size back :=
    ⟨ready,clear _ (Nat.le_add_right Q.E 0),clear _ (Nat.le_add_right Q.E 1),off⟩
  have RA : back (fixedSlot d 19) ∈ Set.Icc 0 1 :=
    ⟨ha.1,ha.2.trans (by norm_num)⟩
  have RB : back (fixedSlot d 20) ∈ Set.Icc 0 1 :=
    ⟨hb.le,huB.trans (by norm_num)⟩
  have kept := words_kept words held
  obtain ⟨v₀,proj,entry⟩ := start p σ N r bs neg acc back ready.route.box clear RA RB kept data.counter
  have image := (Q.launch_project slot (Q.disjoint_of_addr slot maps.allowed)
    car₀ init₀ maps.carrier ready.route.one).trans proj
  obtain ⟨k,u₁,z,w,y,tr,path,prefixes,more,done,after₁,ok,lo₃,lo₄,hi₅,im,stopped,stay,
    len,tick,err,written,part,small,final,trace⟩ :=
    Q.ratio_pass size R fit eps K he fs ts M res seed word stop core leaf slot fallback
      silent high hk pins wires maps lenSafe inst loc before₀ inv on dest image entry hr read old sg tape
  obtain ⟨overhead,time,fee⟩ := Reciprocal.started_clock price rate fixed tr
  have seen (l) (lt : l<cost₀) (out : Vec u)
      (at₀ : Bus.run F T count (Bus.pack (Reciprocal.deliver S F flag v₀ k)) l=Bus.pack out) :
      ∃ ξ, here (cur+1+(k+2+l)) ξ ∧ ξ (slot (addr (F .y)))=out (F .y) := by
    obtain ⟨ξ,hit,_,eq⟩ := prefixes (k+2+l) (Nat.add_lt_add_left lt _)
    have im : project slot ξ = wrap out := by
      rw [eq,trace l lt.le,at₀]
      rfl
    exact ⟨ξ,hit,(congrFun im (addr (F .y))).trans (wrap_read _ _)⟩
  obtain ⟨load,hit₁,init₁⟩ := seen _ (by unfold Bus.duration Bus.cost;omega) u₁ path.load
  obtain ⟨div,hit₂,div₁⟩ := seen _ (by unfold Bus.duration Bus.cost;omega) z path.div
  have value : z (F .y)=Bus.sample p σ N (back (fixedSlot d 19)) (back (fixedSlot d 20)) := by
    rw [← wires.source]
    exact path.reads.next.source
  have get (l) : y (slot (addr l))=w l := (congrFun im (addr l)).trans (wrap_read w l)
  refine ⟨back,c,k,overhead,load,div,y,loc,pos,obsA,obsB,read,hit₁,init₁.trans path.init,
    ?_,hit₂,div₁.trans value,?_,done,after₁,?_,ok,lo₃,lo₄,hi₅,stopped,len,tick,?_,part,
    small,final,time,fee,ret,Q.g3_held slot (Q.disjoint_of_addr slot maps.allowed) held stay,wiped,held,stay,?_,?_⟩
  · intro h
    have n₀ : n=0 := by omega
    subst n
    exact ⟨by simp [F4ReciprocalTape.digits],
      init₁.trans (by simpa only [F4RealRatioLoop.truncatedStart,if_true] using path.init)⟩
  · rw [div₁];exact err
  · intro j hj h
    by_cases lt : j<cur
    · exact paid j hj lt
    exact more j (le_of_not_gt lt) h
  · rw [div₁];exact written
  · rw [← maps.width,pins.source,get]
    exact (Bus.Output.counters wires path.out false).trans tr.entry.u
  · rw [← maps.rounds,get]
    exact (Bus.Output.counters wires path.out true).trans tr.entry.l

end
end Coconut.F4UniformMomentRun.Caller.PulseSpace

namespace Coconut.F4UniformMomentRun.Caller.PulseSpace
noncomputable section
open C7R9Tap (base)
open C7R9ReadyLayout (fixedSlot control)
open C7SameNetworkBoot (readerWidth)
open Successor (B C tag ready lane)
open PostC7BudgetSetup.BudgetTape (W)
open E3RequestWord (Addr gridBits)
open Relaxation.PrivatePC (Window Segment sources)
open Relaxation
open C7R9Network (Live HighRow)
open G2DeployedParameters (LowIdle)
open C7DeployedLayout (Fits callerAt push)
open Successor (physical exitCell)
open Groups (Group)
open DecodePrecisionSchedule (queryBits)
open ScaleBounds (Bounded)
set_option maxRecDepth 12000
set_option maxHeartbeats 1850000
set_option quotPrecheck false

variable {d a : ℕ} {P : Plan d a} (Q : PulseSpace P) (size : Q.w=28)
local notation "hu" => fixedSlot d 0
local notation "fin₀" => phase P 7

local notation "layout₀" => Q.layout size
local notation "e₀" => Q.bank size
variable {x y : Vec (base d)}

open FiniteCircuit (basis dot_basis dot_zero)
open Bus.Wide (project place project_at unchanged)
local notation "pc₃" => phase P 3
local notation "pc₄" => phase P 4
local notation "pc₅" => phase P 5
local notation "pc₂" => phase P 2
local notation "pc₇" => phase P 7
local notation "unitₛ" => Q.cell 359

open FiniteCircuit (dot)
local notation "pc₆" => phase P 6
variable (j : Idx P)
local notation "rem₀" => source P j

/-- An additional saved port may be used for the remaining number
of terms, encoded as a unary counter. The live tag is high while the
caller observes a positive input count, including the last round. -/
theorem extra_location (lo : 26 ≤ j.val) :
    C a+30 ≤ (rem₀).val ∧ (rem₀).val < Q.E := by
  have e : (rem₀).val=P.Z+(j.val-26) := by
    change index P j.val=_
    simp (disch := omega) only [index,if_neg]
  have l := Q.low
  have h := P.separate
  have k : j.val < 26+P.extra := j.isLt
  omega

theorem extra_safe (lo : 26 ≤ j.val) :
    ¬Q.ratioAddress rem₀ ∧ ¬band (P:=P) rem₀ := by
  obtain ⟨c,z⟩ := Q.extra_location j lo
  have ct : 206≤C a := by unfold C B;omega
  have ne (i : Fin 8) : rem₀ ≠ phase P i := by
    intro eq
    have e : (rem₀).val=C a+2+i.val := congrArg Fin.val eq
    omega
  refine ⟨?_,fun h => h.elim (ne 3) (fun h' => h'.elim (ne 4) (ne 5))⟩
  rintro (h|h|h|h|h|⟨i,eq⟩) <;> try omega
  have v : (rem₀).val=Q.E+Q.w+1+i.val := congrArg Fin.val eq
  omega

theorem retained_counter {m : ℕ} (slot : Fin m ↪ Fin (base d))
    (addr : ∀ l, Q.ratioAddress (slot l)) (lo : 26 ≤ j.val) {z : Vec (base d)}
    (held : ∀ l : Idx P, l.val≠1 → x (source P l)=z (source P l))
    (stay : ∀ l, (∀ h, slot h≠l) → ¬band (P:=P) l → y l=x l) :
    y rem₀=z rem₀ := by
  obtain ⟨safe,free⟩ := Q.extra_safe j lo
  exact (stay rem₀ (fun k eq => safe (eq ▸ addr k)) free).trans (held j (by omega))

def remains (v h : ℝ) := relu (100*v-10*h) - relu (100*v-11*h)

theorem remaining (r : ℕ) :
    remains (Bus.tally (r+1)) 1 = if r=0 then 0 else 1 := by
  rw [Bus.tally_next]
  cases r with
  | zero => norm_num [Bus.tally,Stack.encode,remains,relu]
  | succ r =>
    have lo := (Bus.tally_bounds r).1
    rw [if_neg (Nat.succ_ne_zero r),Bus.tally_next,remains,relu,relu]
    rw [max_eq_left (by linarith),max_eq_left (by linarith)]
    ring

/-- One linear pop and two hinges. The nonterminal arm enables the
next coefficient pass. The terminal arm enables the decoder. -/
def advanceGroup : Group (base d) 2 where
  A i := if i=pc₆ then 0 else if i=pc₇ then basis hu
    else if i=rem₀ then (10:ℚ) • basis rem₀ - basis hu
    else if i=pc₅ ∨ Q.E ≤ i.val then 0 else basis i
  C k := (100:ℚ) • basis rem₀ - (if k=0 then (10:ℚ) else 11) • basis hu
  D i := if i=pc₆ then basis 0 - basis 1 else if i=pc₇ then basis 1 - basis 0 else 0

theorem advance_eval (unit : x hu=1) {r : ℕ} (count : x rem₀ = Bus.tally (r+1))
    (i : Fin (base d)) :
    Groups.eval (Q.advanceGroup j) x i =
      if i=pc₆ then (if r=0 then 0 else 1)
      else if i=pc₇ then (if r=0 then 1 else 0)
      else if i=rem₀ then Bus.tally r
      else if i=pc₅ ∨ Q.E ≤ i.val then 0 else x i := by
  change dot ((Q.advanceGroup j).A i) x +
    dot ((Q.advanceGroup j).D i) (fun k => relu (dot ((Q.advanceGroup j).C k) x)) = _
  have s := remaining r
  unfold remains at s
  by_cases a₀ : i=pc₆
  · norm_num [advanceGroup,a₀,unit,count]
    simpa using s
  by_cases b₁ : i=pc₇
  · simp only [advanceGroup,if_neg a₀,if_pos b₁]
    norm_num [unit,count]
    simp only [mul_one] at s
    split_ifs at * <;> linarith
  by_cases c : i=rem₀
  · simp only [advanceGroup,if_neg a₀,if_neg b₁,if_pos c]
    norm_num [unit,count,Bus.tally_next]
    ring
  simp only [advanceGroup,if_neg a₀,if_neg b₁,if_neg c,dot_zero,add_zero]
  split_ifs <;> simp

end
end Coconut.F4UniformMomentRun.Caller.PulseSpace

namespace Coconut.F4UniformMomentRun.Caller.PulseSpace
noncomputable section
open C7R9Tap (base)
open C7R9ReadyLayout (fixedSlot control)
open C7SameNetworkBoot (readerWidth)
open Successor (B C tag ready lane)
open PostC7BudgetSetup.BudgetTape (W)
open E3RequestWord (Addr gridBits)
open Relaxation.PrivatePC (Window Segment sources)
open Relaxation
open C7R9Network (Live HighRow)
open G2DeployedParameters (LowIdle)
open C7DeployedLayout (Fits callerAt push)
open Successor (physical exitCell)
open Groups (Group)
open DecodePrecisionSchedule (queryBits)
open ScaleBounds (Bounded)
set_option maxRecDepth 12000
set_option maxHeartbeats 1850000
set_option quotPrecheck false

variable {d a : ℕ} {P : Plan d a} (Q : PulseSpace P) (size : Q.w=28)
local notation "hu" => fixedSlot d 0
local notation "fin₀" => phase P 7

local notation "layout₀" => Q.layout size
local notation "e₀" => Q.bank size
variable {x y : Vec (base d)}

open FiniteCircuit (basis dot_basis dot_zero)
open Bus.Wide (project place project_at unchanged)
local notation "pc₃" => phase P 3
local notation "pc₄" => phase P 4
local notation "pc₅" => phase P 5
local notation "pc₂" => phase P 2
local notation "pc₇" => phase P 7
local notation "unitₛ" => Q.cell 359

open FiniteCircuit (dot)
local notation "pc₆" => phase P 6
variable (j : Idx P)
local notation "rem₀" => source P j

/-- State shared between the following coefficient pass and the
decoder. The latter consumes a high phase seven. -/
structure Stepped (x : Vec (base d)) : Prop where
  live : Live d x
  low : LowIdle d x
  dark : Dark x
  one : x hu=1
  six : x (fixedSlot d 6)=1
  c : x (control d 2)=0
  r₀ : x (control d 3)=0
  dispatch : x (control d 4)=0
  outer : x (tag (space P))=1
  sent : x (ready (space P))=1
  shared : x (lane (space P) 3)=1
  clear : ∀ i : Fin (base d), Q.E ≤ i.val → x i=0
  off : x pc₂=0
  drop : x pc₃=0
  idle : x pc₄=0
  advanced : x pc₅=0

theorem from_step (state : Q.Stepped x) (more : x pc₇=0) : Q.Available size x := by
  have low (i) : x (e₀ i)=0 := state.clear _ (Nat.le_add_right Q.E i.val)
  exact ⟨⟨⟨state.one,state.six,state.live.box,state.c,state.r₀,state.dispatch,state.outer,
    state.sent,state.shared,more⟩,state.live,state.low,state.dark,
    state.clear _ (Nat.le_add_right Q.E _)⟩,low 0,low 1,state.off⟩

theorem after_advance (lo : 26 ≤ j.val) {k : ℕ} (start : Q.Available size x)
    (off : x pc₃=0) (idle : x pc₄=0) (count : x rem₀=Bus.tally (k+1)) :
    let z := Groups.eval (Q.advanceGroup j) x
    Q.Stepped z ∧ z rem₀=Bus.tally k ∧
    z pc₆=(if k=0 then 0 else 1) ∧ z pc₇=(if k=0 then 1 else 0) ∧
    (∀ i : Idx P, i≠j → z (source P i)=x (source P i)) := by
  intro z
  have h := start.ready
  have val (i) : z i = _ := Q.advance_eval j h.route.one count i
  have c : 206≤C a := by unfold C B;omega
  have c₀ : B+2≤C a := by unfold C;omega
  have lowB : 206≤B := by unfold B;omega
  obtain ⟨left,right⟩ := Q.extra_location j lo
  have box : Bounded 1 z := by
    intro i
    rw [val]
    have pos := (Bus.tally_bounds k).1
    have cap := (Bus.tally_bounds k).2
    split_ifs <;> first | exact h.route.box i | exact (abs_le.mpr ⟨by linarith,cap⟩) | norm_num
  have asIs (i : Fin (base d)) (a₁ : i.val ≤ C a+1) : z i=x i := by
    have ne (l : Fin 8) : i≠phase P l := by
      intro e
      have v : i.val=C a+2+l.val := congrArg Fin.val e
      omega
    rw [val,if_neg (ne 6),if_neg (ne 7),if_neg (fun e => by subst i;omega),
      if_neg (not_or.mpr ⟨ne 5,by omega⟩)]
  have lowPC (i : Fin 9) : z (control d i)=x (control d i) :=
    asIs _ (show 25+i.val ≤ C a+1 by omega)
  have zero (i : Fin (base d)) (high : Q.E ≤ i.val) : z i=0 := by
    have ne (l : Fin 8) : i≠phase P l := by
      intro e
      have v : i.val=C a+2+l.val := congrArg Fin.val e
      omega
    rw [val,if_neg (ne 6),if_neg (ne 7),if_neg (fun e => by subst i;omega),if_pos (.inr high)]
  have loc (i : Fin 8) : rem₀≠phase P i := by
    intro e
    have v : (rem₀).val=C a+2+i.val := congrArg Fin.val e
    omega
  have back (i : Fin 8) (n : i.val≤4) : z (phase P i)=x (phase P i) := by
    rw [val,if_neg (phase_ne (by omega)),if_neg (phase_ne (by omega)),if_neg (loc i).symm,
      if_neg (show ¬(phase P i=pc₅ ∨ Q.E ≤ (phase P i).val) from not_or.mpr ⟨phase_ne (by omega),show ¬Q.E≤C a+2+i.val by omega⟩)]
  have hi := Q.high
  have fit := Q.fit
  refine ⟨⟨⟨⟨?_,?_⟩,?_,?_,box,?_⟩,?_,?_,(asIs _ (show 0≤C a+1 by omega)).trans h.route.one,
    (asIs _ (show 6≤C a+1 by omega)).trans h.route.six_on,(lowPC _).trans h.route.c,
    (lowPC _).trans h.route.r₀,(lowPC _).trans h.route.j,?_,?_,?_,zero,
    (back _ (by decide)).trans start.low,(back _ (by decide)).trans off,
    (back _ (by decide)).trans idle,?_⟩,?_,?_,?_,?_⟩
  · intro i b
    exact (asIs i (by omega)).trans (h.live.ready.1 i b)
  · rw [asIs _ (show 6≤C a+1 by omega),asIs _ (show 0≤C a+1 by omega)]
    exact h.live.ready.2
  · exact (asIs _ (show 9≤C a+1 by omega)).trans h.live.idle
  · rw [← h.live.pc]
    simp only [C7R9Tap.enabled,FiniteCircuit.dot_add,dot_basis,lowPC]
  · intro l
    exact zero _ (show Q.E≤readerWidth d+l.val by omega)
  · intro i l u
    exact (asIs _ (show i.val≤C a+1 by omega)).trans (h.low i l u)
  · exact ⟨(asIs _ (show 21≤C a+1 by omega)).trans h.dark.1,
      (asIs _ (show 24≤C a+1 by omega)).trans h.dark.2.1,
      (asIs _ (show 205≤C a+1 by omega)).trans h.dark.2.2.1,
      (asIs _ (show 22≤C a+1 by omega)).trans h.dark.2.2.2⟩
  · exact (asIs _ (show 206+W+1≤C a+1 by unfold B at *;omega)).trans h.route.outer
  · exact (asIs _ (show B+1≤C a+1 by omega)).trans h.route.sent
  · exact (asIs _ (show C a+1≤C a+1 by omega)).trans h.route.copied
  · rw [val,if_neg (phase_ne (by decide)),if_neg (phase_ne (by decide)),if_neg (loc 5).symm,
      if_pos (.inl rfl)]
  · rw [val,if_neg (loc 6),if_neg (loc 7),if_pos rfl]
  · rw [val,if_pos rfl]
  · rw [val,if_neg (phase_ne (by decide)),if_pos rfl]
  intro i ne
  have n : source P i≠rem₀ := (source P).injective.ne ne
  have small : (source P i).val < Q.E := by
    have v := Q.low
    have bound := (ordered P i.isLt)
    have top : index P (26+P.extra)=P.Z+P.extra := by
      simp (disch := omega) only [index,if_neg];omega
    exact bound.trans_le (top.le.trans v)
  have diff (k : Fin 8) : source P i≠phase P k := by
    intro eq
    have a₁ : index P i.val=C a+2+k.val := congrArg Fin.val eq
    by_cases sm : i.val ≤ 20
    · have h₀ : index P i.val ≤ C a := (ordered P).monotone sm
      omega
    have h₀ : C a+10 ≤ index P i.val := (ordered P).monotone (show 21 ≤ i.val by omega)
    omega
  rw [val,if_neg (diff 6),if_neg (diff 7),if_neg n,if_neg (not_or.mpr ⟨diff 5,not_le.mpr small⟩)]

end
end Coconut.F4UniformMomentRun.Caller.PulseSpace

namespace Coconut.F4UniformMomentRun.Caller.PulseSpace
noncomputable section
open C7R9Tap (base)
open C7R9ReadyLayout (fixedSlot control)
open C7SameNetworkBoot (readerWidth)
open Successor (B C tag ready lane)
open PostC7BudgetSetup.BudgetTape (W)
open E3RequestWord (Addr gridBits)
open Relaxation.PrivatePC (Window Segment sources)
open Relaxation
open C7R9Network (Live HighRow)
open G2DeployedParameters (LowIdle)
open C7DeployedLayout (Fits callerAt push)
open Successor (physical exitCell)
open Groups (Group)
open DecodePrecisionSchedule (queryBits)
open ScaleBounds (Bounded)
set_option maxRecDepth 12000
set_option maxHeartbeats 1850000
set_option quotPrecheck false

variable {d a : ℕ} {P : Plan d a} (Q : PulseSpace P) (size : Q.w=28)
local notation "hu" => fixedSlot d 0
local notation "fin₀" => phase P 7

local notation "layout₀" => Q.layout size
local notation "e₀" => Q.bank size
variable {x y : Vec (base d)}
open C7DeployedLayout (Fits run callerAt)
open G2WaitCommit (fullRows frontRows Before Passive)
open G2DeployedParameters (LowIdle)
open G2ExitCarrierBound (Legal)
open G2TerminalTransport (silent_stored)
open Successor (physical Frame)
open Groups (Group)

variable {p n r₀ s₀ k₀ h₀ : ℕ} (R : ReadySlots.Layout p) (fit : Fits d R.base.base)
    (eps K : ℚ) (he : 0<eps) (fs : List (List Bool)) (ts : List (Group p h₀))
    (M : C7R9Network.Program d r₀ s₀) (res : G2WaitCommit.Room d k₀ R.base.base)
    (seed : Phys p) (word : Fin n → Bool)
local notation "L" => R.base.base
local notation "gs" => frontRows ts fit M res
local notation "last" => G2WaitCommit.commit h₀ fit M res
local notation "row" => fullRows ts fit M res
local notation "live" => run L (row) eps K he fs seed word
local notation "here" => Location R fit eps K he fs (row) seed word
local notation "domain" => Legal L gs last eps K he fs seed word
local notation "pre" => Before ts res fit M eps K he fs seed word



open G5SharpLoadTime
open Relaxation.StackStart
variable {r g s : ℕ} (stop : Fin a) (core : List (Group a g))
    (leaf : Group (base d) s)
local notation "win" => Q.window
local notation "G₀" => (ts.length+G2DeployedParameters.groups M)
local notation "src" => sources (d:=d) (e₀ 2) (e₀ 3)
local notation "probe₀" => Q.firstGate p G₀ eps K
local notation "update₀" => Q.secondGate p G₀ eps K
local notation "attach₀" => Q.attachGate size p
local notation "final₀" => PrivatePC.finish R fit Q.cell
open FiniteCircuit (basis dot_basis dot_zero)
open Bus.Wide (project place project_at unchanged)
local notation "pc₃" => phase P 3
local notation "pc₄" => phase P 4
local notation "pc₅" => phase P 5
local notation "pc₂" => phase P 2
local notation "pc₇" => phase P 7
local notation "unitₛ" => Q.cell 359


variable {m f b : ℕ} (slot : Fin m ↪ Fin (base d))
    (arithmetic : List (Group m f)) (done initial : Fin m)
    (fallback : List (Group (base d) b))
local notation "block₀" => Successor.finish slot arithmetic done pc₄ pc₅
local notation "action₀" => Q.launch (slot initial)
local notation "step₀" => Groups.run (place slot arithmetic)
local notation "result₀" => Successor.update pc₄ pc₅ (slot done)

local notation "arm₀" => Q.ratioArm slot arithmetic done initial fallback
local notation "wired" => Q.Installed size M stop core arm₀ attach₀ probe₀ update₀ final₀ leaf
local notation "Y₁" => (fun i => (step₀)^[i] x)
local notation "Y₂" => (fun i => (Groups.run arithmetic)^[i] (project slot x))


local notation "pc₆" => phase P 6
variable (j : Idx P)
local notation "rem₀" => source P j
local notation "z₀" => Groups.eval (Q.advanceGroup j) x

/-- The fifth phase uses a single action. The selected decoder only
runs on the next feedback step. -/
def middle := Router.combine hu pc₅ fallback [Q.advanceGroup j]

local notation "tail₀" => Q.middle fallback j
local notation "old₀" => Q.ratioArm slot arithmetic done initial tail₀
local notation "inside" => Q.Installed size M stop core old₀ attach₀ probe₀ update₀ final₀ leaf

/-- Complete non-query column. Width and depth are functions of the
two fixed subprograms only. The decoder is outside this column. -/
def ordinary := old₀

theorem ordinary_depth :
    (Q.ordinary slot arithmetic done initial fallback j).length =
      max fallback.length (arithmetic.length+1) := by
  simp only [ordinary,ratioArm,middle,Router.depth,Successor.finish,place,
    F4FixedFeedbackSchedule.extendGroups,List.length_map,List.length_append,List.length_singleton]
  omega

/-- The entry program may raise CALL on its last group. Earlier groups
must leave all outer choices unchanged, including phases 3 through 5. -/
def frontGuard (l : Fin (base d)) : Prop :=
  (Q.guards size l ∨ l=pc₃ ∨ l=pc₄) ∨ l=pc₅

theorem front_next {z : Vec (base d)} (inst : inside) (init : Q.Available size x)
    (off : x pc₃=0) (low : x pc₄=0) (idle : x pc₅=0)
    (path : Protected (Q.frontGuard size) fallback x z) :
    Groups.run M.next x=z := by
  have one : Q.guards size hu := .inl (.inl (.inl rfl))
  have call := path.left [Q.advanceGroup j] (.inl (.inl one)) (.inr rfl)
    init.ready.route.one idle init.ready.route.box
  exact Q.work_next size R fit eps K ts M stop core old₀ leaf inst init.ready init.zero
    init.idle init.low (Q.other_selected size slot arithmetic done initial tail₀ init.ready
      off low ⟨fun i g => call.prior i (.inl g),call.out⟩)

theorem advance_next (inst : inside) (init : Q.Available size x)
    (off : x pc₃=0) (low : x pc₄=0) (go : x pc₅=1) :
    Groups.run M.next x=z₀ := by
  have h := LastOnly.combine_right hu pc₅ fallback init.ready.route.one go init.ready.route.box
    (LastOnly.single (Q.advanceGroup j) x)
  exact Q.work_next size R fit eps K ts M stop core old₀ leaf inst init.ready init.zero
    init.idle init.low (Q.other_selected size slot arithmetic done initial tail₀ init.ready
      off low ⟨fun i _ l hl => congrFun (h.prior l hl) i,h.out⟩)

variable (silent : Passive res ts) (high : HighRow M) (hk : BosBounds.GainBudget eps K)
include silent high hk

theorem forward (inst : inside) (reserve : 26 ≤ j.val) {l k : ℕ}
    (init : Q.Available size x) (off : x pc₃=0) (low : x pc₄=0) (go : x pc₅=1)
    (count : x rem₀ = Bus.tally (k+1))
    (at₀ : here l x) (before₀ : pre l) :
    let z := z₀
    domain 5 l ∧ here (l+1) z ∧ pre (l+1) ∧ Q.Stepped z ∧
    z rem₀=Bus.tally k ∧ (∀ i : Idx P, i≠j → z (source P i)=x (source P i)) ∧
    (0<k → Q.Available size z ∧ z pc₆=1 ∧ z pc₇=0) ∧
    (k=0 → z pc₆=0 ∧ z pc₇=1) := by
  intro z
  obtain ⟨post,pop,more,finish,keep⟩ := Q.after_advance size j reserve init off low count
  have step := Q.advance_next size R fit eps K ts M stop core leaf slot arithmetic done initial
    fallback j inst init off low go
  have fr := idle_frame R fit post.live post.one
  have out := post.dark
  rw [←step] at fr out
  have hit := actual_action R fit eps K he fs ts M res seed word silent high hk.1 at₀ before₀
    init.ready.route.one init.ready.live init.ready.low init.ready.dark fr out
  rw [step] at hit
  refine ⟨hit.1,hit.2.1,hit.2.2,post,pop,keep,?_,?_⟩
  · intro k₀
    rw [if_neg k₀.ne'] at more finish
    exact ⟨Q.from_step size post finish,more,finish⟩
  · intro eq
    rw [if_pos eq] at more finish
    exact ⟨more,finish⟩

end
end Coconut.F4UniformMomentRun.Caller.PulseSpace

namespace Coconut.F4UniformMomentRun.Caller.PulseSpace
noncomputable section
open C7R9Tap (base)
open C7R9ReadyLayout (fixedSlot control)
open C7SameNetworkBoot (readerWidth)
open Successor (B C tag ready lane)
open PostC7BudgetSetup.BudgetTape (W)
open E3RequestWord (Addr gridBits)
open Relaxation.PrivatePC (Window Segment sources)
open Relaxation
open C7R9Network (Live HighRow)
open G2DeployedParameters (LowIdle)
open C7DeployedLayout (Fits callerAt push)
open Successor (physical exitCell)
open Groups (Group)
open DecodePrecisionSchedule (queryBits)
open ScaleBounds (Bounded)
set_option maxRecDepth 12000
set_option maxHeartbeats 1850000
set_option quotPrecheck false

variable {d a : ℕ} {P : Plan d a} (Q : PulseSpace P) (size : Q.w=28)
local notation "hu" => fixedSlot d 0
local notation "fin₀" => phase P 7

local notation "layout₀" => Q.layout size
local notation "bank₉" => Q.bank size
variable {x y : Vec (base d)}
open C7DeployedLayout (Fits run callerAt)
open G2WaitCommit (fullRows frontRows Before Passive)
open G2DeployedParameters (LowIdle)
open G2ExitCarrierBound (Legal)
open G2TerminalTransport (silent_stored)
open Successor (physical Frame)
open Groups (Group)

variable {p n r₀ s₀ k₀ h₀ : ℕ} (R : ReadySlots.Layout p) (fit : Fits d R.base.base)
    (eps K : ℚ) (he : 0<eps) (fs : List (List Bool)) (ts : List (Group p h₀))
    (M : C7R9Network.Program d r₀ s₀) (res : G2WaitCommit.Room d k₀ R.base.base)
    (seed : Phys p) (word : Fin (n+1) → Bool)
local notation "L" => R.base.base
local notation "gs" => frontRows ts fit M res
local notation "last" => G2WaitCommit.commit h₀ fit M res
local notation "row" => fullRows ts fit M res
local notation "live" => run L (row) eps K he fs seed word
local notation "here" => Location R fit eps K he fs (row) seed word
local notation "domain" => Legal L gs last eps K he fs seed word
local notation "pre" => Before ts res fit M eps K he fs seed word



open G5SharpLoadTime

variable {g s : ℕ} (stop : Fin a) (core : List (Group a g))
    (leaf : Group (base d) s)
local notation "win" => Q.window
local notation "G₀" => (ts.length+G2DeployedParameters.groups M)

local notation "probe₀" => Q.firstGate p G₀ eps K
local notation "update₀" => Q.secondGate p G₀ eps K
local notation "attach₀" => Q.attachGate size p
local notation "final₀" => PrivatePC.finish R fit Q.cell
open FiniteCircuit (basis dot_basis dot_zero)
open Bus.Wide (project place project_at unchanged)
local notation "pc₃" => phase P 3
local notation "pc₄" => phase P 4
local notation "pc₅" => phase P 5
local notation "pc₂" => phase P 2
local notation "pc₇" => phase P 7
local notation "unitₛ" => Q.cell 359


open F4FixedFeedbackSchedule
open F4FixedFeedbackSchedule.CallerBank
open F4ClippedRatio (workBits rounds)
open F4ReciprocalTape (Sources digits)
open F4ReciprocalBitStream (frame)
open DecodePrecisionSchedule (accumulatorBits)
open ComputedMomentAccumulator (computedCoeff)
open GeneratedLoaderMomentRecords (records)
open F1ReturnToNextRequest (coefficientInteger magnitudeBits)
open BaseFourCodeInit (bitCode codeTolerance)
open Reciprocal (addr wrap wrap_read)
variable {u b : ℕ} {e : F4ReciprocalTape.Layout u} {S : Sources e}
    {F : Layout u} {T : Term.Layout u} {count flag : Fin u}
    (slot : Fin (u+2+2+2) ↪ Fin (base d)) (fallback : List (Group (base d) b))
    {v : Vec u} {r σ : ℕ} {bs : List Bool} {neg : Bool} {acc : ℝ}

local notation "N" => (n+1)
local notation "b₀" => Bus.budget p σ N
local notation "t₀" => queryBits p N
local notation "u₀" => ratioBits p σ N
local notation "ds" => digits N u₀
local notation "κ₀" => accumulatorBits p N
local notation "cost₀" => Bus.duration p σ N ds bs
local notation "ar₀" => Reciprocal.table S F T count flag
local notation "stop₀" => addr (F (.pc 13))
local notation "init₀" => addr (e (.pc .start))
local notation "car₀" => addr (F .carrier)
local notation "col₀" => Q.ratioArm slot ar₀ stop₀ init₀ fallback
local notation "wired" => Q.Installed size M stop core col₀ attach₀ probe₀ update₀ final₀ leaf
local notation "act₀" => Q.launch (slot init₀)
local notation "stage₀" => Groups.eval act₀ x
local notation "B₀" => x (fixedSlot d 20)
local notation "A₀" => x (fixedSlot d 19)
local notation "out₀" => slot (addr (T .acc))
local notation "steps" => Reciprocal.run S F T count flag v



local notation "pc₆" => phase P 6
variable (j : Idx P)
local notation "rem₀" => source P j
local notation "branch₀" => Q.middle fallback j
local notation "plan₀" => Q.ratioArm slot ar₀ stop₀ init₀ branch₀
local notation "inst₀" => Q.Installed size M stop core plan₀ attach₀ probe₀ update₀ final₀ leaf
local notation "sum₀" => source P ⟨6,lt_of_lt_of_le (by decide : 6<26) (Nat.le_add_right _ _)⟩
local notation "round₀" => source P ⟨21,lt_of_lt_of_le (by decide : 21<26) (Nat.le_add_right _ _)⟩
local notation "len₀" => source P ⟨20,lt_of_lt_of_le (by decide : 20<26) (Nat.le_add_right _ _)⟩
local notation "ks₀" => source P ⟨16,lt_of_lt_of_le (by decide : 16<26) (Nat.le_add_right _ _)⟩
open ConstantParserPrefixCost (binary)
open EncodedConstantParser (bitStack)

variable (silent : Passive res ts) (high : HighRow M) (hk : BosBounds.GainBudget eps K)
include silent high hk

/-- The phase-five action is accounted for separately from the final
accumulation. The chosen remaining-count tape is read from the original
CALL, not supplied at the end of the arithmetic phase. -/
theorem next_moment
    (pins : Reciprocal.Pins S F T count flag) (wires : Bus.Wiring F T count)
    (maps : Q.RatioMap S F T count slot) (lenSafe : Bus.Protected F T count S.len)
    (start : Q.Loader S F T count flag slot) (inst : inst₀)
    (price : G5SharpLoadTime.Program) (rate : F4ReciprocalTape.rate p price.sigma ≤ price.rate)
    (fixed : price.sigma=σ)
    {cut t m : ℕ} {buf : Vec p} {stack : List (Fin 4)}
    (prev : pre t) (inp : RequestInputs P p N r (source P) x)
    (words : RatioWords P p σ N bs neg acc x)
    (reserve : 26 ≤ j.val) (counter : x rem₀=Bus.tally (N-r))
    (record : x ks₀=Stack.encode (frame (binary κ₀)))
    (receipt : Delivered P R fit eps K he fs ts M res seed word cut t m r σ buf x 3 stack)
    (hr : r<N) (old : Bus.PartialSum p eps K word r acc)
    (sg : neg = decide (coefficientInteger (records p eps K n) r < 0))
    (tape : bs = magnitudeBits (F3CoefficientRun.slots p N)
      (coefficientInteger (records p eps K n) r).natAbs) :
    let cap := t+(m+1)
    ∃ (y : Vec (base d)) (elapsed overhead : ℕ),
      let endAt := cap+3+1+elapsed+1
      1+elapsed=overhead+Joined.totalPasses u₀ (ratioRounds p σ N)+(bs.length+1) ∧
      overhead ≤ (ratioRounds p σ N+1)*(u₀+1)*scan price N ∧
      here endAt y ∧ pre endAt ∧ (∀ l, cut≤l → l<endAt → domain 5 l) ∧
      Q.Stepped y ∧ y rem₀=Bus.tally (N-(r+1)) ∧
      y len₀=Stack.encode (frame (N).bits.reverse) ∧
      y ks₀=Stack.encode (frame (binary κ₀)) ∧
      y (source P ⟨22,lt_of_lt_of_le (by decide : 22<26) (Nat.le_add_right _ _)⟩)=bitStack (binary u₀) ∧
      y (source P ⟨23,lt_of_lt_of_le (by decide : 23<26) (Nat.le_add_right _ _)⟩)=bitStack (binary (ratioRounds p σ N)) ∧
      RequestInputs P p N (r+1) (source P) y ∧
      y (source P ⟨1,lt_of_lt_of_le (by decide : 1<26) (Nat.le_add_right _ _)⟩)=Stack.encode stack ∧
      Bus.PartialSum p eps K word (r+1) (y sum₀) ∧ |y sum₀| ≤ 1/4 ∧
      (r+1<N → Q.Available size y ∧ y pc₆=1 ∧ y pc₇=0) ∧
      (r+1=N → y pc₆=0 ∧ y pc₇=1 ∧ |(2:ℝ)^κ₀*y sum₀-bitCode word| < codeTolerance N) ∧
      (∀ l : Fin (base d), P.Z+P.extra ≤ l.val → y l=0) ∧
      ∀ i : Idx P, 7 ≤ i.val → i.val<20 → y (source P i)=x (source P i) := by
  intro cap
  obtain ⟨back,c,k,h,load,div,y,_,_,_,_,_,_,_,_,_,_,_,hit,before₀,paid,init,off,low,go,_,
    len,tick,_,part,small,final,time,fee,ret,fixed₃,wiped,held,stay,width₀,rounds₀⟩ :=
    Q.settle_saved size R fit eps K he fs ts M res seed word stop core leaf slot branch₀
      silent high hk pins wires maps lenSafe start inst price rate fixed prev inp words receipt hr old sg tape
  have pop : y rem₀=Bus.tally (N-(r+1)+1) := by
    rw [Q.retained_counter j slot maps.allowed reserve held stay,counter,
      show N-r=N-(r+1)+1 by omega]
  let z := Groups.eval (Q.advanceGroup j) y
  obtain ⟨lastLegal,at₁,before₁,step,down,save,more,done⟩ :=
    Q.forward size R fit eps K he fs ts M res seed word stop core leaf slot ar₀ stop₀ init₀
      fallback j silent high hk inst reserve init off low go pop hit before₀
  have same (i : Idx P) (lt : i.val<26) : z (source P i)=y (source P i) :=
    save i (fun eq => by subst i;omega)
  have keep (i : Idx P) (lo : 7 ≤ i.val) (hi : i.val<20) :
      z (source P i)=x (source P i) := (same i (by omega)).trans (fixed₃ i lo hi)
  have preserved : z sum₀=y sum₀ := same _ (show (6:ℕ)<26 by decide)
  have stack₁ : y (source P ⟨1,lt_of_lt_of_le (by decide : 1<26) (Nat.le_add_right _ _)⟩)=back (source P ⟨1,lt_of_lt_of_le (by decide : 1<26) (Nat.le_add_right _ _)⟩) := by
    have diff (q₀ : Fin 8) : source P ⟨1,lt_of_lt_of_le (by decide : 1<26) (Nat.le_add_right _ _)⟩≠phase P q₀ := by
      intro eq
      have v : 35=C a+2+q₀.val := congrArg Fin.val eq
      unfold C B at v;omega
    apply stay
    · intro l eq
      have a₀ := maps.allowed l
      rw [eq] at a₀
      have z₀ := Q.start_above
      have cl : 206≤C a := by unfold C B;omega
      rcases a₀ with hx₉|hx₉|hx₉|hx₉|hx₉|⟨i,eq₀⟩
      · exact absurd (show (35:ℕ)=19 from hx₉) (by decide)
      · exact absurd (show (35:ℕ)=20 from hx₉) (by decide)
      · exact absurd (show (35:ℕ)=187 from hx₉) (by decide)
      · change 35=C a at hx₉;omega
      · change C a+10 ≤ 35 ∧ _ at hx₉;omega
      have v : 35=Q.E+Q.w+1+i.val := congrArg Fin.val eq₀
      omega
    exact fun b => b.elim (diff 3) (fun b' => b'.elim (diff 4) (diff 5))
  have blank (l : Fin (base d)) (base₀ : P.Z+P.extra ≤ l.val) : z l=0 := by
    by_cases high₁ : Q.E ≤ l.val
    · exact step.clear l high₁
    have far := P.separate
    have top : (rem₀).val < P.Z+P.extra := by
      have lt := ordered P j.isLt
      have bound : index P (26+P.extra)=P.Z+P.extra := by
        simp (disch := omega) only [index,if_neg]
        omega
      exact lt.trans_le bound.le
    have ne (a₀ : Fin 8) : l ≠ phase P a₀ := by
      intro h
      have eq : l.val=C a+2+a₀.val := congrArg Fin.val h
      omega
    have diff (i) : slot i≠l := by
      intro h
      have ok := maps.allowed i
      rw [h] at ok
      have low₀ : 206≤C a := by unfold C B;omega
      rcases ok with h₁|h₁|h₁|h₁|h₁|⟨q,eq⟩ <;> try omega
      have at₁ : l.val=Q.E+Q.w+1+q.val := congrArg Fin.val eq
      omega
    have eq : y l=0 := (stay _ diff (fun v => v.elim (ne 3)
      (fun w => w.elim (ne 4) (ne 5)))).trans (wiped _ base₀)
    have keep₀ : z l = _ := Q.advance_eval j init.ready.route.one pop l
    rw [keep₀,if_neg (ne 6),if_neg (ne 7),if_neg (fun e => by subst l;omega),
      if_neg (not_or.mpr ⟨ne 5,high₁⟩),eq]
  refine ⟨z,k+2+cost₀,h,time,fee,at₁,before₁,?_,step,down,(same _ (show 20<26 by decide)).trans len,
    (keep _ (show 7≤16 by decide) (show 16<20 by decide)).trans record,
    (same _ (show 22<26 by decide)).trans width₀,(same _ (show 23<26 by decide)).trans rounds₀,
    ⟨(keep _ (show 7≤12 by decide) (show 12<20 by decide)).trans inp.degree,
     (keep _ (show 7≤14 by decide) (show 14<20 by decide)).trans inp.precision,
     (same _ (show 21<26 by decide)).trans tick⟩,
    (same _ (show 1<26 by decide)).trans (stack₁.trans ret),?_,?_,?_,?_,blank,keep⟩
  · intro l hl lt
    rcases (Nat.lt_succ_iff.mp lt).eq_or_lt with rfl|le
    · exact lastLegal
    exact paid l hl le
  · rw [preserved];exact part
  · rw [preserved];exact small
  · intro less
    exact more (by omega)
  intro eq
  rw [preserved]
  exact ⟨(done (by omega)).1,(done (by omega)).2,final eq⟩

end
end Coconut.F4UniformMomentRun.Caller.PulseSpace

namespace Coconut.F4UniformMomentRun.Caller.PulseSpace
noncomputable section
open C7R9Tap (base)
open C7R9ReadyLayout (fixedSlot control)
open C7SameNetworkBoot (readerWidth)
open Successor (B C tag ready lane)
open PostC7BudgetSetup.BudgetTape (W)
open E3RequestWord (Addr gridBits)
open Relaxation.PrivatePC (Window Segment sources)
open Relaxation
open C7R9Network (Live HighRow)
open G2DeployedParameters (LowIdle)
open C7DeployedLayout (Fits callerAt push)
open Successor (physical exitCell)
open Groups (Group)
open DecodePrecisionSchedule (queryBits)
open ScaleBounds (Bounded)
set_option maxRecDepth 12000
set_option maxHeartbeats 1850000
set_option quotPrecheck false

variable {d a : ℕ} {P : Plan d a} (Q : PulseSpace P) (size : Q.w=28)
local notation "hu" => fixedSlot d 0
local notation "fin₀" => phase P 7

local notation "layout₀" => Q.layout size
local notation "e₀" => Q.bank size
variable {x y : Vec (base d)}

open FiniteCircuit (basis dot_basis dot_zero)
open Bus.Wide (project place project_at unchanged)
local notation "pc₃" => phase P 3
local notation "pc₄" => phase P 4
local notation "pc₅" => phase P 5
local notation "pc₂" => phase P 2
local notation "pc₇" => phase P 7
local notation "unitₛ" => Q.cell 359

open FiniteCircuit (dot)
local notation "pc₆" => phase P 6
variable (j : Idx P)
local notation "rem₀" => source P j


open F6PhysicalDecodeEntry.CounterTape (Pins act program from_g3 limit Trip view fill_aux view_box)
open F4ReciprocalBitStream (frame)
open ConstantParserPrefixCost (binary)

local notation "pc₀" => phase P 0
local notation "len₀" => source P ⟨20,lt_of_lt_of_le (by decide : 20<26) (Nat.le_add_right _ _)⟩

/-- The unary counter is constructed before sampling. Reuse nine idle
cells of the later pulse machine. The framed source is never popped. -/
def numberPins : Pins (base d) where
  one := hu
  src := len₀
  aux := (Fin.castLEEmb (show 9 ≤ 512 by decide)).trans Q.cell
  away i := by
    intro eq
    have h : Q.E+Q.w+1+i.val=0 := congrArg Fin.val eq
    exact (Nat.ne_of_gt (lt_of_lt_of_le (Nat.succ_pos (Q.E+Q.w)) (Nat.le_add_right _ i.val))) h

local notation "pin" => Q.numberPins
local notation "read₀" => act (program pin 1)
local notation "stamp" => (pin).aux 8
local notation "counter₀" => (pin).aux 1

theorem number_region (i : Fin 9) : ((pin).aux i).val=Q.E+Q.w+1+i.val := rfl

theorem number_tick (k : ℕ) (hk : 0<k) (init : Q.Available size x)
    (cold : ∀ l : Fin (base d), Q.E ≤ l.val → x l=0)
    (src : x len₀=Stack.encode (frame k.bits.reverse)) :
    ∃ t, t ≤ 4*(k+1) ∧
      (∀ i ≤ t, Q.Available size ((read₀)^[i] x) ∧
        ∀ l : Fin (base d), l.val<Q.E → (read₀)^[i] x l=x l) ∧
      (∀ i<t, (read₀)^[i] x stamp=0) ∧
      (read₀)^[t] x stamp=1 ∧ (read₀)^[t] x counter₀=Bus.tally k := by
  have bin : x (pin).src=Stack.encode (frame (binary k)) := by
    simp only [binary,if_neg hk.ne']
    exact src
  have one : x (pin).one=1 := init.ready.route.one
  have box : Bounded ((1:ℚ):ℝ) x := by simpa only [Rat.cast_one] using init.ready.route.box
  obtain ⟨t,lt,eq,early⟩ := from_g3 pin x one (show (1:ℚ) ≤ 1 by exact le_rfl) box k bin
    (fun i => cold ((pin).aux i) (by rw [Q.number_region];omega))
  have last := view_box pin x .done [] k 0 (show (1:ℚ) ≤ 1 by exact le_rfl) box
  have keep (i) (hi : i ≤ t) :
      Bounded 1 ((read₀)^[i] x) ∧
      ∀ l, (∀ h, (pin).aux h ≠ l) → (read₀)^[i] x l=x l := by
    rcases hi.eq_or_lt with rfl|hi'
    · rw [eq]
      exact ⟨by simpa only [Rat.cast_one] using last,fun l h => dif_neg (not_exists.mpr h)⟩
    exact ⟨by simpa only [Rat.cast_one] using (early i hi').1,(early i hi').2.2⟩
  refine ⟨t,?_,?_,fun i hi => (early i hi).2.1,?_,?_⟩
  · unfold limit at lt
    have := Nat.log2_le_self k
    omega
  · intro i hi
    obtain ⟨b,kp⟩ := keep i hi
    refine ⟨Q.available_after size init b ?_,?_⟩
    · intro l secure
      apply kp
      intro h e
      subst l
      exact Q.cell_free (Fin.castLE (show 9 ≤ 512 by decide) h) secure
    intro l small
    apply kp
    intro h e
    subst l
    rw [Q.number_region] at small
    omega
  · rw [eq,view,fill_aux]
    rfl
  · rw [eq,view,fill_aux]
    rfl

def installCount : Group (base d) 0 where
  A i := if i=rem₀ then basis counter₀ else if i=pc₆ then basis hu
    else if i=pc₀ ∨ Q.E ≤ i.val then 0 else basis i
  C := 0
  D := 0

theorem install_eval {k : ℕ} (one : x hu=1) (n : x counter₀=Bus.tally k)
    (i : Fin (base d)) :
    Groups.eval (Q.installCount j) x i =
      if i=rem₀ then Bus.tally k else if i=pc₆ then 1 else
        if i=pc₀ ∨ Q.E ≤ i.val then 0 else x i := by
  rw [linear]
  simp only [installCount]
  split_ifs <;> simp only [dot_zero,dot_basis,one,n]

theorem number_start (reserve : 26 ≤ j.val) (k : ℕ) (hk : 0<k)
    (init : Q.Available size x) (cold : ∀ l : Fin (base d), Q.E ≤ l.val → x l=0)
    (src : x len₀=Stack.encode (frame k.bits.reverse)) :
    ∃ t, t+1 ≤ 5*(k+1) ∧
      (∀ i ≤ t, Q.Available size ((read₀)^[i] x) ∧
        ∀ l : Fin (base d), l.val<Q.E → (read₀)^[i] x l=x l) ∧
      (∀ i<t, (read₀)^[i] x stamp=0) ∧ (read₀)^[t] x stamp=1 ∧
      let y := Groups.eval (Q.installCount j) ((read₀)^[t] x)
      Q.Available size y ∧ y rem₀=Bus.tally k ∧ y pc₆=1 ∧ y pc₀=0 ∧
      (∀ l : Fin (base d), Q.E ≤ l.val → y l=0) ∧
      ∀ l, l≠rem₀ → l≠pc₆ → l≠pc₀ → y l=x l := by
  obtain ⟨t,ht,each,quiet,flag,value⟩ := Q.number_tick size k hk init cold src
  refine ⟨t,by omega,each,quiet,flag,?_⟩
  intro y
  obtain ⟨good,fixed⟩ := each t le_rfl
  have val (l) : y l = _ := Q.install_eval j good.ready.route.one value l
  obtain ⟨l,r⟩ := Q.extra_location j reserve
  have big : 206 ≤ C a := by unfold C B;omega
  have ne (h : Fin 8) : rem₀≠phase P h := by
    intro e
    have eq : (rem₀).val=C a+2+h.val := congrArg Fin.val e
    omega
  have empty (i : Fin (base d)) (bound : Q.E ≤ i.val) : y i=0 := by
    have off : i≠pc₆ := by
      intro e
      have e₁ : i.val=C a+2+6 := congrArg Fin.val e
      omega
    rw [val,if_neg (fun e => by subst i;omega),if_neg off,if_pos (.inr bound)]
  have kept (i : Fin (base d)) (outside : i≠rem₀) (away : i≠pc₆) (low : i≠pc₀) :
      y i=x i := by
    by_cases h : Q.E ≤ i.val
    · exact (empty i h).trans (cold i h).symm
    rw [val,if_neg outside,if_neg away,if_neg (not_or.mpr ⟨low,h⟩)]
    exact fixed i (lt_of_not_ge h)
  refine ⟨Q.available_after size init ?_ ?_,?_,?_,?_,empty,kept⟩
  · intro i
    rw [val]
    have b := Bus.tally_bounds k
    split_ifs <;> first | exact good.ready.route.box i | exact abs_le.mpr ⟨by linarith [b.1],b.2⟩ | norm_num
  · intro i shi
    have high := Q.high
    have fit := Q.fit
    apply kept
    · rintro rfl
      have h₂ := ne 2
      have h₇ := ne 7
      unfold shield at shi
      omega
    · rintro rfl
      have h₂ : pc₆ ≠ pc₂ := phase_ne (by decide)
      have h₇ : pc₆ ≠ pc₇ := phase_ne (by decide)
      have eq : (pc₆).val=C a+2+6 := rfl
      unfold shield at shi
      omega
    · rintro rfl
      have h₂ : pc₀ ≠ pc₂ := phase_ne (by decide)
      have h₇ : pc₀ ≠ pc₇ := phase_ne (by decide)
      have eq : (pc₀).val=C a+2+0 := rfl
      unfold shield at shi
      omega
  · rw [val,if_pos rfl]
  · rw [val,if_neg (ne 6).symm,if_pos rfl]
  · rw [val,if_neg (ne 0).symm,if_neg (phase_ne (by decide)),if_pos (.inl rfl)]

end
end Coconut.F4UniformMomentRun.Caller.PulseSpace

namespace Coconut.F4UniformMomentRun.Caller.PulseSpace
noncomputable section
open C7R9Tap (base)
open C7R9ReadyLayout (fixedSlot control)
open C7SameNetworkBoot (readerWidth)
open Successor (B C tag ready lane)
open PostC7BudgetSetup.BudgetTape (W)
open E3RequestWord (Addr gridBits)
open Relaxation.PrivatePC (Window Segment sources)
open Relaxation
open C7R9Network (Live HighRow)
open G2DeployedParameters (LowIdle)
open C7DeployedLayout (Fits callerAt push)
open Successor (physical exitCell)
open Groups (Group)
open DecodePrecisionSchedule (queryBits)
open ScaleBounds (Bounded)
set_option maxRecDepth 12000
set_option maxHeartbeats 1850000
set_option quotPrecheck false

variable {d a : ℕ} {P : Plan d a} (Q : PulseSpace P) (size : Q.w=28)
local notation "hu" => fixedSlot d 0
local notation "fin₀" => phase P 7

local notation "layout₀" => Q.layout size
local notation "e₀" => Q.bank size
variable {x y : Vec (base d)}
open C7DeployedLayout (Fits run callerAt)
open G2WaitCommit (fullRows frontRows Before Passive)
open G2DeployedParameters (LowIdle)
open G2ExitCarrierBound (Legal)
open G2TerminalTransport (silent_stored)
open Successor (physical Frame)
open Groups (Group)

variable {p n r₀ s₀ k₀ h₀ : ℕ} (R : ReadySlots.Layout p) (fit : Fits d R.base.base)
    (eps K : ℚ) (he : 0<eps) (fs : List (List Bool)) (ts : List (Group p h₀))
    (M : C7R9Network.Program d r₀ s₀) (res : G2WaitCommit.Room d k₀ R.base.base)
    (seed : Phys p) (word : Fin n → Bool)
local notation "L" => R.base.base
local notation "gs" => frontRows ts fit M res
local notation "last" => G2WaitCommit.commit h₀ fit M res
local notation "row" => fullRows ts fit M res
local notation "live" => run L (row) eps K he fs seed word
local notation "here" => Location R fit eps K he fs (row) seed word
local notation "domain" => Legal L gs last eps K he fs seed word
local notation "pre" => Before ts res fit M eps K he fs seed word



open G5SharpLoadTime
open Relaxation.StackStart
variable {r g s : ℕ} (stop : Fin a) (core : List (Group a g))
    (leaf : Group (base d) s)
local notation "win" => Q.window
local notation "G₀" => (ts.length+G2DeployedParameters.groups M)
local notation "src" => sources (d:=d) (e₀ 2) (e₀ 3)
local notation "probe₀" => Q.firstGate p G₀ eps K
local notation "update₀" => Q.secondGate p G₀ eps K
local notation "attach₀" => Q.attachGate size p
local notation "final₀" => PrivatePC.finish R fit Q.cell
open FiniteCircuit (basis dot_basis dot_zero)
open Bus.Wide (project place project_at unchanged)
local notation "pc₃" => phase P 3
local notation "pc₄" => phase P 4
local notation "pc₅" => phase P 5
local notation "pc₂" => phase P 2
local notation "pc₇" => phase P 7
local notation "unitₛ" => Q.cell 359


variable {m f b : ℕ} (slot : Fin m ↪ Fin (base d))
    (arithmetic : List (Group m f)) (done initial : Fin m)
    (fallback : List (Group (base d) b))
local notation "block₀" => Successor.finish slot arithmetic done pc₄ pc₅
local notation "action₀" => Q.launch (slot initial)
local notation "step₀" => Groups.run (place slot arithmetic)
local notation "result₀" => Successor.update pc₄ pc₅ (slot done)

local notation "arm₀" => Q.ratioArm slot arithmetic done initial fallback
local notation "wired" => Q.Installed size M stop core arm₀ attach₀ probe₀ update₀ final₀ leaf
local notation "Y₁" => (fun i => (step₀)^[i] x)
local notation "Y₂" => (fun i => (Groups.run arithmetic)^[i] (project slot x))


local notation "pc₆" => phase P 6
variable (j : Idx P)
local notation "rem₀" => source P j

open F6PhysicalDecodeEntry.CounterTape (act program)
open F4ReciprocalBitStream (frame)

local notation "pc₀" => phase P 0
local notation "len₀" => source P ⟨20,lt_of_lt_of_le (by decide : 20<26) (Nat.le_add_right _ _)⟩
local notation "pin" => Q.numberPins
local notation "stepN" => (program pin 1).2
local notation "read₀" => act (program pin 1)
local notation "stamp" => (pin).aux 8
local notation "counter₀" => (pin).aux 1

variable {g₁ g₂ : ℕ} (setup₀ : List (Group (base d) g₁))
    (coefficient₀ : List (Group (base d) g₂))

def initRows := Router.combine hu stamp [stepN] [Q.installCount j]

def frontRows₀ := Router.combine hu pc₆
    (Router.combine hu pc₀ setup₀ (Q.initRows j)) coefficient₀

theorem front_depth : (Q.frontRows₀ j setup₀ coefficient₀).length =
    max (max setup₀.length 1) coefficient₀.length := by
  simp only [frontRows₀,initRows,Router.depth,List.length_singleton,max_self]

def guard₀ (l : Fin (base d)) := (Q.frontGuard size l ∨ l = pc₆) ∨ l=pc₀

theorem unit_guard : Q.guard₀ size hu := .inl (.inl (.inl (.inl (.inl (.inl (.inl rfl))))))

theorem setup_path (run₀ : Protected (Q.guard₀ size) setup₀ x y)
    (init : Q.Available size x) (idle : x pc₆=0) (off : x pc₀=0) :
    Protected (Q.frontGuard size) (Q.frontRows₀ j setup₀ coefficient₀) x y := by
  have one := init.ready.route.one
  have box := init.ready.route.box
  have row₁ := run₀.left (Q.initRows j) (Q.unit_guard size) (.inr rfl) one off box
  have row₂ := row₁.left coefficient₀ (Q.unit_guard size) (.inl (.inr rfl)) one idle box
  exact ⟨fun l h => row₂.prior l (.inl (.inl h)),row₂.out⟩

theorem coef_path
    (run₀ : Protected (fun l => Q.frontGuard size l ∨ l=pc₆) coefficient₀ x y)
    (init : Q.Available size x) (go : x pc₆=1) :
    Protected (Q.frontGuard size) (Q.frontRows₀ j setup₀ coefficient₀) x y := by
  have u : Q.frontGuard size hu := .inl (.inl (.inl (.inl (.inl rfl))))
  have row₁ := run₀.right (Router.combine hu pc₀ setup₀ (Q.initRows j)) (.inl u) (.inr rfl)
    init.ready.route.one go init.ready.route.box
  exact ⟨fun l h => row₁.prior l (.inl h),row₁.out⟩

local notation "run₁" => Q.frontRows₀ j setup₀ coefficient₀
local notation "ord₁" => Q.ordinary slot arithmetic done initial run₁ j
local notation "installed₁" => Q.Installed size M stop core ord₁ attach₀ probe₀ update₀ final₀ leaf

theorem init_path (init : Q.Available size x) (idle : x pc₆=0) (on : x pc₀=1)
    (bit : x stamp=0 ∨ x stamp=1) :
    Protected (Q.frontGuard size) run₁ x
      (if x stamp=0 then read₀ x else Groups.eval (Q.installCount j) x) := by
  have one := init.ready.route.one
  have box := init.ready.route.box
  let ctrl := fun l => Q.guard₀ size l ∨ l=stamp
  have u : ctrl hu := .inl (Q.unit_guard size)
  have mul : Protected ctrl (Q.initRows j) x
      (if x stamp=0 then read₀ x else Groups.eval (Q.installCount j) x) := by
    rcases bit with lo|hi
    · rw [if_pos lo]
      exact (Protected.single (ctrl:=ctrl) stepN x).left [Q.installCount j] u (.inr rfl) one lo box
    rw [if_neg (show x stamp≠0 by rw [hi];norm_num)]
    exact (Protected.single (ctrl:=ctrl) (Q.installCount j) x).right [stepN] u (.inr rfl) one hi box
  have row₁ := mul.right setup₀ u (.inl (.inr rfl)) one on box
  have row₂ := row₁.left coefficient₀ u (.inl (.inl (.inr rfl))) one idle box
  exact ⟨fun l h => row₂.prior l (.inl (.inl (.inl h))),row₂.out⟩

variable (silent : Passive res ts) (high : HighRow M) (hk : BosBounds.GainBudget eps K)
include silent high hk

theorem countdown (inst : installed₁) (reserve : 26 ≤ j.val) (hn : 0<n)
    (init : Q.Available size x) (cold : ∀ l : Fin (base d), Q.E ≤ l.val → x l=0)
    (length₀ : x len₀=Stack.encode (frame n.bits.reverse))
    (go : x pc₀=1) (off : x pc₃=0) (low : x pc₄=0) (idle : x pc₅=0) (dark : x pc₆=0)
    {l : ℕ} (loc : here l x) (prior₀ : pre l) :
    ∃ t y, t+1 ≤ 5*(n+1) ∧ here (l+t+1) y ∧ pre (l+t+1) ∧
      (∀ i, l ≤ i → i<l+t+1 → domain 5 i) ∧
      Q.Available size y ∧ y rem₀=Bus.tally n ∧ y pc₆=1 ∧ y pc₀=0 ∧
      (∀ h : Fin (base d), Q.E ≤ h.val → y h=0) ∧
      ∀ h, h≠rem₀ → h≠pc₆ → h≠pc₀ → y h=x h := by
  obtain ⟨t,bill,each,early,flag,good,amount,ready,stop₁,clear,same⟩ :=
    Q.number_start size j reserve n hn init cold length₀
  let V := fun i : ℕ => (read₀)^[i] x
  let W := Groups.eval (Q.installCount j) (V t)
  let move := fun z : Vec (base d) => if z stamp=0 then read₀ z else Groups.eval (Q.installCount j) z
  have advance₁ (i) (hi : i ≤ t) (reached : here (l+i) (V i)) (before₀ : pre (l+i)) :
      domain 5 (l+i) ∧ here (l+i+1) (move (V i)) ∧ pre (l+i+1) := by
    obtain ⟨live₀,eq⟩ := each i hi
    have hold (q : Fin 8) : V i (phase P q)=x (phase P q) := by
      have pl := P.separate
      have pe := Q.low
      exact eq _ (show C a+2+q.val<Q.E by omega)
    have bit : V i stamp=0 ∨ V i stamp=1 := by
      rcases hi.eq_or_lt with rfl|lt
      · exact .inr flag
      exact .inl (early _ lt)
    have path := Q.init_path size j setup₀ coefficient₀ live₀ ((hold 6).trans dark)
      ((hold 0).trans go) bit
    have step : Groups.run M.next (V i) = move (V i) :=
      Q.front_next size R fit eps K ts M stop core leaf slot arithmetic done initial run₁ j
        inst live₀ ((hold 3).trans off) ((hold 4).trans low) ((hold 5).trans idle) path
    have valid : Q.Available size (move (V i)) := by
      rcases hi.eq_or_lt with rfl|lt
      · simpa only [move,V,flag,one_ne_zero,if_false] using good
      simp only [move,V,early _ lt,if_true]
      simpa only [Function.iterate_succ_apply'] using (each (i+1) lt).1
    have frame := idle_frame R fit valid.ready.live valid.ready.route.one
    have quiet := valid.ready.dark
    rw [←step] at frame quiet
    have out := actual_action R fit eps K he fs ts M res seed word silent high hk.1 reached before₀
      live₀.ready.route.one live₀.ready.live live₀.ready.low live₀.ready.dark frame quiet
    rw [step] at out
    exact out
  have prefix₀ (i) (hi : i ≤ t) : here (l+i) (V i) ∧ pre (l+i) ∧
      ∀ u, l ≤ u → u<l+i → domain 5 u := by
    induction i with
    | zero => exact ⟨loc,prior₀,fun u h h' => False.elim (by omega)⟩
    | succ i ih =>
      obtain ⟨hit,guard,paid⟩ := ih (by omega)
      obtain ⟨now,at₀,h₀⟩ := advance₁ i (by omega) hit guard
      have next : move (V i)=V (i+1) := by
        simp only [move,V,early i hi,if_true,Function.iterate_succ_apply']
      rw [next] at at₀
      refine ⟨at₀,h₀,?_⟩
      intro u h h'
      rcases (Nat.lt_succ_iff.mp h').eq_or_lt with rfl|lt
      · exact now
      exact paid _ h lt
  obtain ⟨hit,guard,paid⟩ := prefix₀ t le_rfl
  obtain ⟨now,out,final⟩ := advance₁ t le_rfl hit guard
  have last₁ : move (V t)=W := by simp only [move,V,flag,one_ne_zero,if_false,W]
  rw [last₁] at out
  refine ⟨t,W,bill,out,final,?_,good,amount,ready,stop₁,clear,same⟩
  intro i h lt
  rcases (Nat.lt_succ_iff.mp lt).eq_or_lt with rfl|s
  · exact now
  exact paid _ h s

end
end Coconut.F4UniformMomentRun.Caller.PulseSpace


namespace Coconut.F4UniformMomentRun.Caller.PulseSpace
noncomputable section
open C7R9Tap (base)
open C7R9ReadyLayout (fixedSlot control)
open C7SameNetworkBoot (readerWidth)
open Successor (B C tag ready lane)
open PostC7BudgetSetup.BudgetTape (W)
open E3RequestWord (Addr gridBits)
open Relaxation.PrivatePC (Window Segment sources)
open Relaxation
open C7R9Network (Live HighRow)
open G2DeployedParameters (LowIdle)
open C7DeployedLayout (Fits callerAt push)
open Successor (physical exitCell)
open Groups (Group)
open DecodePrecisionSchedule (queryBits)
open ScaleBounds (Bounded)
set_option maxRecDepth 12000
set_option maxHeartbeats 1850000
set_option quotPrecheck false

variable {d a : ℕ} {P : Plan d a} (Q : PulseSpace P)
/-- The last reserved scratch coordinate is latched only on the
coefficient program's commit. The intermediate probe is not a latch. -/
def latch : Fin (base d) :=
  ⟨Q.E-1,by have := Q.high; have := Q.fit; unfold base; omega⟩

variable (size : Q.w=28)
local notation "hu" => fixedSlot d 0

local notation "e₀" => Q.bank size
variable {x y : Vec (base d)}
open C7DeployedLayout (Fits run callerAt)
open G2WaitCommit (fullRows frontRows Before Passive)
open G2DeployedParameters (LowIdle)
open G2ExitCarrierBound (Legal)
open G2TerminalTransport (silent_stored)
open Successor (physical Frame)
open Groups (Group)

variable {p n r₀ s₀ k₀ h₀ : ℕ} (R : ReadySlots.Layout p) (fit : Fits d R.base.base)
    (eps K : ℚ) (he : 0<eps) (fs : List (List Bool)) (ts : List (Group p h₀))
    (M : C7R9Network.Program d r₀ s₀) (res : G2WaitCommit.Room d k₀ R.base.base)
    (seed : Phys p) (word : Fin n → Bool)
local notation "L" => R.base.base
local notation "gs" => frontRows ts fit M res
local notation "last" => G2WaitCommit.commit h₀ fit M res
local notation "row" => fullRows ts fit M res
local notation "here" => Location R fit eps K he fs (row) seed word
local notation "domain" => Legal L gs last eps K he fs seed word
local notation "pre" => Before ts res fit M eps K he fs seed word

open G5SharpLoadTime
open Relaxation.StackStart
variable {r g s : ℕ} (stop : Fin a) (core : List (Group a g))
    (leaf : Group (base d) s)
local notation "G₀" => (ts.length+G2DeployedParameters.groups M)
local notation "probe₀" => Q.firstGate p G₀ eps K
local notation "update₀" => Q.secondGate p G₀ eps K
local notation "attach₀" => Q.attachGate size p
local notation "final₀" => PrivatePC.finish R fit Q.cell
open FiniteCircuit (basis dot_basis dot_zero)
local notation "pc₃" => phase P 3
local notation "pc₄" => phase P 4
local notation "pc₅" => phase P 5
local notation "pc₂" => phase P 2
local notation "pc₇" => phase P 7

variable {m f b : ℕ} (slot : Fin m ↪ Fin (base d))
    (arithmetic : List (Group m f)) (done initial : Fin m)

local notation "pc₆" => phase P 6
variable (j : Idx P)
local notation "rem₀" => source P j

open F4ReciprocalBitStream (frame)

local notation "len₀" => source P ⟨20,lt_of_lt_of_le (by decide : 20<26) (Nat.le_add_right _ _)⟩

variable {g₁ g₂ : ℕ} (setup₀ : List (Group (base d) g₁))
    (coefficient₀ : List (Group (base d) g₂))


open EncodedConstantParser (bitStack)
open ConstantParserPrefixCost (binary)

local notation "dst₀" => source P ⟨24,lt_of_lt_of_le (by decide : 24<26) (Nat.le_add_right _ _)⟩
local notation "sgn₀" => source P ⟨25,lt_of_lt_of_le (by decide : 25<26) (Nat.le_add_right _ _)⟩
local notation "width₀" => source P ⟨22,lt_of_lt_of_le (by decide : 22<26) (Nat.le_add_right _ _)⟩
local notation "loops₀" => source P ⟨23,lt_of_lt_of_le (by decide : 23<26) (Nat.le_add_right _ _)⟩
local notation "sum₀" => source P ⟨6,lt_of_lt_of_le (by decide : 6<26) (Nat.le_add_right _ _)⟩
local notation "ret₀" => source P ⟨1,lt_of_lt_of_le (by decide : 1<26) (Nat.le_add_right _ _)⟩

def transfer (l : F3CoefficientRun.Install.Bank (base d)) :
    Group (base d) 0 where
  A i := if i=dst₀ then basis (l 4) else if i=sgn₀ then basis (l 12)
    else if i=pc₂ then basis hu else if i=pc₆ ∨ P.Z+P.extra ≤ i.val then 0 else basis i
  C := 0
  D := 0

variable (l : F3CoefficientRun.Install.Bank (base d))
local notation "copy₀" => transfer (P:=P) l
local notation "out₀" => Groups.eval copy₀ x

theorem transfer_eval (one : x hu=1) (i : Fin (base d)) :
    out₀ i = if i=dst₀ then x (l 4) else if i=sgn₀ then x (l 12)
      else if i=pc₂ then 1 else if i=pc₆ ∨ P.Z+P.extra ≤ i.val then 0 else x i := by
  rw [linear]
  simp only [transfer]
  split_ifs <;> simp only [dot_zero,dot_basis,one]

theorem disjoint_phase (j : Idx P) (q : Fin 8) : source P j ≠ phase P q := by
  intro eq
  have key : index P j.val=C a+2+q.val := congrArg Fin.val eq
  by_cases h : j.val≤20
  · have low : index P j.val ≤ C a := (ordered P).monotone h
    omega
  have high : C a+10 ≤ index P j.val := (ordered P).monotone (show 21 ≤ j.val by omega)
  omega

/-- This single linear pass both moves the two computed outputs and
erases the private front and arithmetic space. All other saved cells,
including the countdown and the return stack, keep their old contents. -/
theorem transferred (init : Q.Available size x) :
    let y := out₀
    Q.ReadyRow y ∧ y pc₂=1 ∧ y pc₆=0 ∧
    y dst₀=x (l 4) ∧ y sgn₀=x (l 12) ∧
    (∀ i : Fin (base d), P.Z+P.extra ≤ i.val → y i=0) ∧
    (∀ i : Idx P, i.val≠24 → i.val≠25 → y (source P i)=x (source P i)) := by
  intro z
  have h := init.ready
  have val (i) : z i = _ := transfer_eval l h.route.one i
  have c : 206≤C a := by unfold C B;omega
  have c₀ : B+2≤C a := by unfold C;omega
  have sep := P.separate
  have hi := P.high
  have d₂ : (dst₀).val = C a+20 := rfl
  have d₃ : (sgn₀).val = C a+28 := rfl
  have p₂ : (pc₂).val = C a+2+2 := rfl
  have p₆ : (pc₆).val = C a+2+6 := rfl
  have away (i : Fin (base d)) (small : i.val ≤ C a+1) : z i=x i := by
    rw [val,if_neg (fun eq => by subst i;omega),if_neg (fun eq => by subst i;omega),
      if_neg (fun eq => by subst i;omega),
      if_neg (not_or.mpr ⟨fun eq => by subst i;omega,by omega⟩)]
  have zero (i : Fin (base d)) (high : P.Z+P.extra ≤ i.val) : z i=0 := by
    rw [val,if_neg (fun eq => by subst i;omega),if_neg (fun eq => by subst i;omega),
      if_neg (fun eq => by subst i;omega),if_pos (.inr high)]
  have box : Bounded 1 z := by
    intro i
    rw [val]
    split_ifs <;> first | exact h.route.box _ | norm_num
  have lowPC (i : Fin 9) : z (control d i)=x (control d i) :=
    away _ (show 25+i.val ≤ C a+1 by omega)
  have end₀ : z pc₇=x pc₇ := by
    rw [val,if_neg (disjoint_phase _ _).symm,if_neg (disjoint_phase _ _).symm,
      if_neg (phase_ne (by decide)),if_neg (show ¬(pc₇=pc₆ ∨ P.Z+P.extra ≤ (pc₇).val) from not_or.mpr ⟨phase_ne (by decide),
        show ¬P.Z+P.extra ≤ C a+2+7 by omega⟩)]
  have at₀ := h.route
  have rout : OrdinaryIn P pc₇ z :=
    ⟨(away _ (show 0≤C a+1 by omega)).trans at₀.one,
      (away _ (show 6≤C a+1 by omega)).trans at₀.six_on,box,
      (lowPC _).trans at₀.c,(lowPC _).trans at₀.r₀,(lowPC _).trans at₀.j,
      (away _ (show 206+W+1≤C a+1 by unfold B at *;omega)).trans at₀.outer,
      (away _ (show B+1≤C a+1 by omega)).trans at₀.sent,
      (away _ (show C a+1≤C a+1 by omega)).trans at₀.copied,end₀.trans at₀.before_end⟩
  refine ⟨⟨rout,⟨⟨?_,?_⟩,?_,?_,box,?_⟩,?_,?_,
    zero _ (Q.low.trans (Nat.le_add_right _ _))⟩,?_,?_,?_,?_,zero,?_⟩
  · intro i b
    exact (away i (by omega)).trans (h.live.ready.1 i b)
  · rw [away _ (show 6≤C a+1 by omega),away _ (show 0≤C a+1 by omega)]
    exact h.live.ready.2
  · exact (away _ (show 9≤C a+1 by omega)).trans h.live.idle
  · rw [← h.live.pc]
    simp only [C7R9Tap.enabled,FiniteCircuit.dot_add,dot_basis,lowPC]
  · intro u
    exact zero _ (hi.trans (Nat.le_add_right _ u.val))
  · intro i b v
    exact (away _ (show i.val≤C a+1 by omega)).trans (h.low i b v)
  · exact ⟨(away _ (show 21≤C a+1 by omega)).trans h.dark.1,
      (away _ (show 24≤C a+1 by omega)).trans h.dark.2.1,
      (away _ (show 205≤C a+1 by omega)).trans h.dark.2.2.1,
      (away _ (show 22≤C a+1 by omega)).trans h.dark.2.2.2⟩
  · rw [val,if_neg (disjoint_phase _ _).symm,if_neg (disjoint_phase _ _).symm,if_pos rfl]
  · rw [val,if_neg (disjoint_phase _ _).symm,if_neg (disjoint_phase _ _).symm,
      if_neg (phase_ne (by decide)),if_pos (.inl rfl)]
  · rw [val,if_pos rfl]
  · rw [val,if_neg (show sgn₀≠dst₀ from (source P).injective.ne (fun eq => (show (25:ℕ)≠24 by decide) (congrArg Fin.val eq))),if_pos rfl]
  intro i mag sign
  have high : index P (26+P.extra) = P.Z+P.extra := by
    simp (disch := omega) only [index,if_neg];omega
  have bound : (source P i).val<P.Z+P.extra := ((ordered P) i.isLt).trans_eq high
  rw [val,if_neg ((source P).injective.ne (fun e => mag (congrArg Fin.val e))),
    if_neg ((source P).injective.ne (fun e => sign (congrArg Fin.val e))),
    if_neg (disjoint_phase _ _),if_neg (not_or.mpr ⟨disjoint_phase _ _,not_le.mpr bound⟩)]

def coefficientRows := Router.combine hu Q.latch coefficient₀ [copy₀]

local notation "coeff₁" => Q.coefficientRows coefficient₀ l
local notation "front₁" => Q.frontRows₀ j setup₀ coeff₁
local notation "old₁" => Q.ordinary slot arithmetic done initial front₁ j
local notation "installed₁" => Q.Installed size M stop core old₁ attach₀ probe₀ update₀ final₀ leaf

theorem coefficient_depth : (coeff₁).length = max coefficient₀.length 1 := by
  simp only [coefficientRows,Router.depth,List.length_singleton]

/-- The latch must stay low on every strict prefix of the producer.
The final group may write it together with the coefficient. -/
def productionGuard (i : Fin (base d)) := (Q.frontGuard size i ∨ i=pc₆) ∨ i=Q.latch

theorem production_unit : Q.productionGuard size hu :=
  .inl (.inl (.inl (.inl (.inl (.inl (.inl rfl))))))

theorem production_path (init : Q.Available size x) (go : x pc₆=1) (lo : x Q.latch=0)
    (step : Protected (Q.productionGuard size) coefficient₀ x y) :
    Protected (Q.frontGuard size) front₁ x y := by
  have h := step.left [copy₀] (Q.production_unit size) (.inr rfl)
    init.ready.route.one lo init.ready.route.box
  exact Q.coef_path size j setup₀ coeff₁ ⟨fun i hi => h.prior i (.inl hi),h.out⟩ init go

theorem transfer_path (init : Q.Available size x) (go : x pc₆=1) (hi : x Q.latch=1) :
    Protected (Q.frontGuard size) front₁ x (out₀) := by
  have h := (Protected.single (ctrl:=Q.productionGuard size) copy₀ x).right
    coefficient₀ (Q.production_unit size) (.inr rfl) init.ready.route.one hi init.ready.route.box
  exact Q.coef_path size j setup₀ coeff₁ ⟨fun i hi => h.prior i (.inl hi),h.out⟩ init go

open DecodePrecisionSchedule (accumulatorBits)
local notation "ks₀" => source P ⟨16,lt_of_lt_of_le (by decide : 16<26) (Nat.le_add_right _ _)⟩

/-- The caller owns these cells throughout the coefficient program.
The two new coefficient lanes are deliberately not in this list. -/
structure Tapes (p σ n r : ℕ) (acc : ℝ) (stack : List (Fin 4))
    (x : Vec (base d)) : Prop where
  request : RequestInputs P p n r (source P) x
  remaining : x rem₀=Bus.tally (n-r)
  length : x len₀=Stack.encode (frame n.bits.reverse)
  precision : x ks₀=Stack.encode (frame (binary (accumulatorBits p n)))
  width : x width₀=bitStack (binary (ratioBits p σ n))
  rounds : x loops₀=bitStack (binary (ratioRounds p σ n))
  sum : x sum₀=acc
  stack_eq : x ret₀=Stack.encode stack

variable {σ r₁ : ℕ} {acc : ℝ} {stack : List (Fin 4)} {bs : List Bool} {neg : Bool}

theorem Tapes.kept (h : Tapes j p σ n r₁ acc stack x) (reserve : 26 ≤ j.val)
    (same : ∀ i : Idx P, i.val≠24 → i.val≠25 → y (source P i)=x (source P i)) :
    Tapes j p σ n r₁ acc stack y :=
  ⟨⟨(same ⟨12,lt_of_lt_of_le (by decide : 12<26) (Nat.le_add_right _ _)⟩ (show (12:ℕ)≠24 by decide) (show (12:ℕ)≠25 by decide)).trans h.request.degree,
    (same ⟨14,lt_of_lt_of_le (by decide : 14<26) (Nat.le_add_right _ _)⟩ (show (14:ℕ)≠24 by decide) (show (14:ℕ)≠25 by decide)).trans h.request.precision,
    (same ⟨21,lt_of_lt_of_le (by decide : 21<26) (Nat.le_add_right _ _)⟩ (show (21:ℕ)≠24 by decide) (show (21:ℕ)≠25 by decide)).trans h.request.counter⟩,
    (same j (by omega) (by omega)).trans h.remaining,
    (same ⟨20,lt_of_lt_of_le (by decide : 20<26) (Nat.le_add_right _ _)⟩ (show (20:ℕ)≠24 by decide) (show (20:ℕ)≠25 by decide)).trans h.length,
    (same ⟨16,lt_of_lt_of_le (by decide : 16<26) (Nat.le_add_right _ _)⟩ (show (16:ℕ)≠24 by decide) (show (16:ℕ)≠25 by decide)).trans h.precision,
    (same ⟨22,lt_of_lt_of_le (by decide : 22<26) (Nat.le_add_right _ _)⟩ (show (22:ℕ)≠24 by decide) (show (22:ℕ)≠25 by decide)).trans h.width,
    (same ⟨23,lt_of_lt_of_le (by decide : 23<26) (Nat.le_add_right _ _)⟩ (show (23:ℕ)≠24 by decide) (show (23:ℕ)≠25 by decide)).trans h.rounds,
    (same ⟨6,lt_of_lt_of_le (by decide : 6<26) (Nat.le_add_right _ _)⟩ (show (6:ℕ)≠24 by decide) (show (6:ℕ)≠25 by decide)).trans h.sum,
    (same ⟨1,lt_of_lt_of_le (by decide : 1<26) (Nat.le_add_right _ _)⟩ (show (1:ℕ)≠24 by decide) (show (1:ℕ)≠25 by decide)).trans h.stack_eq⟩


namespace Layout
open F3CoefficientRun.FrontSpace
open C7R6StackTable (width)
variable {D a₀ : ℕ}
variable (space₀ : C a+2+(602+J D a₀) ≤ base d)

/-- The 14 final cells are coordinates of the actual combined stack
table, indexed in the narrow caller via the same embedding. -/
def finalBank : F3CoefficientRun.Install.Bank (base d) :=
  (F3CoefficientRun.PackedExit.bank (exit D)).trans ((regs D a₀).trans (embed space₀))

theorem inside (i : Fin 14) :
    C a+30 < (finalBank space₀ i).val ∧
    (finalBank space₀ i).val < (embed space₀ (tmp D a₀ 63)).val := by
  let u := F3CoefficientRun.PackedExit.bank (exit D) i
  change C a+30 < C a+31+(F3CoefficientRun.FrontSpace.R a₀+u.val) ∧
    C a+31+(F3CoefficientRun.FrontSpace.R a₀+u.val) < C a+31+(F3CoefficientRun.FrontSpace.R a₀+C7R6StackTable.width (F3CoefficientRun.FrontSpace.q D) 4 F3CoefficientRun.FrontSpace.k+63)
  have cap : u.val < C7R6StackTable.width (F3CoefficientRun.FrontSpace.q D) 4 F3CoefficientRun.FrontSpace.k := u.isLt
  omega

theorem last_cell (edge : Q.E=F3CoefficientRun.FrontSpace.E (C a) D a₀) :
    embed space₀ (tmp D a₀ 63) = Q.latch := by
  apply Fin.ext
  change C a+31+(F3CoefficientRun.FrontSpace.R a₀+C7R6StackTable.width (F3CoefficientRun.FrontSpace.q D) 4 F3CoefficientRun.FrontSpace.k+63)=Q.E-1
  rw [edge]
  unfold F3CoefficientRun.FrontSpace.E J
  omega


theorem lift_output {h : ℕ} {bank : F3CoefficientRun.Install.Bank h}
    {emb : Fin h ↪ Fin (base d)} {bs : List Bool} {neg : Bool}
    (out : F3CoefficientRun.Install.Output bank (Bus.Wide.project emb x) bs neg) :
    F3CoefficientRun.Install.Output (bank.trans emb) x bs neg := by
  obtain ⟨data,clear,flag⟩ := out
  refine ⟨⟨data.unit,data.width,data.source,data.tmp,data.dst,data.sign⟩,?_,flag⟩
  rintro _ ⟨i,lo,hi,rfl⟩
  exact clear (bank i) ⟨i,lo,hi,rfl⟩

theorem output {bs : List Bool} {neg : Bool}
    (h : F3CoefficientRun.Install.Output (F3CoefficientRun.PackedExit.bank (exit D))
      (Bus.Wide.project ((regs D a₀).trans (embed space₀)) x) bs neg) :
    F3CoefficientRun.Install.Output (finalBank space₀) x bs neg :=
  lift_output h
end Layout


/-- Data at a coefficient step. This record is the same for round zero
and for a nonterminal return. It puts no constraint on the coefficient
cells, which are overwritten on transfer. -/
structure Producing (p σ n r : ℕ) (acc : ℝ) (stack : List (Fin 4)) (x : Vec (base d)) : Prop where
  available : Q.Available size x
  go : x pc₆=1
  off : x pc₃=0
  low : x pc₄=0
  idle : x pc₅=0
  tapes : Tapes j p σ n r acc stack x


variable (silent : Passive res ts) (high : HighRow M) (hk : BosBounds.GainBudget eps K)
include silent high hk

theorem call_from_install (inst : installed₁) (reserve : 26 ≤ j.val)
    (init : Q.Available size x) (go : x pc₆=1) (hi : x Q.latch=1)
    (off : x pc₃=0) (low : x pc₄=0) (idle : x pc₅=0)
    (cargo : Tapes j p σ n r₁ acc stack x)
    (out : F3CoefficientRun.Install.Output l x bs neg)
    {t : ℕ} (loc : here t x) (before : pre t) :
    let y := Groups.run M.next x
    domain 5 t ∧ here (t+1) y ∧ pre (t+1) ∧ Q.ReadyRow y ∧ y pc₂=1 ∧ y pc₆=0 ∧
    (∀ i, y (e₀ i)=0) ∧ Tapes j p σ n r₁ acc stack y ∧
    RatioWords P p σ n bs neg acc y ∧
    (∀ i : Fin (base d), P.Z+P.extra ≤ i.val → y i=0) := by
  intro y
  have step : y=out₀ := Q.front_next size R fit eps K ts M stop core leaf slot arithmetic
    done initial front₁ j inst init off low idle
    (Q.transfer_path size j setup₀ coefficient₀ l init go hi)
  obtain ⟨good,on,down,mag,sign,zero,keep⟩ := Q.transferred size l init
  obtain ⟨_,_,bits,sg,_⟩ := F3CoefficientRun.Install.post_lanes out
  have save := Tapes.kept j cargo reserve keep
  have frame := idle_frame R fit good.live good.route.one
  have quiet := good.dark
  rw [←step] at frame quiet
  obtain ⟨legal,hit,prior₁⟩ := actual_action R fit eps K he fs ts M res seed word
    silent high hk.1 loc before init.ready.route.one init.ready.live init.ready.low init.ready.dark
    frame quiet
  refine ⟨legal,hit,prior₁,?_⟩
  rw [step]
  exact ⟨good,on,down,fun i => zero _ (Q.low.trans (Nat.le_add_right _ i.val)),
    save,⟨save.length,save.width,save.rounds,mag.trans bits,sign.trans sg,save.sum⟩,zero⟩

/-- With no position bound yet, expose the actual feedback time of
RESET, both costs and the shadow needed by the later query proof. -/
theorem reset_from_install (inst : installed₁) (reserve : 26 ≤ j.val)
    (count : R.base.base.shadowCount=96) (hr : r₁<n)
    (init : Q.Available size x) (go : x pc₆=1) (hi : x Q.latch=1)
    (off : x pc₃=0) (low : x pc₄=0) (idle : x pc₅=0)
    (cargo : Tapes j p σ n r₁ acc stack x)
    (out : F3CoefficientRun.Install.Output l x bs neg)
    {cut t : ℕ} (loc : here t x) (before : pre t)
    (past : ∀ i, cut ≤ i → i<t → domain 5 i) :
    let y := Groups.run M.next x
    let wait := waitCount p n
    ∃ (b k : ℕ) (v : Vec p),
      let i := t+1+2+b+1+k+1
      b ≤ 12*(r₁+gridBits n+queryBits p n+1)^2 ∧
      k+2 ≤ rootTerms p n*(rootBits p n+1)*(20*(n+2)) ∧
      Tapes j p σ n r₁ acc stack y ∧ RatioWords P p σ n bs neg acc y ∧
      Q.ReadyRow y ∧ y pc₂=1 ∧ here (t+1) y ∧
      ReadyNetwork.Prepared R wait v ∧ StoredMagnitude R v G₀ wait eps K n r₁ ∧
      (∀ a, ReadySlots.Shadow R a →
        v a=physical fit (Groups.eval (save P) (Groups.eval (issue P) y)) a) ∧
      (∃ c : ℝ, 0<c ∧ (run L (row) eps K he fs seed word i).hidden=c • pair (ReadyReset.reset R v)) ∧
      pre i ∧ ∀ u, cut ≤ u → u < i → domain 5 u := by
  intro y wait
  obtain ⟨legal,hit,prior₁,good,on,_,free,tapes,words,_⟩ :=
    Q.call_from_install size R fit eps K he fs ts M res seed word stop core leaf slot arithmetic
      done initial j setup₀ coefficient₀ l silent high hk inst reserve init go hi off low idle
      cargo out loc before
  obtain ⟨b,k,z,v,fee,rate,atSeal,prev,hot,_,_,bill,ready,mag,write,held,_⟩ :=
    Q.prepare_call size R fit eps K he fs ts M res seed word stop core old₁ leaf
      silent high hk inst count hr good on tapes.request free hit prior₁
  have packed := unchanged P R fit (pack P R fit y) held
  obtain ⟨closing,scale,next₁⟩ := reset_action P R fit eps K he fs ts M res seed word
    silent high hk.1 atSeal prev hot.route.one hot.live hot.low hot.dark ready packed write
  refine ⟨b,k,v,fee,rate,tapes,words,good,on,hit,ready,mag,held,scale,next₁,?_⟩
  intro u lo lt
  by_cases h : u < t
  · exact past u lo h
  by_cases e : u=t
  · subst u; exact legal
  rcases (show u≤t+1+2+b+1+k by omega).eq_or_lt with rfl|low₁
  · exact closing
  exact bill u (by omega) low₁

/-- A private instruction is charged once. In particular, writing the
latch on its final group keeps the CALL inputs ready for the next pass. -/
theorem produce (inst : installed₁) (reserve : 26 ≤ j.val)
    (state : Q.Producing size j p σ n r₁ acc stack x) (lo : x Q.latch=0)
    (path : Protected (Q.productionGuard size) coefficient₀ x y)
    (box : Bounded 1 y)
    (hold : ∀ i : Fin (base d), i.val < P.Z+P.extra ∨ Q.E ≤ i.val → y i=x i)
    {t : ℕ} (at₀ : here t x) (before : pre t) :
    Groups.run M.next x=y ∧ domain 5 t ∧ here (t+1) y ∧ pre (t+1) ∧
    Q.Producing size j p σ n r₁ acc stack y := by
  have step := Q.front_next size R fit eps K ts M stop core leaf slot arithmetic
    done initial front₁ j inst state.available state.off state.low state.idle
    (Q.production_path size j setup₀ coefficient₀ l state.available state.go lo path)
  have sep := P.separate
  have c : 206≤C a := by unfold C B;omega
  have stable (u : Fin 8) : y (phase P u)=x (phase P u) :=
    hold _ (.inl (show C a+2+u.val < P.Z+P.extra by omega))
  have shield₁ (i) (flag : Q.shield i) : y i=x i := by
    have fit₁ := Q.fit
    have hi := Q.high
    rcases flag with a|a|a|rfl|rfl|a|a
    · exact hold _ (.inl (by omega))
    · exact hold _ (.inl (by omega))
    · exact hold _ (.inl (by omega))
    · exact stable _
    · exact stable _
    · exact hold _ (.inr a.1)
    · exact hold _ (.inr (by omega))
  have next₀ := Q.available_after size state.available box shield₁
  have frame := idle_frame R fit next₀.ready.live next₀.ready.route.one
  have dark := next₀.ready.dark
  rw [←step] at frame dark
  have out := actual_action R fit eps K he fs ts M res seed word silent high hk.1 at₀ before
    state.available.ready.route.one state.available.ready.live state.available.ready.low
    state.available.ready.dark frame dark
  rw [step] at out
  refine ⟨step,out.1,out.2.1,out.2.2,next₀,(stable _).trans state.go,
    (stable _).trans state.off,(stable _).trans state.low,(stable _).trans state.idle,
    Tapes.kept j state.tapes reserve ?_⟩
  intro i _ _
  have high : index P (26+P.extra) = P.Z+P.extra := by
    simp (disch := omega) only [index,if_neg];omega
  exact hold _ (.inl (((ordered P) i.isLt).trans_eq high))

end
end Coconut.F4UniformMomentRun.Caller.PulseSpace


namespace Coconut.F4UniformMomentRun.Caller.PulseSpace
noncomputable section
open C7R9Tap (base)
open Groups (Group)
open Successor (B C)
open G5DeployedSetup (localAt)
open G3SetupTape (resultPort)
open ConstantParserPrefixCost (binary)
open F4ReciprocalBitStream (frame)
set_option maxRecDepth 12000
set_option maxHeartbeats 860000
variable {d a : ℕ} {P : Plan d a} {x y z : Vec (base d)}
    (Q : PulseSpace P) (size : Q.w=28)

/-- Equality to the actual round entry on the saved G.3 addresses.
This includes g3..7, which need not contain canonical number frames. -/
def SameG3 (P : Plan d a) (x y : Vec (base d)) : Prop :=
  ∀ i : Idx P, 7 ≤ i.val → i.val<20 → y (source P i)=x (source P i)

theorem SameG3.refl (x : Vec (base d)) : SameG3 P x x := fun _ _ _ => rfl

theorem SameG3.trans (h : SameG3 P x y) (k : SameG3 P y z) : SameG3 P x z :=
  fun i lo hi => (k i lo hi).trans (h i lo hi)

/-- The keep clause of a single actual producer instruction suffices. -/
theorem same_production
    (hold : ∀ i : Fin (base d), i.val < P.Z+P.extra ∨ Q.E ≤ i.val → y i=x i) :
    SameG3 P x y := by
  have bound : index P (26+P.extra)=P.Z+P.extra := by
    simp (disch := omega) only [index,if_neg];omega
  exact fun i _ _ => hold _ (.inl (((ordered P) i.isLt).trans_eq bound))

theorem same_below (hold : ∀ i : Fin (base d), i.val < C a → y i=x i) :
    SameG3 P x y :=
  fun i _ hi => hold _ (show index P i.val < index P 20 from ordered P hi)

theorem same_transfer (l : F3CoefficientRun.Install.Bank (base d))
    (init : Q.Available size x) : SameG3 P x (Groups.eval (transfer (P:=P) l) x) := by
  obtain ⟨_,_,_,_,_,_,stay⟩ := Q.transferred size l init
  exact fun i _ hi => stay i (by omega) (by omega)

theorem same_save (x : Vec (base d)) :
    let v := Groups.eval (save P) (Groups.eval (issue P) x)
    SameG3 P x v ∧ ∀ i : Idx P, 7 ≤ i.val → i.val<20 → v (backup P i)=x (source P i) :=
  ⟨fun i lo _ => (save_agrees P x i (by omega)).1,
   fun i lo _ => (save_agrees P x i (by omega)).2⟩

/-- All eight numerical frames, with the very same source addresses and
argument order as the receipt of the setup pass. -/
def Frames (P : Plan d G3SetupTape.a) (p n σ : ℕ) (x : Vec (base d)) : Prop :=
  ∀ i, x (localAt (Successor.capacity (space P)) (resultPort i)) =
    Stack.encode (frame (binary (G3SetupTape.output p n σ i)))

section Data
variable {P₀ : Plan d G3SetupTape.a} {p n σ : ℕ}

theorem Frames.across (words : Frames P₀ p n σ x) (same : SameG3 P₀ x y) :
    Frames P₀ p n σ y := by
  intro i
  let k : Idx P₀ := ⟨12+i.val,by omega⟩
  have addr : source P₀ k = localAt (Successor.capacity (space P₀)) (resultPort i) := by
    apply Fin.ext
    change index P₀ (12+i.val)=B+2+(resultPort i).val
    have pin : (resultPort i).val=8+i.val := by fin_cases i <;> rfl
    rw [pin]
    simp (disch := omega) only [index,if_neg,if_pos]
    omega
  rw [←addr,same k (show 7≤12+i.val by omega) (show 12+i.val<20 by omega),addr]
  exact words i

/-- Cargo for D.3 and F.3. The unknown unused cells of the original bank
are never assigned invented values. Only the cells consumed below are read. -/
def AtBank (P₀ : Plan d G3SetupTape.a) (x : Vec (base d))
    (b : D3MomentRecordTape.Configured.Bank) : Prop :=
  x (source P₀ ⟨20,lt_of_lt_of_le (by decide : 20<26) (Nat.le_add_right _ _)⟩)=Stack.encode b.c0 ∧
  ∀ i : Fin 8, x (localAt (Successor.capacity (space P₀)) (resultPort i)) =
    Stack.encode (b.setup ⟨8+i.val,Nat.add_lt_add_left i.isLt 8⟩)

theorem Frames.inputs {b : D3MomentRecordTape.Configured.Bank}
    (words : Frames P₀ p n σ x) (raw : AtBank P₀ x b)
    (len : x (source P₀ ⟨20,lt_of_lt_of_le (by decide : 20<26) (Nat.le_add_right _ _)⟩)=Stack.encode (frame n.bits.reverse)) :
    D3MomentRecordTape.Configured.Inputs b p n ∧
    b.setup 11 = frame (binary (DecodePrecisionSchedule.coefficientBits n)) ∧
    b.setup 12 = F3CoefficientRun.Supply.accFrame p n := by
  have read (i : Fin 8) :=
    Stack.encode_injective ((raw.2 i).symm.trans (words i))
  exact ⟨⟨Stack.encode_injective (raw.1.symm.trans len),read 5,read 6,read 7⟩,read 3,read 4⟩


/-- Slots 0..7 of the logical setup may be fixed by the earlier writer.
On the numerical slots this bank is read from the current row. -/
theorem Frames.bank (words : Frames P₀ p n σ x)
    (len : x (source P₀ ⟨20,by omega⟩)=Stack.encode (frame n.bits.reverse))
    (other : Fin 16 → F3CoefficientRun.Inlet.Tape) :
    ∃ b, AtBank P₀ x b ∧ (∀ i : Fin 16, i.val<8 → b.setup i=other i) ∧
      D3MomentRecordTape.Configured.Inputs b p n ∧
      b.setup 11 = frame (binary (DecodePrecisionSchedule.coefficientBits n)) ∧
      b.setup 12 = F3CoefficientRun.Supply.accFrame p n := by
  let u : Fin 16 → F3CoefficientRun.Inlet.Tape := fun i =>
    if h : 8 ≤ i.val then G3SetupTape.fields p n σ ⟨i.val-8,by omega⟩ else other i
  let b : D3MomentRecordTape.Configured.Bank := ⟨frame n.bits.reverse,u⟩
  have raw : AtBank P₀ x b := by
    refine ⟨len,?_⟩
    intro i
    change x _ = Stack.encode (u ⟨8+i.val,by omega⟩)
    simp only [u,dif_pos (Nat.le_add_right 8 i.val),Nat.add_sub_cancel_left]
    exact words i
  refine ⟨b,raw,?_,words.inputs raw len⟩
  intro i hi
  exact dif_neg (not_le.mpr hi)

theorem AtBank.next {b : D3MomentRecordTape.Configured.Bank} (raw : AtBank P₀ x b)
    (words : Frames P₀ p n σ x) (same : SameG3 P₀ x y)
    (len : y (source P₀ ⟨20,lt_of_lt_of_le (by decide : 20<26) (Nat.le_add_right _ _)⟩)=x (source P₀ ⟨20,lt_of_lt_of_le (by decide : 20<26) (Nat.le_add_right _ _)⟩)) :
    AtBank P₀ y b :=
  ⟨len.trans raw.1,fun i => ((words.across same) i).trans ((words i).symm.trans (raw.2 i))⟩

theorem Frames.on_bank {m : ℕ} {eps K : ℚ} (L : BosRead.Layout p) (heps : 0 < eps)
    (hK : BosBounds.GainBudget eps K) {b : D3MomentRecordTape.Configured.Bank}
    (words : Frames P₀ p (m+1) σ x) (raw : AtBank P₀ x b)
    {j : Idx P₀} {acc : ℝ} {stack : List (Fin 4)} (r : Fin (m+1))
    (tapes : Tapes j p σ (m+1) r.val acc stack x) (q : F3CoefficientRun.Inlet.Tape)
    (lane : x (source P₀ (roundSlot P₀))=Stack.encode q) :
    F3CoefficientRun.Resident.Result p eps K m r b q := by
  obtain ⟨inp,w,k⟩ := words.inputs raw tapes.length
  exact F3CoefficientRun.Resident.on_bank L heps hK inp w k r q
    (lane.symm.trans tapes.request.counter)

end Data

open C7DeployedLayout (Fits)
open Relaxation.PrivatePC (Window)
open Relaxation
variable {p r₀ s₀ h₀ : ℕ} (R : ReadySlots.Layout p) (fit : Fits d R.base.base)
    (eps K : ℚ) (ts : List (Group p h₀)) (M : C7R9Network.Program d r₀ s₀)
    {g s : ℕ} (stop : Fin a) (core : List (Group a g)) (leaf : Group (base d) s)
    {m f : ℕ} (slot : Fin m ↪ Fin (base d)) (arithmetic : List (Group m f)) (done initial : Fin m)
    (j : Idx P) {g₁ g₂ : ℕ} (setup₀ : List (Group (base d) g₁))
    (coefficient₀ : List (Group (base d) g₂)) (l : F3CoefficientRun.Install.Bank (base d))

local notation "G₀" => (ts.length+G2DeployedParameters.groups M)
local notation "front₁" => Q.frontRows₀ j setup₀ (Q.coefficientRows coefficient₀ l)
local notation "old₁" => Q.ordinary slot arithmetic done initial front₁ j

/-- The row supplied to RESET and to the arithmetic continuation is
the actual M.next output. No second CALL row is introduced. -/
theorem same_call
    (inst : Q.Installed size M stop core old₁ (Q.attachGate size p)
      (Q.firstGate p G₀ eps K) (Q.secondGate p G₀ eps K) (PrivatePC.finish R fit Q.cell) leaf)
    (init : Q.Available size x) (go : x (phase P 6)=1) (hi : x Q.latch=1)
    (off : x (phase P 3)=0) (low : x (phase P 4)=0) (idle : x (phase P 5)=0) :
    SameG3 P x (Groups.run M.next x) := by
  rw [Q.front_next size R fit eps K ts M stop core leaf slot arithmetic
    done initial front₁ j inst init off low idle
    (Q.transfer_path size j setup₀ coefficient₀ l init go hi)]
  exact Q.same_transfer size l init

/-- Compose the actual CALL output and the last preservation clause
of next_moment. The eight records are inherited by the same endpoint
which already carries the new tally and partial sum. -/
theorem Frames.round {P₀ : Plan d G3SetupTape.a} (M₀ : C7R9Network.Program d r₀ s₀)
    {p n σ : ℕ} (words : Frames P₀ p n σ x)
    (call : SameG3 P₀ x (Groups.run M₀.next x))
    (back : ∀ i : Idx P₀, 7 ≤ i.val → i.val<20 →
      y (source P₀ i)=Groups.run M₀.next x (source P₀ i)) :
    Frames P₀ p n σ y := words.across (call.trans back)

end
end Coconut.F4UniformMomentRun.Caller.PulseSpace
