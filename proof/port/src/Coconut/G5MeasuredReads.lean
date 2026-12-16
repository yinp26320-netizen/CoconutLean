import Coconut.G5FamilyLoad
import Coconut.G5AfterTable
import Coconut.F4InstalledMoment

/-! # From the measured digital pass and RESET to the same-word clock

The last write bounds the *prefix* of the table clock. The rest is
measured at the first signed exit. The single transfer to CALL is paid
there. Only the subsequent read uses the bound on its position.
-/

namespace Coconut.G5MeasuredReads
open G5FamilyLoad
open G5CompleteLoad NoPERecognition145 NoPERecognition145.Gate NoPERationalRecognition
open NoPEFamily145 G5SharpLoadTime G5FixedPrice G5SingleClock ReferenceLoaderCost
open F1ReturnToNextRequest (magnitudeBits)
open C7R9Tap (base)
open Groups (Group)
set_option maxHeartbeats 1600000
set_option maxRecDepth 14000
set_option quotPrecheck false

/-- The actual padded coefficient, including zero and any high zero bits,
fits the accumulator allowance together with the one advance row. -/
theorem slot_charge {price : Program} {p n f L z : ℕ} (hn : 0<n)
    (paid : Paid price p f L) {bs : List Bool}
    (tape : bs = magnitudeBits (F3CoefficientRun.slots p n) z) :
    bs.length + 1 ≤ G5SharpLoadTime.extra price n := by
  have width (k v : ℕ) : (magnitudeBits k v).length = k := by
    induction k generalizing v with
    | zero => rfl
    | succ k ih => simp [magnitudeBits, ih]
  have hl : 0 < logN n := Nat.clog_pos (by decide : 1 < 2) (by omega : 2 ≤ n+2)
  have hx := Nat.mul_pos (by omega : 0<n+2) hl
  have hr : 4*widthFactor p + 6 ≤ price.rate := by
    have rate := ratio_rate paid
    unfold F4ReciprocalTape.rate workFactor ratioFactor widthFactor at rate
    unfold widthFactor
    omega
  have ha := (precision_widths p n hn).2.1
  have hc := (precision_widths p n hn).2.2.1
  rw [tape, width]
  unfold F3CoefficientRun.slots F3CoefficientRun.ellOf
  calc
    _ ≤ (4*widthFactor p+6)*((n+2)*logN n) := by rw [Nat.add_mul, Nat.mul_assoc]; omega
    _ ≤ price.rate*((n+2)*logN n) := Nat.mul_le_mul_right _ hr
    _ ≤ price.rate*((n+2)^6*logN n) := Nat.mul_le_mul_left _
      (Nat.mul_le_mul_right _ (Nat.le_self_pow (by decide : 6 ≠ 0) _))
    _ = G5SharpLoadTime.extra price n := by unfold G5SharpLoadTime.extra scan; ring

variable (s : Spec) (eps : ℚ) (he : 0 < eps) (S : Source)
variable {r : ℕ} (old : List (Group (base (d s.J)) r))
variable (a : Bool) (tail : Word)
local notation "dp" => (s.design eps he)
local notation "net" => (s.next eps he S old)
local notation "X₀" => ((dp).table S (net))
local notation "word" => (a::tail)
local notation "N" => (tail.length+1)
local notation "rate₁" => (X₀).schedule
local notation "p₁" => (X₀).p
local notation "seen" => Arrival (s.layout eps he S) (s.fit eps he S) eps he
  (X₀).fs (X₀).ts (X₀).pr (X₀).room (List.get word) (saved s.J) rate₁

/-- Consume the RESET index of the measured front. Transfer is included in
the cost to CALL. Only the physical return needs the bound at CAPTURE. -/
theorem local_of_reset {scale t : ℕ} {nodes : Fin (a::tail).length → ℤ}
    {num bits : Fin (a::tail).length → ℕ}
    (len : (net).length = max 10 (dp).z.after)
    (run : ∀ (i : Fin N) j, Prefix (X₀) word t j → live s eps he S old a tail i.val j →
      ∃ (c : MomentTiming) (reset : ℕ), Front rate₁ p₁ scale nodes num bits i c ∧
        j+preWait scale nodes c=reset ∧ c.roundCounter=0 ∧
        (N+2+(reset+(waitCount p₁ N+1)) ≤ LoaderPrefixBudget.positionBudget (N+2) (rate₁).sigma →
          ∃ bs, seen (t+2) reset (waitCount p₁ N) i.val bs)) :
    LocalReads s eps he S old a tail scale nodes num bits t := by
  intro i j prior row
  obtain ⟨c,reset,front,index,noCounter,back⟩ := run i j prior row
  subst reset
  refine ⟨c,front,?_⟩
  intro cap bound
  obtain ⟨bs,arrived⟩ := back bound
  refine ⟨bs,?_,arrived⟩
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,tape⟩ := arrived
  rw [noCounter,Nat.add_zero]
  exact slot_charge (Nat.succ_pos _) ((dp).paid S net len).1 tape

open F3CoefficientRun
open F4UniformMomentRun.Caller.PulseSpace
open GeneratedLoaderMomentRecords (records)
open G2DeployedParameters (gain gain_pos)
open G2CaptureResidual (bits)
open DecodePrecisionSchedule (queryBits)
open ExecutedPrice.RealClock
open ComputedMomentAccumulator

/-- Costs at the common signed cut. The table clock starts after loading
the input and running the node pass. The duration d₀ includes the load. Its domain stops at the last write.
The length of the actual walk excludes only the initial load. -/
def Charges (p σ : ℕ) (ε K : ℚ) {m : ℕ} (row : Fin (m+1))
    (A j len u b k : ℕ) : Prop :=
  let n := m+1
  let R := records p ε K m
  let jCut := j+1+len
  ∃ (ts : List ℕ) (d₀ i time raw l : ℕ) (τ w : ℕ → ℕ),
    Resident.Segment p ε K n (Published.bank p n σ) (ReadDepth.tally row.val) ts ∧
    d₀ ≤ 36*(1+ts.sum) ∧
    τ 0=j+d₀ ∧ Marks τ (1+i) A ∧
    τ (1+i) ≤ jCut ∧ jCut ≤ τ (1+i)+A*l ∧
    elapsed (tableWrites R.nodeBits (Array.ofFn R.nodes) w)=i ∧
    (∀ unit : ℕ, 512*(Supply.envelope p n (R.nodeBits+1)+1)^2 ≤ unit →
      i+(time+padTicks (slots p n) raw) ≤ macros R row * unit) ∧
    l+u<time+padTicks (slots p n) raw ∧
    b ≤ 12*(row.val+(3+Nat.clog 2 n)+queryBits p n+1)^2 ∧
    k+2 ≤ rootTerms p n*(rootBits p n+1)*(20*(n+2))

/-- The two setup rows here are ISSUE and SAVE. The one row between
the latched output and those rows is the transfer, not a second CALL. -/
def resetAt (j len u b k : ℕ) := j+1+len+u+1+2+b+1+k+1

theorem front_of_charges {p m G F A a j len u b k : ℕ}
    {ε K : ℚ} {P : Program} {h : Family} {row : Fin (m+1)}
    (he : 0<ε) (hk : 0<K) (hp : 0<p)
    (paid : Paid P p F (allowance h p G))
    (stepCap : max A 36 ≤ 2^(a*bits p G))
    (room : max (ExecutedPrice.reserve ε K a) (a+9) ≤ h.b)
    (charge : Charges p P.sigma ε K row A j len u b k) :
    let R := records p ε K m
    ∃ c, G5SingleClock.Front P p R.nodeBits R.nodes R.weightNumerators R.weightBits row c ∧
      j+preWait R.nodeBits R.nodes c = resetAt j len u b k ∧ c.roundCounter=0 := by
  obtain ⟨ts,d₀,i,time,raw,l,τ,w,seg,fee,cut,marks,lo,hi,ticks,native,tailBound,wordBound,pulses⟩ :=
    charge
  -- The post-capture fields of this prefix are not charged here.
  -- feedback_of_settle fills them using the actual returned vector.
  let blank : MomentTiming := ⟨0,0,0,fun _ => 0,0,0,0,0,0,0⟩
  have actual := AfterTable.from_packed (t:=time) (raw:=raw) (b:=b) (k:=k)
    (u:=u) (l:=l) (jCut:=j+1+len) (j₀:=j) (d:=d₀) (i:=i)
    row blank w seg he hk hp paid stepCap room cut fee marks lo hi
    ticks native tailBound wordBound pulses
  exact ⟨_,actual.1,actual.2.1,actual.2.2.2.2.2.1⟩

local notation "K₀" => (gain eps : ℚ)
local notation "wait₁" => waitCount p₁ N

/-- The caller reports one measured pass for each reachable input row.
It has the prefix clock before it is asked for the physical delivery. -/
def Measured (A t : ℕ) : Prop :=
  ∀ (row : Fin N) j, Prefix (X₀) word t j → live s eps he S old a tail row.val j →
    ∃ len u b k, Charges p₁ (rate₁).sigma eps K₀ row A j len u b k ∧
      (let reset := resetAt j len u b k
       N+2+(reset+(wait₁+1)) ≤ LoaderPrefixBudget.positionBudget (N+2) (rate₁).sigma →
         ∃ bs, seen (t+2) reset wait₁ row.val bs)

open F4UniformMomentRun
open Caller.PulseSpace (Frames Tapes RatioWords)
open F1ReturnToNextRequest (coefficientInteger)

/-- Project the actual call state and the delayed read of Mounted.to_return.
The coefficient and its sign refer to this row of the generated records. -/
theorem of_return {t reset row : ℕ} {acc : ℝ}
    {call : Vec (base (d s.J))} {buf : Vec p₁} {neg : Bool}
    (before : G2WaitCommit.Before (X₀).ts (X₀).room (X₀).fit (X₀).pr eps K₀ he
      (X₀).fs 0 (List.get word) reset)
    (frames : Frames (P s.J) p₁ N (rate₁).sigma call)
    (tapes : Tapes (saved s.J) p₁ (rate₁).sigma N row acc [] call)
    (ratio : RatioWords (P s.J) p₁ (rate₁).sigma N
      (magnitudeBits (slots p₁ N) (coefficientInteger (records p₁ eps K₀ tail.length) row).natAbs)
      neg acc call)
    (part : Bus.PartialSum p₁ eps K₀ (List.get word) row acc)
    (sign : neg = decide (coefficientInteger (records p₁ eps K₀ tail.length) row < 0))
    (read : N+2+(reset+(wait₁+1)) ≤ Bus.horizon (rate₁).sigma N →
      Caller.Delivered (P s.J) (s.layout eps he S) (s.fit eps he S) eps K₀ he
        (X₀).fs (X₀).ts (X₀).pr (X₀).room 0 (List.get word) (t+2)
        reset wait₁ row (rate₁).sigma buf call 3 []) :
    N+2+(reset+(wait₁+1)) ≤ LoaderPrefixBudget.positionBudget (N+2) (rate₁).sigma →
      ∃ bs, seen (t+2) reset wait₁ row bs :=
  fun pos => ⟨_,call,buf,acc,neg,before,frames,tapes,ratio,read pos,part,sign,rfl⟩

/-- Supply exactly the final argument of G5FamilyLoad.from_pins. The source
family owns the single application of that theorem and the installed pins. -/
theorem measured_reads {D e A : ℕ}
    (lower : s.Lower eps he S old D e)
    (stepCap : max A 36 ≤ 2^(s.cost*bits p₁ (dp).G))
    (calls : ∀ a tail t b c v z, (X₀).Release (a::tail) t b c v z →
      Measured s eps he S old a tail A t) :
    ∀ a tail t b c v z, (X₀).Release (a::tail) t b c v z →
      ∃ scale nodes num bits, LocalReads s eps he S old a tail scale nodes num bits t := by
  have len := (s.assembled eps he S old lower).1
  have paid := ((dp).paid S net len).1
  have hk : 0 < K₀ := Nat.cast_pos.mpr (gain_pos eps he)
  intro a tail t b c v z rel
  let R := records p₁ eps K₀ tail.length
  refine ⟨R.nodeBits,R.nodes,R.weightNumerators,R.weightBits,
    local_of_reset s eps he S old a tail len ?_⟩
  intro row j prior active
  obtain ⟨n,u,convert,pulse,charge,back⟩ := calls a tail t b c v z rel row j prior active
  obtain ⟨cost,front,atReset,zero⟩ :=
    front_of_charges (h:=(dp).costs) (G:=(dp).G) (a:=s.cost) (A:=A)
      he hk (X₀).install.hp paid stepCap (s.cut_price eps he) charge
  exact ⟨cost,resetAt j n u convert pulse,front,atReset,zero,back⟩

end Coconut.G5MeasuredReads
