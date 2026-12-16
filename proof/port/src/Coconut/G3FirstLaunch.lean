import Coconut.G3RatioInstall
import Coconut.F4UniformCycle

namespace Coconut.F4UniformMomentRun.Caller.PulseSpace
noncomputable section
open C7R9Tap (base)
open C7R9ReadyLayout (fixedSlot control)
open C7SameNetworkBoot (readerWidth)
open Successor (B C tag ready lane)
open Relaxation
open C7R9Network (Live HighRow)
open G2DeployedParameters (LowIdle)
open C7DeployedLayout (Fits callerAt)
open Successor (physical exitCell)
open Groups (Group)
open ScaleBounds (Bounded)
open G3SetupTape (resultPort)
open G5DeployedSetup (localAt)
open G2WaitCommit (fullRows frontRows Before Passive)
open G2ExitCarrierBound (Legal)
open Bus.Wide (project place)
open F4ReciprocalBitStream (frame)
open EncodedConstantParser (bitStack)
open ConstantParserPrefixCost (binary)

set_option maxRecDepth 12000
set_option maxHeartbeats 1800000
set_option quotPrecheck false
/-! The first ratio activation on the actual ordinary branch.
The copy latch is already high. The free cells begin immediately after
the unary countdown destination. No coefficient-program cell is used. -/

local notation "ra" => G3SetupTape.Ratio.a

section Addresses

/-- Read exactly the eight published signed frames at offsets 8 through 15. -/
def launchSources {d a : ℕ} (P : Plan d a) : Fin 8 ↪ Fin (base d) where
  toFun j := ⟨B+2+(8+j.val), by
    have := P.lo
    have := P.high
    have hi := P.separate
    unfold C at hi
    unfold base
    omega⟩
  inj' _ _ h := Fin.ext (Nat.add_left_cancel (Nat.add_left_cancel (congrArg Fin.val h)))

variable {d a : ℕ} {P : Plan d a} (Q : PulseSpace P)

/-- Half-open private bank followed by arm and delayed stop.
The remaining three controls belong to the caller. -/
def launchControl (c r : ℕ) (j : Fin 5) :=
  if j.val < 2 then c+31+r+j.val else if j.val = 2 then c+2 else c+8+j.val

theorem launchControl_cases (c r : ℕ) (j : Fin 5) :
    (c+31+r ≤ launchControl c r j ∧ launchControl c r j < c+31+r+2) ∨
    launchControl c r j = c+2 ∨ launchControl c r j = c+11 ∨
      launchControl c r j = c+12 := by
  unfold launchControl
  split_ifs <;> omega

theorem launchControl_injective (c r : ℕ) : Function.Injective (launchControl c r) := by
  intro i j eq
  apply Fin.ext
  unfold launchControl at eq
  split_ifs at eq <;> omega


/-- The reserved F.3 slice includes the two latches and one spare.
The first register and all following scratch cells are kept free. -/
theorem front_gap {D : ℕ} (h : Q.E = F3CoefficientRun.FrontSpace.E (C a) D ra) :
    C a+31+ra+2 ≤ Q.E := by
  rw [h]
  unfold F3CoefficientRun.FrontSpace.E F3CoefficientRun.FrontSpace.J
    F3CoefficientRun.FrontSpace.R
  omega

def launchBank (gap : C a+31+ra+2 ≤ Q.E) : Fin ra ↪ Fin (base d) where
  toFun j := ⟨C a+31+j.val, by have := Q.fit; have := Q.high; unfold base; omega⟩
  inj' _ _ h := Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))

def launchPins (gap : C a+31+ra+2 ≤ Q.E) : Fin 5 ↪ Fin (base d) where
  toFun j := ⟨launchControl (C a) ra j, by
    have := Q.fit
    have := Q.high
    have b := launchControl_cases (C a) ra j
    unfold base
    omega⟩
  inj' _ _ h := launchControl_injective _ _ (congrArg Fin.val h)

variable (gap : C a+31+ra+2 ≤ Q.E)

local notation "bk" => Q.launchBank gap
local notation "ct" => Q.launchPins gap

theorem launch_outside {i : Fin (base d)}
    (h : i.val < C a+2 ∨ (C a+2 < i.val ∧ i.val < C a+11) ∨
      (C a+12 < i.val ∧ i.val < C a+31) ∨ Q.E ≤ i.val) :
    G3RatioInstall.Outside bk ct i := by
  constructor
  · rintro ⟨j,hj⟩
    have e : C a+31+j.val=i.val := congrArg Fin.val hj
    omega
  · rintro ⟨j,hj⟩
    have e : launchControl (C a) ra j=i.val := congrArg Fin.val hj
    have k := launchControl_cases (C a) ra j
    omega

def launchLayout : G3RatioInstall.Layout (base d) where
  one := fixedSlot d 0
  source := launchSources P
  bank := bk
  ctl := ct
  split j := by
    rintro ⟨i,h⟩
    have e : C a+31+i.val=launchControl (C a) ra j := congrArg Fin.val h
    have k := launchControl_cases (C a) ra j
    omega
  unit := Q.launch_outside gap (.inl (show 0 < C a+2 by omega))
  keep j := Q.launch_outside gap (.inl (show B+2+(8+j.val) < C a+2 by
    have := P.lo; unfold C; omega))
  distinct j := by
    intro h
    have e : 0 = B+2+(8+j.val) := congrArg Fin.val h
    omega

local notation "L₀" => Q.launchLayout gap
variable (size : Q.w=28)

theorem launch_shield {i : Fin (base d)} (h : Q.shield i) :
    G3RatioInstall.Outside (L₀).bank (L₀).ctl i := by
  apply Q.launch_outside gap
  have h₀ := Q.high
  have h₁ := Q.fit
  have h₂ : 206 ≤ B := by unfold B; omega
  have h₃ : B+2 ≤ C a := Nat.le_add_right _ _
  rcases h with h|h|h|rfl|rfl|h|h
  · omega
  · omega
  · omega
  · right; left; change C a+2 < C a+2+2 ∧ C a+2+2 < C a+11; omega
  · right; left; change C a+2 < C a+2+7 ∧ C a+2+7 < C a+11; omega
  · omega
  · omega

theorem launch_guard {i : Fin (base d)} (h : Q.guard₀ size i) :
    ¬ ∃ j, (L₀).bank j = i := by
  rcases h with ((((h|h|h)|h)|h)|h)
  · exact (Q.launch_shield gap (Q.shielded size h)).1
  all_goals
    subst i
    rintro ⟨j,e⟩
    have v := congrArg Fin.val e
    have be : ((L₀).bank j).val = C a+31+j.val := rfl
    rw [be] at v
    simp only [phase] at v
    norm_num at v; omega

variable {x : Vec (base d)}

theorem launch_cold (cold : ∀ i : Fin (base d), C a+2 ≤ i.val → x i=0) :
    G3RatioInstall.Cleared L₀ x := by
  refine ⟨fun i => cold _ ?_,fun i => cold _ ?_⟩
  · change C a+2 ≤ C a+31+i.val
    omega
  · change C a+2 ≤ launchControl (C a) ra i
    have := launchControl_cases (C a) ra i
    omega

end Addresses

section Activation

variable {d a : ℕ} {P : Plan d a} (Q : PulseSpace P)
  (gap : C a+31+ra+2 ≤ Q.E) (size : Q.w=28)
  {x : Vec (base d)}
local notation "L₀" => Q.launchLayout gap
local notation "steps" => G3RatioInstall.rows (L₀)
local notation "pc" => phase P
local notation "len₀" => source P ⟨20,lt_of_lt_of_le (by decide : 20<26) (Nat.le_add_right _ _)⟩

/-- The eight inputs stay in the same physical slots. Only two output
stacks, the start bit of the coefficient phase and the tally change. -/
def launchSaved (a i : ℕ) : Prop :=
  i ≠ C a+8 ∧ i ≠ C a+11 ∧ i ≠ C a+12 ∧ i ≠ C a+30

theorem phase_out (i : Fin 8) (hi : i ≠ 0) :
    G3RatioInstall.Outside (L₀).bank (L₀).ctl (pc i) := by
  apply Q.launch_outside gap
  right
  left
  change C a+2 < C a+2+i.val ∧ C a+2+i.val < C a+11
  have hn : i.val ≠ 0 := fun e => hi (Fin.ext e)
  omega

theorem launch_done {y : Vec (base d)} {u v : ℝ}
    (img : G3RatioInstall.Image (L₀) x y 0 ![0,0,1,u,v])
    (cold : ∀ i : Fin (base d), C a+2 ≤ i.val → x i=0)
    (i : Fin (base d)) (h : i.val ≠ C a+2) (hu : i.val ≠ C a+11)
    (hv : i.val ≠ C a+12) : y i=x i := by
  by_cases b : ∃ j, (L₀).bank j=i
  · obtain ⟨j,rfl⟩ := b
    have hj := congrFun img.local_eq j
    exact hj.trans (cold _ (show C a+2 ≤ C a+31+j.val by omega)).symm
  by_cases c : ∃ j, (L₀).ctl j=i
  · obtain ⟨j,rfl⟩ := c
    rw [cold _ (by
      change C a+2 ≤ launchControl (C a) ra j
      have := launchControl_cases (C a) ra j
      omega)]
    fin_cases j
    · exact img.ports 0
    · exact img.ports 1
    · exact False.elim (h rfl)
    · exact False.elim (hu rfl)
    · exact False.elim (hv rfl)
  exact img.held i ⟨b,c⟩

variable {p n r₀ s₀ k₀ h₀ : ℕ} (R : ReadySlots.Layout p) (fit : Fits d R.base.base)
    (eps K : ℚ) (he : 0<eps) (fs : List (List Bool)) (ts : List (Group p h₀))
    (M : C7R9Network.Program d r₀ s₀) (res : G2WaitCommit.Room d k₀ R.base.base)
    (seed : Phys p) (word : Fin n → Bool)
    {g s : ℕ} (stop : Fin a) (core : List (Group a g)) (leaf : Group (base d) s)
    {m f b : ℕ} (slot : Fin m ↪ Fin (base d))
    (arithmetic : List (Group m f)) (done initial : Fin m)
    (j : Idx P) (coefficient : List (Group (base d) b))
    (silent : Passive res ts) (high : HighRow M) (hk : BosBounds.GainBudget eps K)
local notation "here" => Location R fit eps K he fs (fullRows ts fit M res) seed word
local notation "pre" => Before ts res fit M eps K he fs seed word
local notation "legal" => Legal R.base.base (frontRows ts fit M res)
    (G2WaitCommit.commit h₀ fit M res) eps K he fs seed word 5
local notation "G₀" => (ts.length+G2DeployedParameters.groups M)
local notation "front₁" => Q.frontRows₀ j steps coefficient
local notation "ordinary₁" => Q.ordinary slot arithmetic done initial front₁ j
local notation "installed₁" => Q.Installed size M stop core ordinary₁
    (Q.attachGate size p) (Q.firstGate p G₀ eps K) (Q.secondGate p G₀ eps K)
    (PrivatePC.finish R fit Q.cell) leaf

include silent high hk

/-- Replay every invocation of the six groups on the selected branch.
In particular the last done bit is not visible to any earlier selector. -/
theorem first_ratio_path (inst : installed₁) (init : Q.Available size x)
    (cold : ∀ i : Fin (base d), C a+2 ≤ i.val → x i=0)
    {l r : ℕ} (loc : here l x) (prev : pre l)
    (quiet : ∀ i<r, G3RatioInstall.Quiet (L₀) (G3RatioInstall.run (L₀) x i) ∧
      G3RatioInstall.run (L₀) x i ((L₀).ctl 2)=0)
    (held : ∀ i≤r, Bounded 1 (G3RatioInstall.run (L₀) x i) ∧
      ∀ v, G3RatioInstall.Outside (L₀).bank (L₀).ctl v →
        G3RatioInstall.run (L₀) x i v=x v) :
    let y := G3RatioInstall.run (L₀) x
    (∀ i≤r, here (l+i) (y i) ∧ pre (l+i) ∧ Q.Available size (y i)) ∧
    ∀ i, l ≤ i → i < l+r → legal i := by
  intro y
  have ok (i) (hi : i ≤ r) : Q.Available size (y i) :=
    Q.available_after size init (held i hi).1
      (fun v hv => (held i hi).2 v (Q.launch_shield gap hv))
  have advance₁ (i) (hi : i < r) (at₀ : here (l+i) (y i)) (pr : pre (l+i)) :
      legal (l+i) ∧ here (l+i+1) (y (i+1)) ∧ pre (l+i+1) := by
    have low (k : Fin 8) (hk₀ : k≠0) : y i (pc k)=0 :=
      ((held i hi.le).2 _ (Q.phase_out gap k hk₀)).trans
        (cold _ (Nat.le_add_right (C a+2) k.val))
    have guard : Protected (Q.guard₀ size) steps (y i) (y (i+1)) :=
      ⟨fun v hv k h => ((quiet i hi).1 v (Q.launch_guard gap size hv) k h).2,rfl⟩
    have path := Q.setup_path size j steps coefficient guard (ok i hi.le)
      (low 6 (by decide)) (quiet i hi).2
    have act : Groups.run M.next (y i) = y (i+1) :=
      Q.front_next size R fit eps K ts M stop core leaf slot arithmetic done initial
        front₁ j inst (ok i hi.le) (low 3 (by decide)) (low 4 (by decide))
        (low 5 (by decide)) path
    have before := (ok i hi.le).ready
    have after := (ok (i+1) hi).ready
    have frame₁ := idle_frame R fit after.live after.route.one
    have dark := after.dark
    rw [← act] at frame₁ dark
    have out := actual_action R fit eps K he fs ts M res seed word silent high hk.1
      at₀ pr before.route.one before.live before.low before.dark frame₁ dark
    rw [act] at out
    exact out
  have reach (i) (hi : i ≤ r) : here (l+i) (y i) ∧ pre (l+i) := by
    induction i with
    | zero => exact ⟨loc,prev⟩
    | succ k ih =>
      have v := ih (Nat.le_of_succ_le hi)
      exact (advance₁ k hi v.1 v.2).2
  refine ⟨fun i h => ⟨(reach i h).1,(reach i h).2,ok i h⟩,?_⟩
  intro i lo hi
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le lo
  have h := Nat.lt_of_add_lt_add_left hi
  exact (advance₁ k h (reach k h.le).1 (reach k h.le).2).1

open G5SharpLoadTime (ratioBits ratioRounds)

local notation "ub" => source P ⟨22,lt_of_lt_of_le (by decide : 22<26) (Nat.le_add_right _ _)⟩
local notation "lb" => source P ⟨23,lt_of_lt_of_le (by decide : 23<26) (Nat.le_add_right _ _)⟩
local notation "round₀" => source P ⟨21,lt_of_lt_of_le (by decide : 21<26) (Nat.le_add_right _ _)⟩
local notation "acc₀" => source P ⟨6,lt_of_lt_of_le (by decide : 6<26) (Nat.le_add_right _ _)⟩
local notation "ret₀" => source P ⟨1,lt_of_lt_of_le (by decide : 1<26) (Nat.le_add_right _ _)⟩

omit silent high hk in
private theorem launch_values {y : Vec (base d)} {u v : ℝ}
    (img : G3RatioInstall.Image (L₀) x y 0 ![0,0,1,u,v]) :
    y (pc 0) = 1 ∧ y ub = u ∧ y lb = v :=
  ⟨img.ports 2,img.ports 3,img.ports 4⟩

omit silent high hk in
private theorem ratio_codes (p σ n : ℕ) :
    let b := G3SetupTape.output p n σ 1
    let t := G3SetupTape.output p n σ 2
    bitStack (binary (F4ClippedRatio.workBits n b t)) = bitStack (binary (ratioBits p σ n)) ∧
    bitStack (binary (F4ClippedRatio.rounds b t)) = bitStack (binary (ratioRounds p σ n)) := by
  intro b t
  have hb : b = G5SharpLoadTime.anchor p σ n := rfl
  have ht : t = DecodePrecisionSchedule.queryBits p n := rfl
  unfold ratioBits ratioRounds
  exact ⟨congrArg₂ (fun i j => bitStack (binary (F4ClippedRatio.workBits n i j))) hb ht,
    congrArg₂ (fun i j => bitStack (binary (F4ClippedRatio.rounds i j))) hb ht⟩

/-- Output contract at the first live coefficient row. Both indices
belong to the same run. The first two copy steps precede l. -/
def FirstEntryAt (x : Vec (base d)) (p₀ σ l r : ℕ) : Prop :=
  ∃ t y,
    0 < r ∧ r ≤ G3SetupTape.Ratio.ticks p₀ n σ ∧ t+1 ≤ 5*(n+1) ∧
    let m₀ := l+(r+2)
    let z := G3RatioInstall.run (L₀) x (r+2)
    here m₀ z ∧ pre m₀ ∧ Q.Available size z ∧
    z (pc 0)=1 ∧ z (source P j)=0 ∧ z (pc 6)=0 ∧ z (pc 3)=0 ∧ z (pc 4)=0 ∧ z (pc 5)=0 ∧
    z ub=bitStack (binary (ratioBits p₀ σ n)) ∧
    z lb=bitStack (binary (ratioRounds p₀ σ n)) ∧
    (∀ i : Fin (base d), C a+31 ≤ i.val → z i=0) ∧
    (∀ i : Fin (base d), i.val ≠ C a+2 → i.val ≠ C a+11 → i.val ≠ C a+12 → z i=x i) ∧
    here (m₀+t+1) y ∧ pre (m₀+t+1) ∧
    (∀ i, l ≤ i → i < m₀+t+1 → legal i) ∧
    Q.Available size y ∧ y (pc 6)=1 ∧ y (pc 0)=0 ∧
    y (pc 3)=0 ∧ y (pc 4)=0 ∧ y (pc 5)=0 ∧ y (pc 7)=0 ∧
    y (source P j)=Bus.tally n ∧ y round₀=0 ∧ y acc₀=0 ∧ y ret₀=x ret₀ ∧
    y ub=bitStack (binary (ratioBits p₀ σ n)) ∧
    y lb=bitStack (binary (ratioRounds p₀ σ n)) ∧
    y len₀=Stack.encode (frame n.bits.reverse) ∧
    (∀ i, y ((L₀).source i)=Stack.encode (G3SetupTape.fields p₀ n σ i)) ∧
    (∀ i : Fin (base d), C a+31 ≤ i.val → y i=0) ∧
    ∀ i : Fin (base d), launchSaved a i.val → y i=x i

/-- The first stop is measured on the three actual source cells. -/
def LaunchStop (x : Vec (base d)) (r : ℕ) : Prop :=
  let z := G3SetupTape.Ratio.trace (G3RatioInstall.inputs (L₀) x)
  (∀ i < r, z i G3SetupTape.Ratio.stopPort = 0) ∧ z r G3SetupTape.Ratio.stopPort = 1

def FirstEntry (x : Vec (base d)) (p₀ σ l : ℕ) : Prop :=
  ∃ r, Q.LaunchStop gap x r ∧
    Q.FirstEntryAt gap size R fit eps K he fs ts M res seed word j x p₀ σ l r

omit silent high hk in
theorem first_entry_at {p₀ σ l r : ℕ}
    (h : Q.FirstEntry gap size R fit eps K he fs ts M res seed word j x p₀ σ l)
    (stop₀ : Q.LaunchStop gap x r) :
    Q.FirstEntryAt gap size R fit eps K he fs ts M res seed word j x p₀ σ l r := by
  obtain ⟨s,⟨early,hit⟩,result⟩ := h
  rcases lt_trichotomy s r with lt | eq | gt
  · exact False.elim (zero_ne_one ((stop₀.1 s lt).symm.trans hit))
  · exact eq ▸ result
  · exact False.elim (zero_ne_one ((early r gt).symm.trans stop₀.2))

theorem first_entry (inst : installed₁)
    (hj : j.val=26) (hz : P.Z=C a+30)
    {p₀ σ l : ℕ} (hp : 0<p₀) (hn : 0<n)
    (init : Q.Available size x) (cold : ∀ i : Fin (base d), C a+2 ≤ i.val → x i=0)
    (len : x len₀=Stack.encode (frame n.bits.reverse)) (acc : x acc₀=0)
    (read : ∀ i, x ((L₀).source i)=Stack.encode (G3SetupTape.fields p₀ n σ i))
    (loc : here l x) (prev : pre l) :
    Q.FirstEntry gap size R fit eps K he fs ts M res seed word j x p₀ σ l := by
  obtain ⟨r,pos,preR,stopR,_,quiet,held,out,ticks,_,_⟩ :=
    G3RatioInstall.run_spec (L₀) p₀ n σ hp hn x init.ready.route.box
      init.ready.route.one (Q.launch_cold gap cold) read
  let z := G3RatioInstall.run (L₀) x (r+2)
  obtain ⟨through,legal₁⟩ := Q.first_ratio_path gap size R fit eps K he fs ts M res seed word
    stop core leaf slot arithmetic done initial j coefficient silent high hk inst init cold
    (r:=r+2) loc prev (fun i hi => ⟨(quiet i hi).1,(quiet i hi).2.1⟩) held
  obtain ⟨at₀,pr,avail⟩ := through (r+2) le_rfl
  have stay (i : Fin (base d)) (a₀ : i.val≠C a+2) (a₁ : i.val≠C a+11)
      (a₂ : i.val≠C a+12) : z i=x i := Q.launch_done gap out cold i a₀ a₁ a₂
  have blank (i : Fin (base d)) (hi : C a+13 ≤ i.val) : z i=0 :=
    (stay i (by omega) (by omega) (by omega)).trans (cold i (by omega))
  have reserve : (source P j).val=C a+30 := by
    change index P j.val=C a+30
    rw [hj]
    exact hz
  have off (k : Fin 8) (h : k ≠ 0) : z (pc k)=0 :=
    (out.held _ (Q.phase_out gap k h)).trans (cold _ (Nat.le_add_right _ _))
  have ports := Q.launch_values gap out
  have codes := ratio_codes p₀ σ n
  have go : z (pc 0)=1 := ports.1
  have uz : z ub=bitStack (binary (ratioBits p₀ σ n)) := ports.2.1.trans codes.1
  have vz : z lb=bitStack (binary (ratioRounds p₀ σ n)) := ports.2.2.trans codes.2
  have ln : z len₀=Stack.encode (frame n.bits.reverse) :=
    (stay _ (show C a≠C a+2 by omega) (show C a≠C a+11 by omega)
      (show C a≠C a+12 by omega)).trans len
  obtain ⟨t,y,cost,hit,prior,legal₂,ok,tally,on,zero,_,keep⟩ :=
    Q.countdown size R fit eps K he fs ts M res seed word stop core leaf slot arithmetic
      done initial j steps coefficient silent high hk inst hj.ge hn avail
      (fun i hi => blank i (by omega)) ln go (off 3 (by decide))
      (off 4 (by decide)) (off 5 (by decide)) (off 6 (by decide)) at₀ pr
  have rest (i : Fin (base d)) (nj : i.val≠C a+30) (no : i.val≠C a+8)
      (ng : i.val≠C a+2) : y i=z i := by
    apply keep
    · intro e
      exact nj ((congrArg Fin.val e).trans reserve)
    · intro e
      exact no (congrArg Fin.val e)
    · intro e
      exact ng (congrArg Fin.val e)
  have saved (i : Fin (base d)) (s : launchSaved a i.val) : y i=x i := by
    by_cases h : i.val=C a+2
    · have eq : i=pc 0 := Fin.ext h
      exact (congrArg y eq).trans (zero.trans (cold i h.ge).symm)
    exact (rest i s.2.2.2 s.1 h).trans (stay i h s.2.1 s.2.2.1)
  have low (i : Fin (base d)) (h : i.val < C a+8) : y i=x i :=
    saved i ⟨by omega,by omega,by omega,by omega⟩
  have phaseZero (k : Fin 8) (hk₀ : k.val<6) : y (pc k)=0 :=
    (low _ (show C a+2+k.val < C a+8 by omega)).trans (cold _ (Nat.le_add_right _ _))
  have small : 206 ≤ C a := by unfold C B; omega
  refine ⟨r,⟨preR,stopR⟩,t,y,pos,ticks,cost,at₀,pr,avail,go,blank _ (by omega),off 6 (by decide),
    off 3 (by decide),off 4 (by decide),off 5 (by decide),uz,vz,fun i hi => blank i (by omega),stay,hit,prior,?_,ok,on,zero,phaseZero 3 (by decide),
    phaseZero 4 (by decide),phaseZero 5 (by decide),ok.ready.route.before_end,tally,?_,?_,?_,?_,?_,?_,?_,?_,saved⟩
  · intro i lo hi
    rcases lt_or_ge i (l+(r+2)) with h|h
    · exact legal₁ i lo h
    exact legal₂ i h hi
  · exact (saved round₀ (by change launchSaved a (C a+10); unfold launchSaved; omega)).trans
      (cold _ (show C a+2 ≤ C a+10 by omega))
  · exact (low _ (show 187 < C a+8 by omega)).trans acc
  · exact low _ (show 35 < C a+8 by omega)
  · have u : (ub).val=C a+11 := rfl
    exact (rest ub (by omega) (by omega) (by omega)).trans uz
  · have v : (lb).val=C a+12 := rfl
    exact (rest lb (by omega) (by omega) (by omega)).trans vz
  · exact (low _ (show C a < C a+8 by omega)).trans len
  · intro i
    exact (low _ (show B+2+(8+i.val) < C a+8 by
      have := P.lo; unfold C; omega)).trans (read i)
  · intro i hi
    exact (saved i (by unfold launchSaved;omega)).trans (cold i (by omega))


omit silent high hk in
/-- At the stop measured by the clock, give the exact state required
by the coefficient producer. The delay u includes the final transfer
but excludes the two earlier copy steps and the ratio installation. -/
theorem first_producing {p₀ σ l r : ℕ}
    (h : Q.FirstEntry gap size R fit eps K he fs ts M res seed word j x p₀ σ l)
    (stop₀ : Q.LaunchStop gap x r) (ret : x ret₀=0) :
    ∃ u y, 0<u ∧ u ≤ 5*(n+1) ∧
      let finish := l+(r+2)+u
      here finish y ∧ pre finish ∧ (∀ v, l ≤ v → v < finish → legal v) ∧
      Q.Producing size j p₀ σ n 0 0 [] y ∧ y Q.latch=0 ∧
      y (pc 0)=0 ∧ y (pc 7)=0 ∧
      (∀ i, y ((L₀).source i)=Stack.encode (G3SetupTape.fields p₀ n σ i)) ∧
      (∀ i : Fin (base d), C a+31 ≤ i.val → y i=0) ∧
      ∀ i : Fin (base d), launchSaved a i.val → y i=x i := by
  obtain ⟨t,y,_,_,cost,_,_,_,_,_,_,_,_,_,_,_,_,_,hit,prior,path,avail,go,zero,
    off,low,idle,last,count,round,sum,stack,width,loops,len,fields,free,saved⟩ :=
    Q.first_entry_at gap size R fit eps K he fs ts M res seed word j h stop₀
  have req : RequestInputs P p₀ n 0 (source P) y :=
    ⟨fields 0,fields 2,round⟩
  have cargo : Tapes j p₀ σ n 0 0 [] y :=
    ⟨req,count,len,fields 4,width,loops,sum,stack.trans ret⟩
  exact ⟨t+1,y,Nat.succ_pos _,cost,hit,prior,path,⟨avail,go,off,low,idle,cargo⟩,
    free _ (show C a+31 ≤ Q.E-1 by omega),zero,last,fields,free,saved⟩

end Activation

section LowPorts
open C7FixedTrialToRecords C7SameNetworkBoot C7R9ReadyLayout
open PostC7BudgetSetup PostC7BudgetSetup.BudgetTape

theorem setup_22 {d : ℕ} {safe : SafeRoom d} {vals : Vec 13} {x : Vec (base d)}
    {w : List Bool} (hw : G5DeployedSetup.AtSetup safe vals x w) :
    x (fixedSlot d 22)=0 := by
  obtain ⟨a,ha,rfl⟩ := hw
  have keep (i : Fin (base d)) (lo : i.val=22) (hi : i.val<205) :
      outer d safe (put d safe.room a) i=packet d vals i := by
    rw [outer_low d safe _ i hi,if_neg (by omega),if_neg (by omega),put,if_neg (by omega),
      if_neg (by omega),if_neg (by omega),if_neg (by omega),ha.2 _ (no_overlap _ _ hi),
      BudgetTape.posted,if_neg (by omega),if_neg (by omega)]
  exact keep _ rfl (by change (22:ℕ)<205; decide)

end LowPorts

section Copied
open C7R9ReadyLayout (packet)
open F3CoefficientRun.SharedLength (State)
open G5DeployedSetup (AtSetup)
open Successor (Enabled)
variable {d n : ℕ} {P : Plan d G3SetupTape.a} (Q : PulseSpace P)
  (gap : C G3SetupTape.a+31+ra+2 ≤ Q.E) (size : Q.w=28)
  {x : Vec (base d)} {b c : Bool} {v z w : List Bool} (params : G5SharpLoadTime.Program)
local notation "room" => space P
local notation "cap" => Successor.capacity room
local notation "vals" => C7R9Tap.data n params.payloads rfl b v (c::z)
local notation "acc₀" => source P ⟨6,lt_of_lt_of_le (by decide : 6<26) (Nat.le_add_right _ _)⟩
local notation "ret₀" => source P ⟨1,lt_of_lt_of_le (by decide : 1<26) (Nat.le_add_right _ _)⟩
local notation "cut" => C G3SetupTape.a

include gap in
/-- Recover the ordinary route and accumulator from the published packet
and the actual protected prefix. The cold suffix alone says nothing
about the low controls or the accumulator. -/
theorem copied_available {a₀ a₁ : Vec (base d)}
    (putState : AtSetup (cap).safe vals a₀ w)
    (kept : ∀ i : Fin (base d), i.val<B ∨ cut ≤ i.val → a₁ i=a₀ i)
    (lowAfter : ∀ i : Fin (base d), i.val<cut → x i=a₁ i)
    (live : Live d x) (low : LowIdle d x) (ok : G2TerminalTransport.BankStatus d x)
    (state : State (lane room) x (c::z) (frame n.bits.reverse) 1)
    (gate : Enabled room x) (free : ∀ i : Fin (base d), cut+2 ≤ i.val → x i=0) :
    Q.Available size x ∧ x acc₀=0 ∧ x ret₀=0 := by
  have small : 206≤B := by unfold B; omega
  have lo : B ≤ cut := by unfold C; omega
  have same (i : Fin (base d)) (hi : i.val<B) : x i=a₀ i :=
    (lowAfter i (hi.trans_le lo)).trans (kept i (.inl hi))
  obtain ⟨_,pc,_,_,_,_,clear⟩ := G5DeployedSetup.handoff_view cap putState kept
  have control_eq (i : Fin 9) (hi : i ≠ 8) : x (control d i)=0 :=
    (lowAfter _ (show 25+i.val<cut by omega)).trans ((pc i).trans (if_neg hi))
  have dark : Dark x := ⟨ok.2.1,ok.2.2.1,gate.quiet,
    (same _ (show 22 < B by omega)).trans (setup_22 putState)⟩
  have phaseOff (i : Fin 8) : x (phase P i)=0 := free _ (Nat.le_add_right _ _)
  have ready₁ : Q.ReadyRow x :=
    ⟨⟨live.ready.2.symm.trans gate.one,gate.one,live.box,control_eq 2 (by decide),
      control_eq 3 (by decide),control_eq 4 (by decide),gate.active,gate.setup,state.stop,
      phaseOff 7⟩,live,low,dark,free _ (show cut+2 ≤ Q.E+Q.w by omega)⟩
  refine ⟨⟨ready₁,free _ (show cut+2 ≤ Q.E+0 by omega),free _ (show cut+2 ≤ Q.E+1 by omega),
    phaseOff 2⟩,?_,?_⟩
  · exact (lowAfter _ (show 187<cut by omega)).trans
      (clear _ (show 69 ≤ 187 by decide) (show 187<205 by decide))
  · have obs := G5DeployedSetup.setup_view (cap).safe _ putState rfl (C7R9Tap.entry _ _ _ _ _ _ _)
    exact (same _ (show 35 < B by omega)).trans (obs.2.2.2.2.2 1).1

end Copied

section Publication
open C7FixedTrialToRecords
open C7R9ReadyLayout (packet)
open G2DeployedParameters (Execution)
open G5DeployedSetup (AtSetup initFactor fullTable)
open G5DeployedSetup.OnWait (routed Fallback)
open F3CoefficientRun.SharedLength (State ticks)
open Successor (Enabled)
open LoaderPrefixBudget (positionBudget)
open G5SharpLoadTime (logN)

variable {p q h n U u f s b₀ N : ℕ} {D : C7R6SearchBank.Ports q}
  {work : List (Group q h)} {m : ℕ}
local notation "d₀" => (C7R4CommonRead.w m q+4)
variable {P : Plan (C7R4CommonRead.w m q+4) G3SetupTape.a}
  (Q : PulseSpace P) (gap : C G3SetupTape.a+31+ra+2 ≤ Q.E) (size : Q.w=28)
  (R : ReadySlots.Layout p) (fit : Fits (C7R4CommonRead.w m q+4) R.base.base)
  {eps K : ℚ} {hp : 0 < eps} (params : G5SharpLoadTime.Program)
  {prev : Phys (C7R9Network.width (C7R4CommonRead.w m q+4))} {start : Phys p} {raw : Fin n → Bool}
  {J t : ℕ} {b c : Bool} {v z : List Bool} (ts : List (Group p U))
  (res : G2WaitCommit.Room (C7R4CommonRead.w m q+4) u R.base.base)
  (slot : Fin N ↪ Fin (base (C7R4CommonRead.w m q+4)))
  (arithmetic : List (Group N f)) (done initial : Fin N)
  (j : Idx P) (coefficient : List (Group (base (C7R4CommonRead.w m q+4)) b₀))
  (leaf : Group (base (C7R4CommonRead.w m q+4)) s)

local notation "L₀" => Q.launchLayout gap
local notation "front₁" => Q.frontRows₀ j (G3RatioInstall.rows (L₀)) coefficient
local notation "old₀" => Q.ordinary slot arithmetic done initial front₁ j
local notation "G₀" => fullDepth D work m ts old₀
local notation "rest₀" => Q.later size R fit G₀ eps K old₀ leaf
local notation "code₁" => Q.engine size R fit G₀ eps K old₀ leaf
local notation "net" => C7R9Handoff.program D work m (code₁)
local notation "room" => space P
local notation "cap" => Successor.capacity room
local notation "arm" => fullTable cap G3SetupTape.stopPort G3SetupTape.rows
    (Successor.table room rest₀)
local notation "fs" => params.payloads
local notation "vals" => C7R9Tap.data n fs rfl b v (c::z)
local notation "X" => Coupled.logical (code₁) (packet d₀ vals)
local notation "ex" => Execution D work m (code₁) fit eps K hp fs prev start raw rfl J t b c v z
local notation "pre" => Before ts res fit net eps K hp fs start raw
local notation "here" => Location R fit eps K hp fs (fullRows ts fit net res) start raw
local notation "legal" => Legal R.base.base (frontRows ts fit net res)
    (G2WaitCommit.commit U fit net res) eps K hp fs start raw
local notation "ret₀" => source P ⟨1,lt_of_lt_of_le (by decide : 1<26) (Nat.le_add_right _ _)⟩
local notation "acc₀" => source P ⟨6,lt_of_lt_of_le (by decide : 6<26) (Nat.le_add_right _ _)⟩

/-- Start from the same nonempty publication that supplies the two-step
copy. The installed ordinary branch, width and prefix are fixed before
choosing the writer and tape stopping times. -/
theorem first_launch (hj : j.val=26) (hz : P.Z=C G3SetupTape.a+30)
    (silent : Passive res ts) (hk : BosBounds.GainBudget eps K) (e : ex)
    (first : c=true) (hn : 0<n) (pos : 0<params.fields.width)
    (coeff : initFactor params.fields ≤ params.init)
    (stage : G3SetupTape.factor params.fields.width + 2 ≤ params.stage) (enable : 1 ≤ params.setup)
    (rate : G3SetupTape.fixedFactor params.fields.width params.sigma + 2 ≤ params.rate)
    (publication : t+3 ≤ ConstantParserPrefixCost.parserTicks fs +
      (C7R7Loader.publicationCoefficient+2)*C7R5Sizes.L (n+2)^5) :
    ∃ k y T, k+1 ≤ 6000*(params.sigma+logN n+2)^2 ∧
      AtSetup (cap).safe vals (X (k+2)) (true::y) ∧
      0<T ∧ T ≤ G3SetupTape.ticks params.fields.width n params.sigma ∧
      let i := k+3+T
      4*(n+2+(t+2+i)) ≤ positionBudget (n+2) params.sigma ∧
      c=true ∧ ticks (c::z)=2 ∧
      let l := t+2+i+2
      let x := X (i+2)
      here l x ∧ pre l ∧ (∀ A : ℝ, 1 ≤ A → ∀ u, t+2 ≤ u → u < l → legal A u) ∧
      Q.Available size x ∧ State (lane room) x (c::z) (frame n.bits.reverse) 1 ∧
      Enabled room x ∧ RequestInputs P params.fields.width n 0 (source P) x ∧
      x acc₀=0 ∧ x ret₀=0 ∧
      (∀ a, x ((L₀).source a)=Stack.encode (G3SetupTape.fields params.fields.width n params.sigma a)) ∧
      (∀ h : Fin (base d₀), C G3SetupTape.a+2 ≤ h.val → x h=0) ∧
      Q.FirstEntry gap size R fit eps K hp fs ts net res start raw j x
        params.fields.width params.sigma l := by
  have law : Fallback (code₁) (arm) := fun x => route_other P 3 (arm) (x:=x)
  obtain ⟨k,y,T,writer,_,len,putState,tpos,bound,_,_,seg,_,_,gate,_,sent,kept,
    _,_,_,words,_,margin,_⟩ := routed params ts res cap (Successor.table room rest₀)
      silent hk.1 e law hn pos coeff stage enable rate publication
  have cost : ticks (c::z)=2 := by rw [first]; rfl
  let i := k+3+T
  have step := from_handoff P 3 rest₀ params ts res silent hk.1 e (j:=i) seg.1 len gate
    sent putState kept (fun a => (words a).1)
  simp only [cost] at step
  obtain ⟨actual,loc,state,gate₁,request,record,free,lowAfter,_⟩ := step
  have located : here (t+2+(i+2)) (X (i+2)) :=
    Eq.mp (congrArg (fun u : ℕ => here (t+2+(i+u)) (X (i+2))) cost) loc
  have live := actual.1.1 _ le_rfl
  have status := G2TerminalTransport.legal_prefix d₀ (code₁) vals rfl (i+2)
    (fun a ha => (actual.1.2 a ha).step) _ le_rfl
  obtain ⟨init,acc,ret⟩ := Q.copied_available gap size params putState kept lowAfter
    live.1 live.2.1 status state gate₁ free
  refine ⟨k,y,T,writer,putState,tpos,bound,margin,first,cost,?_⟩
  refine ⟨located,actual.2.1,actual.2.2.2.1,init,state,gate₁,request,acc,ret,record,free,?_⟩
  have inst := (mounted D work m Q size R fit eps K ts old₀ leaf).2
  exact Q.first_entry gap size R fit eps K hp fs ts net res start raw
    G3SetupTape.stopPort G3SetupTape.rows leaf slot arithmetic done initial j coefficient
    silent (C7R9Handoff.high D work m (code₁)) hk inst hj hz pos hn init free state.shared
    acc record located actual.2.1

end Publication

end
end Coconut.F4UniformMomentRun.Caller.PulseSpace
