import Coconut.NoPEFamily145
import Coconut.D3PhysicalControl
import Coconut.G3FirstLaunch
import Coconut.G6FrontWeights
import Coconut.F3PhysicalClock
import Coconut.F3ProductProgram
import Coconut.G5FamilyLoad

/-!
# One installed NoPE family

The combined D.3 and F.3 address space, the initial ratio pass, the
unary countdown slot and the final transfer bank are fixed before
epsilon. The lower continuation contains the actual reciprocal table.
The coefficient-table heights may depend on the source. Their bit
rate is chosen before the source. The same rows are used for the charge
and for the completion certificate.
-/

namespace Coconut.NoPEInstalledFamily145
noncomputable section

open NoPEFamily145 NoPERecognition145 NoPERationalRecognition
open F4UniformMomentRun F3CoefficientRun G6RationalDecoder
open G6ArithmeticWeights
open ParallelStore.Tree.Physical (literalBound literalRate)
open F3CoefficientRun.FrontSpace (Host Aux entry)
open ExecutedPrice.RealClock
open C7R9Tap (base)
open MachineCircuit (branches)
open Groups (Group)
open D3MomentRecordTape.Configured.Floor.Physical
open G2DeployedParameters (gain)

set_option maxRecDepth 18000
set_option maxHeartbeats 800000
set_option quotPrecheck false

/-! ## Fixed banks -/

/-- Definitionally the cardinal of ParallelStore.Tree.PQ.Tag.
It only uses the finite port types of the original arithmetic unit. -/
def pair := ParallelStore.Tree.PQ.count
def gateCount := ParallelStore.Tree.Physical.Q

section Addresses
variable (count : ℕ)
local notation "ra" => G3SetupTape.Ratio.a
local notation "δ₀" => FrontSpace.dCount (count+13)
local notation "J₀" => FrontSpace.J δ₀ ra
local notation "Q₀" => Q J₀
local notation "i₀" => saved J₀
local notation "d₀" => NoPEFamily145.d J₀

theorem allocation :
    δ₀ = Front.tags Standalone.count count ∧
    J₀ = Front.frame Standalone.count count ∧
    (Q₀).E = FrontSpace.E C δ₀ ra ∧
    (Q₀).start = FrontSpace.S C δ₀ ra ∧
    (Q₀).U = FrontSpace.U C δ₀ ra ∧
    (Caller.source (P J₀) i₀).val = C+30 ∧
    (Caller.backup (P J₀) i₀).val = 95 :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem space : Successor.C G3SetupTape.a+2+(602+J₀) ≤ base d₀ := by
  rw [← FrontSpace.extent]
  exact (Q J₀).fit.trans (Nat.le_add_right _ _)

theorem gap : C+31+ra+2 ≤ (Q₀).E :=
  (Q J₀).front_gap (D:=δ₀) rfl

local notation "embed₀" => FrontSpace.embed (C:=C) (D:=δ₀) (a:=ra) (space count)

theorem embed_eq : embed₀ = privateFrame J₀ := rfl

/-- The same register address for the launch proof and the weight
calculation. The system of all 185 stacks is treated symbolically. -/
theorem registers :
    (FrontSpace.regs δ₀ ra).trans (embed₀) = Front.packed Standalone.count count := rfl

def launch := (Q J₀).launchLayout (gap count)
def setup := G3RatioInstall.rows (launch count)

def outputBank := Caller.PulseSpace.Layout.finalBank (d:=d₀) (a:=G3SetupTape.a)
  (D:=δ₀) (a₀:=ra) (space count)

theorem bank_eq :
    outputBank count = (F3CoefficientRun.PackedExit.bank (FrontSpace.exit δ₀)).trans
      (Front.packed Standalone.count count) := rfl

theorem latch_eq :
    (embed₀) (FrontSpace.tmp δ₀ ra 63) = (Q₀).latch :=
  Caller.PulseSpace.Layout.last_cell (Q J₀) (space count) (D:=δ₀) (a₀:=ra) rfl

end Addresses

/-! ## One installed node program -/

def boundary := FrontSpace.dCount gateCount
def frameSize := FrontSpace.J boundary G3SetupTape.Ratio.a

theorem dCount_eq (g : ℕ) :
    D3PhysicalControl.SeriesPart.Layout.limit + (104*(g+5)+31) + 2 =
      FrontSpace.dCount g := by
  unfold D3PhysicalControl.SeriesPart.Layout.limit FrontSpace.dCount
  exact Eq.refl _

theorem labels :
    D3PhysicalControl.SeriesPart.Layout.limit + (104*(gateCount+5)+31) + 2 =
      ((entry boundary).tag false).val :=
  (dCount_eq gateCount).trans (FrontSpace.handoff boundary).1.symm

/-- The coefficient program supplies the upper rows before the node
code is installed. No empty host is substituted for them. -/
def Node {b : ℕ} (host : Host b) (p : ℕ) (eps : ℚ) (T : Host b) : Prop :=
  ParallelStore.Short T (literalBound p eps (gain eps)) ∧
  (∀ j : Fin (FrontSpace.q b), b ≤ j.val → T.code j = host.code j) ∧
  D3PhysicalControl.Driver.Runs T (by decide) ((entry b).tag false) p eps (gain eps)

theorem node (s : Spec) (eps : ℚ) (he : 0 < eps) (S : Source)
    {b : ℕ} (room : boundary ≤ b) (host : Host b)
    (short : ParallelStore.Short host (literalBound ((s.design eps he).p S.q S.m) eps (gain eps))) :
    ∃ T : Host b, Node host ((s.design eps he).p S.q S.m) eps T := by
  have pc := (FrontSpace.handoff b).1
  have h := (dCount_eq ParallelStore.Tree.Physical.Q).le.trans (room.trans pc.symm.le)
  obtain ⟨T,ht,hi,run⟩ := D3PhysicalControl.first_return
    (s.layout eps he S).base.base.base.reader.base he
    (G2DeployedParameters.gain_bos eps he) (by decide : 89 ≤ FrontSpace.k)
    ((entry b).tag false) h short le_rfl
  exact ⟨T,ht,fun j hj => hi j (pc.le.trans hj),run⟩

section Scanned
variable {b p : ℕ} {eps : ℚ} {host T : Host b}

/-- The two required installations for F3ProductProgram.from_resident.
The scan is the last layer of the table. -/
def returned (P : Host b) := F3SignedCell.attach (F3ProductProgram.route P)

def productTable (P : Host b) (aux : Aux b) := Scan.table (returned P) aux

theorem returned_ready (P : Host b) :
    F3SignedCell.Installed (returned P) ∧ F3ProductProgram.Wired (returned P) :=
  ⟨F3SignedCell.installed _, F3ProductProgram.routed P⟩

theorem product_ready (ok : Node host p eps T) (aux : Aux b) :
    F3ProductProgram.Mounted (productTable T aux) aux ∧
    F3ProductProgram.Wired (productTable T aux) := by
  obtain ⟨installed,wired,_⟩ := F3ProductProgram.route_ready T aux ok.1
  exact ⟨installed,wired⟩

/-- All the node PCs below the handoff retain their code. The scan
owns PC b+1. Neither signed arithmetic nor the jump overwrites the
host's two row-entry PCs. -/
theorem scan (ok : Node host p eps T) (aux : Aux b) :
    ParallelStore.Short (productTable T aux) (literalBound p eps (gain eps)) ∧
    D3PhysicalControl.Driver.Runs (productTable T aux) (by decide)
      ((entry b).tag false) p eps (gain eps) ∧
    (∀ j : Fin (FrontSpace.q b), j.val < b → (productTable T aux).code j = T.code j) ∧
    (∀ z, (productTable T aux).code (ExecutedPrice.RealClock.Front.headPC b z) =
      host.code (ExecutedPrice.RealClock.Front.headPC b z)) := by
  obtain ⟨_,_,sh,low⟩ := F3ProductProgram.route_ready T aux ok.1
  rw [max_eq_right (ParallelStore.Tree.Physical.enough p eps (gain eps))] at sh
  refine ⟨sh,?_,low,?_⟩
  · intro U h
    exact ok.2.2 (fun j hj => (h j hj).trans (low j hj))
  intro z
  let j := ExecutedPrice.RealClock.Front.headPC b z
  have bounds : b+9964 ≤ j.val ∧ j.val ≤ b+9965 := by
    change b+9964 ≤ b+9964+(if z then 1 else 0) ∧ b+9964+(if z then 1 else 0) ≤ b+9965
    exact ⟨Nat.le_add_right _ _,Nat.add_le_add_left
      (show (if z then (1:ℕ) else 0) ≤ 1 by cases z <;> decide) (b+9964)⟩
  have free : ¬ F3SignedCell.internal b j := by unfold F3SignedCell.internal; omega
  have neq : j ≠ Scan.exit b := by
    have h : j.val ≠ b+10008 := by omega
    exact fun e => h (congrArg Fin.val e)
  refine (Scan.head (F3SignedCell.attach (F3ProductProgram.route T)) aux z).trans ?_
  have keep : (F3SignedCell.attach (F3ProductProgram.route T)).code j =
      (F3ProductProgram.route T).code j := by
    apply F3SignedCell.untouched
    exact fun a eq => free (eq ▸ F3SignedCell.internal_label b a)
  exact keep.trans ((F3ProductProgram.route_keep T neq).trans (ok.2.1 j (by omega)))

end Scanned

section Reciprocal
open F4ReciprocalEntry (ten F T g space_unit space_obsA space_obsB space_length
  space_precision space_rounds space_stack space_sign space_sum space_counter)
open F4UniformMomentRun.Reciprocal (addr)
variable {d a : ℕ} {plan : Caller.Plan d a} (R : Caller.PulseSpace plan)

/-- The ten public ports have their actual allowed addresses. Every
other local port is inside the 512 cells cleared by the caller. -/
theorem ratio_map : R.RatioMap F4ReciprocalEntry.s F T F4ReciprocalEntry.Q
    (F4ReciprocalEntry.space R) := by
  refine ⟨?_,space_unit R,space_obsA R,space_obsB R,space_length R,space_precision R,
    space_rounds R,space_stack R,space_sign R,space_sum R,space_counter R⟩
  intro j
  by_cases hj : j ∈ Set.range (fun i => addr (ten i))
  · obtain ⟨i,rfl⟩ := hj
    fin_cases i
    · exact .inr (.inr (.inr (.inr (.inr ⟨359,space_unit R⟩))))
    · exact .inl rfl
    · exact .inr (.inl rfl)
    · change R.ratioAddress (F4ReciprocalEntry.space R (addr (ten 3)))
      rw [space_length]
      exact R.source_address _ (by norm_num)
    · change R.ratioAddress (F4ReciprocalEntry.space R (addr (ten 4)))
      rw [space_precision]
      exact R.source_address _ (by norm_num)
    · change R.ratioAddress (F4ReciprocalEntry.space R (addr (ten 5)))
      rw [space_rounds]
      exact R.source_address _ (by norm_num)
    · change R.ratioAddress (F4ReciprocalEntry.space R (addr (ten 6)))
      rw [space_stack]
      exact R.source_address _ (by norm_num)
    · change R.ratioAddress (F4ReciprocalEntry.space R (addr (ten 7)))
      rw [space_sign]
      exact R.source_address _ (by norm_num)
    · change R.ratioAddress (F4ReciprocalEntry.space R (addr (ten 8)))
      rw [space_sum]
      exact R.source_address _ (by norm_num)
    · change R.ratioAddress (F4ReciprocalEntry.space R (addr (ten 9)))
      rw [space_counter]
      exact R.source_address _ (by norm_num)
  obtain ⟨i,_,hi⟩ := F4ReciprocalEntry.complement R j hj
  exact .inr (.inr (.inr (.inr (.inr ⟨i,hi⟩))))

theorem ratio_loader : R.Loader F4ReciprocalEntry.s F T F4ReciprocalEntry.Q g
    (F4ReciprocalEntry.space R) := by
  intro p σ n r bs neg acc x box cold ha hb w tally
  obtain ⟨v,eq,ok,_⟩ := F4ReciprocalEntry.start_input R
    (n:=n) (b:=Bus.budget p σ n) (t:=DecodePrecisionSchedule.queryBits p n)
    (r:=r) (bs:=bs) (neg:=neg) (acc:=acc) box cold ha hb
    w.length w.width w.rounds w.bits w.sign w.sum tally
  rw [F4ReciprocalEntry.start_eval,Function.update_self] at eq
  exact ⟨v,eq,ok⟩

end Reciprocal

section Loads
variable (s : Spec) (eps : ℚ) (he : 0 < eps) (S : Source)
variable {r : ℕ} (old : List (Group (base (NoPEFamily145.d s.J)) r))
local notation "X₀" => (s.design eps he).table S (s.next eps he S old)

def Reads : Prop :=
  ∀ a tail t b c v z, (X₀).Release (a::tail) t b c v z →
    ∃ scale nodes num bits, G5FamilyLoad.LocalReads s eps he S old a tail scale nodes num bits t

theorem from_reads {den exp : ℕ} (lower : s.Lower eps he S old den exp)
    (wide : C+31+G3SetupTape.Ratio.a+2 ≤ (Q s.J).E) {v : ℕ}
    (coeff : List (Group (base (NoPEFamily145.d s.J)) v))
    (law : G5FamilyLoad.Matches s old wide (F4ReciprocalEntry.space (Q s.J))
      reciprocal stopPC startPC coeff)
    (calls : Reads s eps he S old) : (X₀).Completes :=
  G5FamilyLoad.from_pins s eps he S old wide (F4ReciprocalEntry.space (Q s.J)) coeff
    lower law F4ReciprocalEntry.pins F4ReciprocalEntry.wiring
    (ratio_map (Q s.J)) F4ReciprocalEntry.protected_len (ratio_loader (Q s.J)) calls

end Loads

/-- Package source-dependent column counts only after fixing the
underlying list. No source word is passed to this generator. -/
def familyRows (s : Spec) {w : Source → ℕ}
    (ys : ∀ S : Source, List (Group (base (NoPEFamily145.d s.J)) (w S))) : s.Generator :=
  fun S => ⟨_,ys S⟩

theorem build_rows (s : Spec) (eps : ℚ) (he : 0 < eps) (e : ℕ)
    {w : Source → ℕ} (ys : ∀ S : Source, List (Group (base (NoPEFamily145.d s.J)) (w S)))
    (paid : ∀ S, ∃ B, s.Lower eps he S (ys S) B e)
    (done : ∀ S, ((s.design eps he).table S (s.next eps he S (ys S))).Completes) :
    s.Builds eps he e (familyRows s ys) :=
  fun S => ⟨paid S,done S⟩

section Alignment
variable {d : ℕ} {P₀ : Caller.Plan d G3SetupTape.a} (R : Caller.PulseSpace P₀)
  (i : Caller.Idx P₀) (wide : Successor.C G3SetupTape.a+31+G3SetupTape.Ratio.a+2 ≤ R.E)

/-- Keep the column count inside the same dependent pair as its
real program. This avoids reducing the size of the finite state set. -/
def aligned {t : ℕ} (xs : List (Group (base d) t)) : Prop :=
  ∃ (v : ℕ) (c : List (Group (base d) v)),
    (⟨_,xs⟩ : Σ u, List (Group (base d) u)) =
      ⟨_,R.ordinary (F4ReciprocalEntry.space R) reciprocal stopPC startPC
        (R.frontRows₀ i (G3RatioInstall.rows (R.launchLayout wide)) c) i⟩

variable {b : ℕ}
  (room : Successor.C G3SetupTape.a+2+(602+FrontSpace.J b G3SetupTape.Ratio.a) ≤ base d)
  (pc : Fin 16 ↪ Fin (FrontSpace.q b)) (V : Host b)

theorem mount :
    aligned R i wide
      (R.ordinary (F4ReciprocalEntry.space R) reciprocal stopPC startPC
        (Caller.PulseSpace.Mounted.front R room pc Caller.PulseSpace.Published.Physical.other
          i (G3RatioInstall.rows (R.launchLayout wide)) V) i) := by
  exact ⟨_,Caller.PulseSpace.Mounted.arm R room pc Caller.PulseSpace.Published.Physical.other
    (Caller.PulseSpace.Mounted.program room V),rfl⟩

end Alignment

theorem charge_room (s : Spec) (eps : ℚ) (he : 0 < eps) (S : Source) :
    1 ≤ branches S.q S.m ∧ branches S.q S.m ≤ (s.design eps he).p S.q S.m := by
  obtain ⟨_,pos,fit,_⟩ := G6DecodeWeights.room ((by decide : 1 ≤ 2).trans S.hq)
    S.hm (s.square eps he S.q S.m)
  exact ⟨pos,fit⟩

theorem of_charge (s : Spec) (eps : ℚ) (he : 0 < eps) (S : Source)
    {r : ℕ} (xs : List (Group (base (NoPEFamily145.d s.J)) r)) (D e : ℕ)
    (charge : G6ArithmeticWeights.Bound s.lo s.depth (branches S.q S.m)
      ((s.design eps he).p S.q S.m) (s.design eps he).G D e xs) :
    s.Lower eps he S xs D e :=
  ⟨charge.1,charge.2.1,charge.2.2⟩

theorem outcome (s : Spec) (eps : ℚ) (he : 0 < eps) (S : Source)
    {r : ℕ} (xs : List (Group (base (NoPEFamily145.d s.J)) r)) (D e : ℕ)
    (lo : s.Lower eps he S xs D e)
    (done : ((s.design eps he).table S (s.next eps he S xs)).Completes) :
    let A := s.design eps he
    A.Result S (s.next eps he S xs) (s.denom eps he S D) (s.exponent eps he e) ∧
      A.D S.q S.m = s.prices.actual eps S.q S.m ∧ A.D S.q S.m ≤ s.prices.upper eps S.q S.m :=
  ⟨s.recognize eps he S xs lo done,s.clock_eq eps he S.q S.m,
    s.envelope eps he S.q S.m ((by decide : 1 ≤ 2).trans S.hq)⟩

section Native
variable (count : ℕ)
local notation "b₀" => FrontSpace.dCount (count+13)
local notation "J₀" => FrontSpace.J b₀ G3SetupTape.Ratio.a
local notation "Q₀" => Q J₀
local notation "i₀" => saved J₀
local notation "edge₀" => (allocation count).2.2.1

/-- No literal length, source machine or epsilon is used to select the
caller arm, program depth, or private frame. -/
def locked := G6FrontWeights.locked Q₀ i₀ (space count) edge₀
def ordinary (V : Host b₀) := G6FrontWeights.rows Q₀ i₀ (space count) edge₀ V

variable (cost search : ℕ)

def spec : Spec := ⟨J₀,(locked count).arm,(locked count).height,cost,search⟩

local notation "s₀" => spec count cost search
variable (eps : ℚ) (he : 0 < eps) (S : Source)
local notation "A₀" => (s₀).design eps he
local notation "p₀" => (A₀).p S.q S.m
local notation "K₀" => (gain eps : ℚ)
local notation "bill₀" => (locked count).denominator (literalBound p₀ eps K₀)
local notation "rate₀" => (locked count).rate (literalRate eps K₀)

theorem tariff : max (ExecutedPrice.reserve eps K₀ cost) (cost+9) ≤ (A₀).costs.b :=
  (s₀).cut_price eps he

theorem lower {V : Host b₀} (short : ParallelStore.Short V (literalBound p₀ eps K₀)) :
    (s₀).Lower eps he S (ordinary count V) bill₀ rate₀ :=
  of_charge (s₀) eps he S (ordinary count V) bill₀ rate₀
    (G6FrontWeights.rows_paid Q₀ i₀ (space count) edge₀ (m:=branches S.q S.m)
      (p:=p₀) (G:=(A₀).G) (eps:=eps) (K:=K₀) (T:=V)
      (charge_room (s₀) eps he S).1 (charge_room (s₀) eps he S).2 short)

/-- Use precisely the same start label and signed transfer as in the
bound on the selected rows. -/
theorem row_match (V : Host b₀) :
    ∃ (v : ℕ) (c : List (Group (base (NoPEFamily145.d J₀)) v)),
      G5FamilyLoad.Matches (s₀) (ordinary count V)
        (gap count) (F4ReciprocalEntry.space Q₀) reciprocal stopPC startPC c := by
  have rows := G6FrontWeights.rows_eq Q₀ i₀ (space count) edge₀ V
  have h : aligned Q₀ i₀ (gap count) (ordinary count V) :=
    (congrArg (fun xs => aligned Q₀ i₀ (gap count) xs) rows).mpr
      (mount Q₀ i₀ (gap count) (space count) (G6FrontWeights.startMap b₀) V)
  obtain ⟨v,c,law⟩ := h
  exact ⟨v,c,law⟩

theorem complete {V : Host b₀} (short : ParallelStore.Short V (literalBound p₀ eps K₀))
    (calls : Reads (s₀) eps he S (ordinary count V)) :
    ((A₀).table S ((s₀).next eps he S (ordinary count V))).Completes := by
  obtain ⟨_,c,law⟩ := row_match count cost search V
  exact from_reads (s₀) eps he S (ordinary count V)
    (lower count cost search eps he S short) (gap count) c law calls

end Native

section Build
variable (cost search : ℕ)
local notation "s₀" => spec pair cost search
variable (eps : ℚ) (he : 0 < eps)
local notation "A₀" => (s₀).design eps he
local notation "K₀" => (gain eps : ℚ)
local notation "e₀" => (locked pair).rate (literalRate eps K₀)

def literalDenom (S : Source) :=
  (locked pair).denominator (literalBound ((A₀).p S.q S.m) eps K₀)

/-- All source-dependent choices are made before the input word.
The high program and its prefix bound are still needed. Its local
work is specified only at a live moment, using precisely the same
table on the subsequent call. -/
def Inputs (S : Source) : Prop :=
  ∃ (host : Host boundary) (aux : Aux boundary),
    ParallelStore.Short host (literalBound ((A₀).p S.q S.m) eps K₀) ∧
    ∀ T : Host boundary, Node host ((A₀).p S.q S.m) eps T →
      G6FrontWeights.runs (productTable T aux) ((A₀).p S.q S.m) eps K₀ →
      Reads (s₀) eps he S (ordinary pair (productTable T aux))

theorem delivered (S : Source) (ok : Inputs cost search eps he S) :
    ∃ (host T : Host boundary) (aux : Aux boundary),
      let V := productTable T aux
      let xs := ordinary pair V
      Node host ((A₀).p S.q S.m) eps T ∧ G6FrontWeights.runs V ((A₀).p S.q S.m) eps K₀ ∧
      (s₀).Lower eps he S xs (literalDenom cost search eps he S) e₀ ∧
      ((A₀).table S ((s₀).next eps he S xs)).Completes := by
  obtain ⟨host,aux,small,calls⟩ := ok
  obtain ⟨T,ins⟩ := node (s₀) eps he S le_rfl host small
  obtain ⟨short,run,_⟩ := scan ins aux
  exact ⟨host,T,aux,ins,run,lower pair cost search eps he S short,
    complete pair cost search eps he S short (calls T ins run)⟩

theorem build (ok : ∀ S, Inputs cost search eps he S) :
    ∃ (host T : Source → Host boundary) (aux : Source → Aux boundary),
      (∀ S,
        let V := productTable (T S) (aux S)
        Node (host S) ((A₀).p S.q S.m) eps (T S) ∧
        G6FrontWeights.runs V ((A₀).p S.q S.m) eps K₀ ∧
        (s₀).Lower eps he S (ordinary pair V) (literalDenom cost search eps he S) e₀) ∧
      (s₀).Builds eps he e₀ (familyRows (s₀)
        (fun S => ordinary pair (productTable (T S) (aux S)))) := by
  choose host T aux charge using fun S => delivered cost search eps he S (ok S)
  refine ⟨host,T,aux,fun S => ⟨(charge S).1,(charge S).2.1,(charge S).2.2.1⟩,?_⟩
  exact build_rows (s₀) eps he e₀ (fun S => ordinary pair (productTable (T S) (aux S)))
    (fun S => ⟨_,(charge S).2.2.1⟩) (fun S => (charge S).2.2.2)

theorem family (ok : ∀ S, Inputs cost search eps he S) :
    ∃ (host T : Source → Host boundary) (aux : Source → Aux boundary),
      (∀ S,
        let V := productTable (T S) (aux S)
        Node (host S) ((A₀).p S.q S.m) eps (T S) ∧
        G6FrontWeights.runs V ((A₀).p S.q S.m) eps K₀ ∧
        (s₀).Lower eps he S (ordinary pair V) (literalDenom cost search eps he S) e₀) ∧
      (let gen := familyRows (s₀) (fun S => ordinary pair (productTable (T S) (aux S)))
       ∀ S : Source, ∃ B,
        let net := (s₀).next eps he S (gen S).2
        ((A₀).table S net).Completes ∧
        (A₀).Result S net ((s₀).denom eps he S B) ((s₀).exponent eps he e₀) ∧
        (A₀).D S.q S.m = (s₀).prices.actual eps S.q S.m ∧
        (A₀).D S.q S.m ≤ (s₀).prices.upper eps S.q S.m) := by
  obtain ⟨host,T,aux,live,paid⟩ := build cost search eps he ok
  exact ⟨host,T,aux,live,(s₀).family eps he e₀
    (familyRows (s₀) (fun S => ordinary pair (productTable (T S) (aux S)))) paid⟩

theorem implemented (ok : ∀ (ε : ℚ) (h : 0 < ε) S, Inputs cost search ε h S) :
    Implemented (s₀) := by
  intro ε h
  obtain ⟨_,_,_,_,paid⟩ := build cost search ε h (ok ε h)
  exact ⟨_,_,paid⟩

end Build

end
end Coconut.NoPEInstalledFamily145
