import Coconut.NoPERecognition145
import Coconut.G6RationalDecoder

/-!
# Rational parameters of the fixed NoPE recognizer

G.5–G.6 and pp. 15–16, 23–25 of the 145-page paper. The reader and its
finite bank are fixed before choosing the source machine. The caller
appears only after the profile has been priced. Its cost and execution
certificates concern the very same groups that enter the decoder.
-/

namespace Coconut.NoPERationalRecognition
noncomputable section

open NoPERecognition145 NoPERecognition145.Gate
open G6RationalDecoder
open G5DeployedSetup.Effective
open G6DecoderSize (Inventory entries entryFactor widthFactor feedFactor)
open MachineCircuit (branches)
open G2DeployedParameters (gain config)
open NoPEPostload145 NoPEPostloadRoundedRun A7 F4FixedFeedbackSchedule CausalNetwork
open C7R7BinaryPublish (nativeBody radius)
open C7R6Recirculate (ports)
open Polynomial

set_option maxRecDepth 16000
set_option maxHeartbeats 2400000
set_option quotPrecheck false

/-- A profile used only to fix the size of the reader tapes.
Its reserved depth, fees and rate are never passed to the decoder. -/
def space (extra : ℕ) : Profile := ⟨extra,0,0,0,0,0,0⟩

def Compatible (F : Publisher) : Prop :=
  ∀ f : Profile, narrow (padding f) = Ready.inner F f

structure Reader where
  F : Publisher
  extra : ℕ
  width : Compatible F

namespace Reader

def actual (extra : ℕ) : Reader :=
  ⟨threshold, extra, Ready.inner_eq⟩

variable (R : Reader)

def d := Ready.inner R.F (space R.extra)
def slots := padding (space R.extra)

local notation "src" => nativeBody R.F.program R.F.entry R.F.pin R.F.pout
local notation "ops" => C7R8Retire.rows src radius

/-- Width zero here only indexes the absent list of successor rows. -/
def core := C7R9Handoff.program (ports src) ops R.slots
  (s:=0) []

def r := Ready.bodyWidth R.core
def bank := Bank.fixed R.core
def trial := G5FixedPrice.trialBits (ports src) ops R.slots

theorem sufficient {n : ℕ} (large : R.trial ≤ n) :
    G2CaptureResidual.searchFactor (ports src) ops R.slots ≤ (2:ℝ)^n :=
  (G5FixedPrice.trial_bound (ports src) ops R.slots).trans (pow_le_pow_right₀ (by norm_num) large)

end Reader

/-- All these data precede the state and alphabet sizes. -/
structure Design where
  R : Reader
  z : Parameters
  eps : ℚ
  he : 0 < eps
  trial : R.trial ≤ z.search

namespace Design

/-- Compute the finite reader bound before the profile is chosen.
A larger provisioned search exponent is retained. -/
def actual (eps : ℚ) (he : 0 < eps) (extra : ℕ) (z : Parameters) : Design :=
  let R := Reader.actual extra
  ⟨R,{z with search := max R.trial z.search},eps,he,le_max_left _ _⟩

theorem preserved (eps : ℚ) (he : 0 < eps) (extra : ℕ) (z : Parameters)
    (enough : (Reader.actual extra).trial ≤ z.search) :
    (actual eps he extra z).z = z :=
  congrArg (fun n => {z with search := n}) (max_eq_right enough)

variable (A : Design)

def h := A.z.reserve A.R.d A.R.r A.R.bank A.eps
def G := A.z.depth A.R.d A.R.r A.R.bank A.eps
def v := A.z.floorIndex A.R.d A.R.r A.R.bank A.eps
def rate := A.z.growth A.R.d A.R.r A.R.bank A.eps
def costs := A.z.costs A.R.d A.R.r A.R.bank A.eps
def bitFactor (a₁ : ℕ) := A.z.exponent A.R.d A.R.r A.R.bank A.eps a₁

def profile (q m : ℕ) :=
  A.z.profile A.R.d A.R.r A.R.bank A.eps A.R.extra q m

def p (q m : ℕ) := physicalWidth (A.profile q m) q m
def D (q m : ℕ) := boundFor (A.profile q m) A.eps q m

def program (q m : ℕ) :=
  config (G5FixedPrice.plan A.eps A.costs (A.p q m) A.G) (A.p q m) A.G A.eps

/-- One denominator shared by the padded blocks and the embeddings. -/
def denominator (q m B : ℕ) :=
  (Bill.denominator A.R.bank A.eps (A.p q m) m A.G A.rate B)^(A.z.degree+16)

variable (q m : ℕ)

/-- The two coefficients of the actual program are the finite G.5
formulae once the fixed reader prices are supplied. -/
theorem formulas :
    let c := A.z.shortWidth A.R.d A.R.r A.R.bank A.eps
    A.D q m = G5FixedPrice.Binding.sharpCoefficient
      A.z.rate c A.z.count A.z.search A.R.extra A.z.after A.eps q m ∧
    768 * A.D q m = G5FixedPrice.Binding.deadlineCoefficient
      A.z.rate c A.z.count A.z.search A.R.extra A.z.after A.eps q m :=
  ⟨rfl,rfl⟩

theorem reserved : A.h + 6 = (A.profile q m).reserved := rfl
theorem after : (A.profile q m).successor = A.z.after := rfl
theorem levels : ordinaryCount (A.profile q m) = A.G := rfl
theorem width : narrow (padding (A.profile q m)) = Ready.inner A.R.F (A.profile q m) :=
  A.R.width _

theorem amount :
    plan (A.profile q m) A.eps q m = A.program q m :=
  (A.z.chosen A.R.d A.R.r A.R.bank A.eps A.R.extra q m).2.2.2.1

def Priced (P : G5SharpLoadTime.Program) : Prop :=
  let size := A.p q m
  G5FixedPrice.Paid P size (G3SetupTape.factor size) (G5FixedPrice.allowance A.costs size A.G) ∧
  P.D size = A.D q m ∧ P.D size ≤ 2^P.sigma ∧
  P.sigma ≤ 64*(A.rate+2)*G2CaptureResidual.bits size A.G ∧
  ∀ n, n+2 + P.D size*(n+2)^7*G5SharpLoadTime.logN n^2 ≤
    LoaderPrefixBudget.positionBudget (n+2) P.sigma

theorem priced : A.Priced q m (plan (A.profile q m) A.eps q m) :=
  (A.z.chosen A.R.d A.R.r A.R.bank A.eps A.R.extra q m).2.2.2.2

variable (S : Source) {w : ℕ}
  (next : List (Groups.Group (C7R9Tap.base A.R.d) w))

local notation "f₀" => A.profile S.q S.m
local notation "wd" => A.width S.q S.m

def table : Gate.Table A.R.F A.eps S := Ready.table S A.he f₀ wd A.h next

local notation "X₀" => A.table S next

theorem same_bank : Bank.fixed (X₀).pr = A.R.bank := by
  let src := nativeBody A.R.F.program A.R.F.entry A.R.F.pin A.R.F.pout
  exact Bank.handoff (l:=0) (ports src) (C7R8Retire.rows src radius) A.R.slots next []
theorem same_width : Ready.bodyWidth (X₀).pr = A.R.r := rfl
theorem same_caller : (X₀).pr.next = next := rfl

variable (len : next.length = max 10 A.z.after)
include len

theorem depth : (X₀).G = A.G :=
  (Ready.ordinary S A.he f₀ wd A.h next (A.reserved S.q S.m) len).trans (A.levels S.q S.m)

theorem schedule : (X₀).schedule = A.program S.q S.m :=
  (Ready.same_plan S A.he f₀ wd A.h next (A.reserved S.q S.m) len).trans (A.amount S.q S.m)

theorem paid : A.Priced S.q S.m (X₀).schedule := by
  rw [A.schedule S next len,← A.amount S.q S.m]
  exact A.priced S.q S.m

theorem coefficients :
    (X₀).schedule.D (X₀).p = A.D S.q S.m ∧
    (X₀).schedule.C (X₀).p = 768 * A.D S.q S.m :=
  ⟨(A.paid S next len).2.1,congrArg (768 * ·) (A.paid S next len).2.1⟩

theorem fields : (X₀).fs = (A.program S.q S.m).payloads :=
  congrArg G5SharpLoadTime.Program.payloads (A.schedule S next len)

theorem floor :
    (X₀).floorValue A.v = G2ExitGainBits.lower A.eps
      (G2ExitGainBits.exponent (A.p S.q S.m) A.G A.v) := by
  unfold Gate.Table.floorValue
  rw [A.depth S next len]
  rfl

end Design

section Transport

variable {F : Publisher} {eps : ℚ} {S : Source} (X : Gate.Table F eps S)

/-- Only these two scalar inputs to the model have different names in
the matrix estimate and in the recognition theorem. -/
def withFields (fs : List (List Bool)) (μ : ℝ) :=
  let bs := C7DeployedLayout.network X.sample.base X.fg eps (gain eps) X.he fs
  let last := dualLayer X.places.L X.places.pc S.q₀ X.body.commit S.A
    (baseBlock X.sample eps (gain eps) X.he) (gain eps) (outputGain eps μ)
  CommonWidth.model (bs.map lower ++ [last])

theorem model_eq (μ : ℝ) : X.install.modelAt μ = withFields X X.fs μ := by
  unfold Installation.modelAt Installation.baseAt
  rw [X.install.prefix_eq]
  change CommonWidth.model
    ((C7DeployedLayout.network X.sample.base (timedGroups X.sample X.body)
      eps (gain eps) X.he X.fs).map lower ++ _) = _
  rw [X.deployed.1]
  rfl

theorem carry {fs : List (List Bool)} {v D L : ℕ} {μ : ℝ}
    (fields : X.fs = fs) (floor : X.floorValue v = μ)
    (enc : Encoding D L X.install.alphabet (withFields X fs μ)) :
    Encoding D L X.install.alphabet (X.install.modelAt (X.floorValue v)) := by
  rw [model_eq,fields,floor]
  exact enc

end Transport

namespace Design

variable (A : Design) (S : Source) {w : ℕ}
  (next : List (Groups.Group (C7R9Tap.base A.R.d) w))

local notation "X₀" => A.table S next
local notation "f₀" => A.profile S.q S.m
local notation "wd" => A.width S.q S.m
local notation "P₀" => A.program S.q S.m
local notation "μ₀" => G2ExitGainBits.lower A.eps
  (G2ExitGainBits.exponent (A.p S.q S.m) A.G A.v)

/-- Static information for this particular physical installation. -/
structure Weights (B a₁ : ℕ) : Prop where
  bounds : (X₀).Bounds A.z.search A.v
  encoded : Encoding (A.denominator S.q S.m B) (A.bitFactor a₁ * Bill.sizeBits S.q S.m)
    (X₀).install.alphabet ((X₀).install.modelAt ((X₀).floorValue A.v))

/-- The size multiplier and encoding bound do not depend on the word. -/
def Dimensions : Prop :=
  let X := X₀
  let I := X.install
  let μ := X.floorValue A.v
  let ff := CommonWidth.width (I.baseAt μ)
  let count := branches S.q S.m
  count ≤ X.p ∧ X.p ≤ widthFactor A.R.d 206 * count ∧
    Inventory A.eps (A.G+5) ff I.alphabet (I.modelAt μ) ∧
    0 < ff ∧ ff ≤ feedFactor A.R.d A.R.r 206 A.z.hidden * count ∧
    entries I.alphabet (I.modelAt μ) + (I.modelAt μ).length + 2*X.p + 1 ≤
      entryFactor A.R.d A.R.r 206 A.z.hidden A.G * count ^ 2

variable (len : next.length = max 10 A.z.after)
  (ht : w ≤ A.z.hidden * branches S.q S.m) {B a₁ : ℕ}

include len in
theorem measured
    (budget : G2ExitGainBits.Budget ((X₀).fg ++ [(X₀).cm]) 5 A.G A.z.search
      (ConstantParserPrefixCost.parserTicks (P₀).payloads) C7R7Loader.publicationCoefficient)
    (small : max 2 (GroupBudget.radius (X₀).fg:ℝ) ≤
      (2:ℝ)^(G2ExitGainBits.logWidth (A.p S.q S.m) * A.v))
    (enc : Encoding (A.denominator S.q S.m B) (A.bitFactor a₁ * Bill.sizeBits S.q S.m)
      (X₀).install.alphabet (withFields (X₀) (P₀).payloads μ₀)) :
    A.Weights S next B a₁ := by
  refine ⟨Ready.bounds S A.he f₀ wd A.h next (A.reserved S.q S.m) len
    (A.R.sufficient A.trial) ?_ small,carry _ (A.fields S next len) (A.floor S next len) enc⟩
  rw [A.amount S.q S.m,A.levels S.q S.m]
  exact budget

include len ht in
theorem dimensions : A.Dimensions S next :=
  Ready.inventory S A.he f₀ wd A.h next (A.reserved S.q S.m) len ht ((X₀).floorValue A.v)

/-- G.5 and G.6 refer to this table even before an execution is
supplied. The denominator can depend on the alphabet and caller. The
factor multiplying the bit count is fixed in advance. -/
structure PricedTable (B a₁ : ℕ) : Prop where
  fixed : Bank.fixed (X₀).pr = A.R.bank
  program : (X₀).schedule = P₀
  depth : (X₀).G = A.G
  clocks : A.Priced S.q S.m (X₀).schedule
  cutoff : (X₀).schedule.C (X₀).p = 768 * A.D S.q S.m
  size : A.Dimensions S next
  weights : A.Weights S next B a₁

/-- Inclusive cutoff and unbounded recognition on exactly the same
precision, left coordinate, model and trace. -/
def Reads : Prop :=
  let X := X₀
  let I := X.install
  let μ := X.floorValue A.v
  let D := A.D S.q S.m
  letI : Nonempty (Fin X.p ⊕ Fin X.p) := ⟨.inl ⟨0,I.hp⟩⟩
  ∃ precision : ℕ, 0 < precision ∧ I.TraceAt μ D precision ∧
    Separated I.alphabet (I.shapeAt₂ μ) precision (.inl (I.layout.slot .accept)) (1/8) (1/16)
      (fun w => ∃ t, (S.config w t).state ∈ S.A) none ∧
    ∀ {L : Language} {u : ℕ → ℕ}, S.Decides L u →
      (∀ H : ℕ[X], (∀ n, u n ≤ H.eval n) →
        Separated I.alphabet (I.shapeAt₂ μ) precision (.inl (I.layout.slot .accept)) (1/8) (1/16)
          L (some (deadline (768*D) H))) ∧
      ∀ t : ℝ[X], PositiveTail (realTime t) → Within u (realTime t) →
        ∃ H : ℕ[X], (∀ n, u n ≤ H.eval n) ∧
          Within (deadline (768*D) H).eval (augmented (realTime t)) ∧
          Separated I.alphabet (I.shapeAt₂ μ) precision (.inl (I.layout.slot .accept)) (1/8) (1/16)
            L (some (deadline (768*D) H))

structure Result (B a₁ : ℕ) : Prop where
  static : A.PricedTable S next B a₁
  positive : 0 < (X₀).floorValue A.v
  gain_pos : 0 < outputGain A.eps ((X₀).floorValue A.v)
  gain_ok : (A.eps:ℝ) ≤ ((outputGain A.eps ((X₀).floorValue A.v):ℝ) * (X₀).floorValue A.v)^2
  cost : G2ExitGainBits.cost (outputGain A.eps ((X₀).floorValue A.v)) ≤ (X₀).bitLimit A.v
  loads : (X₀).install.loadsAt ((X₀).floorValue A.v)
  zero : ∀ b ∈ (X₀).install.modelAt ((X₀).floorValue A.v), b.bO = 0
  reads : A.Reads S next

include len ht in
theorem realize (ok : A.R.F.Confirmed) (static : A.PricedTable S next B a₁)
    (done : (X₀).Completes) : A.Result S next B a₁ := by
  have g := (X₀).quantitative ok static.weights.bounds done
  have c := Ready.certified S A.he f₀ wd A.h next (A.reserved S.q S.m) len
    ok ht static.weights.bounds done
  refine ⟨static,g.1,g.2.2.1,g.2.2.2.1,c.2.2.1,c.1,c.2.2.2.1,?_⟩
  obtain ⟨precision,pos,trace,forever,finite⟩ := c.2.2.2.2
  refine ⟨precision,pos,trace,forever,?_⟩
  intro L u dec
  refine ⟨finite dec,?_⟩
  intro t positive cost
  obtain ⟨H,cover,major⟩ := deadline_majorant positive cost
  exact ⟨H,cover,deadline_within positive major _,finite dec H cover⟩

include len ht in
theorem priced_table
    (caller : Bill.Caller (A.p S.q S.m) A.G B A.z.mag a₁ A.z.degree next) :
    A.PricedTable S next B a₁ := by
  let X := X₀
  have cert := G6RationalDecoder.rational_decoder (D:=X.sample) A.z A.he X.fit X.pr
    X.room X.places.slots X.places.left X.places.right (TapeMachine.compile S.M) S.q₀ S.A
    (Ready.half_eq S A.he f₀ wd A.h next) ht
    (Ready.native S A.he f₀ wd A.h next) len caller
  exact ⟨A.same_bank S next,A.schedule S next len,A.depth S next len,A.paid S next len,
    (A.coefficients S next len).2,A.dimensions S next len ht,
    A.measured S next len cert.2.2.1 cert.2.2.2.1 cert.2.2.2.2.2.2.2.2.2.2.2.2.2⟩

include len ht in
theorem certified (ok : A.R.F.Confirmed)
    (caller : Bill.Caller (A.p S.q S.m) A.G B A.z.mag a₁ A.z.degree next)
    (done : (X₀).Completes) : A.Result S next B a₁ :=
  A.realize S next len ht ok (A.priced_table S next len ht caller) done

end Design

/-- The reader uses the original threshold program. The caller and its
execution are indexed by the very installation whose weights are priced. -/
theorem threshold_result (eps : ℚ) (he : 0 < eps) (extra : ℕ) (z : Parameters) :
    let A := Design.actual eps he extra z
    ∀ (S : Source) {w B a₁ : ℕ} (next : List (Groups.Group (C7R9Tap.base A.R.d) w)),
      next.length = max 10 A.z.after → w ≤ A.z.hidden * branches S.q S.m →
      Bill.Caller (A.p S.q S.m) A.G B A.z.mag a₁ A.z.degree next →
      (A.table S next).Completes → A.Result S next B a₁ := by
  intro A S w B a₁ next len ht caller done
  exact A.certified S next len ht Gate.confirmed caller done

end
end Coconut.NoPERationalRecognition
