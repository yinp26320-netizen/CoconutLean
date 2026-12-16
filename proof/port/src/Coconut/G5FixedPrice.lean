import Coconut.G5SingleClock
import Coconut.G5DeployedSetup
import Coconut.G2ExitGainBits

/-! Fixed pricing for the actual G.3–G.6 deployment.

Choose the profile and all scalar cost fields before the input word.
The first budget search uses the unmodified stage, setup and close fields.
Only the rate subsequently depends on the selected exponent. The width
and the ordinary depth are invariant under this change.

The search inequalities and the identification of the effective profile
adapt proofs supplied by the second mathematical lead. -/

namespace Coconut.G5FixedPrice
open G5SingleClock
open G5SharpLoadTime ConstantParserPrefixCost G2DeployedParameters
set_option maxHeartbeats 800000
set_option maxRecDepth 9000

def initialization (f : FixedFields) : ℕ :=
  1 + parserBase f + 32 * (C7R7Loader.publicationCoefficient+2) + 24000

/-- F is G3SetupTape.factor p. L is the rate of the remaining
actual routines, before multiplication by (1+sigma)^3. -/
def preRate (f : FixedFields) (p F L : ℕ) : ℕ :=
  initialization f + baseA f p + baseB p + ratioFactor p 0 + 3*workFactor p 0 +
  71*F + 6001 + L

def choose (p G : ℕ) (eps : ℚ) (F L : ℕ) : Costs :=
  let f := fixed p (gain eps) G eps
  let R := preRate f p F L
  let b : Costs := ⟨initialization f,128*R^3,1,1,0⟩
  { b with rate := R*((config b p G eps).sigma+1)^3 }

theorem major_bound (f : FixedFields) (p F L : ℕ) :
    let R := preRate f p F L
    1+3*major f p R ≤ 128*R^3 := by
  intro R
  have h : 1 ≤ R := by unfold R preRate; omega
  have a : baseA f p ≤ R := by unfold R preRate; omega
  have b : baseB p ≤ R := by unfold R preRate; omega
  have c : ratioFactor p 0 ≤ R := by unfold R preRate; omega
  have d : workFactor p 0 ≤ R := by unfold R preRate; omega
  have e := Nat.mul_le_mul_right R b
  have k := Nat.mul_le_mul_right (R+11) (Nat.mul_le_mul c d)
  have v : R ≤ R^3 := Nat.le_self_pow (by decide) _
  have w : R^2 ≤ R^3 := Nat.pow_le_pow_right h (by decide)
  unfold major
  nlinarith only [a,e,k,v,w,h]

def Paid (P : Program) (p F L : ℕ) : Prop :=
    1+3*P.D p ≤ 2^P.sigma ∧
    P.init = initialization P.fields ∧ F+2 ≤ P.stage ∧ P.setup = 1 ∧
    6001 ≤ P.rate ∧ 71*(F*(1+P.sigma)^3)+2 + L*(P.sigma+1)^3 ≤ P.rate ∧
    3*workFactor p P.sigma+20 ≤ P.rate

theorem paid_of (P : Program) (p F L : ℕ)
    (hi : P.init = initialization P.fields) (hu : P.setup=1)
    (hs : P.stage = 128*(preRate P.fields p F L)^3)
    (he : P.rate = preRate P.fields p F L * (P.sigma+1)^3) : Paid P p F L := by
  let R := preRate P.fields p F L
  change P.rate = R*(P.sigma+1)^3 at he
  change P.stage = 128*R^3 at hs
  have hw : R ≤ R^3 := Nat.le_self_pow (by decide) _
  have h : R ≤ P.rate := he ▸ Nat.le_mul_of_pos_right R (Nat.pow_pos (by omega))
  refine ⟨low_degree P p R 3 (by decide) he.le ((major_bound P.fields p F L).trans hs.ge),
    hi,?_,hu,?_,?_,?_⟩
  · have f : F+2 ≤ R := by unfold R preRate; omega
    rw [hs];omega
  · have e : 6001 ≤ R := by unfold R preRate; omega
    exact e.trans h
  · have e : 71*F+2+L ≤ R := by unfold R preRate; omega
    have t := Nat.mul_le_mul_right ((P.sigma+1)^3) e
    have v : 0<(P.sigma+1)^3 := by positivity
    rw [he,Nat.add_comm 1,←Nat.mul_assoc]
    rw [Nat.add_mul,Nat.add_mul] at t
    omega
  · have e : 3*workFactor p 0+20 ≤ R := by unfold R preRate;omega
    have t := (Nat.mul_le_mul e (Nat.le_self_pow (by decide : 3 ≠ 0) (P.sigma+1))).trans he.ge
    have u : 3*workFactor p 0+20 ≥ 12 := by omega
    have v := Nat.mul_le_mul_right P.sigma u
    rw [Nat.mul_succ] at t
    unfold workFactor ratioFactor at t v ⊢
    omega

theorem retime (c : Costs) (p G R : ℕ) (eps : ℚ) :
    let c' := { c with rate := R*((config c p G eps).sigma+1)^3 }
    (config c' p G eps).rate = R*((config c' p G eps).sigma+1)^3 := by
  intro c'
  change R*((config c p G eps).sigma+1)^3 = _
  have e : c.budgetCoefficient = c'.budgetCoefficient := by
    simp only [c',Costs.budgetCoefficient]
  exact congrArg (fun n => R*(LoaderBudgetSearch.firstBudgetExponent n+1)^3) e

theorem covered (p G F L : ℕ) (eps : ℚ) :
    Paid (config (choose p G eps F L) p G eps) p F L := by
  let f := fixed p (gain eps) G eps
  let R := preRate f p F L
  let b : Costs := ⟨initialization f,128*R^3,1,1,0⟩
  exact paid_of _ p F L rfl rfl rfl (retime b p G R eps)

theorem cost_bound (p G F L : ℕ) (eps : ℚ) :
    let c := choose p G eps F L
    let R := preRate (fixed p (gain eps) G eps) p F L
    c.budgetCoefficient ≤ 512*R^3 := by
  intro c R
  have e : c.init+1 ≤ R := by
    change initialization (fixed p (gain eps) G eps) + 1 ≤ _
    unfold R preRate
    omega
  have u : R ≤ R^3 := Nat.le_self_pow (by decide) _
  change c.init + 3*(128*R^3) + 1 ≤ _
  omega

/-- W can be G2CaptureResidual.bits p G. This is precisely the
cost hypothesis of layout_budget, before choosing the padding. -/
theorem cost_log (p G F L a W : ℕ) (eps : ℚ) (pos : 0<W)
    (small : preRate (fixed p (gain eps) G eps) p F L ≤ 2^(a*W)) :
    (choose p G eps F L).budgetCoefficient.log2 ≤ (9+3*a)*W := by
  have ub := (cost_bound p G F L eps).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left small 3))
  have exactPower : 512*(2^(a*W))^3 = 2^(9 + a*W*3) := by rw [pow_add,pow_mul 2 (a*W) 3];rfl
  rw [exactPower] at ub
  rw [Nat.log2_eq_log_two]
  apply (Nat.log_mono_right (b:=2) ub).trans
  rw [Nat.log_pow (by decide : 1<2)]
  rw [Nat.add_mul,Nat.mul_assoc 3]
  omega
end Coconut.G5FixedPrice

namespace Coconut.G5FixedPrice
open G5SingleClock
open G5SharpLoadTime ConstantParserPrefixCost G2DeployedParameters
open G2CaptureResidual (bits log2_clog log2_bound)
set_option maxHeartbeats 1100000
set_option maxRecDepth 10000

def fixedPrice (eps : ℚ) :=
  1000000 + 64*C7R7Loader.publicationCoefficient +
    6*((gain eps).log2 + eps.num.natAbs.log2 + eps.den.log2)

private theorem poly (p G X Z : ℕ) (hx : 0 < X) (hp : p ≤ X)
    (hw : bits p G ≤ X) (hz : X^4 ≤ Z) :
    baseB p ≤ 900000*Z ∧ ratioFactor p 0 ≤ 100*Z ∧ workFactor p 0 ≤ 300*Z ∧
    prepFactor p + widthFactor p ≤ 200*Z := by
  have w : Nat.clog 2 p ≤ X := by unfold bits at hw; omega
  have w0 : widthFactor p ≤ 57*X := by unfold widthFactor;omega
  have h : prepFactor p ≤ 77*X := by unfold prepFactor;omega
  have x2 : X ≤ X^2 := Nat.le_self_pow (by decide) _
  have x4 := Nat.pow_le_pow_right hx (by decide : 2 ≤ 4)
  have t : termFactor p ≤ 616*X^2 := by
    exact (Nat.mul_le_mul (Nat.mul_le_mul_left 8 hp) h).trans (le_of_eq (by ring))
  have r : rootFactor p ≤ 1315*X^2 := by unfold rootFactor; omega
  have a : termFactor p*rootFactor p ≤ 810040*Z := by
    apply (Nat.mul_le_mul t r).trans
    exact le_trans (le_of_eq (show 616*X^2*(1315*X^2)=810040*X^4 by ring))
      (Nat.mul_le_mul_left _ hz)
  have b : prepFactor p ^ 2 ≤ 5929*X^2 :=
    (Nat.pow_le_pow_left h 2).trans (le_of_eq (by ring))
  have u : Nat.clog 2 (widthFactor p + 2) ≤ widthFactor p + 2 :=
    (Nat.clog_le_iff_le_pow (by decide : 1<2)).mpr (Nat.le_of_lt Nat.lt_two_pow_self)
  have q : ratioFactor p 0 ≤ 100*Z := by unfold ratioFactor;omega
  unfold baseB workFactor;omega

/-- Cubic polynomial from G3SetupTape.factor once its fixed units are multiplied out. -/
def setupCost (J p : ℕ) := J*(1026*(1+p))^3 + 1

theorem setup_bound (J p G : ℕ) :
    setupCost J p ≤ 2^((Nat.clog 2 (J*2052^3+1)+3) * bits p G) := by
  let W := bits p G
  have hw : 0<W := by unfold W bits;omega
  have hp : p ≤ 2^W := (SeedCounter.ceil_log_spec p).trans
    (Nat.pow_le_pow_right (by decide) (by unfold W bits;omega))
  have one : 1 ≤ 2^W := Nat.pow_pos (by decide)
  have big := Nat.pow_le_pow_left (show 1026*(1+p) ≤ 2052*2^W by omega) 3
  let u := J*2052^3+1
  have up : u ≤ 2^(Nat.clog 2 u * W) :=
    (SeedCounter.ceil_log_spec u).trans (Nat.pow_le_pow_right (by decide)
      (Nat.le_mul_of_pos_right _ hw))
  change J*(1026*(1+p))^3 + 1 ≤ 2^((Nat.clog 2 u+3)*W)
  rw [Nat.add_mul,pow_add,Nat.mul_comm 3,pow_mul 2 W 3]
  apply le_trans _ (Nat.mul_le_mul_right _ up)
  unfold u
  rw [Nat.add_mul,one_mul,Nat.mul_assoc,←Nat.mul_pow]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ big) (Nat.pow_pos (Nat.pow_pos (by decide)))

theorem rate_bound (p G F L a : ℕ) (eps : ℚ)
    (hf : F ≤ 2^(a*bits p G)) (hl : L ≤ 2^(a*bits p G)) :
    preRate (fixed p (gain eps) G eps) p F L ≤
      2^((Nat.clog 2 (fixedPrice eps)+ (a+4))*bits p G) := by
  let W := bits p G
  let X := 2^W
  let Z := 2^((a+4)*W)
  have hw : 0<W := by unfold W bits; omega
  have hx : 0<X := by unfold X; positivity
  have hz : 0<Z := by unfold Z; positivity
  have hwx : W ≤ X := Nat.le_of_lt Nat.lt_two_pow_self
  have hp : p ≤ X := (SeedCounter.ceil_log_spec p).trans
    (Nat.pow_le_pow_right (by decide) (by unfold W bits; omega))
  have pow : X^4 ≤ Z := by
    unfold X Z
    rw [←pow_mul,Nat.mul_comm W 4]
    exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (by omega))
  have wz : W ≤ Z := hwx.trans ((Nat.le_self_pow (by decide : 4≠0) X).trans pow)
  obtain ⟨hB,hr,hu,hA⟩ := poly p G X Z hx hp hwx pow
  have hz' : 2^(a*bits p G) ≤ Z :=
    Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (by omega))
  have f := hf.trans hz'
  have l := hl.trans hz'
  have wp : p.log2 ≤ W := (log2_clog p).trans (by unfold W bits;omega)
  have wg : G.log2 ≤ W := (log2_bound (show G ≤ G+2 by omega)).trans (by unfold W bits;omega)
  have c := Nat.le_mul_of_pos_right (fixedPrice eps) hz
  have price : fixedPrice eps ≤ 2^(Nat.clog 2 (fixedPrice eps)*W) :=
    (SeedCounter.ceil_log_spec _).trans (Nat.pow_le_pow_right (by decide)
      (Nat.le_mul_of_pos_right _ hw))
  rw [Nat.add_mul,pow_add]
  apply le_trans _ (Nat.mul_le_mul_right Z price)
  simp only [preRate,initialization,baseA,parserBase,fixedPayloads,fixed,List.map_cons,
    List.map_nil,List.sum_cons,List.sum_nil,binary_length]
  have paid : fixedPrice eps + 999999*(Z-1) ≤ fixedPrice eps*Z := by
    have e : 999999 ≤ fixedPrice eps := by unfold fixedPrice;omega
    have h := Nat.mul_le_mul_right (Z-1) e
    rw [Nat.mul_sub_left_distrib (fixedPrice eps),mul_one] at h
    omega
  unfold fixedPrice at paid ⊢
  omega

/-- The remaining digital routines may be selected once and for all
with rate at most 2^(b*bits p G). The setup price J is independent of p. -/
def priceExp (eps : ℚ) (J b : ℕ) :=
  9+3*(Nat.clog 2 (fixedPrice eps)+(max (Nat.clog 2 (J*2052^3+1)+3) b + 4))

theorem uniform_cost (eps : ℚ) (J b p G L : ℕ)
    (hl : L ≤ 2^(b*bits p G)) :
    (choose p G eps (setupCost J p) L).budgetCoefficient.log2 ≤ priceExp eps J b * bits p G := by
  let a := max (Nat.clog 2 (J*2052^3+1)+3) b
  have f : setupCost J p ≤ 2^(a*bits p G) :=
    (setup_bound J p G).trans (Nat.pow_le_pow_right (by decide)
      (Nat.mul_le_mul_right _ (le_max_left ..)))
  have l : L ≤ 2^(a*bits p G) :=
    hl.trans (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (le_max_right ..)))
  exact cost_log _ _ _ _ _ _ eps (by unfold bits;omega) (rate_bound p G _ L a eps f l)

end Coconut.G5FixedPrice

namespace Coconut.G5FixedPrice
open G5SingleClock
open G5SharpLoadTime ConstantParserPrefixCost G2DeployedParameters
open G2CaptureResidual (bits FitsDepth multiplier padding layout_budget)
open G2CarrierRecovery (slack)
open G2ExitCarrierBound (radius)
set_option maxRecDepth 10000
set_option maxHeartbeats 1200000

/-- All entries are independent of the target machine, the word,
and the padded number of ordinary groups. -/
structure Family where
  J : ℕ       -- setup units times 100
  b : ℕ       -- exponent for the remaining operation costs
  a : ℕ       -- exponent for the short matrix radius
  d : ℕ       -- growth exponent of the small length search
  C : ℕ       -- publication coefficient

def bound (eps : ℚ) (h : Family) := max (priceExp eps h.J h.b) h.a
def pad (eps : ℚ) (h : Family) :=
  padding (multiplier eps (2*bound eps h + 5) h.d h.C)
def allowance (h : Family) (p G : ℕ) := 2^(h.b * bits p G)
def plan (eps : ℚ) (h : Family) (p G : ℕ) :=
  choose p G eps (setupCost h.J p) (allowance h p G)

/-- The count G is the actual final ordinary group count. The matrix
premise concerns only the short table before padding. -/
theorem prepared (eps : ℚ) (h : Family) (p G : ℕ) {r : ℕ} (short : List (Groups.Group p r))
    (large : pad eps h ≤ G)
    (shortBound : (GroupBudget.radius short : ℝ) ≤ 2^(h.a * bits p G)) :
    let P := config (plan eps h p G) p G eps
    Paid P p (setupCost h.J p) (allowance h p G) ∧
    P.sigma ≤ 64*(bound eps h+2)*bits p G ∧
    (∀ n, n+2 + P.D p*(n+2)^7*logN n^2 ≤ LoaderPrefixBudget.positionBudget (n+2) P.sigma) ∧
    ∃ e z : ℕ, (GroupBudget.radius short : ℝ)*(3*(p:ℝ)/2) ≤ (2:ℝ)^e ∧
      radius short 5 ≤ (2:ℝ)^z ∧
      FitsDepth p G (slack h.d (parserTicks P.payloads) (h.C+2) + z + e) := by
  intro P
  let W := bits p G
  let c := plan eps h p G
  have ready : Paid P p (setupCost h.J p) (allowance h p G) := covered ..
  have cost : c.budgetCoefficient.log2 ≤ bound eps h * W :=
    (uniform_cost eps h.J h.b p G (allowance h p G) le_rfl).trans
      (Nat.mul_le_mul_right _ (le_max_left ..))
  have pos : 0 < W := by unfold W bits;omega
  have small : P.sigma ≤ 64*(c.budgetCoefficient.log2+2) :=
    (LoaderBudgetSearch.firstBudgetExponent_spec _).2.1
  have mat : (GroupBudget.radius short : ℝ) ≤ 2^(bound eps h * W) :=
    shortBound.trans (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right _ (le_max_right ..)))
  refine ⟨ready,?_,(fun n => fits_word P p n ready.1),
    layout_budget p G eps c (bound eps h) h.d h.C short cost mat large⟩
  change P.sigma ≤ 64*(bound eps h+2)*W
  rw [Nat.mul_assoc,Nat.add_mul];omega

end Coconut.G5FixedPrice

namespace Coconut.G5FixedPrice
open G5SingleClock
open G5SharpLoadTime G2DeployedParameters
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000

theorem already (r k : ℕ) (h : 6001 ≤ r) (u : 71*k+2 ≤ r) :
    max (max r (71*k+2)) (max 6001 (k+2)) = r := by omega

/-- Scalar fields returned by G5DeployedSetup.Effective.plan_spec for
stage,setup,close,rate supplied by choice c. F = G3SetupTape.factor p.
No local copy of the deployment module is imported. -/
def priced (p G F : ℕ) (eps : ℚ) (c : Costs) (P : Program) : Prop :=
  let f := fixed p (gain eps) G eps
  let s := max (max c.stage (71*F+2)) (F+2)
  let u := max c.setup 1
  let w := LoaderBudgetSearch.firstBudgetExponent (initialization f+(u+c.close+1)*s+1)
  P.init=initialization f ∧ P.stage=s ∧ P.setup=u ∧ P.close=c.close ∧ P.fields=f ∧
  P.rate=max (max c.rate (71*(F*(1+w)^3)+2)) (max 6001 (F*(1+w)^3+2))

/-- The actual profile maxima all disappear. Every field of the priced
program equals that of the unique configuration used by prepared. -/
theorem samePrice (p G F L : ℕ) (eps : ℚ) (P : Program)
    (pr : priced p G F eps (choose p G eps F L) P) :
    P = config (choose p G eps F L) p G eps := by
  let c := choose p G eps F L
  let R := preRate (fixed p (gain eps) G eps) p F L
  let W := config c p G eps
  have h : 71*F+2 ≤ R := by unfold R preRate;omega
  have s : c.stage = 128*R^3 := rfl
  have v : R ≤ R^3 := Nat.le_self_pow (by decide) _
  have st : max (max c.stage (71*F+2)) (F+2) = c.stage := by
    rw [max_eq_left (show 71*F+2 ≤ c.stage by omega),max_eq_left (by omega)]
  have u : max c.setup 1 = c.setup := rfl
  have ok : Paid W p F L := covered ..
  have base : 6001 ≤ c.rate := ok.2.2.2.2.1
  have top : 71*(F*(1+W.sigma)^3)+2 ≤ c.rate :=
    (Nat.le_add_right _ _).trans ok.2.2.2.2.2.1
  have x : max (max c.rate (71*(F*(1+W.sigma)^3)+2)) (max 6001 (F*(1+W.sigma)^3+2)) =
      c.rate := already _ _ base top
  change priced p G F eps c P at pr
  unfold priced at pr
  dsimp only at pr
  rw [st,u] at pr
  obtain ⟨i,j,k,l,b,t⟩ := pr
  have r : P.rate = c.rate := t.trans x
  cases P
  change _ = Program.mk c.init c.stage c.setup c.close (fixed p (gain eps) G eps) c.rate
  dsimp only at i j k l b r
  rw [i,j,k,l,b,r]
  rfl

/-- Extracted price computation is effective, without instantiating
matrix proofs or searching for a second exponent after deployment. -/
theorem familyPrice (eps : ℚ) (h : Family) (p G : ℕ) (P : Program)
    (pr : priced p G (setupCost h.J p) eps (plan eps h p G) P) :
    P = config (plan eps h p G) p G eps ∧
    Paid P p (setupCost h.J p) (allowance h p G) :=
  let e := samePrice p G (setupCost h.J p) (allowance h p G) eps P pr
  ⟨e,e.symm ▸ (covered p G (setupCost h.J p) (allowance h p G) eps)⟩

end Coconut.G5FixedPrice

namespace Coconut.G5FixedPrice.Binding
open G5SingleClock
open G2DeployedParameters G5DeployedSetup
open G5DeployedSetup.Effective (Profile physicalWidth ordinaryCount)
set_option maxHeartbeats 1200000
set_option maxRecDepth 14000

def family (b a d : ℕ) : Family :=
  ⟨G3SetupTape.units (List.finRange 8)*100,b,a,d,C7R7Loader.publicationCoefficient⟩

def shapePrice (eps : ℚ) (h : Family) (extra after : ℕ) : Profile :=
  ⟨extra,pad eps h+6,after,0,1,1,0⟩

def patch (f : Profile) (c : Costs) : Profile :=
  {f with stage := c.stage, setup := c.setup, close := c.close, rate := c.rate}

theorem dimensions (f : Profile) (c : Costs) (q m : ℕ) :
    physicalWidth (patch f c) q m = physicalWidth f q m ∧
    ordinaryCount (patch f c) = ordinaryCount f := by
  simp only [physicalWidth,Effective.root,Effective.padding,ordinaryCount,patch]
  trivial

theorem fields (f : Profile) (c : Costs) (p G : ℕ) (eps : ℚ) :
    priced p G (G3SetupTape.factor p) eps c (Effective.scheduleFor (patch f c) p G eps) :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

def bill (eps : ℚ) (h : Family) (extra after q m : ℕ) : Profile :=
  let f := shapePrice eps h extra after
  let c := plan eps h (physicalWidth f q m) (ordinaryCount f)
  patch f c

theorem before (eps : ℚ) (h : Family) (extra after q m : ℕ) :
    let f := bill eps h extra after q m
    let base := shapePrice eps h extra after
    physicalWidth f q m=physicalWidth base q m ∧ ordinaryCount f=ordinaryCount base ∧
    pad eps h ≤ ordinaryCount f := by
  intro f base
  let c := plan eps h (physicalWidth base q m) (ordinaryCount base)
  have e := dimensions base c q m
  refine ⟨e.1,e.2,?_⟩
  rw [show f=patch base c from rfl,e.2]
  exact (Nat.le_add_right (pad eps h) 6).trans (Nat.le_add_right _ _)

/-- The fields of the actual plan, with both setup maxima, are definitionally
the inputs of samePrice. No theorem about a second profile is needed. -/
theorem quoted (eps : ℚ) (b a d extra after q m : ℕ) :
    let h := family b a d
    let f := bill eps h extra after q m
    let p := physicalWidth f q m
    let G := ordinaryCount f
    priced p G (setupCost h.J p) eps (plan eps h p G) (Effective.plan f eps q m) := by
  intro h f p G
  let base := shapePrice eps h extra after
  let c := plan eps h (physicalWidth base q m) (ordinaryCount base)
  have e := dimensions base c q m
  dsimp only [G,p,f,Effective.plan]
  rw [show bill eps h extra after q m = patch base c from rfl,e.1,e.2]
  exact fields base c _ _ eps

theorem actual (eps : ℚ) (b a d extra after q m : ℕ) :
    let h := family b a d
    let f := bill eps h extra after q m
    let p := physicalWidth f q m
    let G := ordinaryCount f
    let P := Effective.plan f eps q m
    P = config (plan eps h p G) p G eps ∧
    Paid P p (G3SetupTape.factor p) (allowance h p G) ∧
    P.D p = Effective.boundFor f eps q m ∧
    (∀ n, n+2 + P.D p*(n+2)^7*G5SharpLoadTime.logN n^2 ≤
       LoaderPrefixBudget.positionBudget (n+2) P.sigma) := by
  intro h f p G P
  obtain ⟨same,pay⟩ := familyPrice eps h p G P (quoted eps b a d extra after q m)
  exact ⟨same,pay,rfl,fun n => fits_word P p n pay.1⟩

end Coconut.G5FixedPrice.Binding

namespace Coconut.G5FixedPrice

open G5SharpLoadTime ConstantParserPrefixCost G2DeployedParameters
open G2CaptureResidual (bits Covers)
open G2ExitGainBits (radiusCoeff list_radius Entries Budget)
open G5DeployedSetup.Effective (Profile physicalWidth ordinaryCount)

set_option maxHeartbeats 1500000
set_option maxRecDepth 14000


/-- This is a rational calculation on the small length table, performed
before the target layout and the budget exponent are chosen. -/
def radiusBits (z : ℚ) := Nat.clog 2 ⌈z⌉₊

theorem radiusBits_spec (z : ℚ) : (z:ℝ) ≤ 2^radiusBits z := by
  have ez : (z:ℝ) ≤ (⌈z⌉₊:ℝ) := by exact_mod_cast (Nat.le_ceil z)
  unfold radiusBits
  exact ez.trans (by exact_mod_cast (Nat.le_pow_clog (by decide : 1<2) ⌈z⌉₊))

section SmallTable
open C7FixedTrialToRecords
variable {q h : ℕ} (P : C7R6SearchBank.Ports q) (work : List (Groups.Group q h)) (m : ℕ)

noncomputable def trialBits :=
  radiusBits (GroupBudget.radius (C7R8DualPayload.rows (C7R8DualPayload.common m q)
    (C7R4CommonRead.table m work P.archive)))

theorem trial_bound : G2CaptureResidual.searchFactor P work m ≤ (2:ℝ)^trialBits P work m :=
  radiusBits_spec _

end SmallTable

theorem short_radius {p r : ℕ} (G w count : ℕ) (gs : List (Groups.Group p r))
    (size : gs.length ≤ count) (h : ∀ g∈gs, Entries (w * bits p G) g) :
    (GroupBudget.radius gs : ℝ) ≤ 2^(radiusCoeff w count * bits p G) := by
  have one : 1 ≤ bits p G := by unfold bits; omega
  have b := list_radius gs _ h
  have c := Nat.mul_le_mul_left (2+6*(w*bits p G)) size
  have d : (2+6*(w*bits p G))*gs.length ≤ radiusCoeff w count * bits p G := by
    have e := Nat.mul_le_mul_right count one
    unfold radiusCoeff
    nlinarith only [c,e,one]
  exact_mod_cast b.trans (pow_le_pow_right₀ (by norm_num) d)

namespace Binding

/-- The single profile that is used in both the price proof and the
matrix estimate. Its parameters are independent of any trajectory. -/
def profile (eps : ℚ) (b w count d extra after q m : ℕ) : Profile :=
  bill eps (family b (radiusCoeff w count) d) extra after q m


/-- This has exactly the type expected of the executable upper bound in
NoPERecognition145.BoundedDeployments once the program constants are set. -/
def sharpCoefficient (b w count d extra after : ℕ) (eps : ℚ) (q m : ℕ) : ℕ :=
  G5DeployedSetup.Effective.boundFor (profile eps b w count d extra after q m) eps q m

def deadlineCoefficient (b w count d extra after : ℕ) (eps : ℚ) (q m : ℕ) : ℕ :=
  3 * 2^8 * sharpCoefficient b w count d extra after eps q m

theorem coefficients (b w count d extra after : ℕ) (eps : ℚ) (q m : ℕ) :
    let f := profile eps b w count d extra after q m
    let p := physicalWidth f q m
    let P := G5DeployedSetup.Effective.plan f eps q m
    P.D p = sharpCoefficient b w count d extra after eps q m ∧
    P.C p = deadlineCoefficient b w count d extra after eps q m :=
  ⟨rfl,rfl⟩

theorem schedule (b w count d extra after : ℕ) (eps : ℚ) (q m : ℕ) :
    let f := profile eps b w count d extra after q m
    let h := family b (radiusCoeff w count) d
    let p := physicalWidth f q m
    let G := ordinaryCount f
    f.extra = extra ∧ f.reserved = pad eps h + 6 ∧ f.successor = after ∧
    p = physicalWidth (shapePrice eps h extra after) q m ∧
    G = pad eps h + 6 + (185 + max 10 after) := by
  intro f h p G
  have pr := before eps h extra after q m
  exact ⟨rfl,rfl,rfl,pr.1,pr.2.1⟩

theorem price (eps : ℚ) (b w count d extra after q m : ℕ) :
    let h := family b (radiusCoeff w count) d
    let f := profile eps b w count d extra after q m
    let p := physicalWidth f q m
    let G := ordinaryCount f
    let P := G5DeployedSetup.Effective.plan f eps q m
    P = config (plan eps h p G) p G eps ∧
    Paid P p (G3SetupTape.factor p) (allowance h p G) ∧
    P.D p = G5DeployedSetup.Effective.boundFor f eps q m ∧
    P.D p ≤ 2^P.sigma ∧
    P.sigma ≤ 64*(bound eps h+2)*bits p G ∧
    (∀ n, n+2 + P.D p*(n+2)^7*logN n^2 ≤
      LoaderPrefixBudget.positionBudget (n+2) P.sigma) ∧
    ∀ {r : ℕ} (short rows : List (Groups.Group p r)), Covers short rows →
      short.length ≤ count → (∀ g∈short, Entries (w * bits p G) g) →
        Budget rows 5 G d (parserTicks P.payloads) C7R7Loader.publicationCoefficient := by
  intro h f p G P
  obtain ⟨same,pay,eq,all⟩ := actual eps b (radiusCoeff w count) d extra after q m
  have boundD : P.D p ≤ 2^P.sigma := by
    have hb : 1+3*P.D p ≤ 2^P.sigma := pay.1
    omega
  have large : pad eps h ≤ G := (before eps h extra after q m).2.2
  have cost := uniform_cost eps h.J h.b p G (allowance h p G) le_rfl
  have costs : (plan eps h p G).budgetCoefficient.log2 ≤ bound eps h * bits p G :=
    cost.trans (Nat.mul_le_mul_right _ (le_max_left ..))
  refine ⟨same,pay,eq,boundD,?_,all,?_⟩
  · have pos : 0 < bits p G := by unfold bits; omega
    have s : P.sigma ≤ 64*((plan eps h p G).budgetCoefficient.log2+2) := by
      change P = config (plan eps h p G) p G eps at same
      rw [same]
      exact (LoaderBudgetSearch.firstBudgetExponent_spec _).2.1
    rw [Nat.mul_assoc,Nat.add_mul]
    omega
  · intro r short rows cover size ent
    obtain ⟨_,_,_,e,z,cap,hz,hs⟩ :=
      prepared eps h p G short large (short_radius G w count short size ent)
    change P = config (plan eps h p G) p G eps at same
    rw [same]
    exact ⟨short,e,z,cover,cap,hz,hs⟩

end Binding


/-- The price for setup and the remaining allowance are simultaneous. -/
theorem Paid.allow {P : Program} {p F L : ℕ} (paid : Paid P p F L) :
    71*(F*(1+P.sigma)^3)+2 + L ≤ P.rate ∧ L ≤ P.rate := by
  have full := paid.2.2.2.2.2.1
  have h : L ≤ L*(P.sigma+1)^3 := Nat.le_mul_of_pos_right _ (by positivity)
  omega

/-- The two setup transitions are already included at the entry.
The bound gives exactly the argument used by G5SingleClock.from_entry,
with the ratio work and any further dispatches charged after T. -/
theorem Paid.setup_cost {P : Program} {p L n T R rest : ℕ}
    (paid : Paid P p (G3SetupTape.factor p) L)
    (ht : T ≤ G3SetupTape.ticks p n P.sigma)
    (hr : R ≤ G3SetupTape.Ratio.ticks p n P.sigma)
    (later : rest ≤ L*(P.sigma+1)^3*(n+2)^6*logN n) :
    2+T+(R+rest) ≤ extra P n := by
  have rate : 71*G3SetupTape.fixedFactor p P.sigma + L*(P.sigma+1)^3 + 2 ≤ P.rate := by
    have full := paid.2.2.2.2.2.1
    unfold G3SetupTape.fixedFactor
    omega
  have pair := (G3SetupTape.Ratio.together p n P.sigma T R ht hr).2
  have charged := G5DeployedSetup.setup_rate P n (T+R) rest _ _ rate pair later
  simpa only [Nat.add_assoc] using charged

theorem bits_five (p G : ℕ) : 5 ≤ bits p G := by
  have h : 1 ≤ (G+2).log2 :=
    (show 1 ≤ Nat.log2 2 by
      have e : (2^1:ℕ).log2 = 1 := by
        rw [Nat.log2_eq_log_two, Nat.log_pow (by decide : 1<2)]
      exact e.ge).trans
      (G2CaptureResidual.log2_bound (by omega : 2 ≤ G+2))
  unfold bits
  omega

/-- This coefficient is the left side of the rate hypothesis of
F3CoefficientRun.Supply.rate_ok, with A = widthFactor p. -/
def nativeRate (p : ℕ) := 512*(6*(widthFactor p+17))^2

theorem native_bound (p G : ℕ) : nativeRate p ≤ 2^(8*bits p G) := by
  let W := bits p G
  have pos : 5 ≤ W := bits_five p G
  have l : Nat.clog 2 p ≤ W := by unfold W bits; omega
  have e : W < 2^W := Nat.lt_two_pow_self
  have w : 6*(widthFactor p+17) ≤ 512*2^W := by unfold widthFactor; omega
  calc
    nativeRate p ≤ 512*(512*2^W)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left w 2)
    _ = 2^(9+(9+W)*2) := by
      rw [pow_add 2 9 ((9+W)*2),pow_mul 2 (9+W) 2,pow_add 2 9 W]
      rfl
    _ ≤ 2^(8*W) := Nat.pow_le_pow_right (by decide) (by omega)

/-- A is the number of feedback passes per local instruction; the
extra one accounts for the separate transition to the product table. -/
theorem coefficient_rate {P : Program} {h : Family} {p G F A a : ℕ}
    (paid : Paid P p F (allowance h p G))
    (physical : A+1 ≤ 2^(a*bits p G)) (room : a+8 ≤ h.b) :
    (A+1)*nativeRate p ≤ P.rate := by
  calc
    _ ≤ 2^(a*bits p G) * 2^(8*bits p G) := Nat.mul_le_mul physical (native_bound p G)
    _ = 2^((a+8)*bits p G) := by rw [Nat.add_mul,pow_add]
    _ ≤ allowance h p G := Nat.pow_le_pow_right (by decide)
      (Nat.mul_le_mul_right _ room)
    _ ≤ _ := paid.allow.2

/-- Apply Supply.native_le to the local product and division intervals
first. The local padding pass has positive length, including on the
zero digit, so a single setup transition fits without an extra macro. -/
theorem coefficient_time {P : Program} {p n A M ticks : ℕ}
    (price : (A+1)*nativeRate p ≤ P.rate) (pos : 1 ≤ ticks)
    (native : ticks ≤ M * (nativeRate p * (n+2)^4 * logN n * logN n)) :
    1 + A*ticks ≤ M * (scan P n * logN n) := by
  calc
    1+A*ticks ≤ (A+1)*ticks := by rw [Nat.add_mul,one_mul]; omega
    _ ≤ (A+1) * (M * (nativeRate p * (n+2)^4 * logN n * logN n)) :=
      Nat.mul_le_mul_left _ native
    _ = M * ((A+1)*nativeRate p * (n+2)^4 * logN n * logN n) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ price)))

open DecodePrecisionSchedule (queryBits)

/-- Square cost of the two counter conversions and the little-endian
request. The root program uses its own term of the same PREP budget. -/
theorem request_width {n j : ℕ} (p : ℕ) (hj : j<n) :
    j+(3+Nat.clog 2 n)+queryBits p n+1 ≤ 3*(waitCount p n+1) := by
  have a := G2CaptureResidual.length_le_bits p n
  have b : Nat.clog 2 n ≤ n :=
    (Nat.clog_le_iff_le_pow (by decide : 1<2)).mpr (Nat.le_of_lt Nat.lt_two_pow_self)
  unfold waitCount SeedCounter.rounds
  omega

theorem preparation {P : Program} {p n j A B req pulses other : ℕ}
    (hj : j<n) (paidR : 9*B ≤ P.rate) (paidP : 20*A ≤ P.rate)
    (request : req ≤ B * (j+(3+Nat.clog 2 n)+queryBits p n+1)^2)
    (pulse : pulses ≤ 20*(rootTerms p n * (rootBits p n+1))*(n+2))
    (rest : other ≤ extra P n) :
    req + A*pulses + other ≤
      ((waitCount p n+1)^2 + rootTerms p n * (rootBits p n+1)) * (P.rate*(n+2)^4) +
      extra P n := by
  have lr : 9*B ≤ P.rate*(n+2)^4 := paidR.trans (Nat.le_mul_of_pos_right _ (by positivity))
  have lp : 20*A*(n+2) ≤ P.rate*(n+2)^4 :=
    Nat.mul_le_mul paidP (Nat.le_self_pow (by decide) _)
  rw [Nat.add_mul]
  refine Nat.add_le_add (Nat.add_le_add ?_ ?_) rest
  · calc
      req ≤ B*(3*(waitCount p n+1))^2 :=
        request.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (request_width p hj) 2))
      _ = (waitCount p n+1)^2 * (9*B) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ lr
  · calc
      A*pulses ≤ A*(20*(rootTerms p n * (rootBits p n+1))*(n+2)) :=
        Nat.mul_le_mul_left _ pulse
      _ = rootTerms p n * (rootBits p n+1) * (20*A*(n+2)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ lp

end Coconut.G5FixedPrice

namespace Coconut.G5FixedPrice.Node
open DyadicKeyFromFingerprint (targetBits)
open private DyadicKeyFromFingerprint.scaleCoeff DyadicKeyFromFingerprint.baseDenominator
  DyadicKeyFromFingerprint.denominatorFloor DyadicKeyFromFingerprint.numeratorCoeff
  from Coconut.DyadicKeyFromFingerprint

/-- A rational majorant independent of the width, hence can be used
before assigning the source PC space or any coefficient literals. -/
def keyPrice (eps K : ℚ) : ℚ :=
  let c := min 1 (eps^2)
  let U := (7*(K^2+eps)/2+4)/(2*c)+2
  2 + (3*K+2)/c + K*U/(4*c^2)

def keyLimit (eps K : ℚ) := Nat.clog 2 (max 1 ⌈keyPrice eps K⌉₊)

theorem key_bound {eps K : ℚ} (he : 0<eps) (hk : 0<K) {p : ℕ} (hp : 0<p) :
    DyadicKeyFromFingerprint.widthFactor p eps K ≤ keyPrice eps K := by
  have hp' : (1:ℚ) ≤ p := by exact_mod_cast hp
  have ha : DyadicKeyFromFingerprint.scaleCoeff p eps K ≤ K^2+eps :=
    div_le_self (by positivity) hp'
  have hs : DyadicKeyFromFingerprint.numeratorCoeff p K ≤ K :=
    div_le_self hk.le hp'
  have h0 : 0 < DyadicKeyFromFingerprint.scaleCoeff p eps K := by
    unfold DyadicKeyFromFingerprint.scaleCoeff;positivity
  have h1 : 0 < DyadicKeyFromFingerprint.numeratorCoeff p K := by
    unfold DyadicKeyFromFingerprint.numeratorCoeff;positivity
  have hc : min 1 (eps^2) ≤ DyadicKeyFromFingerprint.denominatorFloor p eps K := by
    unfold DyadicKeyFromFingerprint.denominatorFloor DyadicKeyFromFingerprint.baseDenominator
    exact min_le_min le_rfl (le_add_of_nonneg_left (by positivity))
  have hd : 0 < min 1 (eps^2) := by positivity
  have h2 := hd.trans_le hc
  unfold DyadicKeyFromFingerprint.widthFactor keyPrice
  dsimp only
  gcongr

theorem uniform_offset {eps K : ℚ} (he : 0<eps) (hk : 0<K) {p : ℕ} (hp : 0<p) (u : ℕ) :
    targetBits p eps K u ≤ u + keyLimit eps K := by
  unfold targetBits keyLimit
  have h := max_le_max (le_refl (1:ℕ)) (Nat.ceil_mono (key_bound he hk hp))
  exact Nat.add_le_add_left (Nat.clog_mono_right _ h) _

open G2CaptureResidual (bits)
open G5SharpLoadTime (widthFactor)

/-- Right side of D3MomentRecordTape.Configured.Routed.perRate, including
the two dispatch steps of F3CoefficientRun.RoutedRun.rate. This excludes
the additional cost of executing the rational endpoint routines. -/
def perRate (p : ℕ) (eps K : ℚ) :=
  2 + (2*widthFactor p + 18 + 2000*(widthFactor p + targetBits p eps K 0 + 20)^3)

def rowCoefficient (eps K : ℚ) := 134 + 2000*(77 + keyLimit eps K)^3

end Coconut.G5FixedPrice.Node

namespace Coconut.G5FixedPrice.Node
open G5SharpLoadTime G2DeployedParameters
open G2CaptureResidual (bits)
open ParameterEvaluationPrecision (nodeBits weightBits)
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000

def limb (p : ℕ) (eps K : ℚ) := widthFactor p + keyLimit eps K + 20
def scalarLimb (eps K : ℚ) := 77 + keyLimit eps K

/-- A fixed overhead A for each routed tick and an allowance E times
the cube of the bit width for each separately executed endpoint.
The two dispatches are in perRate. -/
def needed (p : ℕ) (eps K : ℚ) (A E : ℕ) :=
  A * perRate p eps K + 6*E*(limb p eps K)^3 + 512*(32*limb p eps K)^2

def invoice (eps K : ℚ) (A E : ℕ) :=
  A * rowCoefficient eps K + 6*E*(scalarLimb eps K)^3 + 512*(32*scalarLimb eps K)^2

def exponent (eps K : ℚ) (A E : ℕ) := Nat.clog 2 (invoice eps K A E)+3

theorem need_bound {eps K : ℚ} (he : 0<eps) (hk : 0<K) {p : ℕ} (hp : 0<p) (G A E : ℕ) :
    needed p eps K A E ≤ 2^(exponent eps K A E * bits p G) := by
  let W := bits p G
  let X := 2^W
  have hw : 0<W := by unfold W bits;omega
  have hx : 0<X := by unfold X; positivity
  have u : Nat.clog 2 p ≤ X := (show Nat.clog 2 p ≤ W by unfold W bits;omega).trans
    (Nat.le_of_lt Nat.lt_two_pow_self)
  have w : widthFactor p ≤ 57*X := by unfold widthFactor;omega
  have q := uniform_offset he hk hp 0
  have o := Nat.le_mul_of_pos_right (keyLimit eps K) hx
  have s : limb p eps K ≤ scalarLimb eps K*X := by
    unfold limb scalarLimb
    rw [Nat.add_mul]; omega
  have v := Nat.mul_le_mul_left 2000 (Nat.pow_le_pow_left s 3)
  rw [Nat.mul_pow,←Nat.mul_assoc] at v
  have t := Nat.le_self_pow (by decide : 3≠0) X
  have hr : perRate p eps K ≤ rowCoefficient eps K * X^3 := by
    have g := Nat.mul_le_mul_left 2000 (Nat.pow_le_pow_left
      (show widthFactor p + DyadicKeyFromFingerprint.targetBits p eps K 0 + 20 ≤ limb p eps K by
        unfold limb;omega) 3)
    unfold rowCoefficient perRate
    unfold scalarLimb at v
    rw [Nat.add_mul]; omega
  have coeff : invoice eps K A E ≤ 2^(Nat.clog 2 (invoice eps K A E)*W) :=
    (SeedCounter.ceil_log_spec _).trans (Nat.pow_le_pow_right (by decide)
      (Nat.le_mul_of_pos_right _ hw))
  unfold exponent
  rw [Nat.add_mul,pow_add,Nat.mul_comm 3,pow_mul 2 _ 3]
  apply le_trans _ (Nat.mul_le_mul_right (X^3) coeff)
  unfold invoice needed
  rw [Nat.add_mul,Nat.add_mul,Nat.mul_assoc A,Nat.mul_assoc (6*E),Nat.mul_assoc 512]
  refine Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ hr)
    (Nat.mul_le_mul_left _ ?_)) (Nat.mul_le_mul_left _ ?_)
  · rw [←Nat.mul_pow];exact Nat.pow_le_pow_left s _
  · refine le_trans ?_ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hx (by decide : 2 ≤ 3)))
    rw [←Nat.mul_pow,Nat.mul_assoc 32]
    exact Nat.pow_le_pow_left (Nat.mul_le_mul_left _ s) _

/-- The routed tick and endpoint prices may grow with p and G.
Only their common exponent is chosen before the profile. -/
theorem paid {eps K : ℚ} (he : 0<eps) (hk : 0<K)
    {P : Program} {p G F A E a : ℕ} {h : Family} (hp : 0<p)
    (bill : Paid P p F (allowance h p G))
    (tick : A ≤ 2^(a*bits p G)) (callback : E ≤ 2^(a*bits p G))
    (room : a + exponent eps K 1 1 ≤ h.b) :
    needed p eps K A E ≤ P.rate := by
  let H := 2^(a*bits p G)
  have pos : 0<H := by unfold H; positivity
  calc
    needed p eps K A E ≤ H * needed p eps K 1 1 := by
      have scale (t u v : ℕ) : A*t+6*E*u+v ≤ H*(1*t+6*1*u+v) := by
        rw [Nat.mul_add,Nat.mul_add,one_mul,Nat.mul_one,← Nat.mul_assoc H 6,
          Nat.mul_comm H 6]
        exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right _ tick)
          (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 6 callback)))
          (Nat.le_mul_of_pos_left _ pos)
      exact scale _ _ _
    _ ≤ H * 2^(exponent eps K 1 1 * bits p G) :=
      Nat.mul_le_mul_left _ (need_bound he hk hp G 1 1)
    _ = 2^((a+exponent eps K 1 1)*bits p G) := by rw [Nat.add_mul,pow_add]
    _ ≤ allowance h p G := Nat.pow_le_pow_right (by decide)
      (Nat.mul_le_mul_right _ room)
    _ ≤ _ := bill.allow.2

theorem calls (n : ℕ) : n*((if n=1 then 0 else 1)+1) ≤ n*2 :=
  Nat.mul_le_mul_left _ (by split <;> decide)

/-- Connect a concrete list of per-row charges and a second list of
actual endpoint costs. Their total need not be a known polynomial. -/
theorem evaluations (P : Program) (p n A E : ℕ) (eps K : ℚ)
    (hn : 0<n) (price : needed p eps K A E ≤ P.rate)
    (mixed ends : List ℕ) (total : ℕ)
    (len : mixed.length = n)
    (localRow : ∀ t ∈ mixed, t ≤ (perRate p eps K - 2) * (n+2)^4 * logN n)
    (calls : ends.length ≤ n*2)
    (localEnd : ∀ t ∈ ends, t ≤ E*(limb p eps K*(n+2)*logN n)^3)
    (measured : total ≤ A*(2+mixed.sum)+ends.sum) :
    total ≤ n*(max (nodeBits p n) (weightBits p n)+1)*scan P n := by
  let N := n+2
  let L := logN n
  let U := limb p eps K
  let R := perRate p eps K
  have l : 0<L := Nat.clog_pos (by decide : 1<2) (by omega : 2≤n+2)
  have m : mixed.sum ≤ n*((R-2)*N^4*L) := by
    simpa only [len,smul_eq_mul] using List.sum_le_card_nsmul mixed _ localRow
  have h : 0<n*N^4*L := Nat.mul_pos (Nat.mul_pos hn (Nat.pow_pos (by unfold N;omega))) l
  have hm : 2+mixed.sum ≤ n*(R*N^4*L) := by
    have w : R = 2+(R-2) := by unfold R perRate;omega
    conv_rhs => rw [w]
    rw [Nat.add_mul,Nat.add_mul,Nat.mul_add]
    have e : n*(2*N^4*L) = 2*(n*N^4*L) := by ring
    omega
  have e : ends.sum ≤ n*2*(E*(U*N*L)^3) := by
    simpa only [smul_eq_mul] using (List.sum_le_card_nsmul ends _ localEnd).trans
      (show ends.length • (E*(U*N*L)^3) ≤ _ from Nat.mul_le_mul_right _ calls)
  have he : n*2*(E*(U*N*L)^3) ≤ n*(6*E*U^3*N^4*L) := by
    calc
      _ = (n*2*E*U^3*N^3*L)*L^2 := by ring
      _ ≤ (n*2*E*U^3*N^3*L)*(3*N) := Nat.mul_le_mul_left _ (log_square n)
      _ = _ := by ring
  have bill : A*R+6*E*U^3 ≤ P.rate := (Nat.le_add_right ..).trans price
  apply le_trans _ (Nat.mul_le_mul_right (scan P n)
    (Nat.le_mul_of_pos_right n (Nat.succ_pos _)))
  apply measured.trans
  apply (Nat.add_le_add (Nat.mul_le_mul_left A hm) (e.trans he)).trans
  apply le_trans _ (Nat.mul_le_mul_left n (Nat.mul_le_mul_right L (Nat.mul_le_mul_right (N^4) bill)))
  exact le_of_eq (by ring)

end Coconut.G5FixedPrice.Node
