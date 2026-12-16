import Coconut.NoPERationalRecognition
import Coconut.G6DecodeWeights
import Coconut.D3ExecutedPrice

/-!
# A single NoPE family for G.5, G.6 and the two recognition conventions

The size of the private frame is fixed before the reader is constructed.
The alphabet is used only when assembling a caller for a source machine.
All certificates refer to the same lower continuation and the same leaf.
The executable envelope bounds the actual clock without changing it.
-/

namespace Coconut.NoPEFamily145

open NoPERecognition145 NoPERecognition145.Gate NoPERationalRecognition
open G6RationalDecoder F4UniformMomentRun
open G6CallerWeights (Arm columns)
open G5DeployedSetup.Effective (shape root)
open G6DecoderSize (widthFactor feedFactor half)
open G2DeployedParameters (gain)
open MachineCircuit (branches)
open G3SetupTape (a)
open C7SameNetworkBoot (readerWidth)
open C7R9Tap (base)
open Groups (Group)
open NoPEPostload145 NoPEPostloadRoundedRun

set_option maxRecDepth 16000
set_option maxHeartbeats 850000
set_option quotPrecheck false

/-- Natural constants of a single reader and lower program. None of
these depends on epsilon, the source machine or its input. -/
structure Prices where
  physical : ℕ
  feed : ℕ
  bank : ℕ
  magnitude : ℕ
  degree : ℕ
  rate : ℕ
  count : ℕ
  search : ℕ
  extra : ℕ
  after : ℕ

namespace Prices
variable (c : Prices) (eps : ℚ)

def basic := 3 + c.bank + (Nat.clog 2 (1 + eps.num.natAbs) + 1) +
  c.magnitude + Nat.clog 2 (gain eps) + Nat.clog 2 c.feed
def shortWidth := c.basic eps * (c.degree+5)
def fee := ExecutedPrice.reserve eps (gain eps) c.rate
def costs := G5FixedPrice.Binding.family (c.fee eps)
  (G2ExitGainBits.radiusCoeff (c.shortWidth eps) c.count) c.search
def depth := G5FixedPrice.pad eps (c.costs eps) + 6 + (185 + max 10 c.after)
def growth := G5FixedPrice.bound eps (c.costs eps)

/-- The exact coefficient for the deployed program, including its search. -/
def actual := G5FixedPrice.Binding.sharpCoefficient (c.fee eps) (c.shortWidth eps)
  c.count c.search c.extra c.after eps

def power := 64 * (c.growth eps + 2) *
  (Nat.clog 2 c.physical + 5 + (c.depth eps + 2).log2)

/-- Only a logarithm of the source size occurs in the exponent. -/
def upper (q m : ℕ) := 2 ^ (c.power eps * Nat.clog 2 (2 + q*(m+1)^2))

/-- The reserve for the physical callback also covers the separate
nine-bit surcharge of the native evaluation step. -/
theorem native : c.rate + 9 ≤ c.fee eps := by
  let K : ℚ := gain eps
  have large : 2 < G5FixedPrice.Node.invoice eps K 1 1 := by
    unfold G5FixedPrice.Node.invoice G5FixedPrice.Node.rowCoefficient
    omega
  have h : 2 ≤ Nat.clog 2 (G5FixedPrice.Node.invoice eps K 1 1) := by
    by_contra! lt
    have bad := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp
      (show Nat.clog 2 (G5FixedPrice.Node.invoice eps K 1 1) ≤ 1 by omega)
    rw [pow_one] at bad
    exact (not_le_of_gt large) bad
  unfold fee ExecutedPrice.reserve ExecutedPrice.exponent G5FixedPrice.Node.exponent
  dsimp only [K] at h
  omega

theorem polynomial (q m : ℕ) :
    c.upper eps q m ≤ (2 * (2 + q * (m+1)^2)) ^ c.power eps := by
  have step (n : ℕ) (h : 1 ≤ n) : 2^Nat.clog 2 n ≤ 2*n := by
    cases e : Nat.clog 2 n with
    | zero => rw [pow_zero]; omega
    | succ k =>
      have lt : 2^k < n := by
        by_contra! bad
        have := (Nat.clog_le_iff_le_pow (by decide : 1<2)).mpr bad
        omega
      rw [pow_succ]
      omega
  unfold upper
  rw [Nat.mul_comm (c.power eps),pow_mul]
  exact Nat.pow_le_pow_left (step _ (by omega)) _

end Prices

noncomputable section

/-- Only the last of the 27 live words is new. All J cells are
temporary and lie strictly below the request converter. -/
def C := Successor.C a
def extra (J : ℕ) := 602+J
def d (J : ℕ) := (Reader.actual (extra J)).d
def E (J : ℕ) := C+31+J
def U (J : ℕ) := E J+29+512

theorem capacity (J : ℕ) : C+604+J ≤ readerWidth (d J) := by
  have h : ∀ n j : ℕ, n+604+j = n+(2+(602+j)) := by intros; omega
  rw [h C J]
  exact (G5DeployedSetup.padded_space a (2+extra J)
    C7R6ThresholdProgram.Q C7R6ThresholdProgram.K).2

def P (J : ℕ) : Caller.Plan (d J) a :=
  ⟨C+30,1,G3SetupTape.width_min,le_rfl,
    (show C+30+1 ≤ C+604+J from
      (Nat.add_le_add_left (by decide : 31 ≤ 604) C).trans (Nat.le_add_right _ _)).trans
      (capacity J),by decide⟩

theorem end_eq (J : ℕ) : U J+32 = C+604+J := by
  exact (show ∀ n j : ℕ, n+31+j+29+512+32 = n+604+j by intros; omega) C J

def Q (J : ℕ) : Caller.PulseSpace (P J) :=
  Caller.pulseSpace (P J) (E J) (U J) (Nat.le_add_right (C+31) J) le_rfl
    ((end_eq J).le.trans (capacity J))

theorem size (J : ℕ) : (Q J).w = 28 := rfl

def saved (J : ℕ) : Caller.Idx (P J) := ⟨26,show 26 < 26+1 by decide⟩

theorem placement (J : ℕ) :
    (Caller.source (P J) (saved J)).val = C+30 ∧
    (Caller.backup (P J) (saved J)).val = 95 ∧
    (Q J).E = C+31+J ∧ (Q J).active.val = E J+28 ∧
    (Q J).start = E J+29 ∧ (Q J).U = (Q J).start+512 ∧
    (Q J).U+32 = C+604+J := ⟨rfl,rfl,rfl,rfl,rfl,rfl,end_eq J⟩

def privateFrame (J : ℕ) : Fin J ↪ Fin (base (d J)) where
  toFun j := ⟨C+31+j.val,by
    have hj : C+31+j.val < (Q J).E := Nat.add_lt_add_left j.isLt _
    have cap : (Q J).E ≤ readerWidth (d J) :=
      (Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans
        ((Nat.le_add_right _ _).trans ((Q J).high.trans
          ((Nat.le_add_right _ _).trans (Q J).fit))))
    exact hj.trans_le (cap.trans (Nat.le_add_right _ _))⟩
  inj' _ _ h := Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))

theorem private_range {J : ℕ} (j : Fin J) :
    (P J).Z + (P J).extra ≤ (privateFrame J j).val ∧
    (privateFrame J j).val < (Q J).E :=
  ⟨Nat.le_add_right (C+31) j.val,Nat.add_lt_add_left j.isLt _⟩

/-- The five pieces of the front end that have to be estimated before
pricing. The overhead of the decoder leaf is added by `budget`. -/
structure Spec where
  J : ℕ
  lo : Arm
  depth : ℕ
  cost : ℕ
  search : ℕ

/-! Symbolic reservation for the joint D.3/F.3 program (60c87654).
The number of table labels and the number of live registers are
different quantities. No enumeration of the transition branches
is needed for the address calculation. -/
namespace Front

def tags (standalone pair : ℕ) :=
  16+4096+2*standalone+(104*((pair+13)+5)+31)+2
def labels (standalone pair : ℕ) := tags standalone pair + 2^80
def stackCount := 89+96
def ratio := G3SetupTape.Ratio.a+3
def registers (standalone pair : ℕ) := C7R6StackTable.width (labels standalone pair) 4 stackCount
def frame (standalone pair : ℕ) := ratio + registers standalone pair + 64

theorem bank (standalone pair : ℕ) :
    (Q (frame standalone pair)).E =
      C+31+ratio+registers standalone pair+18+14+32 := by
  exact (show ∀ c r n : ℕ, c+31+(r+n+64) = c+31+r+n+18+14+32 by
    intros; omega) C ratio (registers standalone pair)

/-- Inject any subrange, for example the full packed register file,
into the already allocated temporary region. -/
def segment (J start len : ℕ) (h : start+len ≤ J) : Fin len ↪ Fin (base (d J)) :=
  (show Fin len ↪ Fin J from
    ⟨fun i => ⟨start+i.val,(Nat.add_lt_add_left i.isLt start).trans_le h⟩,
     fun _ _ e => Fin.ext (Nat.add_left_cancel (congrArg Fin.val e))⟩).trans (privateFrame J)

theorem address (J start len : ℕ) (h : start+len ≤ J) (i : Fin len) :
    (segment J start len h i).val = C+31+(start+i.val) ∧
    (P J).Z + (P J).extra ≤ (segment J start len h i).val ∧
    (segment J start len h i).val < (Q J).E :=
  ⟨rfl,private_range (J:=J) ⟨start+i.val,(Nat.add_lt_add_left i.isLt start).trans_le h⟩⟩

def packed (standalone pair : ℕ) :=
  segment (frame standalone pair) ratio (registers standalone pair) (Nat.le_add_right _ 64)

def spec (standalone pair : ℕ) (lo : Arm) (depth cost search : ℕ) : Spec :=
  ⟨frame standalone pair,lo,depth,cost,search⟩

end Front

/-- Extract the width without reducing the entire engine expression. -/
theorem columns_le {n w b : ℕ} {xs : List (Group n w)} (h : columns xs ≤ b) : w ≤ b := h

namespace Spec
variable (s : Spec)

def z := (G6DecodeWeights.budget (Q s.J) s.lo s.depth s.cost s.search).freeze
  (Q s.J) (size s.J)

def reader := Reader.actual (extra s.J)

/-- Record the finite scalar constants once. In particular the search
radius is computed from the original small reader with no successor. -/
def prices : Prices where
  physical := widthFactor (d s.J) 206
  feed := feedFactor (d s.J) s.reader.r 206 s.z.hidden
  bank := Bank.width s.reader.bank
  magnitude := s.z.mag
  degree := s.z.degree
  rate := s.cost
  count := s.z.count
  search := max s.reader.trial s.search
  extra := extra s.J
  after := s.depth

variable (eps : ℚ) (he : 0 < eps)

/-- Adding the endpoint charge happens before the reserve and depth
are chosen. It does not change the topology, degrees or lower width. -/
def parameters := { s.z with rate := s.prices.fee eps }

def design (he : 0 < eps) := Design.actual eps he (extra s.J) (s.parameters eps)

local notation "A₀" => s.design eps he
local notation "pool₀" => G6CallerWeights.fixed (P s.J) ((Q s.J).layout (size s.J))

def exponent (e : ℕ) := G6CallerWeights.bitRate
  (e + G6DecodeWeights.rate (G6DecodeWeights.layout (Q s.J))) pool₀ (A₀).G eps

theorem width_singleton : Bank.width {eps} = Nat.clog 2 (1+eps.num.natAbs)+1 := by
  simp only [Bank.width,Bank.high,Finset.sum_singleton]

include he

theorem basic_eq :
    (A₀).z.basic (A₀).R.d (A₀).R.r (A₀).R.bank eps = s.prices.basic eps := by
  unfold Parameters.basic Bill.basic
  rw [width_singleton]
  rfl

theorem width_eq :
    (A₀).z.shortWidth (A₀).R.d (A₀).R.r (A₀).R.bank eps =
      s.prices.shortWidth eps :=
  congrArg (fun x => x * (s.z.degree+5)) (s.basic_eq eps he)

theorem costs_eq : (A₀).costs = s.prices.costs eps :=
  congrArg (fun w => G5FixedPrice.Binding.family (s.prices.fee eps)
    (G2ExitGainBits.radiusCoeff w s.prices.count) s.prices.search) (s.width_eq eps he)

theorem growth_eq : (A₀).rate = s.prices.growth eps :=
  congrArg (G5FixedPrice.bound eps) (s.costs_eq eps he)

theorem depth_eq : (A₀).G = s.prices.depth eps :=
  congrArg (fun h => G5FixedPrice.pad eps h + 6 + (185 + max 10 s.depth))
    (s.costs_eq eps he)

theorem clock_eq (q m : ℕ) : (A₀).D q m = s.prices.actual eps q m :=
  congrArg (fun w => G5FixedPrice.Binding.sharpCoefficient (s.prices.fee eps)
    w s.prices.count s.prices.search s.prices.extra s.prices.after eps q m) (s.width_eq eps he)

theorem reserve_price :
    ExecutedPrice.reserve eps (gain eps) s.cost ≤ (A₀).costs.b := le_rfl

theorem callback_price :
    s.cost + G5FixedPrice.Node.exponent eps (gain eps) 1 1 ≤ (A₀).costs.b :=
  (Nat.add_le_add_right (Nat.le_add_right s.cost
    (ExecutedPrice.exponent eps (gain eps) (G5FixedPrice.Node.keyLimit eps (gain eps)))) _).trans
      (s.reserve_price eps he)

theorem cut_price :
    max (ExecutedPrice.reserve eps (gain eps) s.cost) (s.cost+9) ≤ (A₀).costs.b :=
  max_le (s.reserve_price eps he) (s.prices.native eps)

theorem square (q m : ℕ) : (A₀).p q m = half (d s.J) (shape q m) :=
  congrArg (fun x => half x (shape q m)) ((A₀).width q m)

theorem extent (q m : ℕ) (hq : 1 ≤ q) :
    branches q m ≤ (A₀).p q m ∧ (A₀).p q m ≤ s.prices.physical * branches q m := by
  rw [s.square eps he]
  exact G6DecoderSize.effective_square (d s.J) m hq

theorem power_eq : 64*((A₀).rate+2) * Bill.growth s.prices.physical (A₀).G =
    s.prices.power eps := by
  rw [s.growth_eq eps he,s.depth_eq eps he]
  rfl

/-- The deployed search and its time bound are unchanged. This second
coefficient is an upper bound obtainable with just integer arithmetic
and the rational epsilon. -/
theorem envelope (q m : ℕ) (hq : 1 ≤ q) :
    (A₀).D q m ≤ s.prices.upper eps q m := by
  obtain ⟨_,eq,small,exp,_⟩ := (A₀).priced q m
  have W := Bill.logarithmic (s.extent eps he q m hq).2 (A₀).G
  have H := exp.trans (Nat.mul_le_mul_left _ W)
  rw [← Nat.mul_assoc,s.power_eq eps he] at H
  unfold Bill.sizeBits at H
  rw [G6DecoderSize.branch_count] at H
  exact (eq.symm.le.trans small).trans (Nat.pow_le_pow_right (by decide : 0 < 2) H)

variable (S : Source)

def layout := Ready.squareLayout S ((A₀).profile S.q S.m)
  ((A₀).width S.q S.m)

theorem fit : C7DeployedLayout.Fits (d s.J) (s.layout eps he S).base.base :=
  G2WaitCommit.readySquare_fits (d s.J) (MachineCircuit.width S.q S.m)
    (Ready.baseShape S.q) (G5DeployedSetup.Effective.root ((A₀).profile S.q S.m) S.q S.m)
    (Ready.enough S ((A₀).profile S.q S.m) ((A₀).width S.q S.m))

variable {r : ℕ} (old : List (Group (base (d s.J)) r))

def next := (Q s.J).engine (size s.J) (s.layout eps he S) (s.fit eps he S)
  (A₀).G eps (gain eps) old (G6DecodeWeights.leaf (Q s.J) S.m)

def denom (D : ℕ) := G6CallerWeights.denominator
  (D * G6DecodeWeights.grid (G6DecodeWeights.layout (Q s.J)) S.m)
  pool₀ ((A₀).p S.q S.m) (A₀).G eps

local notation "next₀" => s.next eps he S old

/-- Static part of the lower continuation. Its denominator can depend
on the source, while the bit factor is fixed before choosing S. -/
structure Lower (D e : ℕ) : Prop where
  len : max 10 old.length = max 10 s.depth
  width : r ≤ s.lo.width * branches S.q S.m
  bill : Bill.Caller ((A₀).p S.q S.m) (A₀).G D s.lo.mag e s.lo.degree old

variable {D e : ℕ}

theorem assembled (h : s.Lower eps he S old D e) :
    (next₀).length = max 10 (A₀).z.after ∧
    columns (next₀) ≤ (A₀).z.hidden * branches S.q S.m ∧
    Bill.Caller ((A₀).p S.q S.m) (A₀).G (s.denom eps he S D)
      (A₀).z.mag (s.exponent eps he e) (A₀).z.degree (next₀) :=
  G6DecodeWeights.assembled (Q s.J) (size s.J) (s.layout eps he S) (s.fit eps he S)
    old s.lo s.depth s.cost s.search ((by decide : 1 ≤ 2).trans S.hq) S.hm he
    (s.square eps he S.q S.m) h.len h.width h.bill

/-- This part is available to the proof of completion. It does not
presuppose the execution on a word. -/
theorem priced (h : s.Lower eps he S old D e) :
    (A₀).PricedTable S (next₀) (s.denom eps he S D) (s.exponent eps he e) := by
  obtain ⟨l,w,b⟩ := s.assembled eps he S old h
  exact (A₀).priced_table S (next₀) l (columns_le w) b

theorem recognize (h : s.Lower eps he S old D e)
    (done : ((A₀).table S (next₀)).Completes) :
    (A₀).Result S (next₀) (s.denom eps he S D) (s.exponent eps he e) := by
  obtain ⟨l,w,b⟩ := s.assembled eps he S old h
  exact threshold_result eps he (extra s.J) (s.parameters eps) S (next₀) l (columns_le w) b done

/-- The same generating function supplies the list in all four
obligations. No source word is passed to this function. -/
def Generator := ∀ _ : Source, Σ r : ℕ, List (Group (base (d s.J)) r)

def Builds (e : ℕ) (gen : s.Generator) : Prop :=
  ∀ T : Source, (∃ B, s.Lower eps he T (gen T).2 B e) ∧
    ((A₀).table T (s.next eps he T (gen T).2)).Completes

theorem family (e : ℕ) (gen : s.Generator) (build : s.Builds eps he e gen) :
    ∀ T : Source, ∃ B,
      let net := s.next eps he T (gen T).2
      ((A₀).table T net).Completes ∧
      (A₀).Result T net (s.denom eps he T B) (s.exponent eps he e) ∧
      (A₀).D T.q T.m = s.prices.actual eps T.q T.m ∧
      (A₀).D T.q T.m ≤ s.prices.upper eps T.q T.m := by
  intro T
  obtain ⟨⟨B,lower⟩,done⟩ := build T
  exact ⟨B,done,s.recognize eps he T (gen T).2 lower done,s.clock_eq eps he T.q T.m,
    s.envelope eps he T.q T.m ((by decide : 1 ≤ 2).trans T.hq)⟩

end Spec

/-- One generator for all machines, with the numerical tariff fixed
even before epsilon. Its bit rate may depend on the chosen depth. -/
def Implemented (s : Spec) : Prop :=
  ∀ (eps : ℚ) (he : 0 < eps), ∃ e gen, s.Builds eps he e gen

theorem uniform (s : Spec) (implemented : Implemented s) :
    ∃ c : Prices, ∀ (eps : ℚ), 0 < eps →
      ∃ A : Design, A.eps = eps ∧ A.rate = c.growth eps ∧ A.G = c.depth eps ∧
      widthFactor A.R.d 206 = c.physical ∧
      (∀ q m, A.D q m = c.actual eps q m) ∧
      (∀ q m, 1 ≤ q → A.D q m ≤ c.upper eps q m) ∧
      ∃ a₁ : ℕ, ∀ S : Source, ∃ (w B : ℕ) (next : List (Group (base A.R.d) w)),
        A.Result S next B a₁ := by
  refine ⟨s.prices,?_⟩
  intro eps he
  obtain ⟨e,gen,build⟩ := implemented eps he
  refine ⟨s.design eps he,rfl,s.growth_eq eps he,s.depth_eq eps he,rfl,
    s.clock_eq eps he,s.envelope eps he,s.exponent eps he e,?_⟩
  intro S
  obtain ⟨B,_,result,_,_⟩ := s.family eps he e gen build S
  exact ⟨_,s.denom eps he S B,s.next eps he S (gen S).2,result⟩

theorem results (s : Spec) (implemented : Implemented s) :
    ∀ eps : ℚ, 0 < eps → ∃ A : Design, A.eps = eps ∧
      ∃ a₁ : ℕ, ∀ S : Source, ∃ (w B : ℕ) (next : List (Group (base A.R.d) w)),
        A.Result S next B a₁ := by
  obtain ⟨_,h⟩ := uniform s implemented
  intro eps he
  obtain ⟨A,eq,_,_,_,_,_,payload⟩ := h eps he
  exact ⟨A,eq,payload⟩

/-- Only the two inequalities are weakened. The deployment, precision
and actual execution including the handoff index are unchanged. -/
theorem trace_upper {eps : ℚ} {S : Source} {p t : ℕ} [Nonempty (Fin p ⊕ Fin p)]
    {I : Installation eps S p t} {μ : ℝ} {D D' a₀ : ℕ}
    (trace : I.TraceAt μ D a₀) (le : D ≤ D') : I.TraceAt μ D' a₀ := by
  intro w
  obtain ⟨exec,k,clock,sharp,poly,low,frames⟩ := trace w
  exact ⟨exec,k,clock,sharp.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ le)),
    poly.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ le)),low,frames⟩

open TapeMachine
open NoPERecognition145.Raw
open RobustCodeStackDecode (symbol)

/-- The existing renumbering with its two cardinalities exposed.
The old control table embeds by castSucc and the non-bit symbols
retain their indices shifted by two. -/
theorem renamed (R : Raw) :
    ∃ S : Source, S.q = R.q+1 ∧ S.m = R.m+2 ∧ Nonempty (R.Renaming S) := by
  classical
  let m := R.m+2
  have hm : 2 ≤ m := Nat.le_add_left _ _
  let other (x : Fin R.m) : Fin m := ⟨x.val+2,Nat.add_lt_add_right x.isLt 2⟩
  let code (x : Fin R.m) := if x = R.bit false then symbol hm false
    else if x = R.bit true then symbol hm true else other x
  have inj : Function.Injective code := by
    intro x y eq
    have hev := congrArg Fin.val eq
    unfold code at hev
    split_ifs at hev <;> simp only [symbol, other, Bool.false_eq_true, if_false, if_true] at hev
      <;> first | (subst_vars; rfl) | exact Fin.ext (by omega)
  have bits : ∀ b, code (R.bit b) = symbol hm b := by
    intro b
    cases b <;> simp [code, Ne.symm R.distinct]
  let u : Fin R.q ↪ Fin (R.q+1) :=
    ⟨fun i => i.castSucc, fun _ _ h => Fin.ext (congrArg (fun j : Fin (R.q+1) => j.val) h)⟩
  let v : Fin R.m ↪ Fin m := ⟨code,inj⟩
  let : Nonempty (Fin R.q) := ⟨R.q₀⟩
  let : Nonempty (Fin R.m) := ⟨R.M.blank⟩
  have lu := Function.leftInverse_invFun u.injective
  have lv := Function.leftInverse_invFun v.injective
  let M : Program (R.q+1) m := ⟨v R.M.blank, fun j x =>
    (R.M.delta (Function.invFun u j) (Function.invFun v x)).map (instruction u v)⟩
  have blank : ∀ b, M.blank ≠ symbol hm b := by
    intro b
    rw [← bits]
    exact inj.ne (R.blank b)
  have halt : ∀ j ∈ R.A.map u, ∀ x, M.delta j x = none := by
    intro j hj x
    obtain ⟨k,hk,rfl⟩ := Finset.mem_map.mp hj
    simp [M, lu k, R.absorbing k hk]
  have hq : 2 ≤ R.q+1 := by have := R.q₀.isLt; omega
  let S : Source := ⟨R.q+1,m,hq,hm,M,u R.q₀,R.A.map u,blank,halt⟩
  have fresh : ∀ k, u k ≠ Fin.last R.q := by
    intro k h
    exact k.isLt.ne (congrArg (fun j : Fin (R.q+1) => j.val) h)
  refine ⟨S,rfl,rfl,⟨⟨u,v,⟨_,fresh⟩,rfl,rfl,bits,?_,?_⟩⟩⟩
  · intro j
    exact Finset.mem_map' u
  · intro j x
    change (R.M.delta (Function.invFun u (u j)) (Function.invFun v (v x))).map _ = _
    rw [lu j,lv x]

/-- Keep the original step number and alphabet bound in the language
interface. The only use of the renaming is at this source boundary. -/
theorem raw_result (s : Spec) (implemented : Implemented s) :
    ∀ eps : ℚ, 0 < eps → ∃ A : Design, A.eps = eps ∧
      ∃ a₁ : ℕ, ∀ R : Raw, ∃ (S : Source) (w B : ℕ) (next : List (Group (base A.R.d) w)),
      S.q = R.q+1 ∧ S.m = R.m+2 ∧ branches S.q S.m = (R.q+1)*(R.m+3)^2 ∧
      A.D S.q S.m ≤ s.prices.upper eps (R.q+1) (R.m+2) ∧
      A.Result S next B a₁ ∧
      ∃ f : R.Renaming S, (∀ x t, S.tape x t = f.config (R.tape x t)) ∧
        (∀ x t, (S.config x t).state ∈ S.A ↔ (R.tape x t).state ∈ R.A) ∧
        (∀ L u, S.Decides L u ↔ R.Decides L u) := by
  intro eps he
  obtain ⟨e,gen,build⟩ := implemented eps he
  refine ⟨s.design eps he,rfl,s.exponent eps he e,?_⟩
  intro R
  obtain ⟨S,hq,hm,⟨f⟩⟩ := renamed R
  obtain ⟨B,_,result,_,bound⟩ := s.family eps he e gen build S
  refine ⟨S,_,s.denom eps he S B,s.next eps he S (gen S).2,hq,hm,?_,?_,result,
    f,f.tape_eq,?_,f.decides_iff⟩
  · rw [G6DecoderSize.branch_count,hq,hm]
  · exact bound.trans_eq (by rw [hq,hm])
  · intro x t
    rw [S.state_eq]
    exact f.accept_iff x t

end
end Coconut.NoPEFamily145
