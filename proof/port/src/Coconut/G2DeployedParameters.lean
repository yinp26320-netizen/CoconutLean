import Coconut.C7DeployedLayout
import Coconut.PostC7BudgetSetup
import Coconut.BosBounds

set_option backward.isDefEq.respectTransparency false

/-!
# Binding the six G.2 parameters to the deployed C.7 program

For the 145-page manuscript, pp. 64, 66, 72 and 114. Choose a target
layout, the C.7 program and its caller, and the cost coefficients
before the word. The gain and the rational data follow from positive
epsilon and the square half-width. The ordinary group count comes from
the actual table. The sixth field comes from the fixed G.5 program.

`from_empty_kv_machine` allocates the target, and `from_empty_kv` also
accepts an existing fitting layout. For a different caller use
`from_empty_kv_machine_with` or `from_empty_kv_with`. Both count all
caller rows and run the resulting network from empty KV.

The deployed network has two read
blocks, two clock blocks, the guard and candidate rows, then a linear
commit. Its hidden scales and every cache entry belong to this network.
`Execution.field_path` connects the parser and release observations.
`BudgetRead` transports the existing nonempty budget write.

The budget specialization covers the exact trajectory through the write
or empty cleanup. An arbitrary caller receives the first step and can use
`Execution.follow_idle` or `Execution.follow_preserved` for later steps. The final block here is the exact paired-state commit.
Arbitrary-input residual cleaning, the complete setup and query program,
bounds for future instructions and target execution are outside the claim.
-/

/-! ## Integer gain and the five lower bounds -/

namespace Coconut.G2DeployedParameters

/-- This fixed integer gain depends only on the normalization epsilon. -/
def gain (eps : ℚ) : ℕ := BosBounds.chosenGain eps

theorem gain_bos (eps : ℚ) (hp : 0 < eps) :
    BosBounds.GainBudget eps (gain eps) :=
  BosBounds.chosenGain_budget hp

theorem gain_pos (eps : ℚ) (hp : 0 < eps) : 0 < gain eps := by
  exact_mod_cast (gain_bos eps hp).1

theorem gain_budget (eps : ℚ) (hp : 0 < eps) :
    4*eps*(9+eps) ≤ (gain eps : ℚ)^2 ∧
    8*eps ≤ (gain eps : ℚ)^2 ∧
    8*eps^2 ≤ (gain eps : ℚ)^2 ∧
    2 ≤ (gain eps : ℚ)^2 ∧
    eps*(2+16*(1+eps)) ≤ (gain eps : ℚ)^2 := by
  obtain ⟨hpos,h₁,h₂,h₃,h₄⟩ := gain_bos eps hp
  refine ⟨h₁,h₂,h₃,h₄,?_⟩
  have lower : 4*(eps+1) ≤ (gain eps : ℚ) := Nat.le_ceil _
  have square := (sq_le_sq₀ (by positivity : 0 ≤ 4*(eps+1)) hpos.le).mpr lower
  nlinarith

theorem gain_budget_real (eps : ℚ) (hp : 0 < eps) :
    4*(eps : ℝ)*(9+eps) ≤ (gain eps : ℝ)^2 ∧
    8*(eps : ℝ) ≤ (gain eps : ℝ)^2 ∧
    8*(eps : ℝ)^2 ≤ (gain eps : ℝ)^2 ∧
    2 ≤ (gain eps : ℝ)^2 ∧
    (eps : ℝ)*(2+16*(1+eps)) ≤ (gain eps : ℝ)^2 := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := gain_budget eps hp
  exact ⟨by exact_mod_cast h₁,by exact_mod_cast h₂,by exact_mod_cast h₃,
    by exact_mod_cast h₄,by exact_mod_cast h₅⟩

end Coconut.G2DeployedParameters

/-! ## A common denominator for the scale recurrence -/

namespace Coconut.G2DeployedParameters

/-- The two rational factors in the exact waiting-scale recurrence. -/
def waitBias (eps : ℚ) (K : ℕ) : ℚ := eps / (K:ℚ)^2

def waitBeta (eps : ℚ) (K : ℕ) : ℚ := eps^2 / (K:ℚ)^2

/-- Least common multiple of the four reduced denominators. -/
def commonDen (eps : ℚ) (p K : ℕ) : ℕ :=
  Nat.lcm (Nat.lcm (waitBeta eps K).den ((1+waitBias eps K)/(p:ℚ)).den)
    (Nat.lcm ((1:ℚ)/p).den (waitBias eps K/(p:ℚ)).den)

def Clears (q : ℕ) (x : ℚ) : Prop := ∃ z : ℤ, (q:ℚ)*x=(z:ℚ)

structure Denominates (eps : ℚ) (p K q : ℕ) : Prop where
  positive : 0<q
  beta : Clears q (waitBeta eps K)
  onePlus : Clears q ((1+waitBias eps K)/(p:ℚ))
  one : Clears q ((1:ℚ)/p)
  bias : Clears q (waitBias eps K/(p:ℚ))

private theorem clears_of_dvd (x : ℚ) (q : ℕ) (h : x.den ∣ q) : Clears q x := by
  obtain ⟨a,rfl⟩ := h
  refine ⟨(a:ℤ)*x.num,?_⟩
  have pos : 0 < (x.den:ℚ) := by exact_mod_cast x.den_pos
  have eq : x*(x.den:ℚ)=(x.num:ℚ) := (eq_div_iff pos.ne').mp x.num_div_den.symm
  rw [Nat.cast_mul,Int.cast_mul,Int.cast_natCast,←eq]
  ring

theorem denominator (eps : ℚ) (p K : ℕ) : Denominates eps p K (commonDen eps p K) := by
  unfold commonDen
  constructor
  · exact Nat.lcm_pos (Nat.lcm_pos (Rat.den_pos _) (Rat.den_pos _)) (Nat.lcm_pos (Rat.den_pos _) (Rat.den_pos _))
  · exact clears_of_dvd _ _ ((Nat.dvd_lcm_left _ _).trans (Nat.dvd_lcm_left _ _))
  · exact clears_of_dvd _ _ ((Nat.dvd_lcm_right _ _).trans (Nat.dvd_lcm_left _ _))
  · exact clears_of_dvd _ _ ((Nat.dvd_lcm_left _ _).trans (Nat.dvd_lcm_right _ _))
  · exact clears_of_dvd _ _ ((Nat.dvd_lcm_right _ _).trans (Nat.dvd_lcm_right _ _))

def PositiveNumerator (q : ℕ) (x : ℚ) : Prop := ∃ n : ℕ, 0<n ∧ (q:ℚ)*x=(n:ℚ)

theorem Clears.positive {q : ℕ} {x : ℚ} (h : Clears q x) (hq : 0<q) (hx : 0<x) :
    PositiveNumerator q x := by
  obtain ⟨z,hz⟩ := h
  have pos : (0:ℚ)<z := hz ▸ mul_pos (Nat.cast_pos.mpr hq) hx
  have hi : 0<z := by exact_mod_cast pos
  refine ⟨z.natAbs,Int.natAbs_pos.mpr hi.ne',?_⟩
  rw [hz,← Int.cast_natCast,Int.natAbs_of_nonneg hi.le]

theorem positive_numerators (eps : ℚ) (p K : ℕ) (he : 0<eps) (hp : 0<p) (hK : 0<K) :
    let q := commonDen eps p K
    PositiveNumerator q (waitBeta eps K) ∧ PositiveNumerator q ((1+waitBias eps K)/(p:ℚ)) ∧
    PositiveNumerator q ((1:ℚ)/p) ∧ PositiveNumerator q (waitBias eps K/(p:ℚ)) := by
  let h := denominator eps p K
  have hpos : 0 < (p:ℚ) := Nat.cast_pos.mpr hp
  have kpos : 0 < (K:ℚ)^2 := pow_pos (Nat.cast_pos.mpr hK) _
  have bias : 0 < waitBias eps K := div_pos he kpos
  exact ⟨h.beta.positive h.positive (div_pos (pow_pos he _) kpos),
    h.onePlus.positive h.positive (div_pos (add_pos zero_lt_one bias) hpos),
    h.one.positive h.positive (one_div_pos.mpr hpos), h.bias.positive h.positive (div_pos bias hpos)⟩

theorem reduced (eps : ℚ) (hp : 0<eps) :
    0 < eps.num.natAbs ∧ 0 < eps.den ∧ Nat.Coprime eps.num.natAbs eps.den ∧
    (eps.num.natAbs:ℚ)/eps.den=eps := by
  have pos := Rat.num_pos.mpr hp
  refine ⟨Int.natAbs_pos.mpr pos.ne',eps.den_pos,eps.reduced,?_⟩
  rw [←Int.cast_natCast,Int.natAbs_of_nonneg pos.le,Rat.num_div_den]

end Coconut.G2DeployedParameters

/-! ## Symbols, records and running time -/

namespace Coconut.G2DeployedParameters

open ConstantParserPrefixCost
open F4ReciprocalBitStream (Glyph valueLE readRecord frame recordBit)

def fixed (p K G : ℕ) (eps : ℚ) : FixedFields := ⟨p,K,G,eps.num.natAbs,eps.den⟩

def fields (p K G : ℕ) (eps : ℚ) (σ : ℕ) : List (List Bool) :=
  sixPayloads (fixed p K G eps) σ

theorem fields_length (p K G : ℕ) (eps : ℚ) (σ : ℕ) : (fields p K G eps σ).length=6 := rfl

/-- Apply the F.4 reader to the symbols actually produced on one parser tape. -/
def readParameter (xs : List Symbol) : Option ℕ :=
  (readRecord (xs.map EncodedConstantParser.glyph)).map fun r => valueLE r.bitsLE

private theorem value_bits (k : ℕ) : valueLE k.bits = k := by
  induction k using Nat.binaryRec' with
  | zero => simp [valueLE]
  | bit b m hm ih =>
    rw [Nat.bits_append_bit m b hm,valueLE,ih]
    cases b <;> simp [Nat.bit,Nat.add_comm]

theorem digit_value (k : ℕ) : valueLE (binary k).reverse = k := by
  by_cases h : k=0
  · subst k; rfl
  · simp only [binary,if_neg h,List.reverse_reverse,value_bits]

theorem symbols_frame (w : List Bool) :
    (signedRecord w).map EncodedConstantParser.glyph = frame w := by
  simp [signedRecord,EncodedConstantParser.glyph,frame,Function.comp_def,EncodedConstantParser.bitGlyph,recordBit]

theorem read_parameter (k : ℕ) : readParameter (signedRecord (binary k))=some k := by
  unfold readParameter
  rw [symbols_frame,show frame (binary k)=frame (binary k)++[] by simp,
    F4ReciprocalBitStream.readRecord_framed]
  exact congrArg some (digit_value k)

theorem epsilon_value (eps : ℚ) (h : 0 ≤ eps) :
    (eps.num.natAbs : ℚ)/(eps.den : ℚ) = eps := by
  have e : (eps.num.natAbs : ℤ) = eps.num := Int.natAbs_of_nonneg (Rat.num_nonneg.mpr h)
  have q : (eps.num.natAbs : ℚ) = (eps.num : ℚ) := by
    simpa only [Int.cast_natCast] using congrArg (fun x : ℤ => (x : ℚ)) e
  rw [q,Rat.num_div_den]

structure Parsed (p K G : ℕ) (eps : ℚ) (σ : ℕ) : Prop where
  run : ∀ u : ℝ, let fs := fields p K G eps σ
    let out := parseSix u (packed fs)
    out.phase=.done ∧ out.constant=packed fs ∧ out.fingerprint=u ∧
      out.unread=[] ∧ out.markers=[] ∧ out.left=[] ∧ out.right=[] ∧
      outputs out=fs.map signedRecord ∧ out.ticks=parserTicks fs
  readback : ∀ u : ℝ, let out := parseSix u (packed (fields p K G eps σ))
    (outputs out).map readParameter=[some p,some K,some G,some eps.num.natAbs,some eps.den,some σ]
  rightStack : ∀ (u : ℝ) (j : Fin 6), let fs := fields p K G eps σ
    let out := parseSix u (packed fs)
    EncodedParserGates.registerVector (EncodedConstantParser.encode out) (.right j) =
      Stack.encode (frame (fs.get ⟨j.val,(fields_length p K G eps σ).symm ▸ j.isLt⟩))
  tickFormula : let fs := fields p K G eps σ
    parserTicks fs=1+3*(fs.map List.length).sum+3*6
  sigmaCost : parserTicks (fields p K G eps σ)=parserBase (fixed p K G eps)+3*σ.log2
  sigmaBound : parserTicks (fields p K G eps σ) ≤ parserBase (fixed p K G eps)*(σ+1)
  elapsed : ∀ (u : ℝ) (fuel : ℕ), let fs := fields p K G eps σ
    (parsePrefix u (packed fs) fuel).ticks=min fuel (parserTicks fs)
  reduced : Nat.Coprime eps.num.natAbs eps.den ∧ 0<eps.den ∧
    (0≤eps → (eps.num.natAbs : ℚ)/(eps.den : ℚ)=eps)

theorem parsed (p K G : ℕ) (eps : ℚ) (σ : ℕ) : Parsed p K G eps σ := by
  let fs := fields p K G eps σ
  have hs := fields_length p K G eps σ
  have cost : parserTicks fs = parserBase (fixed p K G eps)+3*σ.log2 :=
    (parseSix_spec () fs hs).2.2.2.2.2.2.2.2.symm.trans (sigma_cost _ σ)
  constructor
  · intro u; exact parseSix_spec u fs hs
  · intro u
    change (outputs (parseSix u (packed fs))).map _ = _
    rw [(parseSix_spec u fs hs).2.2.2.2.2.2.2.1]
    simp only [fs,fields,sixPayloads,fixedPayloads,fixed,List.cons_append,List.nil_append,
      List.map_cons,List.map_nil,read_parameter]
  · intro u j
    refine (EncodedParserFeedbackRun.finished_registers u fs hs (.right j)).trans ?_
    change Stack.encode ((signedRecord _).map EncodedConstantParser.glyph) = Stack.encode _
    rw [symbols_frame]
  · exact (parserTicks_eq fs).trans (by rw [hs])
  · exact cost
  · rw [show fields p K G eps σ=fs from rfl,cost,Nat.mul_succ]
    have hb : 3 ≤ parserBase (fixed p K G eps) := by unfold parserBase; omega
    have h := Nat.mul_le_mul hb (Nat.log2_le_self σ)
    omega
  · intro u fuel; exact parsePrefix_bound u fs hs fuel
  · exact ⟨eps.reduced,eps.den_pos,epsilon_value eps⟩

end Coconut.G2DeployedParameters

/-! ## The initializer coefficient -/

namespace Coconut.G2DeployedParameters

open C7SameNetworkBoot (constant)

theorem constant_range (fs : List (List Bool)) (hf : fs.length=6) :
    0<constant fs ∧ constant fs<1/2 := by
  open ConstantParserPrefixCost in
    have nonempty : ConstantParserPrefixCost.packed fs ≠ [] := by
      cases fs with
      | nil => simp at hf
      | cons bits tail =>
        simp [packed,framed]
  let word := (ConstantParserPrefixCost.packed fs).map EncodedConstantParser.bitGlyph
  change 0<BootstrapConstant.encode word ∧ BootstrapConstant.encode word<1/2
  refine ⟨?_,(BootstrapConstant.encode_interval word).2⟩
  cases h : word with
  | cons d ds => exact BootstrapConstant.encode_positive d ds
  | nil =>
    change (ConstantParserPrefixCost.packed fs).map EncodedConstantParser.bitGlyph = [] at h
    exact (nonempty (List.map_eq_nil_iff.mp h)).elim

/-- Both complete physical networks share the BOS read and every computation block. -/
theorem varies {p r : ℕ} (L : NoPELayout.Layout p) (gs : List (Groups.Group p r)) (eps K : ℚ)
    (hp : 0<eps) (fs fs' : List (List Bool)) :
    let bos := BosRead.parameters (r:=r) L.base.reader.base eps K hp
    let rest := gs.map (C7R3ReaderPrefix.compute L eps K hp)
    C7DeployedLayout.network L gs eps K hp fs =
      bos :: ReaderPadding.initial L.base eps K (constant fs) hp :: rest ∧
    C7DeployedLayout.network L gs eps K hp fs' =
      bos :: ReaderPadding.initial L.base eps K (constant fs') hp :: rest := ⟨rfl,rfl⟩

/-- Within the initializer, changing the field word updates only the second FFN matrix. -/
theorem initial_only_weight {p r : ℕ} (L : NoPELayout.Layout p) (eps K : ℚ) (hp : 0<eps)
    (fs fs' : List (List Bool)) :
    ReaderPadding.initial (r:=r) L.base eps K (constant fs') hp =
      { ReaderPadding.initial (r:=r) L.base eps K (constant fs) hp with
        W2 := secondWeights K (Initialization.matrix L.base (constant fs')) 0 } := rfl

/-- Rows outside the two physical rails of Dconst are identical, including in W2. -/
theorem initial_stable_rows {p r : ℕ} (L : NoPELayout.Layout p) (eps K : ℚ) (hp : 0<eps)
    (fs fs' : List (List Bool)) (i : Fin p) (other : i ≠ NoPELayout.dconst L) :
    let a := ReaderPadding.initial (r:=r) L.base eps K (constant fs) hp
    let b := ReaderPadding.initial (r:=r) L.base eps K (constant fs') hp
    a.W2 (.inl i)=b.W2 (.inl i) ∧ a.W2 (.inr i)=b.W2 (.inr i) := by
  rw [NoPELayout.dconst_eq] at other
  have row : Initialization.matrix L.base (constant fs) i =
      Initialization.matrix L.base (constant fs') i := by simp [Initialization.matrix,other]
  constructor <;> funext j <;> rcases j with j | (j | j) <;>
    simp [ReaderPadding.initial,EosRead.parameters,secondWeights,correction,row]

end Coconut.G2DeployedParameters

/-! ## Parameters of the fixed program -/

namespace Coconut.G2DeployedParameters

/-- The four G.4 cost coefficients and the per-operation G.5 rate used
by the fixed loader program. -/
structure Costs where
  init : ℕ
  stage : ℕ
  setup : ℕ
  close : ℕ
  rate : ℕ

def config (costs : Costs) (p G : ℕ) (eps : ℚ) : G5SharpLoadTime.Program where
  init := costs.init
  stage := costs.stage
  setup := costs.setup
  close := costs.close
  fields := fixed p (gain eps) G eps
  rate := costs.rate

def Costs.budgetCoefficient (c : Costs) : ℕ := c.init+(c.setup+c.close+1)*c.stage+1

theorem config_sigma (costs : Costs) (p G : ℕ) (eps : ℚ) :
    (config costs p G eps).sigma = LoaderBudgetSearch.firstBudgetExponent costs.budgetCoefficient := rfl

theorem config_fields (costs : Costs) (p G : ℕ) (eps : ℚ) :
    (config costs p G eps).fields = fixed p (gain eps) G eps := rfl

theorem config_payload (costs : Costs) (p G : ℕ) (eps : ℚ) :
    (config costs p G eps).payloads = fields p (gain eps) G eps (config costs p G eps).sigma := rfl

/-- The gain, denominator and exponent are fixed before reading the input word.
The sixth field uses the least admissible exponent of the instantiated G.5 program. -/
structure Parameters (costs : Costs) (p G : ℕ) (eps : ℚ) : Prop where
  gainPositive : 0<gain eps
  gainBounds :
    4*eps*(9+eps) ≤ (gain eps : ℚ)^2 ∧ 8*eps ≤ (gain eps : ℚ)^2 ∧
    8*eps^2 ≤ (gain eps : ℚ)^2 ∧ 2 ≤ (gain eps : ℚ)^2 ∧
    eps*(2+16*(1+eps)) ≤ (gain eps : ℚ)^2
  fraction : 0 < eps.num.natAbs ∧ 0 < eps.den ∧ Nat.Coprime eps.num.natAbs eps.den ∧
    (eps.num.natAbs : ℚ) / eps.den = eps
  denominates : Denominates eps p (gain eps) (commonDen eps p (gain eps))
  numerators : let K := gain eps
    let q := commonDen eps p K
    PositiveNumerator q (waitBeta eps K) ∧ PositiveNumerator q ((1+waitBias eps K)/(p:ℚ)) ∧
    PositiveNumerator q ((1:ℚ)/p) ∧ PositiveNumerator q (waitBias eps K/(p:ℚ))
  payload_eq : let P := config costs p G eps
    P.payloads = fields p (gain eps) G eps P.sigma
  length : (config costs p G eps).payloads.length=6
  parsed : Parsed p (gain eps) G eps (config costs p G eps).sigma
  sigmaBudget : let σ := (config costs p G eps).sigma
    let D := costs.budgetCoefficient
    19 ≤ σ ∧ σ ≤ LoaderBudgetSearch.searchUpperBound D ∧ 4*D*(σ+12)^8 ≤ 2^σ ∧
      ∀ j, 19 ≤ j → j < σ → ¬ LoaderBudgetSearch.Fits D j
  constant_range : let P := config costs p G eps
    0<C7SameNetworkBoot.constant P.payloads ∧ C7SameNetworkBoot.constant P.payloads<1/2

theorem parameters (costs : Costs) (p G : ℕ) (eps : ℚ) (hp : 0<eps) (wp : 0<p) :
    Parameters costs p G eps := by
  let P := config costs p G eps
  have six : P.payloads.length=6 := fields_length p (gain eps) G eps P.sigma
  exact ⟨gain_pos eps hp,gain_budget eps hp,reduced eps hp,denominator eps p (gain eps),
    positive_numerators eps p (gain eps) hp wp (gain_pos eps hp),rfl,six,
    parsed p (gain eps) G eps P.sigma,LoaderBudgetSearch.firstBudgetExponent_spec costs.budgetCoefficient,
    constant_range P.payloads six⟩

end Coconut.G2DeployedParameters

/-! ## Two clock groups and common padding -/

namespace Coconut.G2DeployedParameters
noncomputable section
open Groups (Group)
open FiniteCircuit (dot)
open C7FixedTrialToRecords.Round2Clock (pad pad_eval)

variable {p r : ℕ}

/-- The two clock layers only read or replace slots 10 through 14. -/
def Dormant (L : NoPELayout.Layout p) (x : Vec p) : Prop :=
  ∀ i : Fin 17, 10 ≤ i.val → i.val ≤ 14 → x (Initialization.slot L.base i)=0

/-- Leave two leading hidden neurons free in each ordinary layer. -/
def widen (g : Group p r) : Group p (2+r) where
  A := g.A
  C := Fin.append 0 g.C
  D i := Fin.append 0 (g.D i)

theorem widen_eval (g : Group p r) (x : Vec p) :
    Groups.eval (widen g) x = Groups.eval g x := by
  funext i
  change dot (g.A i) x + dot (Fin.append (0 : Fin 2 → ℚ) (g.D i))
    (fun j => relu (dot ((widen g).C j) x)) = dot (g.A i) x + dot (g.D i) _
  simp only [widen,dot,Fin.sum_univ_add,Fin.append_left,Fin.append_right,Pi.zero_apply,
    Rat.cast_zero,zero_mul,Finset.sum_const_zero,zero_add]
  simp only [qmul]

theorem widen_run (gs : List (Group p r)) (x : Vec p) :
    Groups.run (gs.map widen) x = Groups.run gs x := by
  induction gs generalizing x with
  | nil => rfl
  | cons g gs ih => simp only [List.map_cons,Groups.run,widen_eval,ih]

/-- The first two G.2 layers are the original rational clock groups on the
deployed layout, with zero coefficients on the remaining hidden neurons. -/
def clocks (L : NoPELayout.Layout p) (r : ℕ) : List (Group p (2+r)) :=
  [pad r (BootTransition.clock12Group L), pad r (BootTransition.clockVGroup L)]

theorem clocks_length (L : NoPELayout.Layout p) (r : ℕ) : (clocks L r).length=2 := rfl

theorem clock_order (L : NoPELayout.Layout p) (r : ℕ) (x : Vec p) :
    Groups.run (clocks L r) x = BootTransition.clockV L (BootTransition.clock12 L x) := by
  simp only [clocks,Groups.run,pad_eval,BootTransition.clock12_eval,BootTransition.clockV_eval]

theorem clocks_idle (L : NoPELayout.Layout p) (r : ℕ) (x : Vec p) (h : Dormant L x) :
    Groups.run (clocks L r) x = x := by
  have h10 : x (BootTransition.reg L 10)=0 := h 10 (by decide) (by decide)
  have h11 : x (BootTransition.reg L 11)=0 := h 11 (by decide) (by decide)
  have h12 : x (BootTransition.reg L 12)=0 := h 12 (by decide) (by decide)
  have h13 : x (BootTransition.reg L 13)=0 := h 13 (by decide) (by decide)
  have h14 : x (BootTransition.reg L 14)=0 := h 14 (by decide) (by decide)
  have first : BootTransition.clock12 L x = x := by
    funext i
    unfold BootTransition.clock12
    split_ifs with h1 h2 <;> simp_all [relu]
  rw [clock_order,first]
  funext i
  unfold BootTransition.clockV
  split_ifs with hi <;> simp_all [relu]

theorem clocks_profile (L : NoPELayout.Layout p) (r : ℕ) (c : ℚ) (z : ℝ) :
    Groups.run (clocks L r) (BootTransition.profile L c z false) =
      BootTransition.profile L c z false := by
  rw [clock_order,BootTransition.clock12_profile,BootTransition.clockV_profile]

end
end Coconut.G2DeployedParameters

/-! ## The ordinary groups and linear commit -/

namespace Coconut.G2DeployedParameters
noncomputable section
open Groups (Group)
open C7FixedTrialToRecords (Coupled.leftGroup Coupled.rightGroup Entry.extendGroup)
open private Coconut.C7R9Merge.padFront Coconut.C7R9Merge.combine from Coconut.C7FixedTrialToRecords

def groups {d r s : ℕ} (pr : C7R9Network.Program d r s) : ℕ :=
  1 + (C7R9Network.original pr).length + pr.next.length

private theorem join_split {b pad r s : ℕ} (i : Fin pad) (pc ready : Fin b → ℚ) (M : ℕ)
    (old : List (Group b r)) (next : List (Group b s)) (mat : Fin b → Fin b → ℚ) :
    ∃ ordinary commit, C7R9Join.rows i pc ready M old next mat = ordinary ++ [commit] ∧
      ordinary.length = 1 + old.length + next.length ∧ commit.D = 0 := by
  let first := old.map (C7FixedTrialToRecords.Coupled.leftGroup (b+(b+pad)) s)
  let second := (next.map (C7FixedTrialToRecords.Entry.extendGroup (b+pad))).map
    (C7FixedTrialToRecords.Coupled.rightGroup b r)
  let padRow := @Coconut.C7R9Merge.padFront (C7R9Merge.width b pad) (r+s) (C7R9Guard.H b)
  let guard := C7R9Guard.groupPadded (r+s) i pc ready M
  let commit := padRow (Coconut.C7R9Merge.combine pad (r+s) mat)
  refine ⟨guard :: (first ++ second).map padRow,commit,?_,?_,?_⟩
  · simp only [C7R9Join.rows,C7R9Merge.rowsPadded,C7R9Merge.rows,List.map_append,List.map_cons,
      List.map_nil,List.cons_append,first,second,padRow,guard,commit]
  · simp only [List.length_cons,List.length_map,List.length_append,first,second]
    omega
  · funext j k
    change Fin.append (0 : Fin (C7R9Guard.H b) → ℚ) (0 : Fin (r+s) → ℚ) k=0
    exact Fin.addCases (fun _ => Fin.append_left ..) (fun _ => Fin.append_right ..) k

/-- The guard and both candidate row programs precede the single linear writeback. -/
theorem split_rows {d r s : ℕ} (pr : C7R9Network.Program d r s) :
    ∃ ordinary commit, C7R9Network.rows pr = ordinary ++ [commit] ∧
      ordinary.length = groups pr ∧ commit.D = 0 :=
  join_split _ _ _ _ _ _ _

theorem row_count {d r s : ℕ} (pr : C7R9Network.Program d r s) :
    (C7R9Network.rows pr).length = groups pr + 1 := by
  obtain ⟨ordinary,commit,eq,h,_⟩ := split_rows pr
  simp [eq,h]

end
end Coconut.G2DeployedParameters

/-! ## Depth and logical action -/

namespace Coconut.G2DeployedParameters
noncomputable section
open C7DeployedLayout
open C7R9Network (Program width reader)
open Groups (Group)
set_option maxRecDepth 6500
set_option maxHeartbeats 650000

variable {p d r s : ℕ} {L : NoPELayout.Layout p} (fit : Fits d L) (pr : Program d r s)

abbrev hidden (d r s : ℕ) := C7R9Guard.H (C7R9Tap.base d) + (2+r+s)

/-- The reference suffix has a merge but no outer clock pair. Insert the
two clock layers before its guard and widen all following rows uniformly. -/
def rows : List (Group p (2+hidden d r s)) :=
  clocks L (hidden d r s) ++ (deployedRows fit pr).map widen

private theorem linear_widen {a b h : ℕ} (e : Fin a ↪ Fin b) (g : Group a h)
    (hz : g.D=0) : (widen (compileGroup e g)).D=0 := by
  funext i j
  have he : (compileGroup e g).D i=0 := by
    simp only [compileGroup]
    split
    · rw [hz]
      rfl
    · rfl
  change Fin.append (0 : Fin 2 → ℚ) ((compileGroup e g).D i) j=0
  rw [he]
  exact Fin.addCases (fun _ => Fin.append_left ..) (fun _ => Fin.append_right ..) j

theorem partition :
    ∃ ordinary commit, rows fit pr = clocks L (hidden d r s) ++ (ordinary ++ [commit]) ∧
      ordinary.length = groups pr ∧ commit.D=0 := by
  obtain ⟨a,g,e,length,lin⟩ := split_rows pr
  refine ⟨(compile (move fit) a).map widen,widen (compileGroup (move fit) g),?_,?_,
    linear_widen _ _ lin⟩
  · simp only [rows,deployedRows,e,compile,List.map_append,List.map_cons,List.map_nil]
  · rw [List.length_map,compile_length,length]

theorem depth_before (eps K : ℚ) (hp : 0<eps) (fs : List (List Bool)) :
    (network L (deployedRows fit pr) eps K hp fs).length=groups pr+3 := by
  simp only [network,C7R3ReaderPrefix.net,List.length_cons,List.length_map,
    deployedRows,compile_length]
  have eq := row_count pr
  omega

theorem depth (eps K : ℚ) (hp : 0<eps) (fs : List (List Bool)) :
    (network L (rows fit pr) eps K hp fs).length=groups pr+5 := by
  obtain ⟨a,g,e,len,_⟩ := partition fit pr
  simp only [network,C7R3ReaderPrefix.net,List.length_cons,List.length_map,e,
    List.length_append,clocks_length,len,List.length_nil]
  omega

theorem dormant_push (x : Vec (width d)) (h : Dormant (reader d) x) :
    Dormant L (push (move fit) x) := by
  intro i lo hi
  let j := Initialization.slot (reader d).base i
  have front : move fit j = Initialization.slot L.base i :=
    Fin.ext (move_front fit j (show i.val<25 by omega))
  rw [←front,push_image]
  exact h i lo hi

theorem rows_boot (c : ℚ) (z : ℝ) :
    Groups.run (rows fit pr) (BootTransition.profile L c z false) =
      push (move fit) (Groups.run (C7R9Network.rows pr) (BootTransition.profile (reader d) c z false)) := by
  rw [rows,Groups.run_append,clocks_profile,widen_run,boot fit,deployedRows,compile_run]

theorem rows_idle (x : Vec (width d)) (h : Dormant (reader d) x) :
    Groups.run (rows fit pr) (push (move fit) x) =
      push (move fit) (Groups.run (C7R9Network.rows pr) x) := by
  rw [rows,Groups.run_append,clocks_idle _ _ _ (dormant_push fit x h),widen_run,deployedRows,compile_run]

end
end Coconut.G2DeployedParameters

/-! ## Clock channels along the physical trace -/

namespace Coconut.G2DeployedParameters

open C7SameNetworkBoot (readerWidth)
open C7R9ReadyLayout (packet)
open PostC7BudgetSetup

/-- The actual encoded caller uses only positions 0 and 6 in the old reader bank. -/
theorem dormant_encoded {d : ℕ} (u : Fin d) (x : Vec d) (z : ℝ) :
    Dormant (C7R9Network.reader d)
      (C7R9Network.stored d (C7R8RestoredReader.encoded u x) z) := by
  intro i lo hi
  let j : Fin (readerWidth d) := ⟨i.val,by have := C7SameNetworkBoot.readerWidth_room d; omega⟩
  exact (C7R9Network.lower (C7R8RestoredReader.encoded u x) z (j.castAdd d)).trans
    ((C7R8RestoredReader.encoded_low u x j).trans (if_neg (by dsimp [j]; omega)))

private theorem packet_channel (d : ℕ) (v : Vec 13) (i : Fin 17)
    (lo : 10 ≤ i.val) (hi : i.val ≤ 14) :
    packet d v (Initialization.slot (C7R9ReadyLayout.layout d).base i) = 0 := by
  apply C7R9ReadyLayout.off
  change i.val ∉ C7R9ReadyLayout.liveAddresses
  simp only [C7R9ReadyLayout.liveAddresses,Finset.mem_insert,Finset.mem_singleton]
  omega

theorem dormant_packet (d : ℕ) (v : Vec 13) :
    Dormant (C7R9Network.reader d) (C7R9FullLayout.frame d v) := by
  intro i lo hi
  exact (C7R9FullLayout.reader d v i).trans (packet_channel d v i lo hi)

/-- All 17 reader channels are below the budget tape's work bank. -/
private theorem held_reader (d : ℕ) (room : BudgetTape.Room d) (v : Vec 13) {s x}
    (h : BudgetTape.Holds d room v s x) (i : Fin 17) :
    let j := Initialization.slot (C7SameNetworkBoot.layout d).base i
    x j = packet d v j := by
  let j := Initialization.slot (C7SameNetworkBoot.layout d).base i
  have eqv : j.val = i.val := rfl
  change x j = packet d v j
  rw [h.2 j (BudgetTape.no_overlap (BudgetTape.place d room) j (by omega))]
  simp only [BudgetTape.posted,if_neg (by omega : j.val ≠ 32),if_neg (by omega : j.val ≠ 33)]

theorem dormant_holds (d : ℕ) (room : BudgetTape.Room d) (v : Vec 13) {s x}
    (h : BudgetTape.Holds d room v s x) :
    Dormant (C7R9Network.reader d) (C7R9Network.stored d x 0) := by
  intro i lo hi
  exact (C7R9Network.lower x 0 (Initialization.slot (C7SameNetworkBoot.layout d).base i)).trans
    ((held_reader d room v h i).trans (packet_channel d v i lo hi))

theorem hold_unit (d : ℕ) (room : BudgetTape.Room d) (v : Vec 13) {s x}
    (h : BudgetTape.Holds d room v s x) (hu : v 10=1) :
    x (Initialization.slot (C7SameNetworkBoot.layout d).base 0)=1 :=
  (held_reader d room v h 0).trans hu

end Coconut.G2DeployedParameters

/-! ## Reading the released packet -/

namespace Coconut.G2DeployedParameters
noncomputable section
open C7DeployedLayout
open F4ReciprocalBitStream (frame recordBit)
open C7FixedTrialToRecords.Writer (bits)
set_option quotPrecheck false
set_option maxRecDepth 6500

variable {p d : ℕ} {L : NoPELayout.Layout p}
variable (fit : Fits d L) (n : ℕ) (fs : List (List Bool)) (hf : fs.length=6)
    (b c : Bool) (v z : List Bool)

local notation "vals" => C7R9Tap.data n fs hf b v (c::z)
local notation "deployed" => push (move fit) (C7R9FullLayout.frame d vals)
local notation "D" => fun i : Fin 35 => NoPELayout.digital L (i.castLE fit.digital)

/-- The released bank and its source records, observed on both physical rails at the
positive carrier present on this deployed frame. -/
structure SixRead (actual : Phys p) : Prop where
  ordinary : DeployedP L deployed
  records : RecordView fit vals actual
  positive : 0<actual (.inl (Initialization.slot L.base 0))
  full : ∀ i, reads L actual i (deployed i)
  fingerprint : reads L actual (Initialization.slot L.base 7) (BosRead.fingerprint (n+1))
  constant : reads L actual (NoPELayout.dconst L) (C7SameNetworkBoot.constant fs : ℝ)
  fields : ∀ j : Fin 6, reads L actual (D ⟨4+2*j.val,by omega⟩)
    (Stack.encode (frame (fs.get ⟨j.val,hf.symm ▸ j.isLt⟩)))
  total : reads L actual (D 16) (Stack.encode (frame (b::v)))
  length : reads L actual (D 18) (Stack.encode (frame (c::z)))
  cursors : reads L actual (D 20) (Stack.encode (v.map recordBit ++ [3])) ∧
    reads L actual (D 22) (Stack.encode (bits (c::z) ++ [3]))

theorem six_read {old : Phys (C7R9Network.width d)} {actual : Phys p}
    (h : SameFrame (move fit) (C7R9FullLayout.frame d vals) old actual) :
    SixRead fit n fs hf b c v z actual := by
  have ordinary := C7DeployedLayout.ordinary fit vals
    (C7R9FullLayout.ordinary d vals (C7R9Tap.entry d n fs hf b v (c::z)))
  have full := C7DeployedLayout.normalized deployed actual ordinary.carrier h.2
  have receipt := record_view fit vals rfl h
  refine ⟨ordinary,receipt,full.1,full.2,receipt.fingerprint,receipt.constant,?_,receipt.right 6,receipt.right 7,
    receipt.cursor 0,receipt.cursor 1⟩
  intro j
  rw [← C7R9Tap.parameter n fs hf b v (c::z) j]
  exact receipt.right ⟨j.val,by omega⟩

end
end Coconut.G2DeployedParameters

/-! ## Two independent physical histories -/

namespace Coconut.G2DeployedParameters
noncomputable section
open C7SameNetworkBoot C7DeployedLayout
open C7R9Network (width reader Program)
set_option quotPrecheck false
set_option maxRecDepth 6000
set_option maxHeartbeats 600000

variable {p d r s n : ℕ} {L : NoPELayout.Layout p}
    (fit : Fits d L) (pr : Program d r s)
    (eps K : ℚ) (hp : 0<eps) (fs : List (List Bool))
    (initial : Phys (width d)) (seed : Phys p) (raw : Fin n→Bool)
local notation "ref" => C7R9Network.run pr eps K hp fs initial raw
local notation "go" => run L (rows fit pr) eps K hp fs seed raw
local notation "same" => (fun j x => SameFrame (move fit) x (ref j).hidden (go j).hidden)

/-- Equality after choosing the individual scale of each physical run.
Neither the unnormalized hidden vector nor a cache is copied across runs. -/
def Together (j : ℕ) : Prop := ∃ x, same j x

local notation "paired" => Together fit pr eps K hp fs initial seed raw

theorem raw_sync (hK : 0<K) : paired 0 := by
  have orig := start (reader d) (C7R9Network.rows pr) eps K hp fs initial raw hK
  have out := start L (rows fit pr) eps K hp fs seed raw hK
  rw [rows_boot fit pr] at out
  exact ⟨_,orig,out⟩

theorem sync_at (j : ℕ) (x : Vec (width d)) (link : paired j)
    (hx : ∃ a : ℝ, 0<a ∧ (ref j).hidden=a • pair x) : same j x := by
  obtain ⟨_,h⟩ := link
  exact h.rebase x hx

theorem sync_step (hK : 0<K) (j : ℕ) (x : Vec (width d)) (hj : same j x)
    (idleX : Quiet d x) (clk : Dormant (reader d) x) : same (j+1) (Groups.run (C7R9Network.rows pr) x) := by
  have old := physical_step (reader d) (C7R9Network.rows pr) eps K hp fs initial raw hK j x hj.1 idleX.1 idleX.2
  obtain ⟨rdy,zero⟩ := idle fit x idleX.1 idleX.2
  have out := physical_step L (rows fit pr) eps K hp fs seed raw hK j
    (push (move fit) x) hj.2 rdy zero
  rw [rows_idle fit pr x clk] at out
  exact ⟨old,out⟩

theorem sync_through (hK : 0<K) (endTime : ℕ)
    (valid : ∀ i<endTime, ∃ x : Vec (width d), Quiet d x ∧ Dormant (reader d) x ∧
      ∃ a : ℝ, 0<a ∧ (ref i).hidden=a • pair x) :
    ∀ j≤endTime, paired j := by
  intro j hj
  induction j with
  | zero => exact raw_sync fit pr eps K hp fs initial seed raw hK
  | succ j ih =>
    obtain ⟨x,ready,clk,reached⟩ := valid j hj
    have sameX := sync_at fit pr eps K hp fs initial seed raw j x (ih (by omega)) reached
    exact ⟨_,sync_step fit pr eps K hp fs initial seed raw hK j x sameX ready clk⟩

end
end Coconut.G2DeployedParameters

/-! ## Execution up to the first caller step -/

namespace Coconut.G2DeployedParameters
noncomputable section
open C7DeployedLayout EncodedParserFeedbackRun
open C7FixedTrialToRecords C7SameNetworkBoot
open C7R9Network (width stored Live)
open C7R9Tap (base data)
open C7R9Handoff (program)
open C7R9FullLayout (frame)
open C7R9ReadyLayout (packet)
open C7R8RestoredReader (encoded)
open C7R8DualPayload (common portsOut)
open F4ReciprocalBitStream
open Round2Output ConstantParserPrefixCost
set_option maxRecDepth 7000
set_option maxHeartbeats 750000
set_option quotPrecheck false

variable {p q h s n : ℕ} {L : NoPELayout.Layout p}
    (P : C7R6SearchBank.Ports q) (work : List (Groups.Group q h)) (m : ℕ)
local notation "w" => C7R4CommonRead.w m q
local notation "d" => (w+4)
local notation "u" => (common m q).unit.castAdd 4
local notation "gs" => C7R4CommonRead.table m work P.archive
variable (next : List (Groups.Group (base (C7R4CommonRead.w m q+4)) s))
    (fit : Fits (C7R4CommonRead.w m q+4) L)
    (eps K : ℚ) (hp : 0<eps) (fs : List (List Bool))
    (initial : Phys (width (C7R4CommonRead.w m q+4))) (seed : Phys p) (raw : Fin n→Bool)
local notation "net" => program P work m next
local notation "ref" => C7R9Network.run net eps K hp fs initial raw
local notation "go" => run L (rows fit net) eps K hp fs seed raw
local notation "same" => (fun j x => SameFrame (move fit) x (ref j).hidden (go j).hidden)
local notation "paired" => Together fit net eps K hp fs initial seed raw
local notation "v₀" => C7R4ArchiveWriter.base (C7R4CycleEntry.base m n q fs)
local notation "read" => (fun j => C7R9Ports.read m q (pull (move fit) (go j).hidden))
local notation "bank" => (fun j => C7R9Ports.bank m q (pull (move fit) (go j).hidden))
local notation "oldRead" => (fun j => C7R9Ports.read m q (ref j).hidden)
local notation "oldBank" => (fun j => C7R9Ports.bank m q (ref j).hidden)
local notation "stage" => C7R9Bridge.stage P work m n fs

variable (hf : fs.length=6) (C t : ℕ) (b c : Bool) (v z : List Bool)
local notation "vals" => data n fs hf b v (c::z)
local notation "out" => portsOut b c (v.map recordBit ++ [3]) (z.map recordBit ++ [3])
local notation "sample" => stored d (encoded u (Fin.append (Coupled.logical gs v₀ (t+1)) out)) 1
local notation "source" => C7R9Handoff.Result P work m next eps K hp fs initial raw hf C t b c v z

theorem replay (hK : 0<K) (src : source) :
    ∀ j≤t+2, paired j := by
  apply sync_through fit net eps K hp fs initial seed raw hK
  intro i hi
  by_cases h : i≤t
  · exact ⟨stored d (encoded u (stage i)) 0,quiet_encoded _ _ _,dormant_encoded _ _ _,src.prior i h⟩
  have eq : i=t+1 := by omega
  subst i
  exact ⟨sample,quiet_encoded _ _ _,dormant_encoded _ _ _,src.fetched⟩

theorem projected (j : ℕ) (link : paired j) :
    bank j=oldBank j ∧ read j=oldRead j := by
  obtain ⟨_,both⟩ := link
  exact ports m q fit both

local notation "τ" => parserTicks fs
local notation "regAt" => (fun j => (C7R4ArchiveWriter.sourcePort
  (C7R4CycleEntry.leftPort m q (Entry.reg (RawShort.K m) j))).castAdd 4)
local notation "wire" => (fun j => callerAt fit (Fin.natAdd (readerWidth d) j))
local notation "measure" => (fun i => (go τ).hidden (.inl (wire (regAt i))) /
  (go τ).hidden (.inl (wire u)))

/-- A run on the chosen layout, together with its reference implementation.
The two network histories are traced independently from the same raw word.
All the deployed measurements below are on one fixed network and clock. -/
structure Execution : Prop where
  reference : source
  history : History L (rows fit net) eps K hp fs seed raw
  depth_eq : (network L (rows fit net) eps K hp fs).length =
    groups net + 5
  start : parserTicks fs ≤ t
  cost : t+3 ≤ parserTicks fs+(C+2)*(C7R5Sizes.L (n+2))^5
  total : b::v=C7RecoveredLengthRecords.payload (n+2)
  length : valueLE (c::z).reverse=n
  prior : ∀ j≤t, same j (stored d (encoded u (stage j)) 0)
  priorRead : ∀ j≤t, BankView fit u (stage j) (go j).hidden
  parser : 0<(go τ).hidden (.inl (wire u)) ∧ ∀ i : EncodedParserGates.Reg,
    measure i = EncodedParserGates.registerVector (EncodedConstantParser.encode
      (parseSix (BosRead.fingerprint (n+1)) (packed fs))) i
  bank_eq : ∀ j≤t, bank j=oldBank j
  quiet : ∀ j<t, read j (pub .ordinary)=0
  published : Published (b::v) (c::z) [] [] (read t) (read (t+1))
  readFrame : same (t+1) sample
  pulseRead : BankView fit u (Fin.append (Coupled.logical gs v₀ (t+1)) out) (go (t+1)).hidden
  released : same (t+2) (frame d vals)
  readings : SixRead fit n fs hf b c v z (go (t+2)).hidden
  first : same (t+3) (stored d (Groups.run next (packet d vals)) 0)

local notation "receipt" => Execution P work m next fit eps K hp fs initial seed raw hf C t b c v z

theorem execute (hK : 0<K) (src : source) : receipt := by
  have r := replay P work m next fit eps K hp fs initial seed raw hf C t b c v z hK src
  have proj (j : ℕ) (hj : j≤t+2) :=
    projected P work m next fit eps K hp fs initial seed raw j (r j hj)
  have h : same (t+2) (frame d vals) :=
    sync_at fit net eps K hp fs initial seed raw (t+2) _ (r _ le_rfl) src.released
  have pre (j : ℕ) (hj : j≤t) : same j (stored d (encoded u (stage j)) 0) :=
    sync_at fit net eps K hp fs initial seed raw j _ (r j (by omega)) (src.prior j hj)
  have latch : same (t+1) sample :=
    sync_at fit net eps K hp fs initial seed raw (t+1) sample (r _ (by omega)) src.fetched
  have priorView (j : ℕ) (hj : j≤t) :=
    bank_view fit u (stage j) 0 (C7R9Bridge.carrier P work m fs hf j) (pre j hj)
  have live := C7R9Handoff.live_entry d vals rfl (C7R9Tap.entry d n fs hf b v (c::z))
  have nxt := sync_step fit net eps K hp fs initial seed raw hK (t+2) _ h
    (quiet_stored _ _ _ live.ready live.idle) (dormant_packet d vals)
  refine ⟨src,history L (rows fit net) eps K hp fs seed raw,depth fit net eps K hp fs,
    src.start,src.cost,src.total,src.length,pre,priorView,?_,?_,?_,?_,latch,?_,h,
    six_read fit n fs hf b c v z h,nxt.rebase _ src.first⟩
  · have measureAt := priorView τ src.start
    refine ⟨measureAt.1,fun i => ?_⟩
    exact (measureAt.2 (regAt i)).1.trans ((C7R9Bridge.lane P work m fs τ _).trans
      ((C7R9Bridge.fields P work m eps K hp fs raw hK hf τ le_rfl i).trans
        (finished_registers _ fs hf i).symm))
  · intro j hj
    exact (proj j (by omega)).1
  · intro j hj
    exact (congrFun (proj j (by omega)).2 _).trans (src.quiet j hj)
  · rw [(proj t (by omega)).2,(proj (t+1) (by omega)).2]
    exact src.published
  · apply bank_view fit _ _ 1 _ latch
    exact (Fin.append_left ..).trans (C7R8ShortPhysical.source_unit_one P work m fs hf _)

/-- Extend the same run through a caller while both physical clock rows
preserve its low channels. -/
theorem follow (hK : 0<K) (src : receipt) (k : ℕ)
    (domain : ∀ i<k, Live d (Coupled.logical next (packet d vals) i))
    (clk : ∀ i<k, Dormant (C7R9Network.reader d)
      (stored d (Coupled.logical next (packet d vals) i) 0)) :
    same (t+2+k) (stored d (Coupled.logical next (packet d vals) k) 0) := by
  induction k with
  | zero => exact src.released
  | succ k ih =>
    have now := ih (fun i hi => domain i (by omega)) (fun i hi => clk i (by omega))
    have active := domain k (by omega)
    have st := sync_step fit net eps K hp fs initial seed raw hK (t+2+k) _ now
      (quiet_stored _ _ _ active.ready active.idle) (clk k (by omega))
    exact st.rebase _ (C7R9Handoff.continue_rows P work m next eps K hp fs initial raw hK hf
      C t b c v z src.reference (k+1) domain)

end
end Coconut.G2DeployedParameters

/-! ## The budget work area -/

namespace Coconut.G2DeployedParameters
noncomputable section
open C7FixedTrialToRecords PostC7BudgetSetup
open C7R9ReadyLayout (packet)
open F4ReciprocalBitStream (frame)
set_option maxRecDepth 8500
set_option maxHeartbeats 1000000
set_option quotPrecheck false

section Logical
variable (d : ℕ) (room : BudgetTape.Room d) (n : ℕ) (hn : 0<n)
  (fs : List (List Bool)) (hf : fs.length=6) (b : Bool) (v z : List Bool)
local notation "vals" => C7R9Tap.data n fs hf b v z
local notation "X" => Coupled.logical (BudgetTape.suffix (BudgetTape.place d room)) (packet d vals)

include hn
/-- All nonempty budget passes preserve the idle clocks and the normalized unit,
including the incoming packet at relative time zero. -/
theorem budget_trajectory (j : ℕ) :
    Dormant (C7R9Network.reader d) (C7R9Network.stored d (X j) 0) ∧
    X j (Initialization.slot (C7SameNetworkBoot.layout d).base 0)=1 := by
  cases j with
  | zero => exact ⟨dormant_packet d vals,rfl⟩
  | succ j =>
    have pos : BudgetTape.sense ((vals) 0)=0 := (BudgetTape.sense_eq n).trans (if_neg hn.ne')
    have hs : (vals) 7 = Stack.encode (frame (fs.get ⟨5,by omega⟩)) :=
      C7R9Tap.parameter n fs hf b v z 5
    have walk := BudgetTape.holds_path d room vals rfl pos (C7R9Tap.entry d n fs hf b v z)
      (b::v) _ rfl hs j
    exact ⟨dormant_holds d room vals walk,hold_unit d room vals walk rfl⟩
end Logical

section Actual
open ConstantParserPrefixCost (FixedFields sixPayloads)
variable {q h n : ℕ} (D : C7R6SearchBank.Ports q) (work : List (Groups.Group q h)) (m : ℕ)
local notation "d" => (C7R4CommonRead.w m q+4)
variable (room : BudgetTape.Room (C7R4CommonRead.w m q+4)) (eps K : ℚ) (hp : 0<eps)
  (fields : FixedFields) (σ : ℕ) (seed : Phys (C7R9Network.width (C7R4CommonRead.w m q+4)))
  (raw : Fin n → Bool)
local notation "fs" => sixPayloads fields σ
local notation "tapeRows" => BudgetTape.suffix (BudgetTape.place d room)
local notation "here" => C7R9Network.At (C7R9Handoff.program D work m tapeRows) eps K hp fs seed raw
variable {C t k : ℕ} {b c : Bool} {v z y : List Bool}
local notation "vals" => C7R9Tap.data n fs rfl b v (c::z)
local notation "X" => Coupled.logical tapeRows (packet d vals)

/-- The reference network actually visits every budget state from release through
the certified write. The carrier at the write comes from the same budget-tape state. -/
theorem written_continuation (hK : 0<K) (hn : 0<n)
    (del : C7R9Handoff.Result D work m tapeRows eps K hp fs seed raw rfl C t b c v z)
    (write : BudgetTape.Written D work m room eps K hp fields σ seed raw t k b c v z y) :
    (∀ j, j≤k+1 → here (t+2+j) (X j) 0 ∧
      Dormant (C7R9Network.reader d) (C7R9Network.stored d (X j) 0)) ∧
    X (k+1) (Initialization.slot (C7SameNetworkBoot.layout d).base 0)=1 := by
  refine ⟨?_,hold_unit d room vals write.2.2.1 rfl⟩
  intro j hj
  refine ⟨?_,(budget_trajectory d room n hn fs rfl b v (c::z) j).1⟩
  apply C7R9Handoff.continue_rows D work m tapeRows eps K hp fs seed raw hK rfl C t b c v z del j
  intro i hi
  exact write.2.2.2.1 i (le_trans hi.le hj)
end Actual

end
end Coconut.G2DeployedParameters

/-! ## Projecting the existing budget path -/

namespace Coconut.G2DeployedParameters
noncomputable section
open C7DeployedLayout C7SameNetworkBoot C7FixedTrialToRecords PostC7BudgetSetup
open C7R9Network (width stored)
open C7R9ReadyLayout (packet)
open F4ReciprocalBitStream (frame valueLE)
open LoaderPrefixBudget (positionBudget)
open ReferenceLoaderCost (Timing)
set_option maxRecDepth 8500
set_option maxHeartbeats 1300000
set_option quotPrecheck false

variable {p q h n : ℕ} {L : NoPELayout.Layout p}
    (D : C7R6SearchBank.Ports q) (work : List (Groups.Group q h)) (m : ℕ)
local notation "d" => (C7R4CommonRead.w m q+4)
variable (room : BudgetTape.Room (C7R4CommonRead.w m q+4)) (fit : Fits (C7R4CommonRead.w m q+4) L)
    (eps K : ℚ) (hp : 0<eps) (P : G5SharpLoadTime.Program)
    (initial : Phys (width (C7R4CommonRead.w m q+4))) (seed : Phys p) (raw : Fin n→Bool)
local notation "fs" => P.payloads
local notation "place" => BudgetTape.place d room
local notation "rs" => BudgetTape.suffix place
local notation "net" => C7R9Handoff.program D work m rs
local notation "ref" => C7R9Network.run net eps K hp fs initial raw
local notation "go" => run L (rows fit net) eps K hp fs seed raw
local notation "same" => (fun j x => SameFrame (move fit) (stored d x 0) (ref j).hidden (go j).hidden)

variable (t : ℕ) (b c : Bool) (v z : List Bool)
local notation "vals" => C7R9Tap.data n fs rfl b v (c::z)
local notation "X" => Coupled.logical rs (packet d vals)
local notation "checked" => Execution D work m rs fit eps K hp fs initial seed raw rfl

/-- Observe the existing setup table in the enlarged network without
restarting the run. All measurements use the carrier of the current pass. -/
structure BudgetRead (k : ℕ) (y : List Bool) : Prop where
  reference : BudgetTape.Written D work m room eps K hp P.fields P.sigma initial raw t k b c v z y
  limit : k+1 ≤ 6000*(P.sigma+G5SharpLoadTime.logN n+2)^2
  value : valueLE (true::y).reverse = positionBudget (n+2) P.sigma
  trace : ∀ j≤k+1, same (t+2+j) (X j)
  registers : ∀ j≤k+1, ∀ i, reads L (go (t+2+j)).hidden (callerAt fit i) (X j i)
  total : reads L (go (t+2+(k+1))).hidden (callerAt fit ((place).reg (BudgetTape.port .total)))
    (Stack.encode (frame (true::y)))
  time : ∀ w : Timing n, let u := BudgetTape.clock P w t k
    u.parseConstants + u.recoverLength + u.writeBudget = t+2+(k+1) ∧
      u.writeBudget ≤ 6001*(P.sigma+G5SharpLoadTime.logN n+2)^2

local notation "observed" => BudgetRead D work m room fit eps K hp P initial seed raw t b c v z

theorem budget_read {C k : ℕ} {y : List Bool} (hK : 0<K) (hn : 0<n)
    (src : checked C t b c v z)
    (limit : k+1 ≤ 6000*(P.sigma+G5SharpLoadTime.logN n+2)^2)
    (value : valueLE (true::y).reverse = positionBudget (n+2) P.sigma)
    (write : BudgetTape.Written D work m room eps K hp P.fields P.sigma initial raw t k b c v z y) :
    observed k y := by
  have cont := written_continuation D work m room eps K hp P.fields P.sigma initial raw
    hK hn src.reference write
  have path (j : ℕ) (hj : j≤k+1) : same (t+2+j) (X j) := by
    apply follow D work m rs fit eps K hp fs initial seed raw rfl C t b c v z hK src j
    · exact fun i hi => write.2.2.2.1 i (le_trans hi.le hj)
    · exact fun i hi => (cont.1 i (le_trans hi.le hj)).2
  have view (j : ℕ) (hj : j≤k+1) := (caller_read fit (X j) 0 (path j hj)
    (budget_trajectory d room n hn fs rfl b v (c::z) j).2).2
  refine ⟨write,limit,value,path,view,?_,fun w => BudgetTape.budget_clock P w t k hn limit⟩
  have total := (caller_read fit _ _ (path (k+1) le_rfl) cont.2).2
    ((place).reg (BudgetTape.port .total))
  have eq : X (k+1) ((place).reg (BudgetTape.port .total)) = Stack.encode (frame (true::y)) :=
    write.2.2.2.2.2.2.1
  rw [eq] at total
  exact total

/-- Both branches start from the very same released physical record. -/
structure WordRun (C : ℕ) : Prop where
  execution : checked C t b c v z
  short : n ≤ 1 → t=ConstantParserPrefixCost.parserTicks fs
  charge : Charge P n t
  empty : n = 0 → same (t+3) (BudgetTape.cleared d vals)
  emptyTime : n = 0 → ∀ w : Timing 0, let u := BudgetTape.clock P w t 0
    u.writeBudget = 0 ∧ u.setup = 0 ∧ u.emptyCleanup = 2 ∧
      u.parseConstants + u.recoverLength + u.emptyCleanup = t+3
  nonempty : 0<n → ∃ k y, observed k y

end
end Coconut.G2DeployedParameters

/-! ## Parameters before prefill -/

namespace Coconut.G2DeployedParameters
noncomputable section
open C7DeployedLayout C7SameNetworkBoot
open C7R9Network (Program)
set_option maxRecDepth 6500
set_option maxHeartbeats 750000
set_option quotPrecheck false
variable {p d r s : ℕ} {L : NoPELayout.Layout p} (fit : Fits d L) (pr : Program d r s)
    (eps : ℚ) (hp : 0<eps) (costs : Costs)
local notation "P" => config costs p (groups pr) eps
local notation "K" => (gain eps : ℚ)
local notation "R" => (2+hidden d r s)
local notation "fs" => (P).payloads
local notation "gs" => rows fit pr
local notation "init" => (fun w => ReaderPadding.initial (r:=R) L.base eps K (constant w) hp)
local notation "allRows" => (fun w => network L gs eps K hp w)

/-- One table is chosen before the input. The last group here is the
linear exact-trajectory commit. This description makes no assertion
about cleaning an arbitrary unpaired input before normalization. -/
structure Frozen : Prop where
  params : Parameters costs p (groups pr) eps
  square : L.base.reader.base.root * L.base.reader.base.root = (P).fields.width
  large : 6 ≤ (P).fields.width
  positive : 0 < (P).fields.comparison
  shape : ∃ ordinary commit, gs = clocks L (hidden d r s) ++ (ordinary ++ [commit]) ∧
    ordinary.length = (P).fields.comparison ∧ commit.D=0
  blockCount : (allRows fs).length = (P).fields.comparison+5
  variation : ∀ σ, let w := fields p (gain eps) (groups pr) eps σ
    let bos := BosRead.parameters (r:=R) L.base.reader.base eps K hp
    let tail := (gs).map (C7R3ReaderPrefix.compute L eps K hp)
    allRows fs = bos :: init fs :: tail ∧ allRows w = bos :: init w :: tail ∧
      init w = { init fs with W2 := secondWeights K (Initialization.matrix L.base (constant w)) 0 } ∧
      ∀ i, i ≠ NoPELayout.dconst L →
        (init fs).W2 (.inl i)=(init w).W2 (.inl i) ∧ (init fs).W2 (.inr i)=(init w).W2 (.inr i)

theorem freeze : Frozen fit pr eps hp costs := by
  have big := L.base.reader.base.room
  refine ⟨parameters costs p (groups pr) eps hp (by omega),L.base.reader.base.square,big,?_,
    partition fit pr,depth fit pr eps K hp fs,?_⟩
  · change 0 < groups pr
    unfold groups
    omega
  · intro σ w bos tail
    have a := varies L gs eps K hp fs w
    exact ⟨a.1,a.2,initial_only_weight L eps K hp fs w,
      initial_stable_rows L eps K hp fs w⟩

end
end Coconut.G2DeployedParameters

/-! ## Deployed comparisons and reset samples -/

namespace Coconut.G2DeployedParameters
noncomputable section
open C7DeployedLayout C7FixedTrialToRecords C7SameNetworkBoot C7RecoveredLengthRecords
open C7R6Recirculate (Body ports)
open C7R8CleanReplay (Steps)
open C7R5WriterTiming (writerDelay)
open C7R9Network (width)
open C7R9Tap (base)
open ConstantParserPrefixCost (parserTicks)
open Round2Output
set_option quotPrecheck false
set_option maxRecDepth 8500
set_option maxHeartbeats 1200000

variable {p a h s n : ℕ} {L : NoPELayout.Layout p} (B : Body a h) (M m : ℕ)
local notation "q" => C7CycleReset.width a 7
local notation "d" => (C7R4CommonRead.w m q+4)
local notation "work" => C7R8Retire.rows B M
variable (next : List (Groups.Group (base (C7R4CommonRead.w m (C7CycleReset.width a 7)+4)) s))
    (fit : Fits (C7R4CommonRead.w m (C7CycleReset.width a 7)+4) L)
    (eps K : ℚ) (hp : 0<eps) (fs : List (List Bool))
    (seed : Phys p) (raw : Fin n→Bool)
local notation "τ" => parserTicks fs
local notation "net" => C7R9Handoff.program (ports B) work m next
local notation "go" => run L (rows fit net) eps K hp fs seed raw
local notation "bank" => (fun j => C7R9Ports.bank m q (pull (move fit) (go j).hidden))

/-- Reset and comparison samples on this network, up to its first publication. -/
def Trials (t : ℕ) (tr : Transcript) : Prop :=
  ∃ e, t=τ+e+writerDelay n ∧ Steps B bank n τ initial tr (n+2) (τ+e) ∧
    tr.length≤2*(n+2).log2+3

theorem trials (old : Phys (width d)) (hf : fs.length=6) {t C : ℕ} {b c : Bool} {v z : List Bool}
    (receipt : Execution (ports B) work m next fit eps K hp fs old seed raw hf C t b c v z)
    (tr : Transcript) (e : ℕ)
    (path : C7R9Loader.Long B M m next eps K hp fs old raw hf C tr e) :
    Trials B M m next fit eps K hp fs seed raw t tr := by
  obtain ⟨steps,count,_,_,_,_,del⟩ := path
  have eq : t=τ+e+writerDelay n := by
    rcases lt_trichotomy t (τ+e+writerDelay n) with lt|eq|gt
    · exact (zero_ne_one ((del.quiet _ lt).symm.trans receipt.reference.published.ordinary)).elim
    · exact eq
    · exact (zero_ne_one ((receipt.reference.quiet _ gt).symm.trans del.published.ordinary)).elim
  refine ⟨e,eq,steps.congr_on ?_,count⟩
  intro j _ hj
  exact receipt.bank_eq j (eq.symm ▸ hj.trans (Nat.le_add_right _ _))

end
end Coconut.G2DeployedParameters

/-! ## Uniform execution from the empty cache -/

namespace Coconut.G2DeployedParameters
noncomputable section
open C7FixedTrialToRecords C7DeployedLayout C7SameNetworkBoot PostC7BudgetSetup
open C7R6StackTable (Program)
open C7R7BinaryPublish (rawWidth nativeBody radius)
open C7R6Recirculate (ports)
open C7R7Loader (publicationCoefficient)
open C7R6ThresholdProgram (program)
open C7R7ThresholdNative (entry inputPort outputPort)
open C7R9Network (width)
set_option maxRecDepth 9000
set_option maxHeartbeats 1700000
set_option quotPrecheck false

variable {q k : ℕ} (prog : Program q 2 k) (st : Fin q) (pin pout : Fin k)
local notation "B" => nativeBody prog st pin pout
local notation "work" => C7R8Retire.rows B radius

/-- The fixed circuit includes the actual budget suffix and its allocated
work area. Neither the payload list nor a gain is a free argument. -/
def AtLayout (m : ℕ) (room : BudgetTape.Room (rawWidth q k m+4))
    {p : ℕ} (L : NoPELayout.Layout p) (fit : Fits (rawWidth q k m+4) L)
    (eps : ℚ) (hp : 0<eps) (costs : Costs) : Prop :=
  let rs := BudgetTape.suffix (BudgetTape.place (rawWidth q k m+4) room)
  let net := C7R9Handoff.program (ports B) work m rs
  let P := config costs p (groups net) eps
  let K : ℚ := gain eps
  Frozen fit net eps hp costs ∧
    ∀ (old : Phys (width (rawWidth q k m+4))) (seed : Phys p) (n : ℕ) (raw : Fin n → Bool),
      ∃ t b c v z,
        WordRun (ports B) work m room fit eps K hp P old seed raw t b c v z publicationCoefficient ∧
        (2≤n → ∃ tr, Trials B radius m rs fit eps K hp P.payloads seed raw t tr)

def Dispatch : Prop :=
  ∀ (m : ℕ) (room : BudgetTape.Room (rawWidth q k m+4))
    {p : ℕ} (L : NoPELayout.Layout p) (fit : Fits (rawWidth q k m+4) L)
    (eps : ℚ) (hp : 0<eps) (costs : Costs), AtLayout prog st pin pout m room L fit eps hp costs

theorem bind_table (checked : BudgetTape.FromPrompt prog st pin pout)
    (search : C7R9Loader.Dispatch prog st pin pout publicationCoefficient) :
    Dispatch prog st pin pout := by
  intro m room p L fit eps hp costs
  unfold AtLayout
  intro rs net P K
  refine ⟨freeze fit net eps hp costs,?_⟩
  intro old seed n raw
  have hK : 0<K := Nat.cast_pos.mpr (gain_pos eps hp)
  obtain ⟨t,b,c,v,z,refRun,short,charge,empty,rest⟩ :=
    checked m room P eps K hp hK old n raw
  have ex := execute (ports B) work m rs fit eps K hp P.payloads old seed raw rfl
    publicationCoefficient t b c v z hK refRun
  refine ⟨t,b,c,v,z,⟨ex,short,charge,?_,fun _ w => BudgetTape.empty_clock P w t,?_⟩,?_⟩
  · exact fun hn => ex.first.rebase _ (empty hn)
  · intro hn
    obtain ⟨j,y,limit,value,write⟩ := rest hn
    exact ⟨j,y,budget_read (ports B) work m room fit eps K hp P old seed raw t b c v z
      hK hn ex limit value write⟩
  · intro hn
    have path := search m _ rs eps K hp hK P.payloads rfl old n raw
    rw [if_neg (by omega : ¬ n≤1)] at path
    obtain ⟨tr,e,live⟩ := path
    exact ⟨tr,trials B radius m rs fit eps K hp P.payloads seed raw old rfl ex tr e live⟩

/-- From raw tokens and the empty cache of the actual clocked deployment. -/
theorem from_empty_kv : Dispatch program entry inputPort outputPort :=
  bind_table program entry inputPort outputPort BudgetTape.from_empty_kv C7R9Loader.from_empty_kv

end
end Coconut.G2DeployedParameters

/-! ## Following each of the six fields -/

namespace Coconut.G2DeployedParameters
noncomputable section
open C7DeployedLayout EncodedParserFeedbackRun
open C7FixedTrialToRecords C7SameNetworkBoot
open C7R9Network (width stored Live)
open C7R9Tap (base data)
open C7R9Handoff (program)
open C7R9FullLayout (frame)
open C7R9ReadyLayout (packet)
open C7R8RestoredReader (encoded)
open C7R8DualPayload (common portsOut)
open F4ReciprocalBitStream
open Round2Output ConstantParserPrefixCost
set_option maxRecDepth 7000
set_option maxHeartbeats 750000
set_option quotPrecheck false

variable {p q h s n : ℕ} {L : NoPELayout.Layout p}
    {P : C7R6SearchBank.Ports q} {work : List (Groups.Group q h)} {m : ℕ}
local notation "w" => C7R4CommonRead.w m q
local notation "d" => (w+4)
local notation "u" => (common m q).unit.castAdd 4
local notation "gs" => C7R4CommonRead.table m work P.archive
variable {next : List (Groups.Group (base (C7R4CommonRead.w m q+4)) s)}
    {fit : Fits (C7R4CommonRead.w m q+4) L}
    {eps K : ℚ} {hp : 0<eps} {fs : List (List Bool)}
    {initial : Phys (width (C7R4CommonRead.w m q+4))} {seed : Phys p} {raw : Fin n→Bool}
local notation "net" => program P work m next
local notation "ref" => C7R9Network.run net eps K hp fs initial raw
local notation "go" => run L (rows fit net) eps K hp fs seed raw
local notation "same" => (fun j x => SameFrame (move fit) x (ref j).hidden (go j).hidden)
variable {hf : fs.length=6} {C t : ℕ} {b c : Bool} {v z : List Bool}
local notation "τ" => parserTicks fs
local notation "regAt" => (fun j => (C7R4ArchiveWriter.sourcePort
  (C7R4CycleEntry.leftPort m q (Entry.reg (RawShort.K m) j))).castAdd 4)
local notation "wire" => (fun j => callerAt fit (Fin.natAdd (readerWidth d) j))
local notation "measure" => (fun i => (go τ).hidden (.inl (wire (regAt i))) /
  (go τ).hidden (.inl (wire u)))

/-- Read a field at parser exit and again on the released physical
frame. The denominators are the actual units of the two passes. -/
theorem Execution.field_path
    (witness : Execution P work m next fit eps K hp fs initial seed raw hf C t b c v z)
    (j : Fin 6) :
    0<(go τ).hidden (.inl (wire u)) ∧
      measure (.right j) = Stack.encode (F4ReciprocalBitStream.frame (fs.get ⟨j.val,hf.symm ▸ j.isLt⟩)) ∧
      reads L (go (t+2)).hidden (NoPELayout.digital L
        ((⟨4+2*j.val,by omega⟩ : Fin 35).castLE fit.digital)) (measure (.right j)) := by
  have h := witness.parser
  have eq : measure (.right j) =
      Stack.encode (F4ReciprocalBitStream.frame (fs.get ⟨j.val,hf.symm ▸ j.isLt⟩)) := by
    refine (h.2 (.right j)).trans ((finished_registers (BosRead.fingerprint (n+1)) fs hf (.right j)).trans ?_)
    change Stack.encode ((signedRecord _).map EncodedConstantParser.glyph) = Stack.encode _
    rw [symbols_frame]
  refine ⟨h.1,eq,?_⟩
  rw [eq]
  exact witness.readings.fields j

end
end Coconut.G2DeployedParameters

/-! ## Deployment for a finite target -/

namespace Coconut.G2DeployedParameters
noncomputable section
open C7DeployedLayout (Shape squareLayout square_fits rootBound square_work numbering
  numbering_first targetAt move extraAt extra_injective extra_disjoint)
open PostC7BudgetSetup
open C7R9Network (width)
open C7R6StackTable (Program)
open C7R7BinaryPublish (rawWidth engineWidth)
open C7R6ThresholdProgram (program)
open C7R7ThresholdNative (entry inputPort outputPort)
set_option maxRecDepth 9000
set_option maxHeartbeats 1400000
set_option quotPrecheck false

/-- These choices precede the raw word. Padding enlarges the embedded
budget workspace, whereas shape.reserve enlarges the outer compiler bank. -/
structure Plan (mq : ℕ) where
  shape : Shape
  size : mq=shape.states
  padding : ℕ
  costs : Costs

def Plan.m {mq : ℕ} (a : Plan mq) := 206 + BudgetTape.W + a.padding

theorem Plan.room {mq : ℕ} (a : Plan mq) (q k : ℕ) :
    BudgetTape.Room (rawWidth q k a.m+4) :=
  BudgetTape.room_of_padding a.m (C7CycleReset.width (engineWidth q k) 7)
    (Nat.le_add_right _ _)

variable {q k : ℕ} (prog : Program q 2 k) (st : Fin q) (pin pout : Fin k)

/-- Use any sufficiently large square, including the first one allowed
by the layout. The extra target registers do not alias the deployed C.7
table. No target instruction is executed at this interface. -/
def MachineDispatch : Prop :=
  ∀ {mq alphabet : ℕ} (M : Machine.Program mq alphabet) (q₀ : Fin mq)
      (plan : Machine.Program mq alphabet → Plan mq) (eps : ℚ) (hp : 0<eps),
    let a := plan M
    let d := rawWidth q k a.m+4
    let shape := a.shape.withMachine mq alphabet
    ∀ (root : ℕ) (hr : rootBound d shape ≤ root),
      let L := squareLayout d shape root hr
      let fit := square_fits d shape root hr
      L.base.states=mq ∧ (targetAt L (numbering q₀ a.shape a.size q₀)).val=24 ∧
        (∃ e : MachineCircuit.Reg mq alphabet ↪ Fin (root*root),
          ∀ i, NoPELayout.workStart L ≤ (e i).val ∧ ∀ j, e i≠move fit j) ∧
        AtLayout prog st pin pout a.m (a.room q k) L fit eps hp a.costs

theorem for_machines (checked : Dispatch prog st pin pout) :
    MachineDispatch prog st pin pout := by
  intro mq alphabet M q₀ plan eps hp a d shape root hr L fit
  have capacity := (square_work d shape root hr).1
  have room : MachineCircuit.width mq alphabet + (width d - 205) ≤ NoPELayout.workCount L :=
    le_trans (Nat.add_le_add_right (Nat.le_add_left _ a.shape.reserve) _) capacity
  refine ⟨a.size.symm,?_,?_,checked a.m (a.room q k) L fit eps hp a.costs⟩
  · change 24+(numbering q₀ a.shape a.size q₀).val=24
    rw [numbering_first]
  · let e : Fin (MachineCircuit.width mq alphabet) ↪ Fin (root*root) :=
      ⟨extraAt room,extra_injective room⟩
    refine ⟨(MachineCircuit.regIndex mq alphabet).toEmbedding.trans e,fun i => ⟨?_,?_⟩⟩
    · exact NoPELayout.compiled_range L _
    · exact extra_disjoint fit room _

theorem from_empty_kv_machine : MachineDispatch program entry inputPort outputPort :=
  for_machines program entry inputPort outputPort from_empty_kv

end
end Coconut.G2DeployedParameters

/-! ## Continuing an ordinary caller -/

namespace Coconut.G2DeployedParameters
noncomputable section
open C7DeployedLayout C7FixedTrialToRecords
open C7R9Network (Live stored width)
open C7R9Tap (base data)
open C7R9ReadyLayout (packet)
open C7R9Handoff (program)
set_option maxRecDepth 7000
set_option maxHeartbeats 750000
set_option quotPrecheck false

/-- The five coordinates read by the clocks, measured on the caller's own bank. -/
def LowIdle (d : ℕ) (x : Vec (base d)) : Prop :=
  ∀ i : Fin 17, 10 ≤ i.val → i.val ≤ 14 →
    x (Initialization.slot (C7SameNetworkBoot.layout d).base i)=0

theorem low_stored_iff (d : ℕ) (x : Vec (base d)) (z : ℝ) :
    Dormant (C7R9Network.reader d) (stored d x z) ↔ LowIdle d x := by
  have atSlot (i : Fin 17) := C7R9Network.lower x z (Initialization.slot (C7SameNetworkBoot.layout d).base i)
  exact ⟨fun h i lo hi => (atSlot i).symm.trans (h i lo hi),
    fun h i lo hi => (atSlot i).trans (h i lo hi)⟩

theorem low_packet (d : ℕ) (v : Vec 13) : LowIdle d (packet d v) :=
  (low_stored_iff d (packet d v) 0).mp (dormant_packet d v)

variable {p q h s n : ℕ} {L : NoPELayout.Layout p}
  {P : C7R6SearchBank.Ports q} {work : List (Groups.Group q h)} {m : ℕ}
local notation "d" => (C7R4CommonRead.w m q+4)
variable {next : List (Groups.Group (base (C7R4CommonRead.w m q+4)) s)}
  {fit : Fits (C7R4CommonRead.w m q+4) L} {eps K : ℚ} {hp : 0<eps} {fs : List (List Bool)}
  {initial : Phys (width (C7R4CommonRead.w m q+4))} {seed : Phys p} {raw : Fin n → Bool}
  {hf : fs.length=6} {C t : ℕ} {b c : Bool} {v z : List Bool}
local notation "net" => program P work m next
local notation "ref" => C7R9Network.run net eps K hp fs initial raw
local notation "go" => run L (rows fit net) eps K hp fs seed raw
local notation "same" => (fun j x => SameFrame (move fit) x (ref j).hidden (go j).hidden)
local notation "receipt" => Execution P work m next fit eps K hp fs initial seed raw hf C t b c v z
local notation "X" => Coupled.logical next (packet d (data n fs hf b v (c::z)))

/-- Replay a caller whose five clock inputs are idle at each live source state. -/
theorem Execution.follow_idle (witness : receipt) (hK : 0<K) (k : ℕ)
    (domain : ∀ i<k, Live d (X i)) (low : ∀ i<k, LowIdle d (X i)) :
    same (t+2+k) (stored d (X k) 0) :=
  follow P work m next fit eps K hp fs initial seed raw hf C t b c v z hK witness k
    domain (fun i hi => (low_stored_iff d (X i) 0).mpr (low i hi))

/-- Prove the clock condition once on the caller's fixed rows, then replay
any finite sequence of live steps from the actual release packet. -/
theorem Execution.follow_preserved (witness : receipt) (hK : 0<K) (k : ℕ)
    (domain : ∀ i<k, Live d (X i))
    (keeps : ∀ x, Live d x → LowIdle d x → LowIdle d (Groups.run next x)) :
    same (t+2+k) (stored d (X k) 0) := by
  apply witness.follow_idle hK k domain
  intro i hi
  induction i with
  | zero => exact low_packet d _
  | succ i ih => exact keeps (X i) (domain i (by omega)) (ih (by omega))

end
end Coconut.G2DeployedParameters

/-! ## Binding an arbitrary fixed caller -/

namespace Coconut.G2DeployedParameters
noncomputable section
open C7FixedTrialToRecords C7DeployedLayout C7SameNetworkBoot PostC7BudgetSetup
open C7R6StackTable (Program)
open C7R7BinaryPublish (rawWidth nativeBody radius)
open C7R6Recirculate (ports)
open C7R7Loader (publicationCoefficient)
open C7R6ThresholdProgram (program)
open C7R7ThresholdNative (entry inputPort outputPort)
open C7R9Network (width)
open C7R9Tap (base)
open ConstantParserPrefixCost (parserTicks)
set_option maxRecDepth 9000
set_option maxHeartbeats 1800000
set_option quotPrecheck false

variable {q k : ℕ} (prog : Program q 2 k) (st : Fin q) (pin pout : Fin k)
local notation "B" => nativeBody prog st pin pout
local notation "work" => C7R8Retire.rows B radius

/-- Rebind the parameters for each full candidate table. The first
caller step is unconditional. Replacing a suffix changes the network,
so the proof starts at prefill even if the two programs share rows. -/
def WithCaller (m s : ℕ) (next : List (Groups.Group (base (rawWidth q k m+4)) s))
    {p : ℕ} (L : NoPELayout.Layout p) (fit : Fits (rawWidth q k m+4) L)
    (eps : ℚ) (hp : 0<eps) (costs : Costs) : Prop :=
  let net := C7R9Handoff.program (ports B) work m next
  let P := config costs p (groups net) eps
  let K : ℚ := gain eps
  Frozen fit net eps hp costs ∧
    ∀ (old : Phys (width (rawWidth q k m+4))) (seed : Phys p) (n : ℕ) (raw : Fin n → Bool),
      ∃ t b c v z, Execution (ports B) work m next fit eps K hp P.payloads old seed raw rfl
          publicationCoefficient t b c v z ∧ Charge P n t ∧
        (n≤1 → t=parserTicks P.payloads) ∧
        (2≤n → ∃ tr, Trials B radius m next fit eps K hp P.payloads seed raw t tr)

def CallerDispatch : Prop :=
  ∀ (m s : ℕ) (next : List (Groups.Group (base (rawWidth q k m+4)) s))
    {p : ℕ} (L : NoPELayout.Layout p) (fit : Fits (rawWidth q k m+4) L)
    (eps : ℚ) (hp : 0<eps) (costs : Costs),
      WithCaller prog st pin pout m s next L fit eps hp costs

theorem bind_caller (checked : C7R8Wide.Dispatch prog st pin pout publicationCoefficient) :
    CallerDispatch prog st pin pout := by
  intro m s next p L fit eps hp costs
  unfold WithCaller
  intro net P K
  refine ⟨freeze fit net eps hp costs,?_⟩
  intro old seed n raw
  have hK : 0<K := Nat.cast_pos.mpr (gain_pos eps hp)
  have path := checked n m eps K hp hK P.payloads rfl 0 raw
  by_cases hn : n ≤ 1
  · rw [if_pos hn] at path
    have del := C7R9Loader.short B radius m next eps K hp P.payloads old raw hK rfl
      publicationCoefficient hn path.1 path.2
    have ex := execute (ports B) work m next fit eps K hp P.payloads old seed raw rfl
      publicationCoefficient _ _ _ _ _ hK del
    exact ⟨_,_,_,_,_,ex,charge_publication P n _ path.1.2.1,fun _ => rfl,by omega⟩
  · rw [if_neg hn] at path
    obtain ⟨tr,e,live⟩ := path
    have long := C7R9Loader.long B radius m next eps K hp P.payloads old raw hK rfl (by omega)
      (C7R7BinaryPublish.engine_room q k) tr e publicationCoefficient live
    have check := long
    obtain ⟨_,_,b,c,v,z,del⟩ := long
    have ex := execute (ports B) work m next fit eps K hp P.payloads old seed raw rfl
      publicationCoefficient _ b c v z hK del
    exact ⟨_,b,c,v,z,ex,charge_publication P n _ live.2.2.2.2.2.2.1,
      fun h => (hn h).elim,fun _ => ⟨tr,trials B radius m next fit eps K hp P.payloads seed raw old
        rfl ex tr e check⟩⟩

theorem from_empty_kv_with : CallerDispatch program entry inputPort outputPort :=
  bind_caller program entry inputPort outputPort C7R8Wide.from_empty_kv

end
end Coconut.G2DeployedParameters

/-! ## Counting the entire caller -/

namespace Coconut.G2DeployedParameters
noncomputable section
open C7R9Tap (base)
set_option maxRecDepth 8000

variable {q h s : ℕ} (P : C7R6SearchBank.Ports q) (work : List (Groups.Group q h)) (m : ℕ)
    (next : List (Groups.Group (base (C7R4CommonRead.w m q+4)) s))

theorem caller_size :
    groups (C7R9Handoff.program P work m next) =
      groups (C7R9Handoff.program P work m (s:=s) []) + next.length := rfl

/-- An entry/exit pair in the chosen caller contributes two ordinary
groups, even when both happen to act trivially on a particular pass. -/
theorem wrap_size (before after : Groups.Group (base (C7R4CommonRead.w m q+4)) s) :
    groups (C7R9Handoff.program P work m (before :: next ++ [after])) =
      groups (C7R9Handoff.program P work m next) + 2 := by
  rw [caller_size,caller_size P work m next]
  simp only [List.length_append,List.length_cons,List.length_nil]
  omega

end
end Coconut.G2DeployedParameters

/-! ## A machine with an arbitrary caller -/

namespace Coconut.G2DeployedParameters
noncomputable section
open C7DeployedLayout (Shape squareLayout square_fits rootBound square_work numbering
  numbering_first targetAt move extraAt extra_injective extra_disjoint)
open PostC7BudgetSetup
open C7R9Network (width)
open C7R6StackTable (Program)
open C7R7BinaryPublish (rawWidth engineWidth)
open C7R6ThresholdProgram (program)
open C7R7ThresholdNative (entry inputPort outputPort)
set_option maxRecDepth 9000
set_option maxHeartbeats 1400000
set_option quotPrecheck false

variable {q k : ℕ} (prog : Program q 2 k) (st : Fin q) (pin pout : Fin k)

/-- The caller rows may be chosen after the machine and the inner work
area. Their actual length enters the fields before choosing the word.
This permits a larger setup or query table without reusing a cache. -/
def WiredDispatch : Prop :=
  ∀ {mq alphabet : ℕ} (M : Machine.Program mq alphabet) (q₀ : Fin mq)
      (plan : Machine.Program mq alphabet → Plan mq) (eps : ℚ) (hp : 0<eps),
    let a := plan M
    let d := rawWidth q k a.m+4
    let shape := a.shape.withMachine mq alphabet
    ∀ (s : ℕ) (next : List (Groups.Group (C7R9Tap.base d) s)) (root : ℕ) (hr : rootBound d shape ≤ root),
      let L := squareLayout d shape root hr
      let fit := square_fits d shape root hr
      L.base.states=mq ∧ (targetAt L (numbering q₀ a.shape a.size q₀)).val=24 ∧
        (∃ e : MachineCircuit.Reg mq alphabet ↪ Fin (root*root),
          ∀ i, NoPELayout.workStart L ≤ (e i).val ∧ ∀ j, e i≠move fit j) ∧
        WithCaller prog st pin pout a.m s next L fit eps hp a.costs

theorem wire_machines (checked : CallerDispatch prog st pin pout) :
    WiredDispatch prog st pin pout := by
  intro mq alphabet M q₀ plan eps hp a d shape s next root hr L fit
  have capacity := (square_work d shape root hr).1
  have room : MachineCircuit.width mq alphabet + (width d - 205) ≤ NoPELayout.workCount L :=
    le_trans (Nat.add_le_add_right (Nat.le_add_left _ a.shape.reserve) _) capacity
  refine ⟨a.size.symm,?_,?_,checked a.m s next L fit eps hp a.costs⟩
  · change 24+(numbering q₀ a.shape a.size q₀).val=24
    rw [numbering_first]
  · let e : Fin (MachineCircuit.width mq alphabet) ↪ Fin (root*root) :=
      ⟨extraAt room,extra_injective room⟩
    refine ⟨(MachineCircuit.regIndex mq alphabet).toEmbedding.trans e,fun i => ⟨?_,?_⟩⟩
    · exact NoPELayout.compiled_range L _
    · exact extra_disjoint fit room _

theorem from_empty_kv_machine_with : WiredDispatch program entry inputPort outputPort :=
  wire_machines program entry inputPort outputPort from_empty_kv_with

end
end Coconut.G2DeployedParameters
