import Coconut.G2CaptureResidual

/-! A uniform dyadic lower bound for the carrier of the actual proposal.
The exponent simultaneously covers the radius of the target body and
the depth budget already used for calibration. -/

namespace Coconut.G2ExitGainBits
noncomputable section
open G2CaptureResidual G2CarrierRecovery G2ExitCarrierBound
open G2TerminalTransport (proposed feedbackZ)
open C7DeployedLayout CausalNetwork
open Groups (Group)
open C7SameNetworkBoot (constant)

set_option maxRecDepth 11000
set_option maxHeartbeats 1800000
set_option quotPrecheck false

variable {p n r : ℕ} {eps : ℚ}

section Selection

def logWidth (p : ℕ) := Nat.clog 2 p + 4
def exponent (p G v : ℕ) := logWidth p * (G+2+v)
noncomputable def level (eps : ℚ) (E : ℕ) := 3 + ⌈eps⌉₊ + 2*E
def lower (eps : ℚ) (E : ℕ) : ℝ := 1 / 2^(level eps E)
def selected (eps : ℚ) (E : ℕ) := ⌈Real.sqrt (eps : ℝ) / lower eps E⌉₊
def output (eps : ℚ) (E : ℕ) : ℚ := (selected eps E : ℚ) + 1
def cost (x : ℚ) := x.num.natAbs.log2 + x.den.log2 + 3

theorem eps_bound (eps : ℚ) : (eps:ℝ) ≤ 2^⌈eps⌉₊ := by
  have h : (eps:ℝ) ≤ (⌈eps⌉₊:ℝ) := by exact_mod_cast (Nat.le_ceil eps)
  exact h.trans (by exact_mod_cast (Nat.lt_two_pow_self (n:=⌈eps⌉₊)).le)

theorem lower_pos (eps : ℚ) (E : ℕ) : 0 < lower eps E := by
  unfold lower
  positivity

theorem below_floor (he : 0<eps) {E : ℕ} {R : ℝ} (hr : 0≤R) (cap : R≤2^E) :
    lower eps E ≤ floorAt eps R := by
  have h : 0 < (eps:ℝ) := by exact_mod_cast he
  have hh := eps_bound eps
  unfold lower floorAt level
  apply one_div_le_one_div_of_le (by positivity)
  rw [pow_add, pow_add, mul_comm 2 E, pow_mul]
  have a : (1:ℝ) ≤ 2^⌈eps⌉₊ := one_le_pow₀ (by norm_num)
  have b : (1:ℝ) ≤ ((2:ℝ)^E)^2 := one_le_pow₀ (one_le_pow₀ (by norm_num))
  have c := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr cap 2)
    (show 0 ≤ 1+4*(eps:ℝ) by positivity)
  nlinarith only [c,mul_le_mul_of_nonneg_right hh (sq_nonneg ((2:ℝ)^E)),
    mul_le_mul_of_nonneg_right a (sq_nonneg ((2:ℝ)^E)),b]

/-- Characterize the actual integer in the terminal layer by comparisons
of rationals. Includes equality at an exact square. -/
theorem selected_le_iff (he : 0<eps) (E k : ℕ) :
    selected eps E ≤ k ↔ eps*((2:ℚ)^(level eps E))^2 ≤ (k:ℚ)^2 := by
  have h : 0 < (eps:ℝ) := by exact_mod_cast he
  rw [selected,Nat.ceil_le,lower,div_div_eq_mul_div,div_one]
  have pos : 0 ≤ Real.sqrt (eps:ℝ)*2^(level eps E) := by positivity
  rw [← sq_le_sq₀ pos (Nat.cast_nonneg k),mul_pow, Real.sq_sqrt h.le]
  norm_cast

theorem selected_le (he : 0<eps) (E : ℕ) :
    selected eps E ≤ 2^(⌈eps⌉₊+level eps E) := by
  rw [selected_le_iff he, Nat.cast_pow,Nat.cast_ofNat,pow_add,mul_pow]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  have hh : eps ≤ (2:ℚ)^⌈eps⌉₊ := by exact_mod_cast eps_bound eps
  exact hh.trans (by nlinarith [show (1:ℚ) ≤ 2^⌈eps⌉₊ from one_le_pow₀ (by norm_num)])

theorem output_ok (he : 0<eps) (E : ℕ) :
    0 < output eps E ∧ (eps:ℝ) ≤ ((output eps E:ℝ)*lower eps E)^2 := by
  have h : 0 < (eps:ℝ) := by exact_mod_cast he
  refine ⟨by unfold output; positivity, ?_⟩
  have bound : Real.sqrt (eps:ℝ) ≤ (output eps E:ℝ) * lower eps E := by
    apply (div_le_iff₀ (lower_pos eps E)).mp
    unfold output selected
    push_cast
    exact (Nat.le_ceil _).trans (le_add_of_nonneg_right zero_le_one)
  exact (Real.sq_sqrt h.le).symm.le.trans
    (pow_le_pow_left₀ (Real.sqrt_nonneg _) bound 2)

theorem gain_bits (he : 0<eps) (E : ℕ) :
    cost (output eps E) ≤ 7 + 2*⌈eps⌉₊ + 2*E := by
  let j := ⌈eps⌉₊+level eps E
  have hv : selected eps E+1 ≤ 2^(j+1) := by
    have h : selected eps E ≤ 2^j := selected_le he E
    have h' : 1 ≤ (2:ℕ)^j := Nat.one_le_iff_ne_zero.mpr (by positivity)
    rw [pow_succ]
    omega
  have h := log2_bound hv
  have hj : (2^(j+1):ℕ).log2 = j+1 := by
    rw [Nat.log2_eq_log_two, Nat.log_pow (by decide : 1<2)]
  rw [hj] at h
  have eq : output eps E = ((selected eps E + 1 : ℕ) : ℚ) := by
    simp [output]
  rw [cost,eq]
  simp only [Rat.num_natCast,Rat.den_natCast,Int.natAbs_natCast]
  have hone : Nat.log2 1 = 0 := by rw [Nat.log2_eq_log_two]; simp
  unfold j level at h
  omega

theorem linear_bits (he : 0<eps) (p G v : ℕ) :
    cost (output eps (exponent p G v)) ≤
      (7+2*⌈eps⌉₊+2*(G+2+v)) * logWidth p := by
  refine (gain_bits he _).trans ?_
  have pos : 1 ≤ logWidth p := by unfold logWidth; omega
  have h : 7+2*⌈eps⌉₊ ≤ (7+2*⌈eps⌉₊)*logWidth p := Nat.le_mul_of_pos_right _ pos
  unfold exponent
  nlinarith only [h]

end Selection


section Run

variable (L : NoPELayout.Layout p) (gs : List (Group p r)) (g : Group p r)
    (eps K : ℚ) (he : 0<eps) (fs : List (List Bool)) (seed : Phys p) (raw : Fin n → Bool)
local notation "h₀" => Initialization.slot L.base 0
local notation "front" => network L gs eps K he fs
local notation "endBlock" => C7R3ReaderPrefix.compute L eps K he g
local notation "bs" => (front ++ [endBlock])
local notation "state" => Prefill.continueRun bs (Prefill.prefill bs seed (word L raw))
local notation "old" => (fun j => (state j).hidden (.inl h₀))
local notation "domain" => Legal L gs g eps K he fs seed raw

/-- A legal pass halves a loose inverse-scale bound until the fixed
radius is reached. On the pulse itself we need the proposal, so the
last bit may still be outstanding at its input. -/
theorem tail (ys : List (Group p r)) (cover : Covers ys (gs ++ [g]))
    (hk : BosBounds.GainBudget eps K) (linear : g.D=0)
    {B : ℝ} (hb : 0≤B) {E T k : ℕ} (box : radius ys B ≤ (2:ℝ)^E)
    (start : (old T)⁻¹^2 ≤ 4*((2:ℝ)^(n+E))^2)
    (le : T≤k) (elapsed : T+n≤k+1) (later : ∀ j, T ≤ j → j ≤ k → domain B j) :
    lower eps E ≤ proposed g.A (feedbackZ L gs g eps K he fs seed raw k) h₀ := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le le
  let R := fun j : ℕ => (2:ℝ)^(n-j+E)
  have base (j : ℕ) : radius ys B ≤ R j :=
    box.trans (pow_le_pow_right₀ (by norm_num) (Nat.le_add_left ..))
  have halve (i : ℕ) : R i ≤ 2 * R (i+1) := by
    have h := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
      (show n-i+E ≤ n-(i+1)+E+1 by omega)
    simpa only [R,pow_succ,mul_comm] using h
  have bound (j : ℕ) (hj : j ≤ s) : (old (T+j))⁻¹^2 ≤ 4*(R j)^2 := by
    induction j with
    | zero => simpa [R] using start
    | succ j ih =>
      have pre : (old (T+j))⁻¹^2 ≤ 16*(R (j+1))^2 := by
        have hp : 0 ≤ R j := by unfold R; positivity
        nlinarith only [ih (by omega),pow_le_pow_left₀ hp (halve j) 2]
      exact (compressed_row L gs g eps K he fs seed raw ys cover hk linear hb _
        (later (T+j) (by omega) (by omega)) (base _) pre).2
  have lastEq : R (s+1) = 2^E := by simp [R,Nat.sub_eq_zero_of_le (show n ≤ s+1 by omega)]
  have pre : (old (T+s))⁻¹^2 ≤ 16*((2:ℝ)^E)^2 := by
    have h := halve s
    rw [lastEq] at h
    have hp : 0 ≤ R s := by unfold R; positivity
    nlinarith only [bound s le_rfl,pow_le_pow_left₀ hp h 2]
  exact (below_floor he (by positivity) le_rfl).trans
    (compressed_row L gs g eps K he fs seed raw ys cover hk linear hb _
      (later _ (by omega) le_rfl) box pre).1

end Run

/-- This is the same static test as the first physical query uses.
It contains no word and no trajectory data. -/
def Budget (rows : List (Group p r)) (B : ℝ) (G d τ₀ C : ℕ) : Prop :=
  ∃ (ys : List (Group p r)) (e z : ℕ), Covers ys rows ∧
    (GroupBudget.radius ys:ℝ)*(3*(p:ℝ)/2) ≤ (2:ℝ)^e ∧
    radius ys B ≤ (2:ℝ)^z ∧ FitsDepth p G (slack d τ₀ (C+2) + z + e)

theorem of_layout {rows ys : List (Group p r)} (cover : Covers ys rows)
    (G : ℕ) (eps : ℚ) (costs : G2DeployedParameters.Costs) (a d C : ℕ)
    (costs_bound : costs.budgetCoefficient.log2 ≤ a * bits p G)
    (mat : (GroupBudget.radius ys : ℝ) ≤ 2^(a*bits p G))
    (large : padding (multiplier eps (2*a+5) d C) ≤ G) :
    Budget rows 5 G d (ConstantParserPrefixCost.parserTicks
      (G2DeployedParameters.config costs p G eps).payloads) C := by
  obtain ⟨e,z,hf,hz,hs⟩ := layout_budget p G eps costs a d C ys costs_bound mat large
  exact ⟨ys,e,z,cover,hf,hz,hs⟩

section RunFromPublication
open G2WaitCommit C7FixedTrialToRecords
open C7R9Handoff (program)
open G2DeployedParameters (groups)
variable {q h U k s m : ℕ} {L : NoPELayout.Layout p}
    (ts : List (Group p U)) (room : Room (C7R4CommonRead.w m q + 4) k L)
    (P : C7R6SearchBank.Ports q) (work : List (Group q h))
    (next : List (Group (C7R9Tap.base (C7R4CommonRead.w m q+4)) s))
    (fit : Fits (C7R4CommonRead.w m q+4) L)
    (eps K : ℚ) (hp : 0<eps) (fs : List (List Bool)) (seed : Phys p) (raw : Fin n→Bool)
local notation "net" => program P work m next
local notation "fg" => frontRows ts fit net room
local notation "cm" => commit U fit net room
local notation "early" => Transient L fg cm eps K hp fs seed raw
local notation "domain" => Legal L fg cm eps K hp fs seed raw
local notation "rows" => fullRows ts fit net room
local notation "τ₀" => ConstantParserPrefixCost.parserTicks fs
local notation "G" => (ts.length+groups net)

theorem publication (v : ℕ) (passive : Passive room ts) (hk : BosBounds.GainBudget eps K)
    {B : ℝ} (hb : 4+|((constant fs):ℝ)| ≤ B) {d C : ℕ}
    (growth : searchFactor P work m ≤ (2:ℝ)^d)
    (budget : Budget rows B G d τ₀ C)
    {t i : ℕ} {hf : fs.length=6} {b c : Bool} {x y : List Bool}
    {orig : Phys (C7R9Network.width (C7R4CommonRead.w m q+4))}
    (pub : Publication ts room P work next fit eps K hp fs orig seed raw hf C t b c x y)
    (prior : ∀ j<t+2, early j)
    (le : t+2 ≤ i) (clock : t+2+n ≤ i+1)
    (late : ∀ l, t+2 ≤ l → l ≤ i → domain B l) :
    lower eps (exponent p G v) ≤ proposed (J fit net room)
      (feedbackZ L fg cm eps K hp fs seed raw i) (Initialization.slot L.base 0) := by
  obtain ⟨ys,e,z,cov,hf₁,hz,hsize⟩ := budget
  have bound : slack d τ₀ (C+2) + z + e ≤ exponent p G v :=
    Nat.le_trans hsize (Nat.mul_le_mul_left (logWidth p) (Nat.le_add_right (G+2) v))
  have search := search_legal ts room P work next fit eps K hp fs seed raw hk.1 pub prior growth
  have init := boot_unit (m:=m) ts room P work next fit fs passive (n+1)
  have lin := commit_D U fit net room
  have first := sharper L fg cm eps K hp fs seed raw ys cov hk lin hb init
    hf₁ hz (T:=t+1) (τ:=τ₀) (C:=C+2) ((Nat.le_succ _).trans pub.cost)
    (k:=t+2) le_rfl search (prior _ (Nat.lt_succ_self _)) (by intro l hl hr; omega)
  refine tail L fg cm eps K hp fs seed raw ys cov hk lin
    (by linarith [abs_nonneg ((constant fs):ℝ)]) ?_ ?_ le clock late
  · exact hz.trans (pow_le_pow_right₀ (by norm_num) (by omega))
  · exact first.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (pow_le_pow_right₀ (by norm_num) (Nat.add_le_add_left bound n)) _) (by norm_num))

end RunFromPublication

section Fixed
open G2WaitCommit C7FixedTrialToRecords
open G2DeployedParameters (groups)
open C7R7BinaryPublish (nativeBody rawWidth)
open C7R6Recirculate (ports)
open C7R7Loader (publicationCoefficient)
open C7R6ThresholdProgram (program)
open C7R7ThresholdNative (entry inputPort outputPort)
open C7R6StackTable (Program)
open ConstantParserPrefixCost (parserTicks)

variable {q k : ℕ} (prog : Program q 2 k) (st : Fin q) (pin pout : Fin k)
local notation "B₀" => nativeBody prog st pin pout
local notation "ops" => C7R8Retire.rows B₀ C7R7BinaryPublish.radius
local notation "bus" => ports B₀

/-- One fixed physical model. The dyadic lower bound, the exact integer
output gain and its cost precede the word, release and pulse. -/
def FixedExit : Prop :=
  ∀ (m s : ℕ) (next : List (Group (C7R9Tap.base (rawWidth q k m+4)) s))
    {p : ℕ} {L : NoPELayout.Layout p} (fit : Fits (rawWidth q k m+4) L)
    {U B : ℕ} (ts : List (Group p U)) (room : Room (rawWidth q k m+4) B L)
    (_ : Passive room ts) (eps K : ℚ) (hp : 0<eps) (_ : BosBounds.GainBudget eps K)
    (fs : List (List Bool)) (hf : fs.length=6) (R : ℝ),
    4+|((constant fs):ℝ)| ≤ R →
    let net := C7R9Handoff.program bus ops m next
    let fg := frontRows ts fit net room
    let cm := commit U fit net room
    let G := ts.length+groups net
    ∀ (d v : ℕ), searchFactor bus ops m ≤ (2:ℝ)^d →
      Budget (fg ++ [cm]) R G d (parserTicks fs) publicationCoefficient →
      max 2 (GroupBudget.radius fg:ℝ) ≤ (2:ℝ)^(logWidth p*v) →
      let E := exponent p G v
      let μ := lower eps E
      let out := output eps E
      0 < μ ∧ μ ≤ floorAt eps (max 2 (GroupBudget.radius fg:ℝ)) ∧
      0 < out ∧ (eps:ℝ) ≤ ((out:ℝ)*μ)^2 ∧
      cost out ≤ (7+2*⌈eps⌉₊+2*(G+2+v))*logWidth p ∧
      ∀ (w : List Bool) (old : Phys (C7R9Network.width (rawWidth q k m+4)))
        (t : ℕ) (b c : Bool) (x y : List Bool),
        Publication (m:=m) ts room bus ops next fit eps K hp fs old 0 w.get hf
          publicationCoefficient t b c x y →
        ∀ i, t+2 ≤ i → t+2+w.length ≤ i+1 →
          (∀ j, t+2 ≤ j → j ≤ i → Legal L fg cm eps K hp fs 0 w.get R j) →
          μ ≤ proposed (J fit net room) (feedbackZ L fg cm eps K hp fs 0 w.get i)
            (Initialization.slot L.base 0)

theorem apply_prefix (early : RecoveryPrefix prog st pin pout) :
    FixedExit prog st pin pout := by
  intro m s next p L fit U B ts room silent eps K hp hk fs hf R hR net fg cm G d v
    growth budget target E μ out
  have h := output_ok hp E
  refine ⟨lower_pos _ _, below_floor hp (le_max_of_le_left (by norm_num)) ?_,
    h.1,h.2,linear_bits hp p G v,?_⟩
  · exact target.trans (pow_le_pow_right₀ (by norm_num)
      (Nat.mul_le_mul_left _ (Nat.le_add_left v (G+2))))
  intro w old t b c x y pub i le steps late
  have prior := (early m s next fit ts room silent eps K hp hk.1 fs hf
    old 0 w.length w.get t b c x y pub).2
  exact publication (m:=m) ts room bus ops next fit eps K hp fs 0 w.get v
    silent hk hR growth budget pub prior le steps late

theorem fixed_exit : FixedExit program entry inputPort outputPort :=
  apply_prefix program entry inputPort outputPort G2WaitCommit.through_release

end Fixed

section Matrices

/-- A single bound on raw dimensions and coefficient magnitudes can be
discharged before choosing the pulse gain. It concerns the pre-terminal
groups only. -/
def Entries (b : ℕ) (g : Group p r) : Prop :=
  p ≤ 2^b ∧ r ≤ 2^b ∧ (∀ i j, |g.A i j| ≤ 2^b) ∧
    (∀ i j, |g.C i j| ≤ 2^b) ∧ (∀ i j, |g.D i j| ≤ 2^b)

theorem matrix {b : ℕ} (hp : p ≤ 2^b) (hr : r ≤ 2^b)
    (A : Matrix (Fin p) (Fin r) ℚ) (ha : ∀ i j, |A i j| ≤ 2^b) :
    GroupBudget.matrixBudget A ≤ (2:ℚ)^(3*b) := by
  unfold GroupBudget.matrixBudget UnifiedMask.budget
  have hx : (p:ℚ) ≤ 2^b := by exact_mod_cast hp
  have hy : (r:ℚ) ≤ 2^b := by exact_mod_cast hr
  calc
    _ ≤ ∑ _ : Fin p, ∑ _ : Fin r, (2:ℚ)^b :=
      Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => ha i j))
    _ = (p:ℚ)*(r*2^b) := by simp
    _ ≤ (2:ℚ)^b*(2^b*2^b) := by gcongr
    _ = (2:ℚ)^(3*b) := by rw [mul_comm 3 b,pow_mul]; ring

theorem factor {b : ℕ} {g : Group p r} (h : Entries b g) :
    GroupBudget.factor g ≤ (2:ℚ)^(2+6*b) := by
  obtain ⟨hp,hr,a,c,d⟩ := h
  have ha := matrix hp hp g.A a
  have hdc := mul_le_mul (matrix hp hr g.D d) (matrix hr hp g.C c)
    (GroupBudget.matrixBudget_nonneg _) (by positivity)
  have one : (1:ℚ) ≤ 2^(3*b) := one_le_pow₀ (by norm_num)
  unfold GroupBudget.factor
  rw [show 2+6*b = 2 + (3*b+3*b) by omega,pow_add,pow_add]
  nlinarith

theorem list_radius (gs : List (Group p r)) (b : ℕ)
    (h : ∀ g∈gs, Entries b g) :
    GroupBudget.radius gs ≤ (2:ℚ)^((2+6*b)*gs.length) := by
  induction gs with
  | nil => simp [GroupBudget.radius]
  | cons g gs ih =>
    rw [GroupBudget.radius, List.length_cons, Nat.mul_succ,pow_add,mul_comm]
    have hg := factor (h g (List.mem_cons_self ..))
    have hs := ih (fun f hf => h f (List.mem_cons_of_mem _ hf))
    exact mul_le_mul hs hg (zero_le_one.trans (GroupBudget.factor_one _)) (by positivity)

def radiusCoeff (a count : ℕ) := 1+(2+6*a)*count

theorem target_bound (gs : List (Group p r)) (a count : ℕ)
    (size : gs.length ≤ count)
    (h : ∀ g∈gs, Entries (logWidth p*a) g) :
    max 2 (GroupBudget.radius gs : ℝ) ≤ (2:ℝ)^(logWidth p*radiusCoeff a count) := by
  have one : 1 ≤ logWidth p := by unfold logWidth; omega
  have le := Nat.mul_le_mul_right count (show 2≤logWidth p*2 by omega)
  have pos : 1 ≤ radiusCoeff a count := Nat.le_add_right _ _
  have h₁ : 1 ≤ logWidth p*radiusCoeff a count := Nat.mul_pos one pos
  apply max_le
  · simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) h₁
  · have b := list_radius gs _ h
    have c := Nat.mul_le_mul_left (2+6*(logWidth p*a)) size
    have d : (2+6*(logWidth p*a))*gs.length ≤ logWidth p*radiusCoeff a count := by
      unfold radiusCoeff
      nlinarith only [le,c,one]
    exact_mod_cast b.trans (pow_le_pow_right₀ (by norm_num) d)

end Matrices

end
end Coconut.G2ExitGainBits
