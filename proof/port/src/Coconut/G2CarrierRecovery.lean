import Coconut.G2InclusiveReadBound
import Coconut.G5SharpLoadTime

/-!
# Restoring a uniform carrier after an initial transient

Transient rows need no common bound on their logical registers. They
still have to be actual paired inputs of the fixed physical loader,
with Ready, a unit and preservation of that unit. The physical output
of the previous POST-LN always bounds their absolute coordinates.
A later row within a fixed box can recover one binary exponent of
radius per pass. We do not insert any extra passes.
-/

namespace Coconut.G2CarrierRecovery
noncomputable section
open G2ExitCarrierBound G2InclusiveReadBound CausalNetwork
open C7DeployedLayout G2TerminalTransport
open C7SameNetworkBoot (constant)
open Groups (Group)
open ScaleBounds (Bounded)

set_option maxRecDepth 10000
set_option maxHeartbeats 1800000
set_option quotPrecheck false

variable {p r n : ℕ}

section Bounds
variable {eps K : ℚ} {R : ℝ}

theorem contract_block (he : 0 < eps) (hk : BosBounds.GainBudget eps K)
    {e f c : ℝ} (he0 : 0 ≤ e) (hin : e ≤ R^2) (hout : f ≤ R^2)
    (old : c⁻¹^2 ≤ 16*R^2) :
    f + (eps:ℝ)/(K:ℝ)^2 * (e + (eps:ℝ)*c⁻¹^2) ≤ 4*R^2 := by
  have E : 0 < (eps:ℝ) := by exact_mod_cast he
  have G : 0 < (K:ℝ) := by exact_mod_cast hk.1
  have a : 8*(eps:ℝ) ≤ (K:ℝ)^2 := by exact_mod_cast hk.2.2.1
  have b : 8*(eps:ℝ)^2 ≤ (K:ℝ)^2 := by exact_mod_cast hk.2.2.2.1
  have u : (eps:ℝ)/(K:ℝ)^2 ≤ 1/8 :=
    (div_le_iff₀ (sq_pos_of_pos G)).2 (by linarith only [a])
  have v : (eps:ℝ)^2/(K:ℝ)^2 ≤ 1/8 :=
    (div_le_iff₀ (sq_pos_of_pos G)).2 (by linarith only [b])
  have hu := mul_le_mul u hin he0 (by norm_num)
  have hv := mul_le_mul v old (sq_nonneg _) (by norm_num)
  calc
    _ = f + (eps:ℝ)/(K:ℝ)^2*e + (eps:ℝ)^2/(K:ℝ)^2*c⁻¹^2 := by ring
    _ ≤ _ := by linarith only [hu,hv,hout,sq_nonneg R]

theorem contract_read (he : 0 < eps) (hk : BosBounds.GainBudget eps K)
    (x : Vec p) {c : ℝ} (hc : 0 < c) (hv : energy x ≤ R^2)
    (old : c⁻¹^2 ≤ 16*R^2) :
    (BosProtocol.gainScale eps K c x)⁻¹^2 ≤ 4*R^2 := by
  have G : 0 < (K:ℝ) := by exact_mod_cast hk.1
  rw [BosProtocol.gainScale, scale_inverse_square he (mul_pos (scale_pos he hc x) G),
    mul_inv, mul_pow, scale_inverse_square he hc]
  refine le_trans (le_of_eq ?_) (contract_block he hk (energy_nonneg x) hv hv old)
  ring

end Bounds

section Rows
variable (L : NoPELayout.Layout p) (gs : List (Group p r)) (g : Group p r)
    (eps K : ℚ) (he : 0<eps) (fs : List (List Bool)) (seed : Phys p) (raw : Fin n → Bool)

local notation "h₀" => Initialization.slot L.base 0
local notation "front" => network L gs eps K he fs
local notation "last" => C7R3ReaderPrefix.compute L eps K he g
local notation "bs" => (front ++ [last])
local notation "state" => Prefill.continueRun bs (Prefill.prefill bs seed (word L raw))
local notation "allRows" => (gs ++ [g])
local notation "propAt" => (fun j => proposed g.A (feedbackZ L gs g eps K he fs seed raw j))
local notation "readAt" => logicalRead L gs g eps K he fs seed raw
local notation "old" => (fun j => (state j).hidden (.inl h₀))
local notation "domain" => Legal L gs g eps K he fs seed raw

theorem contract_row (hk : BosBounds.GainBudget eps K) (linear : g.D=0)
    {B : ℝ} (hB : 0 ≤ B) (j : ℕ) (legal : domain B j)
    {R : ℝ} (cover : radius allRows B ≤ R)
    (earlier : (old j)⁻¹^2 ≤ 16*R^2) :
    floorAt eps R ≤ propAt j h₀ ∧
    (old (j+1))⁻¹^2 ≤ 4*R^2 := by
  obtain ⟨a,x,ha,row,unit,ready,box,obs,carry⟩ := legal
  have hp : 0 < p := by have := L.base.room; omega
  let y := readAt j a x
  let b := BosProtocol.gainScale eps K (BosProtocol.gainScale eps K a x) y
  let z := Groups.run gs y
  let c := Groups.runScale eps K gs b y
  have hR : B ≤ R := (radius_ge allRows hB).trans cover
  have hx : energy x ≤ R^2 :=
    ScaleBounds.energy_bound hp (hB.trans hR) x (fun i => (box i).trans hR)
  have hy (i : ℕ) : energy (Groups.run ((allRows).take i) y) ≤ R^2 :=
    (energies hp allRows hB y obs i).trans (pow_le_pow_left₀
      (hB.trans (radius_ge allRows hB)) cover 2)
  have inv : a⁻¹^2 ≤ 16*R^2 := by
    simpa only [row,Pi.smul_apply,smul_eq_mul,pair_inl,unit,mul_one] using earlier
  have hb := BosProtocol.gainScale_pos he hk.1 ha x
  have hb' : 0 < b := BosProtocol.gainScale_pos he hk.1 hb y
  have bnd : b⁻¹^2 ≤ 4*R^2 := read_bound he hk y hb (hy 0) (contract_read he hk x ha hx inv)
  have hgs (i : ℕ) : energy (Groups.run (gs.take i) y) ≤ R^2 := by
    by_cases hi : i ≤ gs.length
    · simpa only [List.take_append_of_le_length hi] using hy i
    · have ht : gs.length ≤ i := by omega
      rw [List.take_of_length_le ht]
      simpa only [List.take_left] using hy gs.length
  have hz : energy z ≤ R^2 := by simpa only [List.take_length] using hgs gs.length
  have hc : 0 < c := Groups.runScale_pos eps K he hk.1 gs hb' _
  have hc' : c⁻¹^2 ≤ 4*R^2 := through_groups he hk gs y hb' bnd hgs
  have pre := prefix_exact L gs g eps K he fs seed raw hk.1 j ha x row ready
  obtain ⟨proposal,out⟩ := commit_exact L gs g eps K he fs seed raw hk.1 linear j hc z pre
  have next : Groups.eval g z h₀ = 1 := by rw [Groups.run_append] at carry; exact carry
  have hnext : energy (Groups.eval g z) ≤ R^2 := by
    have hh := hy (allRows).length
    rw [List.take_length,Groups.run_append] at hh
    exact hh
  constructor
  · change _ ≤ proposed g.A (feedbackZ L gs g eps K he fs seed raw j) h₀
    dsimp only at proposal
    rw [proposal,Pi.smul_apply,smul_eq_mul,next,mul_one]
    exact first_ln_floor he z hc hc' hz
  · dsimp only
    rw [out,Pi.smul_apply,smul_eq_mul,pair_inl,next,mul_one,
      nextScale_inverse_square he hk.1 _ _ _ hc]
    exact block_bound he hk (energy_nonneg z) hz hnext hc'


theorem post_cap (L : EosRead.Layout p) (tail : AttentionBlock.Parameters p 2 p r)
    (pre : Network p 2 p r) (input : AttentionPrefix.Stream p) (j : ℕ) (i : Fin p) :
    |full (pre ++ [tail]) input j (.inl i)| ≤ (p:ℝ)/2 := by
  induction pre generalizing input with
  | nil => exact birth_bound L tail input j (.inl i)
  | cons B pre ih => exact ih (AttentionBlock.full B input)

theorem feedback_cap (j : ℕ) (i : Fin p) :
    |(state j).hidden (.inl i)| ≤ (p:ℝ)/2 := by
  cases j with
  | zero =>
    change |(Prefill.prefill bs seed (word L raw)).hidden (.inl i)| ≤ _
    rw [Prefill.prefill_hidden, prefix_eq_full]
    exact post_cap L.base.reader last front _ _ i
  | succ j =>
    rw [Prefill.continue_hidden_succ]
    exact post_cap L.base.reader last front _ _ i

/-- Readiness and actual same-row preservation, with no input box. -/
def Transient (j : ℕ) : Prop :=
  ∃ (a : ℝ) (x : Vec p), 0 < a ∧ (state j).hidden = a • pair x ∧
    x h₀ = 1 ∧ Initialization.Ready L.base x ∧
    Groups.run allRows (readAt j a x) h₀ = 1

theorem transient_domain (hg : 0 < K) {j : ℕ}
    (src : Transient L gs g eps K he fs seed raw j)
    {R : ℝ} (pos : 0 ≤ R) (prior : (old j)⁻¹^2 ≤ 4*R^2) :
    domain (3*((p:ℝ)*R)/2) j := by
  obtain ⟨a,x,ha,row,unit,ready,carry⟩ := src
  have inv : a⁻¹^2 ≤ 4*R^2 := by
    simpa only [row,Pi.smul_apply,smul_eq_mul,pair_inl,unit,mul_one] using prior
  have ai : a⁻¹ ≤ 2*R := by nlinarith
  apply to_legal L gs g eps K he fs seed raw hg
  refine ⟨a,x,ha,row,unit,ready,?_,carry⟩
  intro i
  have cap := feedback_cap L gs g eps K he fs seed raw j i
  rw [row,Pi.smul_apply,smul_eq_mul,pair_inl,abs_mul,abs_of_pos ha] at cap
  have m := mul_le_mul ai cap (mul_nonneg ha.le (abs_nonneg _)) (by positivity)
  rw [← mul_assoc,inv_mul_cancel₀ ha.ne',one_mul] at m
  linarith

/-- A step whose input is controlled only by the preceding physical
POST-LN. Neither the number of steps nor the radius is part of the net. -/
theorem expand (hk : BosBounds.GainBudget eps K) (linear : g.D=0)
    {d j : ℕ} (factor : (GroupBudget.radius allRows:ℝ)*(3*(p:ℝ)/2) ≤ (2:ℝ)^d)
    (src : Transient L gs g eps K he fs seed raw j)
    {R : ℝ} (one : 1 ≤ R) (prior : (old j)⁻¹^2 ≤ 4*R^2) :
    (old (j+1))⁻¹^2 ≤ 4*((2:ℝ)^d * R)^2 := by
  have pos : 0 < R := lt_of_lt_of_le zero_lt_one one
  have legal := transient_domain L gs g eps K he fs seed raw hk.1 src pos.le prior
  have growth : R ≤ (2:ℝ)^d * R :=
    le_mul_of_one_le_left pos.le (one_le_pow₀ (by norm_num))
  have cov : radius allRows (3*((p:ℝ)*R)/2) ≤ (2:ℝ)^d * R := by
    refine max_le (one.trans growth) ?_
    convert mul_le_mul_of_nonneg_right factor pos.le using 1
    ring
  refine (contract_row L gs g eps K he fs seed raw hk linear (by positivity) j legal cov ?_).2
  exact prior.trans (by nlinarith [pow_le_pow_left₀ pos.le growth 2])

/-- Separate the transient and the controlled segment at an actual row.
The final row itself belongs to the controlled segment. -/
theorem recover (hk : BosBounds.GainBudget eps K) (linear : g.D=0)
    {B : ℝ} (hB : 4+|((constant fs):ℝ)| ≤ B)
    (boot : Groups.run allRows
      (InitProtocol.bootState L.base (constant fs) (BosRead.fingerprint (n+1))) h₀ = 1)
    {d : ℕ} (factor : (GroupBudget.radius allRows:ℝ)*(3*(p:ℝ)/2) ≤ (2:ℝ)^d)
    (T s e : ℕ) (cost : d*T ≤ s + e)
    (early : ∀ j < T, Transient L gs g eps K he fs seed raw j)
    (later : ∀ j ≤ s, domain B (T+j)) :
    floorAt eps ((2:ℝ)^e * radius allRows B) ≤ propAt (T+s) h₀ := by
  let R := radius allRows B
  have h0 : 0 ≤ B := le_trans (by positivity) hB
  have h1 : 1 ≤ R := le_max_left _ _
  have pos : 0 < R := zero_lt_one.trans_le h1
  let a := fun j : ℕ => (2:ℝ)^j * R
  have base (i : ℕ) : R ≤ a i :=
    le_mul_of_one_le_left pos.le (one_le_pow₀ (by norm_num))
  have mono {i l : ℕ} (h : i ≤ l) : a i ≤ a l :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) h) pos.le
  have grow (j : ℕ) (hj : j ≤ T) :
      (old j)⁻¹^2 ≤ 4*(a (d*j))^2 := by
    induction j with
    | zero =>
      simpa only [a,mul_zero,pow_zero,one_mul] using
        eos_inverse L gs g eps K he fs seed raw hk hB boot
    | succ j ih =>
      have step := expand L gs g eps K he fs seed raw hk linear factor (early j hj)
        (h1.trans (base (d*j))) (ih (by omega))
      simpa only [a,Nat.mul_succ,add_comm (d*j) d,pow_add,mul_assoc] using step
  have tail (j : ℕ) (hj : j ≤ s) :
      (old (T+j))⁻¹^2 ≤ 4*(a (d*T-j))^2 := by
    induction j with
    | zero => exact grow T le_rfl
    | succ j ih =>
      have next : a (d*T-j) ≤ 2 * a (d*T-(j+1)) := by
        have z := mono (show d*T-j ≤ (d*T-(j+1))+1 by omega)
        refine z.trans (le_of_eq ?_)
        simp only [a,pow_succ]
        ring
      have pre := ih (by omega)
      have lt0 := pos.le.trans (base (d*T-j))
      have pre' : (old (T+j))⁻¹^2 ≤ 16*(a (d*T-(j+1)))^2 := by
        nlinarith only [pre,pow_le_pow_left₀ lt0 next 2]
      exact (contract_row L gs g eps K he fs seed raw hk linear h0 (T+j)
        (later j (by omega)) (base _) pre').2
  have fin := tail s le_rfl
  have low := pos.le.trans (base (d*T-s))
  have ordered := mono (show d*T-s ≤ e by omega)
  have pre : (old (T+s))⁻¹^2 ≤ 16*(a e)^2 := by
    nlinarith only [fin,pow_le_pow_left₀ low ordered 2,sq_nonneg (a e)]
  exact (contract_row L gs g eps K he fs seed raw hk linear h0 (T+s)
    (later s le_rfl) (base e) pre).1

end Rows

section Clock
/-- The constant here is deliberately coarse and computable. -/
theorem sixth (k : ℕ) : (k+2)^6 ≤ 1000000 * 2^k := by
  induction k with
  | zero => decide
  | succ k ih =>
    by_cases low : k < 8
    · have bound : k+1+2 ≤ 10 := by omega
      calc
        _ ≤ 10^6 := Nat.pow_le_pow_left bound _
        _ = 1000000 := by decide
        _ ≤ _ := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
    · have h : 10*(k+1+2) ≤ 11*(k+2) := by omega
      have f := Nat.pow_le_pow_left h 6
      rw [mul_pow,mul_pow] at f
      rw [pow_succ 2]
      omega

def excess (A : ℕ) := 2 + A * (A*1000000)^5

theorem fifth (A n : ℕ) : A * C7R5Sizes.L (n+2)^5 ≤ n + excess A := by
  let k := (n+2).log2
  have eq : C7R5Sizes.L (n+2) = k+2 := by
    unfold C7R5Sizes.L F4ReciprocalBitStream.ceilLog2
    rw [if_neg (by omega), Nat.add_sub_cancel]
    unfold k
    omega
  rw [eq]
  unfold excess
  by_cases little : k+2 ≤ A*1000000
  · exact (Nat.mul_le_mul_left A (Nat.pow_le_pow_left little 5)).trans (by omega)
  have upper : 2^k ≤ n+2 := Nat.log2_self_le (by omega)
  have r : A*(k+2)^5 ≤ 2^k := by
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 1000000)
    calc
      _ = (A*1000000) * (k+2)^5 := by ring
      _ ≤ (k+2) * (k+2)^5 := Nat.mul_le_mul_right _ (by omega)
      _ = (k+2)^6 := by ring
      _ ≤ _ := sixth k
  omega

/-- No test of the particular word is used in fixing the slack. -/
def slack (d τ C : ℕ) := d*τ + excess (d*C)

theorem publication_slack (d τ C n T : ℕ)
    (budget : T ≤ τ+C*C7R5Sizes.L (n+2)^5) : d*T ≤ n + slack d τ C := by
  have h := Nat.mul_le_mul_left d budget
  rw [Nat.mul_add,←Nat.mul_assoc] at h
  unfold slack
  have := fifth (d*C) n
  omega

end Clock

section Publication
open G2TargetPrefix G2DeployedParameters
open private C7R8RestoredReader.row_feedback from Coconut.C7FixedTrialToRecords
open C7R9Network (stored width)
open C7R8RestoredReader (encoded)
open C7R9Handoff (program)
open C7R8DualPayload (common)
open C7R9Tap (base)
open C7FixedTrialToRecords

variable {d s q h : ℕ} {L : NoPELayout.Layout p}

theorem encoded_unit (fit : Fits d L) (u : Fin d) (v : Vec d) (z : ℝ) :
    push (move fit) (stored d (encoded u v) z) (Initialization.slot L.base 0) = v u := by
  rw [←moved_carrier fit,push_image]
  refine (C7R9Network.lower (encoded u v) z (C7R9ReadyLayout.fixedSlot d 0)).trans ?_
  have low (j : Fin 25) : encoded u v (C7R9ReadyLayout.fixedSlot d j) =
      if j.val=0 ∨ j.val=6 then v u else 0 :=
    C7R8RestoredReader.encoded_low u v
      ⟨j.val, by have := C7SameNetworkBoot.readerWidth_room d; omega⟩
  rw [low]
  norm_num

variable (P : C7R6SearchBank.Ports q) (work : List (Group q h)) (m : ℕ)
local notation "sz" => (C7R4CommonRead.w m q+4)
local notation "u₀" => (common m q).unit.castAdd 4
variable (next : List (Group (base (C7R4CommonRead.w m q+4)) s))
    (fit : Fits (C7R4CommonRead.w m q+4) L)
    (eps K : ℚ) (hp : 0<eps) (fs : List (List Bool)) (seed : Phys p) (raw : Fin n → Bool)
local notation "net" => program P work m next
local notation "stage" => C7R9Bridge.stage P work m n fs
local notation "enc" => (fun j => encoded u₀ (stage j))

private theorem stored_step {d r s : ℕ} (pr : C7R9Network.Program d r s) (v : Vec d) :
    Groups.run (C7R9Network.rows pr) (stored d (encoded pr.unit v) 0) =
      stored d (encoded pr.unit (Groups.run pr.body v))
        (FiniteCircuit.dot pr.pulse (encoded pr.unit v)) := by
  have body : Groups.run (C7R9Network.original pr) (encoded pr.unit v) =
      encoded pr.unit (Groups.run pr.body v) := by
    rw [C7R9Network.original, Groups.run, C7R9Outer.swap_encoded d (2+r) pr.unit v]
    exact C7R8RestoredReader.row_feedback pr.unit pr.body v
  exact (C7R9Join.cold (C7R9Outer.i (base d)) (C7R9Tap.enabled d) pr.pulse 1
    (C7R9Network.original pr) pr.next pr.release (encoded pr.unit v)
    (C7R9Tap.disabled_old pr.unit v)).trans
      (congrArg (fun x => stored d x (FiniteCircuit.dot pr.pulse (encoded pr.unit v))) body)

/-- The old comparison loop may use its whole workspace. Its unit comes
from the next actual comparison state, even on the publication step. -/
theorem stage_unit (hf : fs.length = 6) (j : ℕ) :
    Groups.run (G2DeployedParameters.rows fit net) (push (move fit) (stored sz (enc j) 0))
      (Initialization.slot L.base 0) = 1 := by
  rw [rows_idle fit net _ (dormant_encoded _ _ _)]
  have step : Groups.run (C7R9Network.rows net) (stored sz (enc j) 0) =
      stored sz (enc (j+1)) (FiniteCircuit.dot (net).pulse (enc j)) :=
    stored_step net (stage j)
  erw [step,encoded_unit]
  exact C7R9Bridge.carrier P work m fs hf (j+1)

variable (H : ℕ)
local notation "fg" => frontRows H fit net
local notation "cm" => commit fit net
local notation "actual" => run L (fullRows H fit net) eps K hp fs seed raw

theorem stage_transient (hf : fs.length = 6) (j : ℕ)
    (atStage : ∃ a : ℝ, 0<a ∧ (actual j).hidden = a • pair (push (move fit) (stored sz (enc j) 0))) :
    Transient L fg cm eps K hp fs seed raw j := by
  obtain ⟨a,ha,row⟩ := atStage
  unfold run at row
  rw [full_network] at row
  have quiet := quiet_encoded u₀ (stage j) 0
  have idleNow := idle fit _ quiet.1 quiet.2
  refine ⟨a,_,ha,row,(encoded_unit fit _ _ _).trans (C7R9Bridge.carrier P work m fs hf j),
    idleNow.1,?_⟩
  rw [idle_read L fg cm eps K hp fs seed raw j a _ idleNow.2]
  change Groups.run (fullRows H fit net) _ _ = _
  rw [full_run]
  exact stage_unit (n:=n) P work m next fit fs hf j

/-- Consume the actual prefilling and publication result, rather than
assuming the repeated comparison vector as an independent input. -/
theorem publication_prefix {hf : fs.length=6} {C t : ℕ} {b c : Bool} {v z : List Bool}
    {old : Phys (width (C7R4CommonRead.w m q+4))}
    (pub : G2TargetPrefix.Publication H P work m next fit eps K hp fs old seed raw hf C t b c v z)
    (j : ℕ) (hj : j≤t) :
    Transient L fg cm eps K hp fs seed raw j :=
  stage_transient P work m next fit eps K hp fs seed raw H hf j (pub.prior j hj).2


open Round2Output ConstantParserPrefixCost

/-- All prior rows and the latch, on the reserved deployment. Only the
latch needs the finite-box result from the retired writer. -/
theorem through_release (hK : 0<K) (hf : fs.length=6) (C t : ℕ)
    (delivery : C7R8Wide.Delivery P work m eps K hp fs 0 raw hf C t)
    (early : ∀ j<t, C7R8Wide.readAt P work m eps K hp fs 0 raw j (pub .ordinary)=0)
    (erase : C7R8Wide.Erased P work m eps K hp fs 0 raw (t+1))
    (right : C7R9Box.Right P work m n fs (t+1))
    (old : Phys (width (C7R4CommonRead.w m q+4))) :
    ∃ b c v z,
      Publication H P work m next fit eps K hp fs old seed raw hf C t b c v z ∧
      ∀ j<t+2, Transient L fg cm eps K hp fs seed raw j := by
  obtain ⟨start,time,⟨b,c,v,z,κ,total,size,published,_⟩,_⟩ := delivery
  have receipt := C7R9Handoff.deliver P work m next eps K hp fs old raw hK hf C t start
    time early erase right b c v z total size published
  have ex := execute P work m next fit eps K hp fs old seed raw hf C t b c v z hK receipt
  have real := publish H hK ex (release_path ex)
  refine ⟨b,c,v,z,real,?_⟩
  intro j hj
  by_cases before : j ≤ t
  · exact publication_prefix P work m next fit eps K hp fs seed raw H real j before
  have late : j = t+1 := by omega
  subst j
  have box := C7R9Bridge.bound P work m eps K hp fs raw hK hf t start b c v z published erase right
  have sampled := real.readFrame.2
  rw [← C7R9Bridge.payload_at P work m eps K hp fs raw hK hf t b c v z published] at sampled
  obtain ⟨a,ha,row⟩ := sampled
  unfold run at row
  rw [full_network] at row
  have quiet := quiet_encoded u₀ (stage (t+1)) 1
  have ok := idle fit _ quiet.1 quiet.2
  refine ⟨a,_,ha,row,(encoded_unit fit _ _ _).trans (C7R9Bridge.carrier P work m fs hf (t+1)),
    ok.1,?_⟩
  rw [idle_read L fg cm eps K hp fs seed raw (t+1) a _ ok.2]
  change Groups.run (fullRows H fit net) _ _ = _
  rw [full_run,rows_idle fit net _ (dormant_encoded _ _ _)]
  have fire : FiniteCircuit.dot (net).pulse (enc (t+1))=1 :=
    (C7R9Bridge.public P work m eps K hp fs raw hK hf (t+1) .ordinary).trans published.ordinaryNext
  let vals := C7R9Tap.data n fs hf b v (c::z)
  have action : Groups.run (C7R9Network.rows net) (stored sz (enc (t+1)) 1) =
      stored sz (C7R9ReadyLayout.packet sz vals) 0 := by
    erw [C7R9Network.rows,stored,C7R9Join.release _ _ _ _ _ _ _ _ (C7R9Tap.disabled_old _ _)
      (by simpa using box) fire]
    have output : qmul (net).release (enc (t+1)) = C7R9ReadyLayout.packet sz vals :=
      C7R9Bridge.transfer_at P work m eps K hp fs raw hK hf t start b c v z published
    erw [output]
    rfl
  erw [action,←moved_carrier fit,push_image]
  exact (C7R9Network.lower (C7R9ReadyLayout.packet sz vals) 0
    (C7R9ReadyLayout.fixedSlot sz 0)).trans rfl

/-- A second derivation of the same first publication cannot move the
boundary used for the carrier proof. -/
theorem time_unique {hf : fs.length=6} {C t t' : ℕ} {b c b' c' : Bool}
    {v z v' z' : List Bool} {old : Phys (width (C7R4CommonRead.w m q+4))}
    (a : Publication H P work m next fit eps K hp fs old seed raw hf C t b c v z)
    (b0 : Publication H P work m next fit eps K hp fs old seed raw hf C t' b' c' v' z') :
    t=t' := by
  rcases lt_trichotomy t t' with h|h|h
  · exact absurd ((b0.quiet t h).symm.trans a.published.ordinary) zero_ne_one
  · exact h
  · exact absurd ((a.quiet t' h).symm.trans b0.published.ordinary) zero_ne_one

end Publication


section FromEmpty
open C7R6StackTable (Program)
open C7R7BinaryPublish (nativeBody rawWidth engine_room)
open C7R6Recirculate (ports)
open C7R7Loader (publicationCoefficient)
open C7R7ThresholdNative (entry inputPort outputPort)
open C7R9Network (width)
open C7R9Tap (base)
open G2TargetPrefix
open ConstantParserPrefixCost (parserTicks)

variable {q k : ℕ} (prog : Program q 2 k) (st : Fin q) (pin pout : Fin k)
local notation "B₀" => nativeBody prog st pin pout
local notation "P₀" => ports B₀
local notation "ws" => C7R8Retire.rows B₀ C7R7BinaryPublish.radius

/-- All the length recovery rows on the very deployment used by the
caller, including the latch. The prefix length is determined by the
first pulse and is not an input of the program. -/
def Prefix (C : ℕ) : Prop :=
  ∀ (H m s : ℕ) (next : List (Group (base (rawWidth q k m+4)) s))
    {p : ℕ} {L : NoPELayout.Layout p} (fit : Fits (rawWidth q k m+4) L)
    (eps K : ℚ) (hp : 0<eps) (_ : 0<K) (fs : List (List Bool)) (hf : fs.length=6)
    (old : Phys (width (rawWidth q k m+4))) (seed : Phys p) (n : ℕ) (raw : Fin n→Bool)
    (t : ℕ) (b c : Bool) (v z : List Bool),
    Publication H P₀ ws m next fit eps K hp fs old seed raw hf C t b c v z →
    let net := C7R9Handoff.program P₀ ws m next
    (t+2 ≤ parserTicks fs + (C+2)*C7R5Sizes.L (n+2)^5) ∧
    ∀ j < t+2, Transient L (frontRows H fit net) (commit fit net) eps K hp fs seed raw j

theorem prefix_of_dispatch (C : ℕ) (checked : C7R8Wide.Dispatch prog st pin pout C) :
    Prefix prog st pin pout C := by
  intro H m s next p L fit eps K hp hK fs hf old seed n raw t b c v z a net
  refine ⟨(Nat.le_succ _).trans a.cost,?_⟩
  have path := checked n m eps K hp hK fs hf 0 raw
  by_cases hn : n ≤ 1
  · rw [if_pos hn] at path
    have same := C7R8Wide.ports P₀ ws m eps K hp fs 0 raw hK hf
    obtain ⟨_,_,_,_,other,all⟩ := through_release P₀ ws m next fit eps K hp fs seed raw H hK hf C
      (parserTicks fs) path.1 (fun j hj => by
        rw [(same j).2]
        exact C7R9ReadyShort.before_parser P₀ ws m eps K hp fs 0 raw hK hf j hj)
      (path.2 _) (C7R9Edge.from_short P₀ ws m fs hf hn _) old
    have eq := time_unique P₀ ws m next fit eps K hp fs seed raw H a other
    rw [eq]
    exact all
  · rw [if_neg hn] at path
    obtain ⟨tr,e,live⟩ := path
    have young := (C7R9ReadyLong.from_long B₀ C7R7BinaryPublish.radius m eps K hp fs 0 raw
      hK hf (by omega) (engine_room q k) tr e C live).1
    have edge := C7R9Edge.from_long B₀ C7R7BinaryPublish.radius m eps K hp fs 0 raw
      hK hf (by omega) (engine_room q k) tr e C live
    obtain ⟨_,_,_,erase,late,delivery⟩ := live
    obtain ⟨_,_,_,_,other,all⟩ := through_release P₀ ws m next fit eps K hp fs seed raw H hK hf C
      _ delivery young (erase _ (lt_trans late (Nat.lt_succ_self _))) edge old
    have eq := time_unique P₀ ws m next fit eps K hp fs seed raw H a other
    rw [eq]
    exact all

theorem from_empty :
    Prefix C7R6ThresholdProgram.program entry inputPort outputPort publicationCoefficient :=
  prefix_of_dispatch _ _ _ _ _ C7R8Wide.from_empty_kv

end FromEmpty

section Schedule
open ReferenceLoaderCost G5SharpLoadTime
open private G5SharpLoadTime.elapsed_append G5SharpLoadTime.elapsed_cons
  G5SharpLoadTime.elapsed_nil G5SharpLoadTime.elapsed_replicate from Coconut.G5SharpLoadTime

/-- The n unit offset updates are already present in the nonempty G.5
ledger. The zero-based handoff index is n+2+k, including installation.
Using this result on a physical run requires the ledger to be realized
there. An upper bound on elapsed time does not give this hypothesis. -/
theorem offset_passes (P : Program) (p s t k : ℕ) (nodes : Fin n → ℤ) (c : Timing n)
    (hn : 0 < n)
    (realized : (referenceSchedule p s nodes (onPublication P c t)).handoffPosition ≤ n+2+k+1) :
    t+2+n ≤ k := by
  have pub := publication_elapsed P c t
  simp only [Schedule.handoffPosition,referenceSchedule,closingEvents,if_neg hn.ne',
    G5SharpLoadTime.elapsed_append,G5SharpLoadTime.elapsed_cons,G5SharpLoadTime.elapsed_nil,
    G5SharpLoadTime.elapsed_replicate] at realized
  omega

/-- An alternate lower bound from actual distinct passes in the suffix. -/
theorem distinct_passes {T k : ℕ} (hit : Fin n → ℕ) (inj : Function.Injective hit)
    (live : ∀ i, T ≤ hit i ∧ hit i < k) : T+n ≤ max T k := by
  let f := fun i => (⟨hit i - T,by have := live i; omega⟩ : Fin (k-T))
  have unique : Function.Injective f := by
    intro i j eq
    have h : hit i - T = hit j - T := congrArg Fin.val eq
    apply inj
    have := live i
    have := live j
    omega
  have h := Fintype.card_le_of_injective f unique
  rw [Fintype.card_fin,Fintype.card_fin] at h
  omega

end Schedule

section Uniform
variable (L : NoPELayout.Layout p) (gs : List (Group p r)) (g : Group p r)
    (eps K : ℚ) (he : 0<eps) (fs : List (List Bool))
local notation "h₀" => Initialization.slot L.base 0
local notation "allRows" => (gs ++ [g])

/-- The constants, including the slack for small words, precede all the
word, transient length and elapsed time quantifiers. The short direct
branch may have no controlled passes before its handoff. -/
theorem uniform_recovery (hk : BosBounds.GainBudget eps K) (linear : g.D=0)
    {B : ℝ} (hB : 4+|((constant fs):ℝ)| ≤ B)
    (unit : ∀ i, Groups.run allRows
      (InitProtocol.bootState L.base (constant fs) (BosRead.fingerprint i)) h₀ = 1)
    (τ C : ℕ) {target : ℝ} (ht : 0 < target) :
    ∃ (μ : ℝ) (out : ℚ), 0 < μ ∧ μ ≤ target ∧ 0 < out ∧
      (eps:ℝ) ≤ ((out:ℝ)*μ)^2 ∧
      ∀ (w : List Bool) (T k : ℕ),
        T ≤ τ + C * C7R5Sizes.L (w.length+2)^5 →
        T ≤ k → T + w.length ≤ k+1 →
        (∀ j < T, Transient L gs g eps K he fs 0 w.get j) →
        (∀ j, T ≤ j → j ≤ k → Legal L gs g eps K he fs 0 w.get B j) →
        μ ≤ proposed g.A (feedbackZ L gs g eps K he fs 0 w.get k) h₀ := by
  obtain ⟨d,hd⟩ := pow_unbounded_of_one_lt
    ((GroupBudget.radius allRows:ℝ)*(3*(p:ℝ)/2)) (by norm_num : (1:ℝ)<2)
  let e := slack d τ C + 1
  let R := (2:ℝ)^e * radius allRows B
  let μ := min target (floorAt eps R)
  have pos : 0 < μ := lt_min ht (floor_pos he R)
  obtain ⟨out,good,large⟩ := output_gain eps he pos
  refine ⟨μ,out,pos,min_le_left _ _,good,large,?_⟩
  intro w T k cost le steps early later
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le le
  have spent := publication_slack d τ C w.length T cost
  have ok : d*T ≤ s+e := by unfold e; omega
  exact (min_le_right _ _).trans (recover L gs g eps K he fs 0 w.get hk linear hB
    (unit _) hd.le T s e ok early (fun j hj => later (T+j) (by omega) (by omega)))

end Uniform

section Handoff
open C7R6StackTable (Program)
open C7R7BinaryPublish (nativeBody rawWidth)
open C7R6Recirculate (ports)
open C7R7Loader (publicationCoefficient)
open C7R7ThresholdNative (entry inputPort outputPort)
open C7R9Tap (base)
open G2TargetPrefix G2DeployedParameters
open ConstantParserPrefixCost (parserTicks)

variable {q k : ℕ} (prog : Program q 2 k) (st : Fin q) (pin pout : Fin k)
local notation "B₀" => nativeBody prog st pin pout
local notation "P₀" => ports B₀
local notation "ws" => C7R8Retire.rows B₀ C7R7BinaryPublish.radius

/-- The empty case requires only its own exit pulse. For one bit there
is no lower-clock obligation beyond reaching the caller. For longer
words we ask for enough elapsed feedback positions on this same run.
T is determined internally, and neither a source certificate nor a box
for any of the first T rows appears in the conclusion. -/
def CarrierAfterPublication : Prop :=
  ∀ (H m s : ℕ) (next : List (Group (base (rawWidth q k m+4)) s))
    {p : ℕ} (L : NoPELayout.Layout p) (fit : Fits (rawWidth q k m+4) L)
    (eps : ℚ) (hp : 0<eps) (costs : Costs),
    let net := C7R9Handoff.program P₀ ws m next
    let P := config costs p (H+groups net) eps
    let K : ℚ := gain eps
    let fs := P.payloads
    let gs := frontRows H fit net
    let g := commit fit net
    ∀ (B target : ℝ), 4 + |((constant fs):ℝ)| ≤ B → 0 < target →
    ∃ (μ : ℝ) (out : ℚ), 0 < μ ∧ μ ≤ target ∧ 0 < out ∧
      (eps:ℝ) ≤ ((out:ℝ)*μ)^2 ∧
      ∀ w : List Bool, ∃ t b c v z,
        Publication H P₀ ws m next fit eps K hp fs 0 0 w.get rfl
          publicationCoefficient t b c v z ∧
        Before H fit net eps K hp fs 0 w.get (t+2) ∧
        Continuation H P₀ ws m next fit eps K hp fs 0 w.get rfl t b c v z ∧
        PostC7BudgetSetup.Charge P w.length t ∧
        ∀ i : ℕ,
          (w = [] → Pulse H fit net eps K hp fs 0 w.get i) →
          (w ≠ [] → t+2 ≤ i ∧ (2 ≤ w.length → t+2+w.length ≤ i) ∧
            ∀ j, t+2 ≤ j → j ≤ i → Legal L gs g eps K hp fs 0 w.get B j) →
          μ ≤ proposal H P₀ ws m next fit eps hp fs w i (Initialization.slot L.base 0)

theorem after_publication (loader : WithPrefix prog st pin pout)
    (prefixOk : Prefix prog st pin pout publicationCoefficient) :
    CarrierAfterPublication prog st pin pout := by
  intro H m s next p L fit eps hp costs net P K fs gs g B target budget ht
  have hk : BosBounds.GainBudget eps K := gain_bos eps hp
  obtain ⟨a,pos,empty⟩ := empty_floor H fit net eps K hp fs
  obtain ⟨μ,out,hμ,small,good,large,lower⟩ := uniform_recovery L gs g eps K hp fs hk
    (commit_D fit net) budget (boot_unit H P₀ ws m next fit fs)
    (parserTicks fs) (publicationCoefficient+2) (lt_min ht pos)
  refine ⟨μ,out,hμ,small.trans (min_le_left _ _),good,large,?_⟩
  intro w
  obtain ⟨t,b,c,v,z,real,before,cont,charge,_⟩ :=
    (loader H m s next L fit eps hp costs).2 0 0 w.length w.get
  refine ⟨t,b,c,v,z,real,before,cont,charge,?_⟩
  intro i pulse live
  rw [proposal_eq]
  by_cases hw : w = []
  · subst w
    exact (small.trans (min_le_right _ _)).trans (empty i (pulse rfl))
  obtain ⟨limit,initial⟩ := prefixOk H m s next fit eps K hp hk.1 fs rfl
    0 0 w.length w.get t b c v z real
  obtain ⟨le,length,late⟩ := live hw
  exact lower w (t+2) i limit le (by
    by_cases hl : 2 ≤ w.length
    · exact (length hl).trans (Nat.le_succ _)
    · omega)
    initial late

theorem deployed_recovery :
    CarrierAfterPublication C7R6ThresholdProgram.program entry inputPort outputPort :=
  after_publication _ _ _ _ G2TargetPrefix.from_empty_kv_with from_empty

end Handoff

end
end Coconut.G2CarrierRecovery
