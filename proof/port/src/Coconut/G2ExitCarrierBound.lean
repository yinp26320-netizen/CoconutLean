import Coconut.G2TargetPrefix
import Coconut.GroupBudget

/-!
# The carrier before the terminal FFN (145 pages, C.5, F.9, G.2, K)

The gain in this file is the loading gain.  No assumption about a later
target gain, a numerical output, or a simulator at the handoff is used.
The old, paired execution starts at the raw prompt.  All attention values
below refer to the histories of that execution, including the current
row.  The conclusion is about the proposal on that very execution.

The domain of the theorem is explicit.  A reference loader must preserve
the unit register, stay ready for the two readers, and meet its logical
range bounds.  These are obligations of the source program.  Neither a
uniform carrier floor nor a bound on the number of passes is one of them.
-/

namespace Coconut.G2ExitCarrierBound
noncomputable section
open CausalNetwork C7DeployedLayout G2TerminalTransport
open C7SameNetworkBoot (constant)
open Groups (Group)
open ScaleBounds (Bounded)
open F4FixedFeedbackSchedule.AppendPrefix (splitCaches pass_append)
open NoPEExactPathBridge (firstLN)
open private C7R3ReaderPrefix.tail_pass C7R3ReaderPrefix.tail_full
  C7R3ReaderPrefix.finish from Coconut.C7FixedTrialToRecords

set_option maxRecDepth 10000
set_option maxHeartbeats 1600000
set_option quotPrecheck false

variable {p r n : ℕ}

section Bounds
variable {eps K : ℚ} {R : ℝ}

/-- One complete block.  The coefficient bounds here follow directly
from the deployed integer gain, without changing its value. -/
theorem block_bound (he : 0 < eps) (hk : BosBounds.GainBudget eps K)
    {e f c : ℝ} (he0 : 0 ≤ e) (hin : e ≤ R^2) (hout : f ≤ R^2)
    (old : c⁻¹^2 ≤ 4*R^2) :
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

theorem read_bound (he : 0 < eps) (hk : BosBounds.GainBudget eps K)
    (x : Vec p) {c : ℝ} (hc : 0 < c) (hv : energy x ≤ R^2)
    (old : c⁻¹^2 ≤ 4*R^2) :
    (BosProtocol.gainScale eps K c x)⁻¹^2 ≤ 4*R^2 := by
  have G : 0 < (K:ℝ) := by exact_mod_cast hk.1
  rw [BosProtocol.gainScale, scale_inverse_square he (mul_pos (scale_pos he hc x) G),
    mul_inv, mul_pow, scale_inverse_square he hc]
  refine le_trans (le_of_eq ?_) (block_bound he hk (energy_nonneg x) hv hv old)
  ring

theorem through_groups (he : 0 < eps) (hk : BosBounds.GainBudget eps K)
    (gs : List (Group p r)) (x : Vec p) {c : ℝ} (hc : 0 < c)
    (old : c⁻¹^2 ≤ 4*R^2)
    (bounds : ∀ i, energy (Groups.run (gs.take i) x) ≤ R^2) :
    (Groups.runScale eps K gs c x)⁻¹^2 ≤ 4*R^2 := by
  induction gs generalizing x c with
  | nil => exact old
  | cons g gs ih =>
    apply ih (Groups.eval g x) (nextScale_pos he hk.1 _ _ _ hc x)
    · rw [nextScale_inverse_square he hk.1 _ _ _ hc]
      exact block_bound he hk (energy_nonneg x) (bounds 0) (bounds 1) old
    · intro i
      exact bounds (i+1)

/-- This radius counts the actual matrices, including padding and the commit. -/
def radius (gs : List (Group p r)) (B : ℝ) : ℝ :=
  max 1 ((GroupBudget.radius gs : ℝ)*B)

theorem radius_ge (gs : List (Group p r)) {B : ℝ} (hB : 0 ≤ B) :
    B ≤ radius gs B := by
  have hr : (1:ℝ) ≤ GroupBudget.radius gs := by exact_mod_cast GroupBudget.radius_one gs
  exact (le_mul_of_one_le_left hB hr).trans (le_max_right _ _)

theorem energies (hp : 0 < p) (gs : List (Group p r)) {B : ℝ} (hB : 0 ≤ B)
    (x : Vec p) (hx : Bounded B x) (i : ℕ) :
    energy (Groups.run (gs.take i) x) ≤ radius gs B ^ 2 := by
  apply ScaleBounds.energy_bound hp (hB.trans (radius_ge gs hB))
  intro j
  have hj := GroupBudget.run_bound (gs.take i) hB x hx j
  have ht : (GroupBudget.radius (gs.take i) : ℝ) ≤ GroupBudget.radius gs := by
    exact_mod_cast GroupBudget.take_radius gs i
  exact hj.trans ((mul_le_mul_of_nonneg_right ht hB).trans (le_max_right _ _))

/-- First LN on the last computation block. -/
def floorAt (eps : ℚ) (R : ℝ) := 1 / (1 + (1+4*(eps:ℝ))*R^2)

theorem floor_pos (he : 0 < eps) (R : ℝ) : 0 < floorAt eps R := by
  unfold floorAt
  positivity

theorem first_ln_floor (he : 0 < eps) (y : Vec p) {c : ℝ} (hc : 0 < c)
    (old : c⁻¹^2 ≤ 4*R^2) (hy : energy y ≤ R^2) :
    floorAt eps R ≤ scale eps c y := by
  have E : 0 < (eps:ℝ) := by exact_mod_cast he
  apply ScaleBounds.lower_from_inverse_bound (scale_pos he hc y) (by positivity)
  rw [scale_inverse_square he hc]
  linarith only [hy,mul_le_mul_of_nonneg_left old E.le]

end Bounds

section Boot

theorem boot_box (L : Initialization.Layout p) (c : ℚ) (i : ℕ) :
    Bounded (4+|(c:ℝ)|) (InitProtocol.bootState L c (BosRead.fingerprint i)) := by
  intro j
  have hu (k : Fin p) : |BosRead.unit k j| ≤ 1 := by
    unfold BosRead.unit
    split_ifs <;> norm_num
  have hf : |BosRead.fingerprint i| ≤ 1 := by
    rw [abs_of_nonneg (BosBounds.fingerprint_nonneg i)]
    linarith [BosBounds.fingerprint_lt_quarter i]
  have hmul (k : Fin p) (a : ℝ) : |a*BosRead.unit k j| ≤ |a| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (hu _)
  simp only [InitProtocol.bootState, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  apply abs_le.mpr
  have u := abs_le.mp (hu (Initialization.slot L 0))
  have v := abs_le.mp (hu (Initialization.slot L 6))
  have b := abs_le.mp (hu (Initialization.boot L))
  have f := abs_le.mp ((hmul (Initialization.slot L 7) (BosRead.fingerprint i)).trans hf)
  have t := abs_le.mp (hmul (Initialization.constant L) (c:ℝ))
  constructor <;> linarith only [u.1,u.2,v.1,v.2,b.1,b.2,f.1,f.2,t.1,t.2]

/-- Exact coefficient of the two-reader prompt output. -/
def bootGain (L : NoPELayout.Layout p) (eps K c : ℚ) (tok : BosProtocol.Token) (i : ℕ) :=
  nextScale eps K (Initialization.matrix L.base c) (0 : Matrix (Fin 0) (Fin p) ℚ) 0
    (BosBounds.kappa p eps K i) (BosBounds.profile L.base.reader.base tok i)

theorem boot_bound (L : NoPELayout.Layout p) {eps K : ℚ} (he : 0 < eps)
    (hk : BosBounds.GainBudget eps K) (c : ℚ) (tok : BosProtocol.Token) (i : ℕ)
    {R : ℝ} (hR : 1 ≤ R) (hb : 4+|(c:ℝ)| ≤ R) :
    (bootGain L eps K c tok i)⁻¹^2 ≤ 4*R^2 := by
  have hz : 1 ≤ R^2 := by nlinarith
  have hi := BosBounds.kappa_inverse_lt_one L.base.reader.base he hk i
  have upper := (BosBounds.profile_energy_interval L.base.reader.base tok i).2
  unfold bootGain
  rw [nextScale_inverse_square he hk.1 _ _ _ (BosBounds.kappa_pos he hk.1 i),
    Initialization.source_eq, InitProtocol.update_profile]
  apply block_bound he hk (energy_nonneg _) (upper.trans (by linarith)) _ (by linarith)
  apply ScaleBounds.energy_bound (by have := L.base.room; omega) (by linarith)
  exact fun j => (boot_box L.base c i j).trans hb

end Boot

section Inclusive

variable {t : ℕ}

/-- Logical increment computed from the two inclusive attention heads.
a is the actual first-reader scale on this row. -/
def observed (L : Initialization.Layout p) (eps K c : ℚ) (he : 0 < eps)
    (past : AttentionBlock.History 2 t p) (a : ℝ) (x : Vec p) :=
  let b := Initialization.parameters L eps K c he
  let h := fun i => attention (b.heads i) (past i) (a • pair x)
  x + a⁻¹ • EosRead.observations L.reader h

theorem observed_idle (L : Initialization.Layout p) (eps K c : ℚ) (he : 0 < eps)
    (past : AttentionBlock.History 2 t p) (tw : past 0 = past 1)
    (a : ℝ) (x : Vec p) (off : x (Initialization.slot L 9) = 0) :
    observed L eps K c he past a x = x := by
  have eq := EosRead.inactive_attention L.reader (past 1) (a • pair x)
    (by change a*x (Initialization.slot L 9) = 0; rw [off,mul_zero])
  simp [observed, EosRead.observations, Initialization.parameters, EosRead.parameters, tw, eq]

theorem second_reader (L : Initialization.Layout p) (eps K c : ℚ) (he : 0 < eps)
    (hg : 0 < K) (past : AttentionBlock.History 2 t p) (a : ℝ) (ha : 0 < a)
    (x : Vec p) (ready : Initialization.Ready L x) :
    let y := observed L eps K c he past a x
    (AttentionBlock.step (Initialization.parameters L eps K c he) past (a • pair x)).1 =
      BosProtocol.gainScale eps K a y • pair y := by
  let b := Initialization.parameters L eps K c he
  let h := fun i => attention (b.heads i) (past i) (a • pair x)
  let o := EosRead.observations L.reader h
  let y := x + a⁻¹ • o
  have hr : Initialization.Ready L y := by
    have ho := Initialization.ready_smul L a⁻¹ o (InitProtocol.observations_ready L h)
    refine ⟨fun i hi => ?_, ?_⟩
    · exact (congrArg₂ (· + ·) (ready.1 i hi) (ho.1 i hi)).trans (zero_add _)
    · exact congrArg₂ (· + ·) ready.2 ho.2
  have add : a • pair x + pair o = a • pair y := by
    have v : a • x + o = a • y := by
      rw [show y = x + a⁻¹ • o from rfl,smul_add,smul_smul,mul_inv_cancel₀ ha.ne',one_smul]
    rw [← pair_smul,← pair_smul,← v]
    funext i
    cases i <;> simp [pair,add_comm]
  change AttentionBlock.finish (Initialization.parameters L eps K c he) (a • pair x) h =
    BosProtocol.gainScale eps K a y • pair y
  rw [Initialization.parameters,EosRead.finish_eq,add,
    computationBlock_pair (by have := L.room; omega) he hg _ _ _ ha,
    Initialization.source_eq, Initialization.update_of_ready L c y hr]
  simp only [nextScale, Initialization.source_eq, Initialization.update_of_ready L c y hr,
    BosProtocol.gainScale]

end Inclusive

section Trace
variable (L : NoPELayout.Layout p) (gs : List (Group p r)) (g : Group p r)
    (eps K : ℚ) (he : 0<eps) (fs : List (List Bool)) (seed : Phys p) (raw : Fin n → Bool)

local notation "h₀" => Initialization.slot L.base 0
local notation "front" => network L gs eps K he fs
local notation "last" => C7R3ReaderPrefix.compute L eps K he g
local notation "bs" => (front ++ [last])
local notation "state" => Prefill.continueRun bs (Prefill.prefill bs seed (word L raw))
local notation "cache" => (fun j => (splitCaches [last] front (state j).caches).1)
local notation "allRows" => (gs ++ [g])
local notation "propAt" => (fun j => proposed g.A (feedbackZ L gs g eps K he fs seed raw j))
local notation "boot" => InitProtocol.bootState L.base (constant fs) (BosRead.fingerprint (n+1))

/-- The new readings cannot be supplied independently of the history. -/
def logicalRead (j : ℕ) (a : ℝ) (x : Vec p) :=
  observed L.base eps K (constant fs) he (cache j).2.1 (BosProtocol.gainScale eps K a x) x

local notation "readAt" => logicalRead L gs g eps K he fs seed raw

theorem idle_read (j : ℕ) (a : ℝ) (x : Vec p) (off : x (Initialization.slot L.base 9) = 0) :
    readAt j a x = x :=
  observed_idle _ _ _ _ _ _ (prefix_heads L gs g eps K he fs seed raw j).2 _ x off

/-- The actual feedback vector, the two-cache read and the physical output
of the prefix all share their time index. -/
theorem prefix_exact (hg : 0 < K) (j : ℕ) {a : ℝ} (ha : 0 < a) (x : Vec p)
    (row : (state j).hidden = a • pair x) (ready : Initialization.Ready L.base x) :
    let y := readAt j a x
    let b := BosProtocol.gainScale eps K (BosProtocol.gainScale eps K a x) y
    (pass front (cache j) (state j).hidden).1 =
      Groups.runScale eps K gs b y • pair (Groups.run gs y) := by
  have tw := prefix_heads L gs g eps K he fs seed raw j
  have clear : BosRead.raw L.base.reader.base (a • pair x) = 0 := by
    rw [← pair_smul]
    exact ReadoutFeedback.ready_raw L.base _ (Initialization.ready_smul L.base a x ready)
  intro y b
  have hb : 0 < b :=
    BosProtocol.gainScale_pos he hg (BosProtocol.gainScale_pos he hg ha x) y
  have hp : 0 < p := by have := L.base.room; omega
  rw [row]
  change (pass (gs.map (C7R3ReaderPrefix.compute L eps K he)) (cache j).2.2
    (AttentionBlock.step (ReaderPadding.initial (r:=r) L.base eps K (constant fs) he) (cache j).2.1
      (AttentionBlock.step (BosRead.parameters (r:=r) L.base.reader.base eps K he)
        (cache j).1 (a • pair x)).1).1).1 = _
  rw [C7R3ReaderPrefix.tail_pass, BosProtocol.inactive_paired _ eps K he hg _ ha x tw.1.symm clear,
    ReaderPadding.initial_step_zero,
    second_reader L.base eps K (constant fs) he hg _ _ (BosProtocol.gainScale_pos he hg ha x) x ready]
  exact Groups.runBlocks_pair hp eps K he hg gs hb y

/-- The two views of the commit differ by exactly its two LN scales. -/
theorem commit_exact (hg : 0 < K) (linear : g.D=0) (j : ℕ)
    {c : ℝ} (hc : 0 < c) (z : Vec p)
    (pre : (pass front (cache j) (state j).hidden).1 = c • pair z) :
    propAt j = scale eps c z • Groups.eval g z ∧
    (state (j+1)).hidden =
      nextScale eps K g.A g.C g.D c z • pair (Groups.eval g z) := by
  have hp : 0 < p := by have := L.base.room; omega
  constructor
  · dsimp only
    rw [feedbackZ,terminal_split,pre]
    unfold firstLN
    rw [compute_mix,add_zero]
    exact proposed_ln_pair hp eps g linear c z
  · have full : (state (j+1)).hidden =
        (pass [last] (splitCaches [last] front (state j).caches).2
          (pass front (cache j) (state j).hidden).1).1 :=
      (pass_append front [last] (state j).caches (state j).hidden).1
    rw [full, pre]
    exact (C7R3ReaderPrefix.finish L eps K he g _ _).trans
      (computationBlock_pair hp he hg _ _ _ hc z)


/-- A logical source certificate, stated only at the actual inputs.
It bounds fresh observations in the same units as the source program.
On an idle row this second bound reduces to the first by idle_read. -/
def Legal (B : ℝ) (j : ℕ) : Prop :=
  ∃ (a : ℝ) (x : Vec p), 0 < a ∧ (state j).hidden = a • pair x ∧
    x h₀ = 1 ∧ Initialization.Ready L.base x ∧ Bounded B x ∧
    Bounded B (readAt j a x) ∧ Groups.run allRows (readAt j a x) h₀ = 1

local notation "old" => (fun j => (state j).hidden (.inl h₀))
local notation "domain" => Legal L gs g eps K he fs seed raw

/-- No fresh reading is required on a zero-capture row. -/
theorem idle_legal {B : ℝ} {j : ℕ} {a : ℝ} {x : Vec p}
    (ha : 0 < a) (row : (state j).hidden = a • pair x) (unit : x h₀ = 1)
    (ready : Initialization.Ready L.base x) (box : Bounded B x)
    (off : x (Initialization.slot L.base 9) = 0) (carry : Groups.run allRows x h₀ = 1) :
    domain B j := by
  refine ⟨a,x,ha,row,unit,ready,box,?_⟩
  rw [idle_read L gs g eps K he fs seed raw j a x off]
  exact ⟨box,carry⟩

theorem one_row (hk : BosBounds.GainBudget eps K) (linear : g.D=0)
    {B : ℝ} (hB : 0 ≤ B) (j : ℕ) (legal : domain B j)
    (earlier : (old j)⁻¹^2 ≤ 4*(radius allRows B)^2) :
    floorAt eps (radius allRows B) ≤ propAt j h₀ ∧
    (old (j+1))⁻¹^2 ≤ 4*(radius allRows B)^2 := by
  obtain ⟨a,x,ha,row,unit,ready,box,obs,carry⟩ := legal
  have hp : 0 < p := by have := L.base.room; omega
  let R := radius allRows B
  let y := readAt j a x
  let b := BosProtocol.gainScale eps K (BosProtocol.gainScale eps K a x) y
  let z := Groups.run gs y
  let c := Groups.runScale eps K gs b y
  have hR : B ≤ R := radius_ge allRows hB
  have hx : energy x ≤ R^2 :=
    ScaleBounds.energy_bound hp (hB.trans hR) x (fun i => (box i).trans hR)
  have hy := energies hp allRows hB y obs
  have inv : a⁻¹^2 ≤ 4*R^2 := by
    simpa only [row,Pi.smul_apply,smul_eq_mul,pair_inl,unit,mul_one] using earlier
  have hb := BosProtocol.gainScale_pos he hk.1 ha x
  have hb' : 0 < b := BosProtocol.gainScale_pos he hk.1 hb y
  have bnd : b⁻¹^2 ≤ 4*R^2 := read_bound he hk y hb (hy 0) (read_bound he hk x ha hx inv)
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

-- Only first-reader outputs up to and including the current row are needed.
private theorem reader_tail_full (A : BootTransition.Layout p) (eps K c : ℚ)
    (hp : 0 < eps) (rows : List (Group p r)) (x : AttentionPrefix.Stream p) (k : ℕ) :
    CausalNetwork.full (C7R3ReaderPrefix.net A eps K c hp rows) x k =
      Groups.runBlocks eps K rows
        (CausalNetwork.full (ReadoutFeedback.network A.base eps K c hp) x k) := by
  let first (d : ℕ) : AttentionPrefix.Stream p :=
    AttentionBlock.full (BosRead.parameters (r := d) A.base.reader.base eps K hp) x
  have same : ∀ j ≤ k, first r j = first 0 j := fun j _ =>
    ReaderPadding.bos_full_extra (r := r) (s := 0) A.base.reader.base eps K hp x j
  have second := (ReaderPadding.initial_full_zero (r := r) A.base eps K c hp (first r) k).trans
    (AttentionBlock.full_causal (Initialization.parameters A.base eps K c hp)
      (first r) (first 0) k same)
  exact (C7R3ReaderPrefix.tail_full A eps K hp rows
    (AttentionBlock.full (ReaderPadding.initial (r := r) A.base eps K c hp) (first r)) k).trans
      (congrArg (Groups.runBlocks eps K rows : Phys p → Phys p) second)

private theorem cached_last (net : Network p 2 p r) (seed : Phys p)
    (x : Fin (n+1) → Phys p) :
    (Prefill.prefill net seed x).hidden = CausalNetwork.full net (AttentionPrefix.extend x) n :=
  (Prefill.prefill_hidden net seed x).trans (CausalNetwork.prefix_eq_full net x (Fin.last n))

private theorem eos_core_transport :
    (state 0).hidden = Groups.runBlocks eps K allRows
      (Prefill.prefill (ReadoutFeedback.network L.base eps K (constant fs) he) seed
        (word L raw)).hidden := by
  have hnet : bs = network L allRows eps K he fs := by
    simp [network, C7R3ReaderPrefix.net]
  let x := word L raw
  have move := congrArg (fun net : Network p 2 p r => (Prefill.prefill net seed x).hidden) hnet
  have tailEq := reader_tail_full L eps K (constant fs) he allRows
    (AttentionPrefix.extend x) (n+1)
  have readEq := cached_last (ReadoutFeedback.network L.base eps K (constant fs) he) seed x
  exact move.trans ((cached_last (network L allRows eps K he fs) seed x).trans
    (tailEq.trans (congrArg (Groups.runBlocks eps K allRows : Phys p → Phys p) readEq.symm)))

/-- The EOS row uses the last prompt token, starting with the empty cache.
Only the logical BOOT action is required from the deployed code. -/
theorem eos_inverse (hk : BosBounds.GainBudget eps K)
    {B : ℝ} (hB : 4+|((constant fs):ℝ)| ≤ B)
    (unit : Groups.run allRows boot h₀ = 1) :
    (old 0)⁻¹^2 ≤ 4*(radius allRows B)^2 := by
  let token := BootSampleInput.prompt raw
  have ht (i : Fin (n+2)) : token i = .bos ↔ i.val=0 := BootSampleInput.prompt_bos raw i
  have base := ReadoutFeedback.prefill_formula L.base eps K (constant fs) he hk.1 seed token ht
  have hp : 0 < p := by have := L.base.room; omega
  have hB' : 0 ≤ B := le_trans (by positivity) hB
  let a := bootGain L eps K (constant fs) (token (Fin.last (n+1))) (n+1)
  have ha : 0 < a := nextScale_pos he hk.1 _ _ _ (BosBounds.kappa_pos he hk.1 _) _
  have hin : a⁻¹^2 ≤ 4*(radius allRows B)^2 :=
    boot_bound L he hk _ _ _ (le_max_left _ _) (hB.trans (radius_ge _ hB'))
  have hboot : Bounded B boot := fun i => (boot_box _ _ _ i).trans hB
  have cap := through_groups he hk allRows boot ha hin (energies hp allRows hB' boot hboot)
  have eq : (state 0).hidden =
      Groups.runScale eps K allRows a boot • pair (Groups.run allRows boot) :=
    (eos_core_transport L gs g eps K he fs seed raw).trans
      ((congrArg (Groups.runBlocks eps K allRows : Phys p → Phys p) base).trans
        (Groups.runBlocks_pair hp eps K he hk.1 allRows ha boot))
  dsimp only
  rw [eq, Pi.smul_apply,smul_eq_mul,pair_inl,unit,mul_one]
  exact cap

theorem proposal_floor (hk : BosBounds.GainBudget eps K) (linear : g.D=0)
    {B : ℝ} (hB : 4+|((constant fs):ℝ)| ≤ B)
    (unit : Groups.run allRows boot h₀ = 1)
    (k : ℕ) (legal : ∀ j ≤ k, domain B j) :
    floorAt eps (radius allRows B) ≤ propAt k h₀ := by
  have nb : 0 ≤ B := le_trans (by positivity) hB
  have bound (i : ℕ) (hi : i ≤ k) : (old i)⁻¹^2 ≤ 4*(radius allRows B)^2 := by
    induction i with
    | zero => exact eos_inverse L gs g eps K he fs seed raw hk hB unit
    | succ i ih =>
      exact (one_row L gs g eps K he fs seed raw hk linear nb i
        (legal i (by omega)) (ih (by omega))).2
  exact (one_row L gs g eps K he fs seed raw hk linear nb k
    (legal k le_rfl) (bound k le_rfl)).1

/-- Fix the list of actual groups before choosing the word.  In particular
the bound includes all reserved target layers.  The caller may take k=0
or a different, arbitrarily large k on each input. -/
theorem uniform (hk : BosBounds.GainBudget eps K) (linear : g.D=0)
    {B : ℝ} (hB : 4+|((constant fs):ℝ)| ≤ B)
    (unit : ∀ i, Groups.run allRows
      (InitProtocol.bootState L.base (constant fs) (BosRead.fingerprint i)) h₀ = 1)
    {target : ℝ} (ht : 0 < target) :
    ∃ μ : ℝ, 0 < μ ∧ μ ≤ target ∧
      ∀ (w : List Bool) (k : ℕ),
        (∀ j ≤ k, Legal L gs g eps K he fs 0 w.get B j) →
        μ ≤ proposed g.A (feedbackZ L gs g eps K he fs 0 w.get k) h₀ := by
  refine ⟨min target (floorAt eps (radius allRows B)),
    lt_min ht (floor_pos he _),min_le_left _ _,?_⟩
  intro w k legal
  exact (min_le_right _ _).trans
    (proposal_floor L gs g eps K he fs 0 w.get hk linear hB (unit _) k legal)

end Trace

section Deployment

open G2TargetPrefix G2DeployedParameters
open NoPEExactPathBridge (terminalMid stateAt stream)
open C7R9Network (stored)
open C7R8RestoredReader (encoded)

variable {d s q h : ℕ} {L : NoPELayout.Layout p}

/-- A genuine first pulse is unique.  This uses the quiet prefix on the
very same network, with no bound on the time of that pulse. -/
theorem pulse_unique {H : ℕ} {fit : Fits d L} {pr : C7R9Network.Program d r s}
    {eps K : ℚ} {he : 0 < eps} {fs : List (List Bool)}
    {seed : Phys p} {raw : Fin n → Bool} {j k : ℕ}
    (a : Pulse H fit pr eps K he fs seed raw j)
    (b : Pulse H fit pr eps K he fs seed raw k) : j=k := by
  have first : ∀ {u v : ℕ}, Pulse H fit pr eps K he fs seed raw u →
      Pulse H fit pr eps K he fs seed raw v → ¬u<v := by
    intro u v left right before
    have zero := (right.before.feedback u before).1.2
    obtain ⟨c,hc,eq⟩ := left.fires
    rw [eq, Pi.smul_apply, smul_eq_mul, marker_exit, mul_one] at zero
    exact hc.ne' zero
  exact le_antisymm (le_of_not_gt (first b a)) (le_of_not_gt (first a b))

/-- A positive scale on a single fixed empty prompt suffices for that
one prompt. This argument is never used for a varying nonempty word. -/
theorem empty_floor (H : ℕ) (fit : Fits d L) (pr : C7R9Network.Program d r s)
    (eps K : ℚ) (he : 0 < eps) (fs : List (List Bool)) :
    ∃ a : ℝ, 0 < a ∧ ∀ k, Pulse H fit pr eps K he fs 0 ([] : List Bool).get k →
      a ≤ proposed (commit fit pr).A
        (feedbackZ L (frontRows H fit pr) (commit fit pr) eps K he fs 0
          ([] : List Bool).get k) (Initialization.slot L.base 0) := by
  by_cases fires : ∃ k, Pulse H fit pr eps K he fs 0 ([] : List Bool).get k
  · obtain ⟨k,hk⟩ := fires
    obtain ⟨a,pos,out⟩ := hk.fires
    refine ⟨a,pos,?_⟩
    intro j hj
    rw [pulse_unique hj hk, out, Pi.smul_apply, smul_eq_mul, marker_carrier, mul_one]
  · exact ⟨1,one_pos,fun i hi => (fires ⟨i,hi⟩).elim⟩

/-- A separate rational terminal gain exists after the two floors are
fixed. This estimate places no lower bound on the unchanged reader gain. -/
theorem output_gain (eps : ℚ) (he : 0 < eps) {μ : ℝ} (hm : 0 < μ) :
    ∃ out : ℚ, 0 < out ∧ (eps:ℝ) ≤ ((out:ℝ)*μ)^2 := by
  have E : 0 < (eps:ℝ) := by exact_mod_cast he
  obtain ⟨t,ht⟩ := exists_nat_gt (((eps:ℝ)+1)/μ)
  have h := (div_lt_iff₀ hm).mp ht
  have pos : 0 < (t:ℝ) := lt_trans (by positivity) ht
  refine ⟨t,by exact_mod_cast pos,?_⟩
  rw [Rat.cast_natCast]
  nlinarith [sq_nonneg ((t:ℝ)*μ-1)]

variable (H : ℕ) (D : C7R6SearchBank.Ports q) (work : List (Group q h)) (m : ℕ)
local notation "wd" => (C7R4CommonRead.w m q+4)
variable (next : List (Group (C7R9Tap.base (C7R4CommonRead.w m q+4)) s))
    (fit : Fits (C7R4CommonRead.w m q+4) L)
    (eps : ℚ) (he : 0 < eps) (fs : List (List Bool))
local notation "pr₀" => C7R9Handoff.program D work m next
local notation "gs₀" => frontRows H fit pr₀
local notation "g₀" => commit fit pr₀
local notation "K₀" => (G2DeployedParameters.gain eps : ℚ)
local notation "net₀" => network L gs₀ eps K₀ he fs
local notation "fin₀" => C7R3ReaderPrefix.compute L eps K₀ he g₀
local notation "stack" => (net₀ ++ [fin₀])

/-- Unit register after the actual BOOT program, including all H reserved
blocks. Only their logical action is simplified, never their scale. -/
theorem boot_unit (i : ℕ) :
    Groups.run (gs₀ ++ [g₀])
      (InitProtocol.bootState L.base (constant fs) (BosRead.fingerprint i))
      (Initialization.slot L.base 0) = 1 := by
  obtain ⟨x,unit,init⟩ := boot_encoded D work m next (BosRead.fingerprint i) fs
  change Groups.run (fullRows H fit pr₀)
    (BootTransition.profile L (constant fs) (BosRead.fingerprint i) false) _ = _
  rw [full_run,rows_boot,←moved_carrier fit,push_image]
  refine (congrFun init (C7R9FullLayout.lift wd
    (Initialization.slot (C7SameNetworkBoot.layout wd).base 0))).trans ?_
  refine (C7R9Network.lower (encoded (pr₀).unit x) 0 (C7R9ReadyLayout.fixedSlot wd 0)).trans ?_
  have low (j : Fin 25) : encoded (pr₀).unit x (C7R9ReadyLayout.fixedSlot wd j) =
      if j.val=0 ∨ j.val=6 then x (pr₀).unit else 0 :=
    C7R8RestoredReader.encoded_low (pr₀).unit x
      ⟨j.val, by have := C7SameNetworkBoot.readerWidth_room wd; omega⟩
  rw [low,unit]
  norm_num

/-- Absolute zero-based row of the last FFN on the original cache stream. -/
def proposal (w : List Bool) (k : ℕ) :=
  let i := w.length+2+k
  proposed (g₀).A (terminalMid fin₀ net₀
    (stateAt (alphabet L) stack w i).caches (stream (alphabet L) stack w i))

theorem proposal_eq (w : List Bool) (k : ℕ) :
    proposal H D work m next fit eps he fs w k =
      proposed (g₀).A (feedbackZ L gs₀ g₀ eps K₀ he fs 0 w.get k) := by
  unfold proposal
  dsimp only
  rw [native_feedback L gs₀ g₀ eps K₀ he fs (alphabet L) w (prompt_rows L w) k]

/-- The empty branch consumes the first pulse supplied by the deployed
program. Nonempty words require the logical invariants only along the
actual run through the handoff. No reference observation is passed in. -/
theorem deployed (B : ℝ) (budget : 4+|((constant fs):ℝ)| ≤ B)
    {target : ℝ} (ht : 0 < target) :
    ∃ (μ : ℝ) (out : ℚ), 0 < μ ∧ μ ≤ target ∧ 0 < out ∧
      (eps:ℝ) ≤ ((out:ℝ)*μ)^2 ∧
      ∀ (w : List Bool) (k : ℕ),
        (w = [] → Pulse H fit pr₀ eps K₀ he fs 0 w.get k) →
        (w ≠ [] → ∀ j ≤ k, Legal L gs₀ g₀ eps K₀ he fs 0 w.get B j) →
        μ ≤ proposal H D work m next fit eps he fs w k (Initialization.slot L.base 0) := by
  obtain ⟨a,pos,empty⟩ := empty_floor H fit pr₀ eps K₀ he fs
  obtain ⟨μ,hμ,below,all⟩ := uniform L gs₀ g₀ eps K₀ he fs (gain_bos eps he)
    (commit_D fit pr₀) budget (boot_unit H D work m next fit fs) (lt_min ht pos)
  obtain ⟨out,hout,large⟩ := output_gain eps he hμ
  refine ⟨μ,out,hμ,below.trans (min_le_left _ _),hout,large,?_⟩
  intro w k pulse legal
  rw [proposal_eq]
  by_cases e : w = []
  · subst w
    exact (below.trans (min_le_right _ _)).trans (empty k (pulse rfl))
  · exact all w k (legal e)

end Deployment



end
end Coconut.G2ExitCarrierBound
