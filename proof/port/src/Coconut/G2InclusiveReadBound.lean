import Coconut.G2ExitCarrierBound
import Coconut.NoPERawRecordError

/-!
# Inclusive read on the installed loading trajectory

The common score may be arbitrary. The additional score of the boosted
head is proportional to the physical scale of its query. A uniform
softmax estimate on the two heads' common inclusive history cancels this
scale before any lower bound on the carrier is chosen.

All bounds here refer to the exact side of the record estimate. No
rounded entry is substituted into that history.
-/

namespace Coconut.G2InclusiveReadBound
noncomputable section
open G2ExitCarrierBound CausalNetwork C7DeployedLayout G2TerminalTransport
open C7SameNetworkBoot (constant)
open Groups (Group)
open ScaleBounds (Bounded)
open F4FixedFeedbackSchedule.AppendPrefix (splitCaches)
open private T7FirstLower.norm_coord_bound from Coconut.T7FirstLower
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000
set_option quotPrecheck false

variable {p r n : ℕ}

section Softmax

/-- The vector at every birth row has passed through the first POST-LN
block, regardless of the source program or the word. -/
theorem birth_bound (L : EosRead.Layout p) (F : AttentionBlock.Parameters p 2 p r)
    (z : AttentionPrefix.Stream p) (j : ℕ) (i : Fin p ⊕ Fin p) :
    |AttentionBlock.full F z j i| ≤ (p:ℝ) / 2 := by
  have hn : 17 ≤ (p:ℝ) := by exact_mod_cast L.room
  have hp : 0 < p := F.physical_pos
  let : NeZero p := ⟨hp.ne'⟩
  unfold AttentionBlock.full AttentionBlock.finish
  refine (T7FirstLower.norm_coord_bound F.eps_pos _ i).trans ?_
  rw [Fintype.card_sum, Fintype.card_fin, Nat.cast_add]
  exact Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith⟩

/-- The key and both observed value coordinates have size at most 1/2.
Current writes use precisely the same bound as older entries. -/
theorem head_difference (L : EosRead.Layout p)
    (u : AttentionPrefix.Stream p) (t : ℕ)
    (hu : ∀ j i, |u j i| ≤ (p:ℝ)/2) (i : Fin p) :
    |AttentionPrefix.full (EosRead.head L false) u t i -
      AttentionPrefix.full (EosRead.head L true) u t i| ≤
      |u t (EosRead.pos L 9)| / 2 := by
  have hp : (0:ℝ) < p := by exact_mod_cast (show 0 < p by have := L.room; omega)
  let s := fun (e : Bool) (j : Fin (t+1)) =>
    score (query (EosRead.head L e) (u t)) (bornKV (EosRead.head L e) (u j.val)).key
  let v := fun j : Fin (t+1) => (bornKV (EosRead.head L false) (u j.val)).value i
  have cap (j : ℕ) (k) : |u j k / (p:ℝ)| ≤ 1 / 2 := by
    rw [abs_div, abs_of_pos hp, div_le_iff₀ hp]
    linarith [hu j k]
  have scores (j) : |s false j - s true j| ≤ |u t (EosRead.pos L 9)| / 2 := by
    simp only [s,EosRead.score_born,Bool.false_eq_true,ite_false,ite_true,add_zero,
      sub_add_cancel_left,abs_neg,abs_mul]
    simpa only [← div_eq_mul_one_div] using
      mul_le_mul_of_nonneg_left (cap j.val (EosRead.pos L 4)) (abs_nonneg (u t (EosRead.pos L 9)))
  have values (j) : |v j| ≤ 1 / 2 := by
    simp only [v,EosRead.born_value,EosRead.channels]
    split_ifs
    · rw [abs_div,abs_of_pos (by positivity : 0 < 2*(p:ℝ)),div_le_iff₀ (by positivity)]
      linarith [hu j.val (EosRead.pos L 3)]
    · exact cap _ _
    · norm_num
  have h := NoPERawRecordError.sm_read (s false) (s true) v v scores
    (U:=0) (fun j => by simp) values
  rw [zero_add,show (2:ℝ)*(1/2)=1 by norm_num,one_mul] at h
  exact h

/-- Both components are taken from one history with the current row
appended. This bound does not use the sign of the query. -/
theorem observed_bound (L : Initialization.Layout p) (eps K c : ℚ) (he : 0 < eps)
    (u : AttentionPrefix.Stream p) (t : ℕ)
    (hu : ∀ j i, |u j i| ≤ (p:ℝ)/2)
    (past : AttentionBlock.History 2 t p)
    (h0 : past 0 = AttentionPrefix.bornPrefix (EosRead.head L.reader false) u t)
    (h1 : past 1 = AttentionPrefix.bornPrefix (EosRead.head L.reader true) u t)
    {a : ℝ} (ha : 0 < a) (x : Vec p) (here : u t = a • pair x) (i : Fin p) :
    |observed L eps K c he past a x i - x i| ≤ |x (Initialization.slot L 9)| / 2 := by
  let b := Initialization.parameters L eps K c he
  let f := fun k => attention (b.heads k) (past k) (a • pair x)
  have att0 : f 0 = AttentionPrefix.full (EosRead.head L.reader false) u t := by
    unfold f
    rw [h0,← here]
    exact AttentionPrefix.attention_full _ _ _
  have att1 : f 1 = AttentionPrefix.full (EosRead.head L.reader true) u t := by
    unfold f
    rw [h1,← here]
    exact AttentionPrefix.attention_full _ _ _
  have diff (k : Fin p) : |a⁻¹ * (f 0 k - f 1 k)| ≤ |x (Initialization.slot L 9)| / 2 := by
    rw [att0,att1,abs_mul,abs_inv,abs_of_pos ha,inv_mul_le_iff₀ ha]
    refine (head_difference L.reader u t hu k).trans ?_
    rw [here]
    change |a * x (Initialization.slot L 9)| / 2 ≤ _
    rw [abs_mul,abs_of_pos ha,mul_div_assoc]
  have ne : EosRead.slot L.reader 15 ≠ EosRead.slot L.reader 16 :=
    fun h => (by decide : (15:ℕ) ≠ 16) (congrArg Fin.val h)
  change |(x + a⁻¹ • EosRead.observations L.reader f) i - x i| ≤ _
  rw [Pi.add_apply,add_sub_cancel_left,Pi.smul_apply,smul_eq_mul]
  by_cases i15 : i = EosRead.slot L.reader 15
  · simpa [EosRead.observations,BosRead.unit,i15,ne,ne.symm] using diff (EosRead.slot L.reader 0)
  by_cases i16 : i = EosRead.slot L.reader 16
  · simpa [EosRead.observations,BosRead.unit,i16,ne,ne.symm] using diff (EosRead.slot L.reader 1)
  simp [EosRead.observations,BosRead.unit,i15,i16]
  positivity

end Softmax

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
local notation "readAt" => logicalRead L gs g eps K he fs seed raw
local notation "read" => afterRead L gs g eps K he fs seed raw
local notation "F" => BosRead.parameters (r:=r) L.base.reader.base eps K he
local notation "input" => Prefill.combined bs seed (word L raw)
local notation "u" => AttentionBlock.full F input

/-- The reference history in the softmax estimate is obtained from the
actual prefill and the same feedback steps. -/
theorem histories (j : ℕ) :
    (cache j).2.1 0 = AttentionPrefix.bornPrefix (EosRead.head L.base.reader false) u (n+2+j) ∧
    (cache j).2.1 1 = AttentionPrefix.bornPrefix (EosRead.head L.base.reader true) u (n+2+j) := by
  dsimp only
  rw [Prefill.continue_caches]
  exact ⟨rfl,rfl⟩

theorem first_reader (hg : 0<K) (j : ℕ) {a : ℝ} (ha : 0<a) (x : Vec p)
    (row : (state j).hidden = a • pair x) (ready : Initialization.Ready L.base x) :
    (AttentionBlock.step F (cache j).1 (state j).hidden).1 =
      BosProtocol.gainScale eps K a x • pair x := by
  have clear : BosRead.raw L.base.reader.base (a • pair x) = 0 := by
    rw [← pair_smul]
    exact ReadoutFeedback.ready_raw L.base _ (Initialization.ready_smul L.base a x ready)
  rw [row]
  exact BosProtocol.inactive_paired _ eps K he hg _ ha x
    (prefix_heads L gs g eps K he fs seed raw j).1.symm clear

theorem current (hg : 0<K) (j : ℕ) {a : ℝ} (ha : 0<a) (x : Vec p)
    (row : (state j).hidden = a • pair x) (ready : Initialization.Ready L.base x) :
    u (n+2+j) = BosProtocol.gainScale eps K a x • pair x := by
  have h := first_reader L gs g eps K he fs seed raw hg j ha x row ready
  dsimp only at h
  rw [Prefill.continue_caches, ← Prefill.combined_generated] at h
  change (AttentionBlock.step F (AttentionBlock.history F input (n+2+j)) (input (n+2+j))).1 = _ at h
  rw [AttentionBlock.step_history] at h
  exact h

theorem increment (hg : 0<K) (j : ℕ) {a : ℝ} (ha : 0<a) (x : Vec p)
    (row : (state j).hidden = a • pair x) (ready : Initialization.Ready L.base x)
    (i : Fin p) :
    |readAt j a x i - x i| ≤ |x (Initialization.slot L.base 9)| / 2 := by
  obtain ⟨h0,h1⟩ := histories L gs g eps K he fs seed raw j
  exact observed_bound L.base eps K (constant fs) he u (n+2+j)
    (birth_bound L.base.reader F input) (cache j).2.1 h0 h1
    (BosProtocol.gainScale_pos he hg ha x) x
    (current L gs g eps K he fs seed raw hg j ha x row ready) i

theorem read_range (hg : 0<K) (j : ℕ) {a : ℝ} (ha : 0<a) (x : Vec p)
    (row : (state j).hidden = a • pair x) (ready : Initialization.Ready L.base x)
    {B : ℝ} (box : Bounded B x) : Bounded (3*B/2) (readAt j a x) := by
  intro i
  have h := increment L gs g eps K he fs seed raw hg j ha x row ready i
  have tri := abs_add_le (readAt j a x i - x i) (x i)
  rw [sub_add_cancel] at tri
  linarith [box i,box (Initialization.slot L.base 9)]

theorem read_unit (j : ℕ) (a : ℝ) (x : Vec p) : readAt j a x h₀ = x h₀ := by
  have l : h₀ ≠ EosRead.slot L.base.reader 15 :=
    fun e => (by decide : (0:ℕ) ≠ 15) (congrArg Fin.val e)
  have m : h₀ ≠ EosRead.slot L.base.reader 16 :=
    fun e => (by decide : (0:ℕ) ≠ 16) (congrArg Fin.val e)
  simp [logicalRead,observed,EosRead.observations,BosRead.unit,l,m]

theorem after_read (hg : 0<K) (j : ℕ) {a : ℝ} (ha : 0<a) (x : Vec p)
    (row : (state j).hidden = a • pair x) (ready : Initialization.Ready L.base x) :
    ∃ b : ℝ, 0 < b ∧ read j = pair (b • readAt j a x) := by
  let d := BosProtocol.gainScale eps K a x
  have hd : 0 < d := BosProtocol.gainScale_pos he hg ha x
  refine ⟨_,BosProtocol.gainScale_pos he hg hd (readAt j a x),?_⟩
  unfold afterRead
  rw [first_reader L gs g eps K he fs seed raw hg j ha x row ready,
    ReaderPadding.initial_step_zero, pair_smul]
  exact second_reader L.base eps K (constant fs) he hg _ d hd x ready

/-- Only the selected action on the physical read vector needs to
preserve the carrier. It need not be an identity on an entire space. -/
def KeepsUnit (j : ℕ) : Prop :=
  ∀ v, read j = pair v → Groups.run allRows v h₀ = v h₀

local notation "kept" => KeepsUnit L gs g eps K he fs seed raw

theorem safe_unit {d : ℕ} (fit : Fits d L) (j : ℕ)
    (safe : G2TargetPrefix.SafeAction fit gs g eps K he fs seed raw j) : kept j := by
  intro v hv
  obtain ⟨_,_,guards,_,_,eq⟩ := safe v hv
  rw [eq]
  exact guarded_value guards v h₀ (Or.inl (by decide : (0:ℕ)≤6))

theorem run_factor (ys : List (Group p r)) {b : ℝ} (hb : 0 ≤ b) (v : Vec p) :
    Groups.run ys (b • v) = b • Groups.run ys v := by
  induction ys generalizing v with
  | nil => rfl
  | cons a ys ih =>
    simp only [Groups.run,Groups.eval,source_smul a.A a.C a.D hb]
    exact ih _

theorem carry (hg : 0<K) (j : ℕ) {a : ℝ} (ha : 0<a) (x : Vec p)
    (row : (state j).hidden = a • pair x) (ready : Initialization.Ready L.base x)
    (keep : kept j) : Groups.run allRows (readAt j a x) h₀ = x h₀ := by
  obtain ⟨b,hb,read_eq⟩ := after_read L gs g eps K he fs seed raw hg j ha x row ready
  have h := keep _ read_eq
  rw [run_factor _ hb.le,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,
    read_unit L gs g eps K he fs seed raw] at h
  exact mul_left_cancel₀ hb.ne' h

/-- A source-side condition. It does not include the read range, a
carrier floor, a choice of query result or an externally supplied KV. -/
def Source (B : ℝ) (j : ℕ) : Prop :=
  ∃ (a : ℝ) (x : Vec p), 0 < a ∧ (state j).hidden = a • pair x ∧
    x h₀ = 1 ∧ Initialization.Ready L.base x ∧ Bounded B x ∧
    Groups.run allRows (readAt j a x) h₀ = 1

local notation "src" => Source L gs g eps K he fs seed raw
local notation "legal" => Legal L gs g eps K he fs seed raw

theorem of_legal {j : ℕ} {B : ℝ} (h : legal B j) : src B j := by
  obtain ⟨a,x,ha,row,unit,ready,box,_,keep⟩ := h
  exact ⟨a,x,ha,row,unit,ready,box,keep⟩

theorem of_entry (hg : 0<K) (j : ℕ) {a : ℝ} (ha : 0<a) (x : Vec p)
    (row : (state j).hidden = a • pair x) (unit : x h₀ = 1)
    (ready : Initialization.Ready L.base x) {B : ℝ} (box : Bounded B x)
    (keep : kept j) : src B j :=
  ⟨a,x,ha,row,unit,ready,box,
    (carry L gs g eps K he fs seed raw hg j ha x row ready keep).trans unit⟩

theorem to_legal (hg : 0<K) {B : ℝ} {j : ℕ} (h : src B j) : legal (3*B/2) j := by
  obtain ⟨a,x,ha,row,unit,ready,box,out⟩ := h
  have hn : 0 ≤ B := (abs_nonneg _).trans (box h₀)
  exact ⟨a,x,ha,row,unit,ready,fun i => (box i).trans (by linarith),
    read_range L gs g eps K he fs seed raw hg j ha x row ready box,out⟩


/-- On a genuine capture with cleared observation slots, the box need
not be enlarged at all. Other coordinates are unchanged. -/
theorem cleared (hg : 0<K) (j : ℕ) {a : ℝ} (ha : 0<a) (x : Vec p)
    (row : (state j).hidden = a • pair x) (ready : Initialization.Ready L.base x)
    {B : ℝ} (box : Bounded B x)
    (c15 : x (Initialization.slot L.base 15) = 0)
    (c16 : x (Initialization.slot L.base 16) = 0) : Bounded B (readAt j a x) := by
  intro i
  have h := increment L gs g eps K he fs seed raw hg j ha x row ready i
  have lim : |x (Initialization.slot L.base 9)| / 2 ≤ B :=
    (half_le_self (abs_nonneg _)).trans (box _)
  by_cases l : i = EosRead.slot L.base.reader 15
  · have hx : x i = 0 := l.symm ▸ c15
    rw [hx,sub_zero] at h
    exact h.trans lim
  by_cases m : i = EosRead.slot L.base.reader 16
  · have hx : x i = 0 := m.symm ▸ c16
    rw [hx,sub_zero] at h
    exact h.trans lim
  have eq : readAt j a x i = x i := by
    simp [logicalRead,observed,EosRead.observations,BosRead.unit,l,m]
  rw [eq]
  exact box _

/-- Any front list and linear terminal, including a change to the
ordinary WAIT program. The BOOT identity and the on-path source
conditions must be verified for that very list. -/
theorem uniform_source (hk : BosBounds.GainBudget eps K) (linear : g.D=0)
    {B : ℝ} (hB : 4+|((constant fs):ℝ)| ≤ B)
    (unit : ∀ i, Groups.run allRows
      (InitProtocol.bootState L.base (constant fs) (BosRead.fingerprint i)) h₀ = 1)
    {target : ℝ} (ht : 0 < target) :
    ∃ μ : ℝ, 0 < μ ∧ μ ≤ target ∧
      ∀ (w : List Bool) (k : ℕ),
        (∀ j ≤ k, Source L gs g eps K he fs 0 w.get B j) →
        μ ≤ proposed g.A (feedbackZ L gs g eps K he fs 0 w.get k) h₀ := by
  obtain ⟨μ,pos,le,lower⟩ := G2ExitCarrierBound.uniform L gs g eps K he fs hk linear
    (B:=3*B/2) (by linarith [abs_nonneg ((constant fs):ℝ)]) unit ht
  exact ⟨μ,pos,le,fun w k srcs => lower w k
    (fun j hj => to_legal L gs g eps K he fs 0 w.get hk.1 (srcs j hj))⟩

end Trace

section Deployed
open G2TargetPrefix G2DeployedParameters
variable {s q h : ℕ} {L : NoPELayout.Layout p}
variable (H : ℕ) (D : C7R6SearchBank.Ports q) (work : List (Group q h)) (m : ℕ)
local notation "wd" => (C7R4CommonRead.w m q+4)
variable (next : List (Group (C7R9Tap.base (C7R4CommonRead.w m q+4)) s))
    (fit : Fits (C7R4CommonRead.w m q+4) L)
    (eps : ℚ) (he : 0 < eps) (fs : List (List Bool))
local notation "pr₀" => C7R9Handoff.program D work m next
local notation "gs₀" => frontRows H fit pr₀
local notation "g₀" => commit fit pr₀
local notation "K₀" => (G2DeployedParameters.gain eps : ℚ)

/-- Direct consumer of the deployed carrier reduction. The empty case
uses its own first pulse, as in the original deployment theorem. -/
theorem deployed_source (B : ℝ) (budget : 4+|((constant fs):ℝ)| ≤ B)
    {target : ℝ} (ht : 0 < target) :
    ∃ (μ : ℝ) (out : ℚ), 0 < μ ∧ μ ≤ target ∧ 0 < out ∧
      (eps:ℝ) ≤ ((out:ℝ)*μ)^2 ∧
      ∀ (w : List Bool) (k : ℕ),
        (w = [] → Pulse H fit pr₀ eps K₀ he fs 0 w.get k) →
        (w ≠ [] → ∀ j ≤ k, Source L gs₀ g₀ eps K₀ he fs 0 w.get B j) →
        μ ≤ proposal H D work m next fit eps he fs w k (Initialization.slot L.base 0) := by
  obtain ⟨μ,out,pos,le,good,large,lower⟩ := deployed H D work m next fit eps he fs (3*B/2)
    (by linarith [abs_nonneg ((constant fs):ℝ)]) ht
  refine ⟨μ,out,pos,le,good,large,?_⟩
  intro w k pulse srcs
  exact lower w k pulse fun ne j hj =>
    to_legal L gs₀ g₀ eps K₀ he fs 0 w.get (gain_bos eps he).1 (srcs ne j hj)

end Deployed

end
end Coconut.G2InclusiveReadBound
