import Coconut.F4SameRunRecordConsumer

/-!
# Strict prefixes at the native ratio and SAVE columns (145 pp., C.1, F.4–F.6, G.1)

The vectors below are the logical inputs of the actual groups. A prefix
of length zero is included. The commit after the last group is excluded.
In particular, the two counter tapes need not be empty during the second
SAVE window. The prefix never substitutes a different backend or history.
-/

noncomputable section
namespace Coconut.F6PrefixPreservation

open FiniteCircuit ReturnSlots F4FixedFeedbackSchedule F4SameRunRecordConsumer
open NativeReturnGate NativeReturnGate.Relocated
open DivisionConsumer (h)
open NativeLayerPlan (Along padded port)
open F4SameRunHornerInit
open GroupBudget

set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

variable {p r s : ℕ}

/-- State just before each of the groups, including the first one. -/
def BeforeEach (Q : Vec p → Prop) (gs : List (Groups.Group p r)) (v : Vec p) : Prop :=
  ∀ k < gs.length, Q (Groups.run (gs.take k) v)

theorem before_iff {Q : Vec p → Prop} {gs : List (Groups.Group p r)} {v : Vec p} :
    BeforeEach Q gs v ↔ Along Q gs v := by
  constructor
  · exact NativeLayerPlan.along_of_prefixes Q gs v
  · intro trace k hk
    induction gs generalizing v k with
    | nil => simp at hk
    | cons g gs ih =>
      rw [Along] at trace
      cases k with
      | zero => exact trace.1
      | succ k => exact ih trace.2 k (Nat.lt_of_succ_lt_succ hk)

section Routing
variable {Q : Vec p → Prop} {v : Vec p} {R : ℚ}
  {gs : List (Groups.Group p r)} {other : List (Groups.Group p s)}

private theorem keepOff (a b : Fin p) (hn : 0 ≤ R) (fit : other.length ≤ gs.length)
    (pre : BeforeEach Q gs v) (sel : ∀ x, Q x → port a b R 0 x) :
    BeforeEach Q (NativeSplice.groups a b R gs other) v := by
  have tr : Along (port a b R 0) gs v := before_iff.mp fun k hk => sel _ (pre k hk)
  intro k hk
  rw [NativeSplice.groups_length _ _ _ _ _ fit] at hk
  rw [NativeLatch.clean_take a b R hn gs other fit v k tr]
  exact pre k hk

private theorem keepOn (a b : Fin p) (hn : 0 ≤ R) (fit : other.length ≤ gs.length)
    (pre : BeforeEach Q (padded gs.length other) v) (sel : ∀ x, Q x → port a b R 1 x) :
    BeforeEach Q (NativeSplice.groups a b R gs other) v := by
  have tr : Along (port a b R 1) (padded gs.length other) v :=
    before_iff.mp fun k hk => sel _ (pre k hk)
  intro k hk
  rw [NativeSplice.groups_length _ _ _ _ _ fit] at hk
  rw [NativeLatch.active_take a b R hn gs other fit v k tr]
  exact pre k (by rwa [NativeLayerPlan.padded_length _ _ fit])

private theorem padEach {d : ℕ} (fits : gs.length ≤ d) (pos : 0 < gs.length)
    (pre : BeforeEach Q gs v) : BeforeEach Q (padded d gs) v := by
  intro k hk
  rw [NativeLayerPlan.padded_length _ _ fits] at hk
  rw [NativeLatch.padded_prefix]
  exact pre _ (by omega)

/-- Infer the column operation from its public prefix law and check the
three length equations structurally. No unfolding of a scheduled orbit
or its precision-dependent lists is required. -/
private theorem column_length {m : List (Groups.Group p r) → List (Groups.Group p (r+1))}
    (_law : ∀ (xs : List (Groups.Group p r)) (x : Vec p) k, k < xs.length →
      Groups.run ((m xs).take k) x = Groups.run (xs.take k) x)
    (nil : (m []).length = 0) (single : ∀ a, (m [a]).length = 1)
    (step : ∀ a b xs, (m (a :: b :: xs)).length = (m (b :: xs)).length + 1)
    (xs : List (Groups.Group p r)) : (m xs).length = xs.length := by
  induction xs with
  | nil => exact nil
  | cons a xs ih =>
    cases xs with
    | nil => exact single a
    | cons b ys => exact (step a b ys).trans (congrArg Nat.succ ih)

/-- Marking a final write does not affect the inputs of any group. The
actual marked column is inferred from the public strict-prefix equality. -/
private theorem markedOn {t : ℕ} (old : List (Groups.Group p t))
    (a b : Fin p) (hn : 0 ≤ R)
    (fits : gs.length ≤ old.length) (pos : 0 < gs.length)
    (pre : BeforeEach Q (padded old.length gs) v)
    (agree : ∀ k < gs.length, Groups.run (other.take k) v = Groups.run (gs.take k) v)
    (len : other.length = gs.length) (sel : ∀ x, Q x → port a b R 1 x) :
    BeforeEach Q (NativeSplice.groups a b R old other) v := by
  have fit : other.length ≤ old.length := len.le.trans fits
  refine keepOn a b hn fit ?_ sel
  intro k hk
  rw [NativeLayerPlan.padded_length _ _ fit] at hk
  have hpre := pre k (by rwa [NativeLayerPlan.padded_length _ _ fits])
  rw [NativeLatch.padded_prefix] at hpre
  rw [NativeLatch.padded_prefix, len, agree _ (by omega)]
  exact hpre

end Routing

section Arithmetic
open CallerBank F4SquareProductGates

/-- Radius for the copied bank at the start of a still uncommitted pass. -/
private theorem copy_bound (f : CallerBank.Layout p) (v : Vec p) (box : ScaleBounds.Bounded 1 v)
    (n j : ℕ) (hj : j ≤ n) :
    ScaleBounds.Bounded (NativeDomain.inner f n : ℝ)
      ((Groups.run (arithmeticGroups f))^[j] (Groups.eval (CallerInstall.copyGroup f) v)) := by
  let c := CallerInstall.copyGroup f
  let gs := arithmeticGroups f
  have fc : 0 ≤ factor c := zero_le_one.trans (factor_one _)
  have orbit (m : ℕ) : ScaleBounds.Bounded ((radius gs ^ m * factor c : ℚ) : ℝ)
      ((Groups.run gs)^[m] (Groups.eval c v)) := by
    induction m with
    | zero =>
      simpa only [pow_zero, one_mul, mul_one, Function.iterate_zero_apply] using
        eval_bound c (R := 1) zero_le_one v box
    | succ m ih =>
      have pos : (0:ℝ) ≤ ((radius gs ^ m * factor c : ℚ) : ℝ) := by
        exact_mod_cast mul_nonneg (pow_nonneg (zero_le_one.trans (radius_one gs)) m) fc
      simpa only [Function.iterate_succ_apply', Rat.cast_mul, pow_succ', mul_assoc] using
        run_bound gs pos _ ih
  have cmp : radius gs ^ j * factor c ≤ NativeDomain.inner f n := by
    apply mul_le_mul_of_nonneg_right _ fc
    exact (pow_le_pow_right₀ (radius_one gs) hj).trans
      (le_mul_of_one_le_left (pow_nonneg (zero_le_one.trans (radius_one gs)) n) (factor_one _))
  intro i
  exact (orbit j i).trans (by exact_mod_cast cmp)

/-- All unused ports, including the pending marker before the final
mark, survive installation and every subsequent strict arithmetic prefix. -/
theorem bank_along (f : CallerBank.Layout p) (u ll j : ℕ) (hj : j < Joined.totalPasses u ll)
    (v : Vec p) (box : ScaleBounds.Bounded 1 v)
    (hx : v (f .x) ∈ Set.Icc 0 1) (hy : v (f .y) ∈ Set.Icc 0 1)
    (hc : v (f .carrier) = 1) (ht : v (f .retire) = 1)
    (hu : v (f (.bits false)) = EncodedConstantParser.bitStack (ConstantParserPrefixCost.binary u))
    (hl : v (f (.bits true)) = EncodedConstantParser.bitStack (ConstantParserPrefixCost.binary ll))
    (i : Fin p) (free : ∀ a, f a ≠ i) (depth : ℕ) :
    let B := NativeDomain.inner f (Joined.totalPasses u ll)
    let ar := CallerInstall.program f 14 B
    Along (fun x => x i = v i) (padded depth ar) ((Groups.run ar)^[j] v) := by
  intro B ar
  let z := (Groups.run ar)^[j] v
  let b := Groups.eval (CallerInstall.copyGroup f) v
  have ri := (free .retire).symm
  have bi (t) : bank f t ≠ i := free (.bank t)
  have eq (hp : 0 < j) : z = (Groups.run (arithmeticGroups f))^[j] b :=
    NativeDomain.precommit f 14 u ll v box hx hy hc ht hu hl j hp hj
  have hz : z i = v i := by
    by_cases hp : 0 < j
    · rw [eq hp]
      exact (arithmetic_preserves f b i j bi).trans (CallerInstall.copy_keeps f v i ri bi)
    · simp only [z, show j = 0 by omega, Function.iterate_zero_apply]
  have install : Groups.eval (CallerInstall.installGroup f B) z i = z i := by
    rw [CallerInstall.install_eval]
    by_cases hp : 0 < j
    · have clear : z (f .retire) = 0 := by
        rw [eq hp]
        exact (arithmetic_preserves f b (f .retire) j
          (fun k => f.injective.ne (show CallerBank.Port.bank k ≠ .retire by simp))).trans
          (CallerInstall.copy_clears f v)
      have one : z (f .carrier) = 1 := by
        rw [eq hp]
        exact (arithmetic_preserves f b (f .carrier) j
          (fun k => f.injective.ne (show CallerBank.Port.bank k ≠ .carrier by simp))).trans
          ((CallerInstall.copy_port f v .carrier (by decide) (by simp)).trans hc)
      have bound : ScaleBounds.Bounded (B:ℝ) z := by
        rw [eq hp]
        exact copy_bound f v box _ j hj.le
      rw [CallerInstall.guarded_off f B (NativeDomain.inner_nonneg f _) z bound one clear]
    · have start : z = v := by simp only [z,show j = 0 by omega,Function.iterate_zero_apply]
      rw [start, CallerInstall.guarded_on f B v hc ht]
      exact CallerInstall.copy_keeps f v i ri bi
  have trace := NativeDomain.along_port f 14 B z i bi ri install depth
  rw [hz] at trace
  exact trace

end Arithmetic

section Native

variable [scheme : AnchorPlan] (L : ReturnSlots.Layout p) (room : Room L)
  (words : Bool ↪ Fin (nl L).digitalCount)

local notation "F₀" => PortLayout.caller L (ordinaryRoom L room) words
local notation "P₀" => PortLayout.ports L (ordinaryRoom L room)

attribute [local irreducible] watchedNative NativeFixed.prep NativeFixed.guard
  CallerInstall.program NativeDomain.inner NativeLayerPlan.padded NativeLayerPlan.Along

/-- The length bound also covers full backends truncated to the deployed depth. -/
private theorem outer_depth (B : Backend p) (eps R : ℚ) :
    let d := (watchedNative L room words).length
    let load := padded d (stageProgram L room words eps R)
    (NativeSplice.groups (h L) (loaded L room) R load (B.program d)).length = d := by
  intro d load
  have minD : 17 ≤ d := depth_bound L room words
  have len : load.length = d := NativeLayerPlan.padded_length _ _ (by change 1 ≤ d; omega)
  have fits : (B.program d).length ≤ load.length := by
    rw [len]
    unfold Backend.program
    split
    · exact B.fit.trans minD
    · exact List.length_take_le _ _
  exact (NativeSplice.groups_length _ _ _ _ _ fits).trans len

/-- The selection through the mark, run gate and pending gate is proved
for all strict prefixes, even on the pass about to write the return mark. -/
theorem native_route (B : Backend p) (eps R : ℚ)
    (hR : NativeFixed.guard P₀ F₀ 14 ≤ R) (z : Vec p) (i : Fin p) :
    let d := (NativeFixed.prep P₀ F₀).length
    let ar := padded d (NativeFixed.arithmetic F₀ 14)
    Along (port (h L) (F₀ .run) (NativeFixed.guard P₀ F₀ 14) 1) ar z →
    Along (fun x => x (pending L room) = 0) ar z →
    Along (fun x => x i = 0) ar z →
    BeforeEach (fun x => x i = 0 ∧ x (h L) = 1 ∧ ScaleBounds.Bounded (R:ℝ) x)
      (groupsWith L room words B eps R) z := by
  intro d ar tr hp hi
  let a := NativeFixed.arithmetic F₀ 14
  let M := NativeFixed.guard P₀ F₀ 14
  let tagger := basis (F₀ .retire)
  have len : a.length = 17 := CallerInstall.program_length F₀ 14 _
  have fit : a.length ≤ d := by
    dsimp only [d]
    rw [len, NativeFixed.depth]
    simpa only [CallerInstall.program_length] using
      (CallerInstall.program_fits L F₀ (23/100) 1 0)
  let Q := fun x : Vec p => x i = 0 ∧ x (pending L room) = 0 ∧ port (h L) (F₀ .run) M 1 x
  have qa : BeforeEach Q ar z := fun k hk =>
    ⟨before_iff.mpr hi k hk, before_iff.mpr hp k hk, before_iff.mpr tr k hk⟩
  have pos := NativeFixed.mask_nonneg P₀ F₀ 14
  have watched : BeforeEach Q (watchedNative L room words) z := by
    unfold watchedNative
    refine markedOn (NativeFixed.prep P₀ F₀) (h L) (F₀ .run) pos (gs := a)
      fit (by rw [len]; decide) qa (mark_prefix (pending L room) tagger a z) ?_ (fun _ q => q.2.2)
    exact column_length (r := CallerProgram.Neurons p) (mark_prefix (pending L room) tagger)
      rfl (fun _ => rfl) (fun _ _ _ => rfl) a
  have all : BeforeEach Q (groupsWith L room words B eps R) z :=
    keepOff (h L) (pending L room) (pos.trans hR) (outer_depth L room words B eps R).le
      watched (fun _ q => ⟨q.2.2.1, q.2.1, fun t => (q.2.2.2.2 t).trans (by exact_mod_cast hR)⟩)
  intro k hk
  have q := all k hk
  exact ⟨q.1,q.2.2.1,fun t => (q.2.2.2.2 t).trans (by exact_mod_cast hR)⟩

/-- This equality is reflexive at the deployed u and ll. It keeps the
guard radius of the arithmetic orbit tied to the very same network. -/
theorem native_prefix (B : Backend p) (eps R : ℚ)
    (hR : NativeFixed.guard P₀ F₀ 14 ≤ R) (u ll j : ℕ)
    (count : Joined.totalPasses u ll = NativeFixed.ticks p)
    (hj : j < Joined.totalPasses u ll) (v : Vec p) (box : ScaleBounds.Bounded 1 v)
    (pending0 : v (pending L room) = 0)
    (hx : v (F₀ .x) ∈ Set.Icc 0 1) (hy : v (F₀ .y) ∈ Set.Icc 0 1)
    (hc : v (F₀ .carrier) = 1) (ht : v (F₀ .retire) = 1)
    (hu : v (F₀ (.bits false)) = EncodedConstantParser.bitStack (ConstantParserPrefixCost.binary u))
    (hl : v (F₀ (.bits true)) = EncodedConstantParser.bitStack (ConstantParserPrefixCost.binary ll)) :
    let ar := NativeFixed.arithmetic F₀ 14
    let z := (Groups.run ar)^[j] v
    let gs := groupsWith L room words B eps R
    Along (port (h L) (F₀ .run) (NativeFixed.guard P₀ F₀ 14) 1)
      (padded (NativeFixed.prep P₀ F₀).length ar) z →
    ∀ i : Fin p, PortLayout.firstFree L + 7 ≤ i.val → v i = 0 →
    ∀ k < gs.length, let x := Groups.run (gs.take k) z
                     x i = 0 ∧ x (h L) = 1 ∧ ScaleBounds.Bounded (R:ℝ) x := by
  intro ar z gs tr i high empty
  have unused (t : Fin p) (htop : PortLayout.firstFree L ≤ t.val) (e : v t = 0) :
      Along (fun x => x t = 0) (padded (NativeFixed.prep P₀ F₀).length ar) z := by
    have free (a) : F₀ a ≠ t :=
      Fin.ne_of_val_ne (ne_of_lt (lt_of_lt_of_le
        (PortLayout.caller_before L (ordinaryRoom L room) words a) htop))
    have q := bank_along F₀ u ll j hj v box hx hy hc ht hu hl t free
      (NativeFixed.prep P₀ F₀).length
    rw [count, e] at q
    exact q
  exact native_route L room words B eps R hR z i tr
    (unused _ (Nat.le_add_right _ 5) pending0) (unused i (by omega) empty)

/-- Specialization to the physical schedule. Only entry data are needed:
the padded run trace follows from NativeDomain.domain. -/
theorem native_ticks (B : Backend p) (eps R : ℚ)
    (hR : NativeFixed.guard P₀ F₀ 14 ≤ R) (j : ℕ) (hj : j < NativeFixed.ticks p)
    (v : Vec p) (box : ScaleBounds.Bounded 1 v) (pending0 : v (pending L room) = 0)
    (ready : Initialization.Ready (nl L).base v) (quiet : v (SampleSlots.reg (sl L) 9) = 0)
    (hx : v (F₀ .x) ∈ Set.Icc 0 1) (hy : v (F₀ .y) ∈ Set.Icc 0 1)
    (hc : v (F₀ .carrier) = 1) (ht : v (F₀ .retire) = 1) (run : v (F₀ .run) = 1) :
    let u := F4ClippedRatio.workBits 2 (NativeFixed.b p) (NativeFixed.t p)
    let ll := F4ClippedRatio.rounds (NativeFixed.b p) (NativeFixed.t p)
    let z := (Groups.run (NativeFixed.arithmetic F₀ 14))^[j] v
    let gs := groupsWith L room words B eps R
    v (F₀ (.bits false)) = EncodedConstantParser.bitStack (ConstantParserPrefixCost.binary u) →
    v (F₀ (.bits true)) = EncodedConstantParser.bitStack (ConstantParserPrefixCost.binary ll) →
    ∀ i : Fin p, PortLayout.firstFree L + 7 ≤ i.val → v i = 0 →
    ∀ k < gs.length, let x := Groups.run (gs.take k) z
                     x i = 0 ∧ x (h L) = 1 ∧ ScaleBounds.Bounded (R:ℝ) x := by
  intro u ll z gs hu hl
  have space : NativePorts.spareStart L + NativePorts.spareCount ≤ p :=
    Nat.le_trans (Nat.le_add_right _ _) (ordinaryRoom L room)
  have dom := NativeDomain.domain L space words (23/100) 1 14 u ll v box ready quiet
    hx hy hc ht run hu hl
  have inc : NativeDomain.outer L F₀ (23/100) 1 14 (NativeFixed.ticks p) ≤
      NativeFixed.guard P₀ F₀ 14 := by unfold NativeFixed.guard; exact le_max_right _ _
  have dom' := NativeDomain.domain_mono L F₀ (23/100) 1 14 _ inc v (NativeFixed.ticks p) dom
  apply native_prefix L room words B eps R hR u ll j rfl hj v box pending0 hx hy hc ht hu hl
  rw [NativeFixed.depth]
  exact (dom' j hj).2.2

end Native

section Save

attribute [local irreducible] NativeLayerPlan.Along NativeLayerPlan.padded watchedNative
  F5Actual.program NativeFixed.guard

/-- Extending the neuron dimension changes no strict prefix of a
program followed by a single final group. -/
private theorem widen_before_last (gs : List (Groups.Group p r)) (e : Fin r ↪ Fin s)
    (last : Groups.Group p s) (v : Vec p) (k : ℕ) :
    let full := extendGroups (Function.Embedding.refl (Fin p)) e gs ++ [last]
    k < full.length → Groups.run (full.take k) v = Groups.run (gs.take k) v := by
  intro full hk
  have lim : k ≤ (extendGroups (Function.Embedding.refl (Fin p)) e gs).length := by
    unfold full at hk
    rw [List.length_append,List.length_singleton] at hk
    exact Nat.le_of_lt_succ hk
  unfold full
  rw [List.take_append_of_le_length lim]
  unfold extendGroups
  rw [← List.map_take]
  exact extendGroups_reads (Function.Embedding.refl _) e _ v

private theorem six_before (L : ReturnSlots.Layout p) (R : ℚ) (v : Vec p) (k : ℕ)
    (hk : k < (saveBackend L R).code.length) :
    Groups.run ((saveBackend L R).code.take k) v = Groups.run ((F5Actual.program L).take k) v := by
  unfold saveBackend at *
  exact widen_before_last (F5Actual.program L) _ _ v k hk

/-- Evaluate the actual first group of branch. Its phase sample is
the identity on the SAVE entry, before the first old program group. -/
private theorem phase_off (L : ReturnSlots.Layout p) (more : More L) (R : ℚ)
    (act : Groups.Group p r) (v : Vec p) (one : v (h L) = 1)
    (clear : v (phase L more) = 0) (early : v (PrepareSlots.pc (pl L) 6) = 0) :
    let g := (branch L more R act).code.head (by simp [branch])
    Groups.eval g v = v := by
  intro g
  let a := phase L more
  let b := PrepareSlots.pc (pl L) 6
  let n := (branch L more R act).neurons
  let o : Fin n := ⟨0, by
    change 0 < SelectGroup.neurons p (saveBackend L R).neurons r
    rw [SelectGroup.neuron_count]
    have := (h L).isLt
    omega⟩
  funext i
  change dot (if i = a then basis b + basis a else basis i) v +
    dot (if i = a then -basis o else 0)
      (fun _ => relu (dot (basis b + basis a - basis (h L)) v)) = v i
  by_cases eq : i = a
  · subst i
    simp [a,b,one,clear,early,sub_eq_add_neg,relu]
  · simp [eq]

/-- Project through the phase latch. The old program is visited after
one sampling group and before the six simultaneous copies. -/
theorem branch_prefix (L : ReturnSlots.Layout p) (more : More L)
    (R : ℚ) (hR : 0 ≤ R) (act : Groups.Group p r) (v : Vec p)
    (one : v (h L) = 1) (clear : v (phase L more) = 0) (early : v (PrepareSlots.pc (pl L) 6) = 0)
    (box : ∀ j, ScaleBounds.Bounded (R:ℝ) (Groups.run ((F5Actual.program L).take j) v))
    (k : ℕ) (hk : k < (branch L more R act).code.length) :
    Groups.run ((branch L more R act).code.take k) v =
      Groups.run ((F5Actual.program L).take (k-1)) v := by
  let old := (saveBackend L R).code
  have low : NativeF5Quiet.Kept L (h L) := Or.inl (by change (0:ℕ) ≤ 9; decide)
  have high : NativeF5Quiet.Kept L (phase L more) :=
    Or.inr (by change PortLayout.firstFree L+5 ≤ PortLayout.firstFree L+7; omega)
  have tr : Along (port (h L) (phase L more) R 0) old v := by
    apply NativeLayerPlan.along_of_prefixes
    intro j hj
    rw [show Groups.run (old.take j) v = _ from six_before L R v j hj]
    exact ⟨(NativeF5Quiet.program_prefix L v j _ low).trans one,
      (NativeF5Quiet.program_prefix L v j _ high).trans clear,box j⟩
  have fit : [act].length ≤ old.length := by
    simp only [old,saveBackend,List.length_append,List.length_cons,List.length_nil]
    omega
  let tail := NativeSplice.groups (h L) (phase L more) R old [act]
  have len : tail.length = old.length := NativeSplice.groups_length _ _ _ _ _ fit
  cases k with
  | zero => rfl
  | succ k =>
    let g := (branch L more R act).code.head (by simp [branch])
    change k+1 < tail.length+1 at hk
    have small : k < old.length := (Nat.lt_of_succ_lt_succ hk).trans_eq len
    change Groups.run (tail.take k) (Groups.eval g v) = Groups.run ((F5Actual.program L).take k) v
    have idg : Groups.eval g v = v := phase_off L more R act v one clear early
    rw [idg]
    exact (NativeLatch.clean_take (h L) (phase L more) R hR old [act] fit v k tr).trans
      (six_before L R v k small)

variable [scheme : AnchorPlan]

/-- Select the relocated column through both pending and loaded.
No hypothesis about an intermediate state of either selector is needed. -/
private theorem select_overlay (L : ReturnSlots.Layout p) (room : Room L)
    (words : Bool ↪ Fin (nl L).digitalCount) (wide : Wide L) (col : Column L room words)
    (eps R : ℚ) (hR : 0 ≤ R) (act : Groups.Group p r) (v : Vec p) (Q : Vec p → Prop)
    (pre : BeforeEach Q (overlay L room words wide col R act) v)
    (sel : ∀ x, Q x → x (h L) = 1 ∧ x (pending L room) = 1 ∧ x (loaded L room) = 1 ∧
      ScaleBounds.Bounded (R:ℝ) x) :
    BeforeEach Q (groupsWith L room words (backend L room words wide col R act) eps R) v := by
  let W := watchedNative L room words
  let B := backend L room words wide col R act
  let load := padded W.length (stageProgram L room words eps R)
  let outer := NativeSplice.groups (h L) (loaded L room) R load (B.program W.length)
  have depth : 17 ≤ W.length := depth_bound L room words
  have len : load.length = W.length :=
    NativeLayerPlan.padded_length _ _ ((show 1 ≤ 17 by decide).trans depth)
  have code : B.program W.length = overlay L room words wide col R act :=
    program_eq L room words wide col R act
  have plen : (B.program W.length).length = W.length :=
    (congrArg List.length code).trans (overlay_length L room words wide col R act)
  have ol : outer.length = W.length := outer_depth L room words B eps R
  have preB : BeforeEach Q (B.program W.length) v := by rw [code]; exact pre
  have pf := padEach (plen.trans len.symm).le (lt_of_lt_of_le (by decide : 0 < 17) (depth.trans plen.ge)) preB
  have po : BeforeEach Q outer v := keepOn (h L) (loaded L room) hR
    (gs := load) (plen.trans len.symm).le pf
    (fun x q => ⟨(sel x q).1,(sel x q).2.2.1,(sel x q).2.2.2⟩)
  exact keepOn (h L) (pending L room) hR (gs := W) ol.le
    (padEach ol.le (lt_of_lt_of_le (by decide : 0 < 17) (depth.trans ol.ge)) po) (fun x q => ⟨(sel x q).1,(sel x q).2.1,(sel x q).2.2.2⟩)

/-- Same premises as Relocated.branch_save. Works unchanged when the
two tapes already hold data. No value of the inspected slot is assumed. -/
theorem save_prefix (L : ReturnSlots.Layout p) (room : Room L)
    (words : Bool ↪ Fin (nl L).digitalCount) (more : More L) (wide : Wide L)
    (col : Column L room words) (eps R : ℚ) (hR : 0 ≤ R) (act : Groups.Group p r) (v : Vec p)
    (unit : v (h L) = 1) (armed : v (pending L room) = 1) (done : v (loaded L room) = 1)
    (t0 : v (tag L wide) = 0) (clear : v (phase L more) = 0)
    (early : v (PrepareSlots.pc (pl L) 6) = 0)
    (box : ∀ j, ScaleBounds.Bounded (R:ℝ) (Groups.run ((F5Actual.program L).take j) v)) :
    let gs := groupsWith L room words (backend L room words wide col R act) eps R
    ∀ i : Fin p, PortLayout.firstFree L + 10 ≤ i.val →
    ∀ k < gs.length, let x := Groups.run (gs.take k) v
                     x i = v i ∧ x (h L) = 1 ∧ ScaleBounds.Bounded (R:ℝ) x := by
  intro gs i hi
  let Q := fun x : Vec p => x i = v i ∧ x (tag L wide) = 0 ∧ x (h L) = 1 ∧
    x (pending L room) = 1 ∧ x (loaded L room) = 1 ∧ ScaleBounds.Bounded (R:ℝ) x
  let old := (branch L more R act).code
  let D := (watchedNative L room words).length
  have small : old.length ≤ D := (branch L more R act).fit.trans (depth_bound L room words)
  have pos : 0 < old.length := by simp [old,branch]
  have good : BeforeEach Q old v := by
    intro j hj
    rw [show Groups.run (old.take j) v = _ from branch_prefix L more R hR act v unit clear early box j hj]
    have keep := NativeF5Quiet.program_prefix L v (j-1)
    have high (t : Fin p) (ht : PortLayout.firstFree L + 5 ≤ t.val) := keep t (Or.inr ht)
    exact ⟨high i (by omega),
      (high (tag L wide) (by change PortLayout.firstFree L + 5 ≤ PortLayout.firstFree L + 9; omega)).trans t0,
      (keep _ (Or.inl (by change (0:ℕ) ≤ 9; decide))).trans unit,
      (high _ le_rfl).trans armed,
      (high (loaded L room) (by change PortLayout.firstFree L + 5 ≤ PortLayout.firstFree L + 6; omega)).trans done,
      box (j-1)⟩
  have fit : col.groups.length ≤ (padded D old).length :=
    (col.length.trans (NativeLayerPlan.padded_length _ _ small).symm).le
  have routed : BeforeEach Q (overlay L room words wide col R act) v :=
    keepOff (h L) (tag L wide) hR fit (padEach small pos good)
      (fun _ q => ⟨q.2.2.1,q.2.1,q.2.2.2.2.2⟩)
  have all : BeforeEach Q gs v :=
    select_overlay L room words wide col eps R hR act v Q routed (fun _ q => q.2.2)
  intro k hk
  have q := all k hk
  exact ⟨q.1,q.2.2.1,q.2.2.2.2.2⟩

end Save

section Relocation
open R7Capture

variable (L : ReturnSlots.Layout p) (room : Room L) (wide : Wide L)

/-- Exactly the tag among indices starting at +7 participates in a swap.
At +9 use Relocated.moved_tag instead. -/
theorem move_free (v : Vec p) (i : Fin p) (lo : PortLayout.firstFree L + 7 ≤ i.val)
    (nt : i ≠ tag L wide) : move L room wide v i = v i := by
  have above : width L ≤ i.val := by
    unfold PortLayout.firstFree NativePorts.spareStart at lo
    omega
  have sh (k : Fin 6) : i ≠ PrepareSlots.shadow (pl L) k :=
    Ne.symm (Fin.ne_of_val_ne (ne_of_lt (lt_of_lt_of_le (PrepareSlots.shadow_before _ _) above)))
  have cap : i ≠ ReadySlots.capture (rl L) :=
    Ne.symm (Fin.ne_of_val_ne (ne_of_lt (lt_of_lt_of_le (ReadySlots.control_before _ _) above)))
  have pn : i ≠ pending L room := by
    intro e
    rw [e] at lo
    change PortLayout.firstFree L + 7 ≤ PortLayout.firstFree L + 5 at lo
    omega
  have ld : i ≠ loaded L room := by
    intro e
    rw [e] at lo
    change PortLayout.firstFree L + 7 ≤ PortLayout.firstFree L + 6 at lo
    omega
  let a := Equiv.swap (pending L room) (PrepareSlots.shadow (pl L) 4)
  let b := Equiv.swap (loaded L room) (PrepareSlots.shadow (pl L) 5)
  let c := Equiv.swap (tag L wide) (ReadySlots.capture (rl L))
  change v (c (b (a i))) = v i
  simp [a,b,c,Equiv.swap_apply_def,pn,ld,nt,sh,cap]

theorem move_high (v : Vec p) (i : Fin p) (hi : PortLayout.firstFree L + 10 ≤ i.val) :
    move L room wide v i = v i := by
  apply move_free L room wide v i (by omega)
  intro e
  rw [e] at hi
  change PortLayout.firstFree L + 10 ≤ PortLayout.firstFree L + 9 at hi
  omega

/-- The relocation transports a strict-prefix certificate on the actual
renamed groups, at the identical prefix index. -/
theorem move_take (gs : List (Groups.Group p r)) (v : Vec p) (i : Fin p)
    (hi : PortLayout.firstFree L + 10 ≤ i.val) (R : ℚ) (q : ℝ)
    (pre : ∀ k < gs.length, let x := Groups.run (gs.take k) v
                            x i = q ∧ x (h L) = 1 ∧ ScaleBounds.Bounded (R:ℝ) x) :
    let renamed := GatePerm.rename (perm L room wide) gs
    ∀ k < renamed.length, let x := Groups.run (renamed.take k) (move L room wide v)
                          x i = q ∧ x (h L) = 1 ∧ ScaleBounds.Bounded (R:ℝ) x := by
  intro renamed k hk
  have lt : k < gs.length := lt_of_lt_of_eq hk (GatePerm.length _ _)
  let x := Groups.run (gs.take k) v
  have eq : Groups.run (renamed.take k) (move L room wide v) = move L room wide x :=
    GatePerm.take _ _ _ _
  obtain ⟨qi,one,box⟩ := pre k lt
  rw [eq]
  exact ⟨(move_high L room wide x i hi).trans qi,
    (congrArg x (perm_low_reg L room wide (h L) (by change 0 < 24; decide))).trans one,
    fun j => box (perm L room wide j)⟩

end Relocation
end Coconut.F6PrefixPreservation
