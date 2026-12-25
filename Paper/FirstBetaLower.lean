import FirstLogLower

/-!
# §6.3, FIRST at arbitrary logarithmic precision, and the cost of loading

147-page manuscript, pp. 9–10, 29–30, 134–136, 146–147. This file specializes
the same J.5 machine as FirstLogRun to a general NoPE precision function.
Row and per-layer proofs follow FirstLogRun and FirstLogLower (ba82925f).
The weighted estimate here pays a uniform allowance for every birth,
including the latest output. Its constants are independent of the word
and the observation time. The final corollary compares handoff time to an
observed hit on exactly this run.
-/
namespace CoconutDecember.FirstBeta
open FirstLog I4 I10 J5 PEJ5KVOnline PEJ5KVRow PEJ5KVSavedError
open PEJ6OnlineTrajectoryError PEJ6StandardOnlineTrajectory
open PET7FirstEOS (FIRST tokens tokens_eos tokens_feedback)
open FirstLog.Decoder (Seen)
open Coconut (qmul)
open Coconut.T7FirstLower (Near Bounded radius radius_nonneg radius_le radius_antitone
  radius_mul weight_sum cacheRead cacheRead_estimate qmul_estimate log_barrier)
open scoped BigOperators InnerProductSpace

set_option maxHeartbeats 1600000

/-- The schedule has access only to the input length and absolute row.
Its lower envelope is a proof parameter, never passed to the evaluator. -/
structure Machine {d L : ℕ} (net : Fin L → LayerWeights d) where
  dec : Decoder net
  nope : dec.pe = false
  Q : ℕ → ℕ → ℕ
  β : ℝ
  positive : 0 < β
  enough : ∀ n i : ℕ, 0 < i →
    β * Real.log ((n:ℝ)+2) / Real.log 2 ≤ (Q n i : ℝ)

variable {d L : ℕ} {net : Fin L → LayerWeights d}

namespace Machine
variable (D : Machine net)

theorem q_pos (n i : ℕ) (hi : 0 < i) : 0 < D.Q n i := by
  have hn := Real.log_pos (show 1 < (n:ℝ)+2 by linarith [Nat.cast_nonneg (α:=ℝ) n])
  have hp := div_pos (mul_pos D.positive hn) (Real.log_pos (by norm_num : (1:ℝ)<2))
  exact_mod_cast hp.trans_le (D.enough n i hi)

noncomputable def floorBits (n : ℕ) :=
  ⌈D.β * Real.log ((n:ℝ)+2) / Real.log 2⌉₊

noncomputable def eta (n : ℕ) : ℝ := 1 / (2:ℝ)^D.floorBits n

noncomputable def error (n i : ℕ) : ℝ := rowUnit (D.Q n i)

theorem eta_pos (n : ℕ) : 0 < D.eta n := by unfold eta; positivity

theorem eta_le (n : ℕ) : D.eta n ≤ 1 :=
  div_le_self zero_le_one (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))

theorem error_le (n i : ℕ) (hi : 0 < i) : D.error n i ≤ D.eta n := by
  have he : D.floorBits n ≤ D.Q n i := Nat.ceil_le.mpr (D.enough n i hi)
  rw [error,rowUnit,Rat.cast_div,Rat.cast_one,Rat.cast_pow,Rat.cast_ofNat]
  exact one_div_le_one_div_of_le (by positivity : (0:ℝ) < 2^D.floorBits n)
    (pow_le_pow_right₀ (by norm_num) he)

/-- NoPE selects precisely the unshifted prompt token or unshifted feedback. -/
theorem event_eq (w : List Bool) (t : ℕ) :
    D.dec.event w t = match tokens w t with
      | some a => Input.raw (D.dec.embedding a)
      | none => Input.feedback 0 := by
  cases ht : tokens w t <;>
    simp [Decoder.event, standardMode, Decoder.model, ht, numericInput, Decoder.offset, D.nope]

/-- Exactly one step from the preceding state. Exponent zero passes Q through
the existing work and storage guard policy without any rescaling. -/
def run (w : List Bool) : (t : ℕ) → Option (State net t)
  | 0 => some (empty net)
  | t+1 => (run w t).bind fun prev =>
    step (D.dec.radius t) D.dec.bias D.dec.eps D.dec.pe (D.Q w.length (t+1)) 0 w.length D.dec.dmax
      prev (D.dec.event w t)

theorem unstep {w : List Bool} {t : ℕ} {out : State net (t+1)}
    (hr : D.run w (t+1) = some out) :
    ∃ prev, D.run w t = some prev ∧
      step (D.dec.radius t) D.dec.bias D.dec.eps D.dec.pe (D.Q w.length (t+1)) 0 w.length D.dec.dmax
        prev (D.dec.event w t) = some out := by
  rw [run] at hr
  cases h : D.run w t with
  | none => rw [h, Option.bind_none] at hr; contradiction
  | some prev => exact ⟨prev,rfl,by rwa [h, Option.bind_some] at hr⟩

theorem grid {w : List Bool} {t : ℕ} {out : State net t}
    (hr : D.run w t = some out) : OnBirthGrid out := by
  induction t with
  | zero => exact fun _ _ i => Fin.elim0 i
  | succ t ih =>
    obtain ⟨_,hp,hs⟩ := D.unstep hr
    exact (step_cache_spec _ _ _ _ _ _ _ _ (ih hp) hs).2.2

theorem persists {w : List Bool} {s t : ℕ} (le : s ≤ t)
    {before : State net s} {after : State net t}
    (hb : D.run w s = some before) (ha : D.run w t = some after) :
    ∀ j h (i : Fin s), after.cache j h (i.castLE le) = before.cache j h i ∧
      after.birth j h (i.castLE le) = before.birth j h i := by
  induction le with
  | refl =>
    obtain rfl := Option.some.inj (hb.symm.trans ha)
    exact fun _ _ _ => ⟨rfl,rfl⟩
  | @step t le ih =>
    obtain ⟨prev,hp,hs⟩ := D.unstep ha
    intro j h i
    have hf := (step_cache_spec _ _ _ _ _ _ _ _ (D.grid hp) hs).1 j h (i.castLE le)
    exact ⟨hf.1.trans (ih hp j h i).1,hf.2.trans (ih hp j h i).2⟩

theorem exists_hidden (w : List Bool) (t : ℕ) :
    ∃ (out : State net (t+1)) (z : Fin d → ℚ), D.run w (t+1) = some out ∧ out.hidden = some z := by
  induction t with
  | zero =>
    rw [run,run,Option.bind_some,step_eq_reference _ _ _ _ _ _ _ _ _ _
      (fun _ _ i => Fin.elim0 i)]
    exact ⟨_,_,rfl,rfl⟩
  | succ t ih =>
    obtain ⟨prev,z,hp,hz⟩ := ih
    rw [run,hp,Option.bind_some,step_eq_reference _ _ _ _ _ _ _ _ _ _ (D.grid hp)]
    unfold referenceStep
    cases D.dec.event w (t+1) with
    | raw x => exact ⟨_,_,rfl,rfl⟩
    | feedback c =>
      simp only [hz,Input.prepare,Option.map_some,bind,Option.bind_some]
      exact ⟨_,_,rfl,rfl⟩

def obs (w : List Bool) (s : ℕ) : Option (Fin d → ℚ) :=
  (D.run w (w.length+2+s)).bind State.hidden

def read (w : List Bool) (s : ℕ) : ℚ := ((D.obs w s).getD 0) D.dec.port

theorem reads (w : List Bool) (s : ℕ) :
    ∃ z, D.obs w s = some z ∧ D.read w s = z D.dec.port := by
  obtain ⟨out,z,h,hz⟩ := D.exists_hidden w (w.length+1+s)
  have ho : D.obs w s = some z := by
    rw [obs, show w.length+2+s = w.length+1+s+1 by omega, h, Option.bind_some, hz]
  exact ⟨z,ho,by rw [read,ho]; rfl⟩

def window (w : List Bool) (H : ℕ) : Bool :=
  (List.range (H+1)).any (fun s => decide (D.dec.high ≤ D.read w s))

theorem window_iff (w : List Bool) (H : ℕ) :
    D.window w H = true ↔ ∃ s ≤ H, D.dec.high ≤ D.read w s := by
  simp [window]

def First (w : List Bool) (s : ℕ) : Prop :=
  D.dec.high ≤ D.read w s ∧ ∀ t < s, D.read w t < D.dec.high

theorem First.windows {D : Machine net} {w : List Bool} {s : ℕ}
    (h : D.First w s) (H : ℕ) : D.window w H = true ↔ s ≤ H := by
  rw [window_iff]
  refine ⟨?_,fun hs => ⟨s,hs,h.1⟩⟩
  rintro ⟨t,lt,b⟩
  exact (le_of_not_gt (fun e => (not_lt_of_ge b) (h.2 t e))).trans lt

structure Recognizes (deadline : Option (ℕ → ℕ)) : Prop where
  gap : D.dec.low < D.dec.high
  yes : ∀ w, FIRST w → ∃ s, Seen deadline w.length s ∧ D.dec.high ≤ D.read w s
  no : ∀ w, ¬ FIRST w → ∀ s, Seen deadline w.length s → D.read w s ≤ D.dec.low

theorem first_of_hit (w : List Bool) (s : ℕ) (hit : D.dec.high ≤ D.read w s) :
    ∃ t ≤ s, D.First w t := by
  have e : ∃ t, D.dec.high ≤ D.read w t := ⟨s, hit⟩
  exact ⟨_, Nat.find_min' e hit, Nat.find_spec e,
    fun t ht => lt_of_not_ge (Nat.find_min e ht)⟩

theorem decision {H : ℕ → ℕ} (hr : D.Recognizes (some H)) (w : List Bool) :
    D.window w (H w.length) = true ↔ FIRST w := by
  rw [window_iff]
  refine ⟨?_,hr.yes w⟩
  rintro ⟨s,hs,h⟩
  by_contra no
  exact (not_le_of_gt hr.gap) (h.trans (hr.no w no s hs))


theorem run_eq_fixed (same : ∀ n i : ℕ, 0 < i → D.Q n i = bits n i)
    (w : List Bool) (t : ℕ) : D.run w t = D.dec.run w t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [run, Decoder.run, ih, same _ _ (Nat.succ_pos _)]

theorem read_eq_fixed (same : ∀ n i : ℕ, 0 < i → D.Q n i = bits n i)
    (w : List Bool) (s : ℕ) : D.read w s = D.dec.read w s := by
  rw [read,obs,run_eq_fixed D same]
  rfl

/-- The frozen supplemental schedule is an instance, with β = 1. -/
noncomputable def fixed (M : Decoder net) (h : M.pe = false) : Machine net where
  dec := M
  nope := h
  Q := bits
  β := 1
  positive := zero_lt_one
  enough := by
    intro n i _
    have le : n + 2 + i ≤ 2 ^ Nat.clog 2 (n + 2 + i) :=
      (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp le_rfl
    have le' : n + 2 ≤ 2 ^ bits n i :=
      (Nat.le_add_right _ _).trans (le.trans
        (Nat.pow_le_pow_right (by decide) (by unfold bits; omega)))
    have p := Real.log_le_log (by positivity : (0:ℝ) < (n:ℝ)+2)
      (by exact_mod_cast le' : (n:ℝ)+2 ≤ (2:ℝ)^bits n i)
    rw [Real.log_pow] at p
    rw [one_mul,div_le_iff₀ (Real.log_pos (by norm_num : (1:ℝ)<2))]
    exact p

theorem fixed_run (M : Decoder net) (h : M.pe = false) (w : List Bool) (t : ℕ) :
    (fixed M h).run w t = M.run w t :=
  (fixed M h).run_eq_fixed (fun _ _ _ => rfl) w t

theorem fixed_recognizes (M : Decoder net) (h : M.pe = false)
    {deadline : Option (ℕ → ℕ)} (recog : M.Recognizes deadline) :
    (fixed M h).Recognizes deadline := by
  have eq (w : List Bool) (s : ℕ) : (fixed M h).read w s = M.read w s :=
    (fixed M h).read_eq_fixed (fun _ _ _ => rfl) w s
  refine ⟨recog.gap,?_,?_⟩
  · intro w hw
    obtain ⟨s,hs,hit⟩ := recog.yes w hw
    exact ⟨s,hs,by rw [eq]; exact hit⟩
  · intro w hw s hs
    rw [eq]
    exact recog.no w hw s hs

private noncomputable def descriptor (w : List Bool) (t : ℕ) : Program net :=
  { D.dec.descriptor w t with a := D.Q w.length (t+1) }

variable [NeZero d]

theorem numeric_radius (v : D.dec.Valid) (w : List Bool) (t : ℕ)
    (prev : State net t) (x : Fin d → ℚ) (h : D.dec.Ranges prev)
    (hp : (D.dec.event w t).prepare prev.hidden = some x) (j : Fin L) :
    ‖realVector (referencePrefix net (D.dec.radius t) D.dec.bias D.dec.eps D.dec.pe
      (D.Q w.length (t+1)) 0 w.length D.dec.dmax prev.cache x j.val j.isLt.le).hidden‖ ≤
      (D.dec.radius t j : ℝ) := by
  by_cases hj : j.val = 0
  · obtain ⟨k,hk⟩ := j
    change k = 0 at hj
    subst k
    exact D.dec.exact_radius v w t prev x h hp ⟨0,hk⟩
  · have later : D.dec.radius t j = normalizedRadius d := by
      simp [Decoder.radius, D.nope, noPERadius, hj, normalizedRadius]
    rw [later]
    exact referencePrefix_positive_radius (D.descriptor w t) prev.cache x j.isLt.le
      (Nat.pos_of_ne_zero hj) (D.q_pos _ _ (Nat.succ_pos _)) v.pos (D.dec.nonneg t) v.hidden

theorem ranges (v : D.dec.Valid) (hL : 0 < L) {w : List Bool} {t : ℕ}
    {out : State net t} (hr : D.run w t = some out) : D.dec.Ranges out := by
  induction t with
  | zero =>
    have hz : empty net = out := Option.some.inj hr
    subst out
    constructor
    · intro y h
      cases h
    · intro j h i
      exact Fin.elim0 i
  | succ n ih =>
    obtain ⟨prev,hprev,hrun⟩ := D.unstep hr
    have hg := D.grid hprev
    have hbefore := ih hprev
    have hold := (step_cache_spec _ _ _ _ _ _ _ _ hg hrun).1
    rw [step_eq_reference _ _ _ _ _ _ _ _ _ _ hg] at hrun
    cases hx : (D.dec.event w n).prepare prev.hidden with
    | none => simp [referenceStep,hx] at hrun
    | some x =>
      have hxnorm := D.numeric_radius v w n prev x hbefore hx
      simp only [referenceStep, hx, bind, Option.bind_some, pure, Option.some.injEq] at hrun
      subst out
      let p := D.descriptor w n
      constructor
      · intro hidden hhidden
        obtain rfl := Option.some.inj hhidden
        exact referencePrefix_positive_radius p prev.cache x le_rfl hL
          (D.q_pos _ _ (Nat.succ_pos _)) v.pos (D.dec.nonneg n) v.hidden
      · intro j h slot
        refine Fin.lastCases ?_ (fun k => ?_) slot
        · change ‖realVector (((referencePrefix net (p.radii n) p.bias p.eps p.pe p.a p.k0 p.len
            p.dmax prev.cache x L le_rfl).cache j h (Fin.last n)).key)‖ ≤ _ ∧
            ‖realVector (((referencePrefix net (p.radii n) p.bias p.eps p.pe p.a p.k0 p.len
              p.dmax prev.cache x L le_rfl).cache j h (Fin.last n)).value)‖ ≤ _
          rw [referencePrefix_cache]
          have wide (k : Fin n) := kvBounds_mono ((net j).heads h) (D.dec.mono j k.isLt.le)
          exact rationalLayer_cache_preserves_radii net (p.radii n) j (p.bias j) p.eps p.pe p.a
            p.k0 p.len p.dmax (prev.cache j) _ h (D.q_pos _ _ (Nat.succ_pos _)) v.pos (D.dec.nonneg n) (hxnorm j)
            (v.keys j h) (v.values j h)
            (fun k => (hbefore.2 j h k).1.trans (wide k).1)
            (fun k => (hbefore.2 j h k).2.trans (wide k).2) (Fin.last n)
        · rw [(hold j h k).1]
          exact hbefore.2 j h k

/-- Error against a local exact row on the old stored cache. The current
slot uses the exact projection on the local exact layer input in this
comparison. The machine itself reads the rounded new entry. -/
theorem local_update (v : D.dec.Valid) (hL : 0 < L) {w : List Bool} {t : ℕ}
    {out : State net (t+1)} (hr : D.run w (t+1) = some out) :
    let η := if D.dec.pe then D.error w.length (t+1) / 2 else D.error w.length (t+1)
    ∃ (prev : State net t) (x z : Fin d → ℚ),
      D.run w t = some prev ∧ (D.dec.event w t).prepare prev.hidden = some x ∧
      out.hidden = some z ∧
      dist (realVector z) (exactPrefix net D.dec.bias D.dec.eps prev.cache (realVector x) L le_rfl) ≤ η ∧
      ∀ j h, let head := (net j).heads h
             let y := WithLp.ofLp (exactPrefix net D.dec.bias D.dec.eps prev.cache (realVector x)
               j.val j.isLt.le)
             let entry := out.cache j h (Fin.last t)
             out.birth j h (Fin.last t) = currentBirth (net := net) (D.dec.radius t)
               D.dec.eps D.dec.pe (D.Q w.length (t+1)) 0 w.length D.dec.dmax t j ∧
             dist (realVector entry.key) (affineProjection head.WK head.bK y) ≤ η ∧
             dist (realVector entry.value) (affineProjection head.WV head.bV y) ≤ η := by
  dsimp only
  obtain ⟨prev,hp,hs⟩ := D.unstep hr
  have hg := D.grid hp
  have hb := (step_cache_spec _ _ _ _ _ _ _ _ hg hs).2.1
  have hprev := D.ranges v hL hp
  cases hx : (D.dec.event w t).prepare prev.hidden with
  | none => simp [step,hx] at hs
  | some x =>
    have hrow := runRow_eq_reference net (D.dec.radius t) D.dec.bias D.dec.eps D.dec.pe
      (D.Q w.length (t+1)) 0 w.length D.dec.dmax prev.cache prev.birth x hg
    have he := runRow_record_error net (D.dec.radius t) D.dec.bias D.dec.eps D.dec.pe
      (D.Q w.length (t+1)) 0 w.length D.dec.dmax prev.cache prev.birth x hg
      v.pos (D.dec.nonneg t) v.hidden v.widths v.keys v.values
      (D.numeric_radius v w t prev x hprev hx) (D.dec.exact_radius v w t prev x hprev hx)
      (fun j h i => (hprev.2 j h i).1.trans
        (kvBounds_mono ((net j).heads h) (D.dec.mono j i.isLt.le)).1)
      (fun j h i => (hprev.2 j h i).2.trans
        (kvBounds_mono ((net j).heads h) (D.dec.mono j i.isLt.le)).2) hrow
    simp only [rowPrecision, pow_zero, mul_one] at he
    simp only [step, hx, hrow, bind, Option.bind_some, pure, Option.some.injEq] at hs
    subst out
    exact ⟨prev,x,_,hp,hx,rfl,he.1,fun j h => ⟨hb j h,he.2 j h⟩⟩


end Machine

noncomputable section
private abbrev Z (d : ℕ) := EuclideanSpace ℝ (Fin d)

private theorem finite_upper {ι : Type*} [Fintype ι] (f : ι → ℝ) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ i, f i ≤ M := by
  obtain ⟨C, hC⟩ := (Set.finite_range f).bddAbove
  exact ⟨max 1 C, le_max_left _ _, fun i =>
    le_trans (hC (Set.mem_range_self i)) (le_max_right _ _)⟩

private theorem triangle_error {x y x' y' D E : ℝ}
    (hx : |x - x'| ≤ E) (hy : |y - y'| ≤ E) (hd : |x' - y'| ≤ D) :
    |x - y| ≤ D + 2 * E := by
  rw [abs_sub_comm] at hy
  linarith [abs_sub_le x x' y, abs_sub_le x' y' y]

private theorem triangle_bound {x y C : ℝ} (hx : |x - y| ≤ 1) (hy : |y| ≤ C) :
    |x| ≤ C + 1 := by
  linarith [abs_sub_abs_le_abs_sub x y]

private theorem radius_average (E : ℝ) (hE : 0 ≤ E) (i : ℕ) :
    (∑ j : Fin (i+1), radius E j.val) / ((i : ℝ)+1) ≤ 2 * radius E i := by
  have hp : 0 < (i : ℝ)+1 := by positivity
  have hW := mul_le_mul_of_nonneg_left (weight_sum i) hE
  rw [Finset.mul_sum] at hW
  simp only [← mul_div_assoc, mul_one] at hW
  apply (div_le_iff₀ hp).mpr
  refine hW.trans ?_
  have hh := Real.sq_sqrt hp.le
  have hs := Real.sqrt_pos_of_pos hp
  unfold radius
  apply le_of_eq
  field_simp
  nlinarith [congrArg (fun z : ℝ => E*z) hh]

/-- Local stability of a fixed rational projection, allowing errors in the
stored output. For the exact query, both of these errors are zero. -/
private theorem projection {ι κ : Type*} [Fintype ι] [Fintype κ]
    (W : Matrix ι κ ℚ) (b : ι → ℚ) {R : ℝ} (hR : 1 ≤ R) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (x y : κ → ℝ) (u v : ι → ℝ) (E : ℝ),
      Bounded x R → Bounded y R → Near x y E →
      Near u (qmul W x + fun i => (b i : ℝ)) (min 1 E) →
      Near v (qmul W y + fun i => (b i : ℝ)) (min 1 E) →
      0 ≤ E → Bounded u C ∧ Bounded v C ∧ Near u v (C * E) := by
  obtain ⟨L, hL, hlip⟩ := qmul_estimate W
  obtain ⟨K, hK, hk⟩ := finite_upper (fun i => |qmul W 0 i + (b i : ℝ)|)
  let C := max (L * R + K + 1) (L + 2)
  have hC : L + 2 ≤ C := le_max_right _ _
  have bound (x : κ → ℝ) (u : ι → ℝ) (E : ℝ) (hx : Bounded x R)
      (hu : Near u (qmul W x + fun i => (b i : ℝ)) (min 1 E)) : Bounded u C := by
    intro i
    apply le_trans _ (le_max_left _ _)
    refine triangle_bound ((hu i).trans (min_le_left _ _)) ?_
    have hi := hlip x 0 R (by linarith) (fun j => by simpa using hx j) i
    change |qmul W x i + (b i : ℝ)| ≤ _
    rw [show qmul W x i + (b i : ℝ) = qmul W x i - qmul W 0 i +
      (qmul W 0 i + (b i : ℝ)) by ring]
    exact (abs_add_le _ _).trans (add_le_add hi (hk i))
  refine ⟨C, by linarith, ?_⟩
  intro x y u v E hx hy hxy hu hv he
  refine ⟨bound x u E hx hu, bound y v E hy hv, ?_⟩
  intro i
  have hd : |(qmul W x + fun i => (b i : ℝ)) i -
      (qmul W y + fun i => (b i : ℝ)) i| ≤ L * E := by
    simpa only [Pi.add_apply, add_sub_add_right_eq_sub] using hlip x y E he hxy i
  exact (triangle_error ((hu i).trans (min_le_right _ _)) ((hv i).trans (min_le_right _ _)) hd).trans
    (by linarith [mul_le_mul_of_nonneg_right hC he])


private theorem from_dist {d : ℕ} {x y : Z d} {E : ℝ} (h : dist x y ≤ E) :
    Near (WithLp.ofLp x) (WithLp.ofLp y) E := by
  intro j
  rw [← Real.dist_eq]
  exact (PiLp.dist_apply_le x y j).trans h

private theorem to_dist {d : ℕ} {x y : Z d} {E : ℝ} (hz : 0 ≤ E)
    (h : Near (WithLp.ofLp x) (WithLp.ofLp y) E) :
    dist x y ≤ Real.sqrt d * E := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [EuclideanSpace.dist_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  calc
    _ ≤ ∑ _j : Fin d, E^2 := Finset.sum_le_sum fun j _ =>
      pow_le_pow_left₀ dist_nonneg (by rw [Real.dist_eq]; exact h j) 2
    _ = _ := by simp

private theorem radius_next {E : ℝ} (he : 0 ≤ E) (i : ℕ) :
    radius E i ≤ radius (2 * E) (i+1) := by
  have h : Real.sqrt (((i+1 : ℕ) : ℝ)+1) ≤ 2 * Real.sqrt ((i : ℝ)+1) := by
    rw [Nat.cast_add_one]
    apply Real.sqrt_le_iff.mpr
    constructor
    · positivity
    nlinarith [Real.sq_sqrt (show 0 ≤ (i : ℝ)+1 by positivity), Nat.cast_nonneg (α:=ℝ) i]
  apply (div_le_div_iff₀ (by positivity : 0 < Real.sqrt ((i : ℝ)+1))
    (by positivity : 0 < Real.sqrt (((i+1 : ℕ) : ℝ)+1))).mpr
  linarith [mul_le_mul_of_nonneg_left h he]


/-- The second term bounds the cost of a fresh rounding even on a late
feedback row. It remains constant during averaging over a prefix. -/
private def weight (b E : ℝ) (i : ℕ) := radius E i + E*b

private theorem weight_nonneg {b E : ℝ} (hb : 0 ≤ b) (he : 0 ≤ E) (i : ℕ) :
    0 ≤ weight b E i := add_nonneg (radius_nonneg he i) (mul_nonneg he hb)

private theorem weight_le {b E F : ℝ} (hb : 0 ≤ b) (he : E ≤ F) (i : ℕ) :
    weight b E i ≤ weight b F i :=
  add_le_add (radius_le he i) (mul_le_mul_of_nonneg_right he hb)

private theorem weight_mul (b C E : ℝ) (i : ℕ) :
    weight b (C * E) i = C * weight b E i := by
  rw [weight,weight,radius_mul,mul_add,mul_assoc]

private theorem weight_antitone (b : ℝ) {E : ℝ} (he : 0 ≤ E) {i j : ℕ} (h : j ≤ i) :
    weight b E i ≤ weight b E j :=
  add_le_add (radius_antitone he h) le_rfl

private theorem weight_next {b E : ℝ} (hb : 0 ≤ b) (he : 0 ≤ E) (i : ℕ) :
    weight b E i ≤ weight b (2*E) (i+1) :=
  add_le_add (radius_next he i) (mul_le_mul_of_nonneg_right (by linarith) hb)

private theorem weight_average {b : ℝ} (hb : 0 ≤ b) (E : ℝ) (hE : 0 ≤ E) (i : ℕ) :
    (∑ j : Fin (i+1), weight b E j.val) / ((i : ℝ)+1) ≤ 2 * weight b E i := by
  have hp : (i:ℝ)+1 ≠ 0 := by positivity
  unfold weight
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_add_one, add_div, mul_div_cancel_left₀ _ hp]
  linarith [radius_average E hE i, mul_nonneg hE hb]

private theorem fit {b a E : ℝ} (ha : a ≤ 1) (hb : 0 ≤ b) (hab : a ≤ b)
    (he : 1 ≤ E) (i : ℕ) : a ≤ min 1 (weight b E i) :=
  le_min ha ((hab.trans (le_mul_of_one_le_left hb he)).trans
    (le_add_of_nonneg_left (radius_nonneg (zero_le_one.trans he) i)))

variable (D : Machine net)

private def slack (u w : List Bool) := max (D.eta u.length) (D.eta w.length)

private theorem slack_nonneg (u w : List Bool) : 0 ≤ slack D u w :=
  (D.eta_pos _).le.trans (le_max_left _ _)

private theorem reached (w : List Bool) (t : ℕ) :
    ∃ r, D.run w t = some r := by
  cases t with
  | zero => exact ⟨_,rfl⟩
  | succ t =>
    obtain ⟨r,_,hr,_⟩ := D.exists_hidden w t
    exact ⟨_,hr⟩

private def atRow (w : List Bool) (t : ℕ) := Classical.choose (reached D w t)

private theorem state_eq (w : List Bool) (t : ℕ) :
    D.run w t = some (atRow D w t) := Classical.choose_spec (reached D w t)

private def prepared (w : List Bool) (t : ℕ) :=
  ((D.dec.event w t).prepare (atRow D w t).hidden).getD 0

private def z (w : List Bool) (t : ℕ) := (atRow D w (t+1)).hidden.getD 0

private def layer (w : List Bool) (t k : ℕ) (hk : k ≤ L) :=
  exactPrefix net D.dec.bias D.dec.eps (atRow D w t).cache (realVector (prepared D w t)) k hk

private theorem step_ok (w : List Bool) (t : ℕ) :
    step (D.dec.radius t) D.dec.bias D.dec.eps D.dec.pe (D.Q w.length (t+1)) 0 w.length D.dec.dmax
      (atRow D w t) (D.dec.event w t) = some (atRow D w (t+1)) := by
  have h := state_eq D w (t+1)
  rwa [Machine.run, state_eq, Option.bind_some] at h

private theorem prep_ok (w : List Bool) (t : ℕ) :
    (D.dec.event w t).prepare (atRow D w t).hidden = some (prepared D w t) := by
  have h := step_ok D w t
  unfold prepared
  cases e : (D.dec.event w t).prepare (atRow D w t).hidden with
  | some x => rfl
  | none => simp [step,e] at h

private theorem raw (no : D.dec.pe = false) {w : List Bool} {i : ℕ} {a : Fin 4}
    (h : tokens w i = some a) : prepared D w i = D.dec.embedding a := by
  simp [prepared, Decoder.event, standardMode, Decoder.model, h, numericInput,
    Input.prepare, Decoder.offset, no]

private theorem feedback (no : D.dec.pe = false) (w : List Bool) {i : ℕ}
    (hi : w.length+1 ≤ i) : prepared D w (i+1) = z D w i := by
  have hi' : w.length+2 ≤ i+1 := by omega
  have h := prep_ok D w (i+1)
  have e : (atRow D w (i+1)).hidden = some (prepared D w (i+1)) := by
    simpa [Decoder.event,standardMode,Decoder.model,tokens_feedback w hi',numericInput,
      Input.prepare,Decoder.offset,no] using h
  rw [z,e,Option.getD_some]

private theorem read_eq (w : List Bool) (s : ℕ) :
    D.read w s = z D w (w.length+1+s) D.dec.port := by
  rw [Machine.read,Machine.obs,show w.length+2+s=w.length+1+s+1 by omega,
    state_eq,Option.bind_some]
  rfl

private theorem positive_depth (no : D.dec.pe = false) {deadline : Option (ℕ → ℕ)}
    (h : D.Recognizes deadline) : 0 < L := by
  by_contra zero
  obtain rfl : L = 0 := by omega
  have idrow (w : List Bool) (i : ℕ) : z D w i = prepared D w i := by
    have hr := step_ok D w i
    rw [step_eq_reference _ _ _ _ _ _ _ _ _ _ (D.grid (state_eq D w i))] at hr
    simp only [referenceStep, prep_ok, bind, Option.bind_some, pure, Option.some.injEq] at hr
    unfold z
    rw [← hr]
    rfl
  have same (w : List Bool) (s : ℕ) : D.read w s = D.dec.embedding 3 D.dec.port := by
    induction s with
    | zero => rw [read_eq, Nat.add_zero, idrow, raw D no (tokens_eos w)]
    | succ s ih =>
      rw [read_eq, Nat.add_succ, idrow, feedback D no w (Nat.le_add_right _ _), ← read_eq, ih]
  obtain ⟨s,seen,hit⟩ := h.yes [true] ⟨[],rfl⟩
  have lo := h.no [false] (by simp [FIRST]) s seen
  rw [same] at hit lo
  exact (not_le_of_gt h.gap) (hit.trans lo)

variable [NeZero d]

private theorem data (v : D.dec.Valid) (no : D.dec.pe = false) (pos : 0 < L)
    (w : List Bool) (i : ℕ) :
    dist (realVector (z D w i)) (layer D w i L le_rfl) ≤ D.error w.length (i+1) ∧
    ∀ j h, let H := (net j).heads h
           let x := WithLp.ofLp (layer D w i j.val j.isLt.le)
           let entry := (atRow D w (i+1)).cache j h (Fin.last i)
           dist (realVector entry.key) (affineProjection H.WK H.bK x) ≤ D.error w.length (i+1) ∧
           dist (realVector entry.value) (affineProjection H.WV H.bV x) ≤ D.error w.length (i+1) := by
  obtain ⟨prev,x,u,hp,hx,hu,hout,hkv⟩ := D.local_update v pos (state_eq D w (i+1))
  have eq := Option.some.inj (hp.symm.trans (state_eq D w i))
  subst prev
  have ex := Option.some.inj (hx.symm.trans (prep_ok D w i))
  subst x
  simp only [no, Bool.false_eq_true, if_false] at hout hkv
  rw [z,hu,Option.getD_some]
  exact ⟨hout,fun j h => (hkv j h).2⟩

private theorem bound (v : D.dec.Valid) (no : D.dec.pe = false) (pos : 0 < L) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ (j : Fin L) (w : List Bool) (i : ℕ),
      Bounded (WithLp.ofLp (layer D w i j.val j.isLt.le)) R := by
  obtain ⟨R,hR,h⟩ := finite_upper (fun j : Fin L => (D.dec.radius 0 j : ℝ))
  refine ⟨R,hR,?_⟩
  intro j w i l
  have a := D.dec.exact_radius v w i (atRow D w i) _ (D.ranges v pos (state_eq D w i))
    (prep_ok D w i) j
  have eq : D.dec.radius i = D.dec.radius 0 := by simp [Decoder.radius,no]
  rw [eq] at a
  rw [← Real.norm_eq_abs]
  exact (PiLp.norm_apply_le (layer D w i j.val j.isLt.le) l).trans (a.trans (h j))

private abbrev Past (H : HeadWeights d) (t : ℕ) :=
  Fin t → I10.KV H.qkDim H.valueDim

private def keys (H : HeadWeights d) {t : ℕ} (p : Past H t) (x : Z d) :
    Fin (t+1) → Z H.qkDim :=
  Fin.snoc (fun i => realVector (p i).key) (affineProjection H.WK H.bK (WithLp.ofLp x))

private def vals (H : HeadWeights d) {t : ℕ} (p : Past H t) (x : Z d) :
    Fin (t+1) → Z H.valueDim :=
  Fin.snoc (fun i => realVector (p i).value) (affineProjection H.WV H.bV (WithLp.ofLp x))

private def query (H : HeadWeights d) (x : Z d) :=
  affineProjection H.WQ H.bQ (WithLp.ofLp x)

/-- Scalar projection of a real head, permitting unequal key and value widths.
Repeating one value coordinate does not change any of the attention scores. -/
private def lane (H : HeadWeights d) {t : ℕ} (p : Past H t) (x : Z d) (l : Fin H.valueDim)
    (i : Fin (t+1)) : Coconut.KV H.qkDim :=
  ⟨WithLp.ofLp (keys H p x i), fun _ => vals H p x i l⟩

omit [NeZero d] in
private theorem lane_eq (H : HeadWeights d) {t : ℕ} (p : Past H t) (x : Z d)
    (l : Fin H.valueDim) (a : Fin H.qkDim) :
    exactProjectedHead H p x l =
      cacheRead (WithLp.ofLp (query H x)) (lane H p x l) a := by
  have eq : headScores H.scale (query H x) (keys H p x) =
      fun i => Coconut.score (WithLp.ofLp (query H x)) (lane H p x l i).key := by
    funext i
    change (1 / Real.sqrt (H.qkDim : ℝ)) * ⟪query H x, keys H p x i⟫_ℝ =
      (∑ j, query H x j * keys H p x i j) / _
    simp [PiLp.inner_apply, div_eq_mul_inv, mul_comm]
  change mixture (PldrLlm.softmax (headScores H.scale (query H x) (keys H p x)))
    (vals H p x) l = _
  rw [eq]
  simp [mixture, cacheRead, lane, PldrLlm.softmax, Coconut.softmax, Coconut.partition]

private theorem born (v : D.dec.Valid) (no : D.dec.pe = false) (pos : 0 < L)
    (w : List Bool) (j : Fin L) (h : Fin (net j).headCount) (t : ℕ) (i : Fin (t+1)) :
    let H := (net j).heads h
    let p := (atRow D w t).cache j h
    let x := fun r => layer D w r j.val j.isLt.le
    dist (keys H p (x t) i) (affineProjection H.WK H.bK (WithLp.ofLp (x i))) ≤ D.eta w.length ∧
    dist (vals H p (x t) i) (affineProjection H.WV H.bV (WithLp.ofLp (x i))) ≤ D.eta w.length := by
  dsimp only
  refine Fin.lastCases ?_ (fun k => ?_) i
  · simp only [keys, vals, Fin.snoc_last, Fin.val_last, dist_self]
    exact ⟨(D.eta_pos _).le,(D.eta_pos _).le⟩
  · have ea : (atRow D w t).cache j h k =
        (atRow D w (k.val+1)).cache j h (Fin.last k.val) :=
      (D.persists k.isLt (state_eq D w (k.val+1)) (state_eq D w t) j h (Fin.last k.val)).1
    simp only [keys,vals,Fin.snoc_castSucc,ea]
    have old := (data D v no pos w k).2 j h
    exact ⟨old.1.trans (D.error_le _ _ (Nat.succ_pos _)),old.2.trans (D.error_le _ _ (Nat.succ_pos _))⟩

private def atLayer (j : Fin L) (w : List Bool) (i : ℕ) := layer D w i j.val j.isLt.le

private def response (j : Fin L) (h : Fin (net j).headCount) (w : List Bool) (i : ℕ) :=
  exactProjectedHead ((net j).heads h) ((atRow D w i).cache j h) (atLayer D j w i)

private def close (b : ℝ) (x y : ℕ → Z d) (t : ℕ) (E : ℝ) :=
  ∀ i ≤ t, Near (WithLp.ofLp (x i)) (WithLp.ofLp (y i)) (weight b E i)

private theorem head_stability (v : D.dec.Valid) (no : D.dec.pe = false) (pos : 0 < L)
    {R : ℝ} (hR : 1 ≤ R) (j : Fin L) (h : Fin (net j).headCount)
    (bnd : ∀ w i, Bounded (WithLp.ofLp (atLayer D j w i)) R) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (u w : List Bool) (t : ℕ) (E : ℝ), 1 ≤ E →
      close (slack D u w) (atLayer D j u) (atLayer D j w) t E →
      Near (WithLp.ofLp (response D j h u t)) (WithLp.ofLp (response D j h w t))
        (C * weight (slack D u w) E t) := by
  let H := (net j).heads h
  obtain ⟨Q,hQ,q⟩ := projection H.WQ H.bQ hR
  obtain ⟨K,hK,k⟩ := projection H.WK H.bK hR
  obtain ⟨V,hV,val⟩ := projection H.WV H.bV hR
  let M := Q + K + V
  have hM : 1 ≤ M := by dsimp [M]; linarith
  have mq : Q ≤ M := by dsimp [M]; linarith
  have mk : K ≤ M := by dsimp [M]; linarith
  have mv : V ≤ M := by dsimp [M]; linarith
  obtain ⟨C,hC,read⟩ := cacheRead_estimate (d := H.qkDim) hM
  refine ⟨C * (2*M), one_le_mul_of_one_le_of_one_le hC (by linarith), ?_⟩
  intro u w t E he near l
  let x := atLayer D j u
  let y := atLayer D j w
  let p := (atRow D u t).cache j h
  let r := (atRow D w t).cache j h
  have he0 : 0 ≤ E := by linarith
  have fu := fit (D.eta_le u.length) (slack_nonneg D u w) (le_max_left _ _) he
  have fw := fit (D.eta_le w.length) (slack_nonneg D u w) (le_max_right _ _) he
  have hz := weight_nonneg (slack_nonneg D u w) he0 t
  have qe (a : Z d) : Near (WithLp.ofLp (query H a))
      (qmul H.WQ (WithLp.ofLp a) + fun i => (H.bQ i : ℝ)) (min 1 (weight (slack D u w) E t)) := by
    intro i
    change |query H a i - query H a i| ≤ _
    rw [sub_self,abs_zero]
    exact le_min zero_le_one hz
  obtain ⟨qx,qy,qd⟩ := q _ _ _ _ _ (bnd u t) (bnd w t) (near t le_rfl)
    (qe (x t)) (qe (y t)) hz
  have key (i : Fin (t+1)) := k _ _ (WithLp.ofLp (keys H p (x t) i))
    (WithLp.ofLp (keys H r (y t) i)) _ (bnd u i) (bnd w i)
    (near i (Nat.le_of_lt_succ i.isLt))
    ((from_dist (born D v no pos u j h t i).1).mono (fu i))
    ((from_dist (born D v no pos w j h t i).1).mono (fw i)) (weight_nonneg (slack_nonneg D u w) he0 i)
  have value (i : Fin (t+1)) := val _ _ (WithLp.ofLp (vals H p (x t) i))
    (WithLp.ofLp (vals H r (y t) i)) _ (bnd u i) (bnd w i)
    (near i (Nat.le_of_lt_succ i.isLt))
    ((from_dist (born D v no pos u j h t i).2).mono (fu i))
    ((from_dist (born D v no pos w j h t i).2).mono (fw i)) (weight_nonneg (slack_nonneg D u w) he0 i)
  let a : Fin H.qkDim := ⟨0,v.widths j h⟩
  have hb := read t (WithLp.ofLp (query H (x t))) (WithLp.ofLp (query H (y t)))
    (lane H p (x t) l) (lane H r (y t) l) (fun i => M * weight (slack D u w) E i.val)
    (fun m => (qx m).trans mq) (fun m => (qy m).trans mq)
    (fun i m => ((key i).1 m).trans mk) (fun i m => ((key i).2.1 m).trans mk)
    (fun i _ => ((value i).2.1 l).trans mv)
    (fun i m => (qd m).trans (mul_le_mul mq (weight_antitone (slack D u w) he0 (Nat.le_of_lt_succ i.isLt))
      (weight_nonneg (slack_nonneg D u w) he0 _) (by linarith)))
    (fun i m => ((key i).2.2 m).trans (mul_le_mul_of_nonneg_right mk (weight_nonneg (slack_nonneg D u w) he0 _)))
    (fun i _ => ((value i).2.2 l).trans (mul_le_mul_of_nonneg_right mv (weight_nonneg (slack_nonneg D u w) he0 _))) a
  change |exactProjectedHead H p (x t) l - exactProjectedHead H r (y t) l| ≤ _
  rw [lane_eq H p (x t) l a,lane_eq H r (y t) l a]
  rw [← Finset.mul_sum, mul_div_assoc] at hb
  have avg := mul_le_mul_of_nonneg_left (weight_average (slack_nonneg D u w) E he0 t) (show 0 ≤ M by linarith)
  exact hb.trans ((mul_le_mul_of_nonneg_left avg (show 0 ≤ C by linarith)).trans_eq (by ring))

private theorem tail_stability (W : LayerWeights d) (b : LayerBiases W)
    (ε : ℚ) (he : 0 < ε) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (x y : Z d) (u v : Fin (∑ j, W.valueDims j) → ℝ)
      (E : ℝ), 0 ≤ E → Near (WithLp.ofLp x) (WithLp.ofLp y) E → Near u v E →
      Near (WithLp.ofLp (exactLayerTail W b ε (x + affineProjection W.WO b.bO u)))
        (WithLp.ofLp (exactLayerTail W b ε (y + affineProjection W.WO b.bO v))) (C * E) := by
  obtain ⟨B,hB,proj⟩ := qmul_estimate W.WO
  let T : ℝ := twoNormGain ε (matrixBound W.W1) (matrixBound W.W2)
  let U := max 1 T
  have hU : 1 ≤ U := le_max_left _ _
  refine ⟨max 1 (U * (Real.sqrt d * (1+B))),le_max_left _ _,?_⟩
  intro x y u v E hE hx hu
  let a := x + affineProjection W.WO b.bO u
  let c := y + affineProjection W.WO b.bO v
  have ab : Near (WithLp.ofLp a) (WithLp.ofLp c) ((1+B)*E) := by
    intro j
    change |x j + (qmul W.WO u j + (b.bO j : ℝ)) -
      (y j + (qmul W.WO v j + (b.bO j : ℝ)))| ≤ _
    rw [add_sub_add_comm, add_sub_add_right_eq_sub, add_mul, one_mul]
    exact (abs_add_le _ _).trans (add_le_add (hx j) (proj u v E hE hu j))
  apply from_dist
  calc
    _ ≤ T * dist a c := exactLayerTail_dist_le W b ε he a c
    _ ≤ U * (Real.sqrt d * ((1+B)*E)) :=
      mul_le_mul (le_max_right _ _) (to_dist (by positivity) ab) dist_nonneg (by linarith)
    _ = U * (Real.sqrt d * (1+B)) * E := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hE

private def afterLayer (j : Fin L) (w : List Bool) (i : ℕ) :=
  layer D w i (j.val+1) j.isLt

private theorem layer_stability (v : D.dec.Valid) (no : D.dec.pe = false) (pos : 0 < L) (j : Fin L) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (u w : List Bool) (t : ℕ) (E : ℝ), 1 ≤ E →
      close (slack D u w) (atLayer D j u) (atLayer D j w) t E →
      close (slack D u w) (afterLayer D j u) (afterLayer D j w) t (C*E) := by
  obtain ⟨R,hR,bnd⟩ := bound D v no pos
  choose c _hc heads using fun h => head_stability D v no pos hR j h (bnd j)
  obtain ⟨B,hB,big⟩ := finite_upper c
  obtain ⟨T,hT,tail⟩ := tail_stability (net j) (D.dec.bias j) D.dec.eps v.pos
  refine ⟨T*B,one_le_mul_of_one_le_of_one_le hT hB,?_⟩
  intro u w t E hE near i hi
  let mix (s : List Bool) := concatHeads (net j).valueDims
    (fun h => WithLp.ofLp (response D j h s i))
  have hz := weight_nonneg (slack_nonneg D u w) (zero_le_one.trans hE) i
  have m : Near (mix u) (mix w) (B * weight (slack D u w) E i) := by
    intro l
    let a := (finSigmaFinEquiv (n := (net j).valueDims)).symm l
    exact (heads a.1 u w i E hE (fun k hk => near k (hk.trans hi)) a.2).trans
      (mul_le_mul_of_nonneg_right (big a.1) hz)
  rw [weight_mul, mul_assoc]
  exact tail (atLayer D j u i) (atLayer D j w i) (mix u) (mix w) (B * weight (slack D u w) E i)
    (mul_nonneg (zero_le_one.trans hB) hz)
    ((near i hi).mono (le_mul_of_one_le_left hz hB)) m

private def entry (w : List Bool) (i : ℕ) := realVector (prepared D w i)

private theorem prefix_stability (v : D.dec.Valid) (no : D.dec.pe = false) (pos : 0 < L)
    (k : ℕ) (hk : k ≤ L) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (u w : List Bool) (t : ℕ) (E : ℝ), 1 ≤ E →
      close (slack D u w) (entry D u) (entry D w) t E →
      close (slack D u w) (fun i => layer D u i k hk) (fun i => layer D w i k hk) t (C*E) := by
  induction k with
  | zero =>
    refine ⟨1, le_rfl, ?_⟩
    intro u w t E _ near
    rw [one_mul]
    exact near
  | succ k ih =>
    obtain ⟨A,hA,prev⟩ := ih (Nat.le_of_succ_le hk)
    obtain ⟨B,hB,next⟩ := layer_stability D v no pos ⟨k,hk⟩
    refine ⟨B*A,one_le_mul_of_one_le_of_one_le hB hA,?_⟩
    intro u w t E hE near
    rw [mul_assoc]
    exact next u w t (A*E) (one_le_mul_of_one_le_of_one_le hA hE) (prev u w t E hE near)

private theorem stored_step (v : D.dec.Valid) (no : D.dec.pe = false) (pos : 0 < L) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ (u w : List Bool) (t : ℕ) (E : ℝ), 1 ≤ E →
      close (slack D u w) (entry D u) (entry D w) t E →
      Near (WithLp.ofLp (realVector (z D u t))) (WithLp.ofLp (realVector (z D w t)))
        (weight (slack D u w) (A * E) t) := by
  obtain ⟨C,hC,pref⟩ := prefix_stability D v no pos L le_rfl
  refine ⟨C+2,by linarith,?_⟩
  intro u w t E hE near l
  have fu := fit (D.eta_le u.length) (slack_nonneg D u w) (le_max_left _ _) hE t
  have fw := fit (D.eta_le w.length) (slack_nonneg D u w) (le_max_right _ _) hE t
  have eu := (from_dist (data D v no pos u t).1 l).trans
    ((D.error_le _ _ (Nat.succ_pos _)).trans (fu.trans (min_le_right _ _)))
  have ew := (from_dist (data D v no pos w t).1 l).trans
    ((D.error_le _ _ (Nat.succ_pos _)).trans (fw.trans (min_le_right _ _)))
  have h := triangle_error eu ew (pref u w t E hE near t le_rfl l)
  rw [weight_mul] at h
  rw [weight_mul, add_mul]
  exact h

omit [NeZero d] in
private theorem same_prompt (no : D.dec.pe = false) (u : List Bool) (i : ℕ)
    (hi : i ≤ u.length+1+1) (h : i ≠ 1) :
    prepared D (true::u) i = prepared D (false::u) i := by
  have a : ∃ r, tokens (true::u) i = some r ∧ tokens (false::u) i = some r := by
    cases i with
    | zero => exact ⟨0,rfl,rfl⟩
    | succ i =>
      cases i with
      | zero => contradiction
      | succ j =>
        by_cases hj : j < u.length
        · refine ⟨if u[j] then 2 else 1, ?_⟩
          simp [tokens,hj]
        · obtain rfl : j = u.length := by omega
          exact ⟨3,tokens_eos _,tokens_eos _⟩
  obtain ⟨r,h₁,h₂⟩ := a
  exact (raw D no h₁).trans (raw D no h₂).symm

/-- Uniform separation on the stored port. Suffix and observation time
are quantified after all model-dependent constants. -/
theorem stored_separation (v : D.dec.Valid) (pos : 0 < L) :
    ∃ A C : ℝ, 1 ≤ A ∧ 0 < C ∧ ∀ (u : List Bool) (s : ℕ),
      |(D.read (true::u) s : ℝ) - (D.read (false::u) s : ℝ)| ≤
        C * A^s * (1 / Real.sqrt (((u.length+1 : ℕ) : ℝ) + 2) + D.eta (u.length+1)) := by
  have no := D.nope
  obtain ⟨R,hR,bnd⟩ := bound D v no pos
  obtain ⟨A,hA,hlayer⟩ := stored_step D v no pos
  have hF : 1 ≤ 2 * A := by linarith
  have hR0 : 0 < R := by linarith
  have hA0 : 0 < A := by linarith
  let E := fun s : ℕ => 4 * R * (2 * A)^s
  have hE (s : ℕ) : 1 ≤ E s :=
    one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ hF)
  refine ⟨2 * A, A * (4 * R), hF, by positivity, ?_⟩
  intro u s
  let X := true :: u
  let Y := false :: u
  let m := u.length+1+1
  have one (t : ℕ) := hlayer X Y (m+t) (E t) (hE t)
  have pref (t : ℕ) : close (slack D X Y) (entry D X) (entry D Y) (m+t) (E t) := by
    induction t with
    | zero =>
      intro i hi
      by_cases h : i = 1
      · subst i
        have hs : Real.sqrt ((1 : ℝ)+1) ≤ 2 := Real.sqrt_le_iff.mpr (by norm_num)
        intro l
        have ht := (abs_sub _ _).trans
          (add_le_add (bnd ⟨0,pos⟩ X 1 l) (bnd ⟨0,pos⟩ Y 1 l))
        refine ht.trans (le_trans ?_ (le_add_of_nonneg_right (mul_nonneg
          (zero_le_one.trans (hE 0)) (slack_nonneg D X Y))))
        simp only [radius, Nat.cast_one, E, pow_zero, mul_one]
        exact (le_div_iff₀ (by positivity)).mpr (by nlinarith)
      unfold entry X Y
      rw [same_prompt D no u i hi h]
      intro l
      rw [sub_self, abs_zero]
      exact weight_nonneg (slack_nonneg D X Y) (by linarith [hE 0]) _
    | succ t ih =>
      intro i hi
      have hstep : E (t+1) = 2 * (A * E t) := by dsimp [E]; rw [pow_succ]; ring
      by_cases old : i ≤ m+t
      · apply (ih i old).mono
        apply weight_le (slack_nonneg D X Y)
        rw [hstep]
        nlinarith [hE t]
      have heq : i = m+t+1 := by omega
      subst i
      unfold entry
      rw [feedback D no X (Nat.le_add_right m t),feedback D no Y (Nat.le_add_right m t),hstep]
      exact (one t ih).mono (weight_next (slack_nonneg D X Y) (mul_nonneg hA0.le (by linarith [hE t])) _)
  rw [read_eq,read_eq]
  have result := one s (pref s) D.dec.port
  refine result.trans ?_
  rw [show A * E s = A * (4*R) * (2*A)^s by dsimp [E]; ring]
  have hb : slack D X Y = D.eta (u.length+1) := by simp [slack,X,Y]
  rw [weight, hb, mul_add]
  apply add_le_add _ le_rfl
  rw [radius, ← mul_div_assoc, mul_one]
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  apply Real.sqrt_le_sqrt
  dsimp [m]
  push_cast
  linarith

end

noncomputable section
variable (D : Machine net)

/-- Avoid changing the exponent of the causal average. A single fixed
integer power suffices to reduce both sources of error to the old barrier. -/
theorem eta_power :
    ∃ l : ℕ, 1 ≤ l ∧ ∀ n : ℕ, D.eta n ^ l ≤ 1 / Real.sqrt ((n:ℝ)+2) := by
  have hb := D.positive
  obtain ⟨l,hl⟩ := exists_nat_gt (1 / D.β)
  have hl' : 1 ≤ l := by
    have : (0:ℝ) < l := lt_trans (by positivity) hl
    exact (show 0 < l by exact_mod_cast this)
  have hb' := ((div_lt_iff₀ hb).mp hl).le
  refine ⟨l,hl',?_⟩
  intro n
  have hN : 1 ≤ (n:ℝ)+2 := by linarith [Nat.cast_nonneg (α:=ℝ) n]
  have hN0 := zero_lt_one.trans_le hN
  have hq : D.β * Real.log ((n:ℝ)+2) ≤ (D.floorBits n:ℝ) * Real.log 2 :=
    (div_le_iff₀ (Real.log_pos (by norm_num : (1:ℝ)<2))).mp (Nat.le_ceil _)
  have hlog : Real.log ((n:ℝ)+2) ≤ Real.log (((2:ℝ)^D.floorBits n)^l) := by
    rw [Real.log_pow,Real.log_pow]
    calc
      _ ≤ ((l:ℝ) * D.β) * Real.log ((n:ℝ)+2) :=
        le_mul_of_one_le_left (Real.log_nonneg hN) hb'
      _ = (l:ℝ) * (D.β * Real.log ((n:ℝ)+2)) := mul_assoc _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left hq (Nat.cast_nonneg _)
  have hpow := Real.exp_le_exp.mpr hlog
  rw [Real.exp_log hN0,Real.exp_log (by positivity)] at hpow
  rw [Machine.eta, one_div_pow]
  apply one_div_le_one_div_of_le (Real.sqrt_pos.mpr hN0)
  exact (Real.sqrt_le_iff.mpr ⟨hN0.le,by nlinarith⟩).trans hpow

private theorem shrink {n l : ℕ} (hl : 1 ≤ l)
    (hq : D.eta n ^ l ≤ 1 / Real.sqrt ((n:ℝ)+2)) :
    (max (1 / Real.sqrt ((n:ℝ)+2)) (D.eta n))^l ≤ 1 / Real.sqrt ((n:ℝ)+2) := by
  have h : 1 / Real.sqrt ((n:ℝ)+2) ≤ 1 :=
    div_le_self zero_le_one (Real.one_le_sqrt.mpr (by linarith [Nat.cast_nonneg (α:=ℝ) n]))
  rcases le_total (1 / Real.sqrt ((n:ℝ)+2)) (D.eta n) with a|a
  · rw [max_eq_right a]
    exact hq
  · rw [max_eq_left a]
    exact pow_le_of_le_one (by positivity) h (by omega)

private theorem gap_barrier {A C gap : ℝ} (hA : 1 ≤ A) (hC : 0 < C) (hg : 0 < gap) :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n s : ℕ, n₀ ≤ n →
      gap ≤ C * A^s * (1 / Real.sqrt ((n:ℝ)+2) + D.eta n) →
      c * Real.log ((n:ℝ)+2) ≤ (s : ℝ) := by
  obtain ⟨l,hl,small⟩ := eta_power D
  obtain ⟨c,hc,n₀,barrier⟩ := log_barrier (show 1 ≤ A^l from one_le_pow₀ hA)
    (pow_pos (show 0 < 2*C by positivity) l) (pow_pos hg l)
  refine ⟨c,hc,n₀,?_⟩
  intro n s hn h
  apply barrier n s hn
  let M := max (1 / Real.sqrt ((n:ℝ)+2)) (D.eta n)
  have hM : 1 / Real.sqrt ((n:ℝ)+2) + D.eta n ≤ 2*M := by
    rw [two_mul]
    exact add_le_add (le_max_left _ _) (le_max_right _ _)
  have hA0 := zero_lt_one.trans_le hA
  have h' : gap ≤ (2*C) * A^s * M :=
    h.trans ((mul_le_mul_of_nonneg_left hM (by positivity : 0 ≤ C * A^s)).trans_eq (by ring))
  calc
    gap^l ≤ ((2*C)*A^s*M)^l := pow_le_pow_left₀ hg.le h' l
    _ = (2*C)^l * (A^l)^s * M^l := by
      rw [mul_pow,mul_pow,← pow_mul,← pow_mul,Nat.mul_comm s l]
    _ ≤ (2*C)^l * (A^l)^s * (1/Real.sqrt ((n:ℝ)+2)) :=
      mul_le_mul_of_nonneg_left (shrink D hl (small n)) (by positivity)
    _ = _ := by rw [← mul_div_assoc,mul_one]

variable [NeZero d]

/-- The lower bound on p. 29 applies to any deadline, including none. There
is no premise about a successful run, radii, guard bits or layer errors. -/
theorem first_lower (v : D.dec.Valid) {deadline : Option (ℕ → ℕ)}
    (recog : D.Recognizes deadline) :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ u : List Bool, n₀ ≤ u.length + 1 →
      ∃ s : ℕ, Decoder.Seen deadline (u.length+1) s ∧ D.First (true::u) s ∧
        (∀ H, D.window (true::u) H = true ↔ s ≤ H) ∧
        c * Real.log (((u.length+1 : ℕ) : ℝ) + 2) ≤ (s : ℝ) := by
  obtain ⟨A,C,hA,hC,sep⟩ := stored_separation D v (positive_depth D D.nope recog)
  have gap : (0 : ℝ) < (D.dec.high : ℝ) - D.dec.low := sub_pos.mpr (Rat.cast_lt.mpr recog.gap)
  obtain ⟨c,hc,n₀,barrier⟩ := gap_barrier D hA hC gap
  refine ⟨c,hc,n₀,?_⟩
  intro u hu
  obtain ⟨r,hr,yes⟩ := recog.yes (true::u) ⟨u,rfl⟩
  obtain ⟨s,hs,hit⟩ := D.first_of_hit _ _ yes
  have seen : Decoder.Seen deadline (u.length+1) s := by
    cases deadline with
    | none => trivial
    | some _ => exact hs.trans hr
  have lo := recog.no (false::u) (by simp [FIRST]) s seen
  refine ⟨s,seen,hit,hit.windows,barrier _ _ hu (le_trans ?_ (sep u s))⟩
  exact (sub_le_sub (Rat.cast_le.mpr hit.1) (Rat.cast_le.mpr lo)).trans (le_abs_self _)

/-- Simulator interface for the machine testing the initial cell. The
positive report may be earlier than handoff + 1, but it must actually
be observed. The negative condition uses exactly the same deadline.
Time is counted in feedback steps from EOS. -/
structure ReportsByOne (deadline : Option (ℕ → ℕ)) (load : List Bool → ℕ) : Prop where
  gap : D.dec.low < D.dec.high
  yes : ∀ w, FIRST w → ∃ r ≤ load w + 1,
    Seen deadline w.length r ∧ D.dec.high ≤ D.read w r
  no : ∀ w, ¬ FIRST w → ∀ r, Seen deadline w.length r → D.read w r ≤ D.dec.low

variable {deadline : Option (ℕ → ℕ)} {load : List Bool → ℕ}

omit [NeZero d] in
theorem ReportsByOne.recognizes {D : Machine net} (rep : ReportsByOne D deadline load) :
    D.Recognizes deadline := by
  refine ⟨rep.gap, ?_, rep.no⟩
  intro w hw
  obtain ⟨s,_,hs⟩ := rep.yes w hw
  exact ⟨s,hs⟩

omit [NeZero d] in
theorem ReportsByOne.first_le {D : Machine net} (rep : ReportsByOne D deadline load)
    {w : List Bool} (hw : FIRST w) {s : ℕ} (hit : D.First w s) :
    s ≤ load w + 1 := by
  obtain ⟨r,hr,_,high⟩ := rep.yes w hw
  exact (hit.windows _).mp ((D.window_iff w _).mpr ⟨r,hr,high⟩)

/-- The lower bound holds on *each* sufficiently long positive input.
The witnessed first hit is the actual first threshold crossing, even
when the simulator's reporting rule only specifies an upper bound. -/
theorem loading_lower (v : D.dec.Valid) (rep : ReportsByOne D deadline load) :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ u : List Bool, n₀ ≤ u.length+1 →
      ∃ s, Seen deadline (u.length+1) s ∧ D.First (true::u) s ∧
        s ≤ load (true::u)+1 ∧
        c * Real.log (((u.length+1 : ℕ) : ℝ)+2) ≤ (load (true::u) : ℝ) := by
  obtain ⟨c,hc,k,lower⟩ := first_lower D v rep.recognizes
  obtain ⟨m,hm⟩ := exists_nat_ge (Real.exp (2/c))
  refine ⟨c/2, by positivity, max k m, ?_⟩
  intro u hu
  obtain ⟨hk,hm'⟩ := max_le_iff.mp hu
  obtain ⟨s,hs,hit,_,lb⟩ := lower u hk
  have le := rep.first_le ⟨u,rfl⟩ hit
  refine ⟨s,hs,hit,le,?_⟩
  have hme : (m:ℝ) ≤ ((u.length+1:ℕ):ℝ) := by exact_mod_cast hm'
  have hlog := Real.log_le_log (Real.exp_pos (2/c))
    (show Real.exp (2/c) ≤ ((u.length+1:ℕ):ℝ)+2 by linarith)
  rw [Real.log_exp, div_le_iff₀ hc] at hlog
  have htime : (s:ℝ) ≤ (load (true::u) : ℝ)+1 := by exact_mod_cast le
  linarith

/-- A length-by-length witness for the worst case. -/
theorem worst_case_loading (v : D.dec.Valid) (rep : ReportsByOne D deadline load) :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ w : List Bool,
      w.length = n ∧ FIRST w ∧ c * Real.log ((n:ℝ)+2) ≤ (load w : ℝ) := by
  obtain ⟨c,hc,k,lower⟩ := loading_lower D v rep
  refine ⟨c,hc,k+1,?_⟩
  intro n hn
  let u := List.replicate (n-1) false
  have eq : u.length + 1 = n := by simp only [u,List.length_replicate]; omega
  obtain ⟨_,_,_,_,lb⟩ := lower u (by omega)
  rw [eq] at lb
  exact ⟨true::u,eq,⟨u,rfl⟩,lb⟩

/-- A fixed handoff test on the actual full state after t processed
positions. It has no word or deadline argument. -/
abbrev Signal (net : Fin L → LayerWeights d) := (t : ℕ) → State net t → Prop

def ready (flag : Signal net) (w : List Bool) (k : ℕ) : Prop :=
  ∃ out, D.run w (w.length+2+k) = some out ∧ flag _ out

def handoff (flag : Signal net) (w : List Bool) (k : ℕ) : Prop :=
  ready D flag w k ∧ ∀ j < k, ¬ready D flag w j

/-- Only used when the flag is reached. The proof below supplies this
fact on all inputs on which the value is used. -/
def loadingTime (flag : Signal net) (w : List Bool) : ℕ := by
  classical
  exact if h : ∃ k, ready D flag w k then Nat.find h else 0

omit [NeZero d] in
theorem loadingTime_spec {flag : Signal net} {w : List Bool}
    (h : ∃ k, ready D flag w k) : handoff D flag w (loadingTime D flag w) := by
  classical
  rw [loadingTime,dif_pos h]
  exact ⟨Nat.find_spec h,fun _ hj => Nat.find_min h hj⟩

/-- State-level form for an implementation of the test of the initial
cell. There is no clock supplied to this theorem. Handoff is the first
flag in the stored trajectory. The acceptance report is made on that
trajectory, by the next transition, and inside the observation interval.
An earlier threshold crossing is allowed. -/
theorem handoff_loading (v : D.dec.Valid) (flag : Signal net)
    (gap : D.dec.low < D.dec.high)
    (delivers : ∀ w, FIRST w → ∃ k, ready D flag w k)
    (report : ∀ w, FIRST w → ∀ k, handoff D flag w k →
      ∃ r ≤ k+1, Seen deadline w.length r ∧
        ∃ y, D.obs w r = some y ∧ D.dec.high ≤ y D.dec.port)
    (negative : ∀ w, ¬ FIRST w → ∀ r, Seen deadline w.length r → D.read w r ≤ D.dec.low) :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ u : List Bool, n₀ ≤ u.length+1 →
      ∃ k s, handoff D flag (true::u) k ∧ Seen deadline (u.length+1) s ∧
        D.First (true::u) s ∧ s ≤ k+1 ∧
        c * Real.log (((u.length+1 : ℕ) : ℝ)+2) ≤ (k:ℝ) := by
  have actual (w) (hw : FIRST w) := loadingTime_spec D (delivers w hw)
  have rep : ReportsByOne D deadline (loadingTime D flag) := by
    refine ⟨gap,?_,negative⟩
    intro w hw
    obtain ⟨r,hr,seen,y,hy,hit⟩ := report w hw _ (actual w hw)
    refine ⟨r,hr,seen,?_⟩
    rw [Machine.read,hy,Option.getD_some]
    exact hit
  obtain ⟨c,hc,n₀,lower⟩ := loading_lower D v rep
  refine ⟨c,hc,n₀,?_⟩
  intro u hu
  obtain ⟨s,hs⟩ := lower u hu
  exact ⟨_,s,actual _ ⟨u,rfl⟩,hs⟩

end
end CoconutDecember.FirstBeta
