import PET7FirstEOS

/-!
# The supplementary FIRST precision on the J.5 row machine

147-page manuscript, pp. 30, 132–139, 143–147. The argument of `rowPrecision`
at exponent zero passes the prescribed number of bits unchanged. Neither
a tunable coefficient nor an observation horizon enters the state recursion.
The prefix argument follows PEJ6StandardOnlineTrajectory (b80d9d4d)
with a new local program at each position, and uses only one old state.
-/
namespace CoconutDecember.FirstLog
open I4 I10 J5 PldrLlm PEJ5KVOnline PEJ5KVRow PEJ5KVSavedError
open PEJ6OnlineTrajectoryError PEJ6QuadraticWindowGain PEJ6CertifiedPositionWindow
open PEJ6StandardOnlineTrajectory
open PET7FirstEOS (tokens FIRST)

set_option maxHeartbeats 1000000

def bits (n i : ℕ) := 12 + 2 * Nat.clog 2 (n + 2 + i)

theorem bits_pos (n i : ℕ) : 0 < bits n i := by unfold bits; omega

theorem precision (n i : ℕ) : rowPrecision (bits n i) 0 n i = bits n i := by
  simp [rowPrecision]

/-- The zeroth error is for the empty state. -/
noncomputable def err (n : ℕ) : ℕ → ℝ
  | 0 => 0
  | i+1 => (rowUnit (bits n (i+1)) : ℝ)

theorem unit_decay (n i : ℕ) :
    (rowUnit (bits n i) : ℝ) ≤ (1 / 4096 : ℝ) / ((n + 2 + i : ℕ) : ℝ)^2 := by
  let m := n + 2 + i
  have hm : (m : ℝ) ≤ (2:ℝ)^Nat.clog 2 m := by
    exact_mod_cast (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp
      (le_refl (Nat.clog 2 m))
  have hp : (0:ℝ) < m := by unfold m; positivity
  have hd : (4096 : ℝ) * (m : ℝ)^2 ≤ (2:ℝ)^(bits n i) := by
    rw [bits, pow_add, Nat.mul_comm 2, pow_mul]
    norm_num
    exact pow_le_pow_left₀ (by positivity) hm 2
  change (rowUnit _ : ℝ) ≤ (1 / 4096 : ℝ) / (m : ℝ)^2
  rw [rowUnit, Rat.cast_div, Rat.cast_one, Rat.cast_pow, Rat.cast_ofNat, div_div]
  exact one_div_le_one_div_of_le (by positivity) hd

theorem unit_bound (n i : ℕ) : (rowUnit (bits n i) : ℝ) ≤ 1/4096 := by
  apply (unit_decay n i).trans
  apply div_le_self (by norm_num)
  exact one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ n+2+i))

theorem err_nonneg (n t : ℕ) : 0 ≤ err n t := by
  cases t
  · exact le_rfl
  · rw [err, rowUnit]; positivity

/-- Fixed data. The only positional mode needed besides NoPE is base four. -/
structure Decoder {d L : ℕ} (net : Fin L → LayerWeights d) where
  embedding : Fin 4 → Fin d → ℚ
  bias : (j : Fin L) → LayerBiases (net j)
  eps : ℚ
  pe : Bool
  dmax : ℕ
  port : Fin d
  low : ℚ
  high : ℚ

variable {d L : ℕ} {net : Fin L → LayerWeights d}

namespace Decoder
variable (D : Decoder net)

structure Valid : Prop where
  pos : 0 < D.eps
  hidden : d ≤ D.dmax
  widths : ∀ j h, 0 < ((net j).heads h).qkDim
  keys : ∀ j h, ((net j).heads h).qkDim ≤ D.dmax
  values : ∀ j h, ((net j).heads h).valueDim ≤ D.dmax

/-- The two witnesses use equal positive head widths, zero output bias,
and the true maximum width. The lower bound needs only Valid. -/
structure Paper (ε : ℚ) (mode : Bool) : Prop where
  valid : D.Valid
  same : D.eps = ε
  encoding : D.pe = mode
  depth : 0 < L
  maximum : D.dmax = d
  active : ∀ j, 0 < (net j).headCount
  width : ∀ j h, ((net j).heads h).qkDim = ((net j).heads h).valueDim
  unbiased : ∀ j, (D.bias j).bO = 0

def model (w : List Bool) (t : ℕ) : StandardModel net 4 where
  embedding := D.embedding
  rows := tokens w
  bias := D.bias
  eps := D.eps
  a := bits w.length (t+1)
  k0 := 0
  len := w.length
  dmax := D.dmax

def radius (t : ℕ) : Fin L → ℚ :=
  if D.pe then standardRadius (D.model [] 0) 4 t else noPERadius D.embedding

def offset (w : List Bool) (t : ℕ) : ℚ :=
  if D.pe then standardOffset (D.model w t) 4 (by decide) t else 0

def event (w : List Bool) (t : ℕ) :=
  numericInput (standardMode (D.model w t) t) (D.offset w t)

/-- The position estimate and numerical calls see the same base precision.
The old birth grids are passed without recomputation. -/
def run (w : List Bool) : (t : ℕ) → Option (State net t)
  | 0 => some (empty net)
  | t+1 => (run w t).bind fun prev =>
    step (D.radius t) D.bias D.eps D.pe (bits w.length (t+1)) 0 w.length D.dmax
      prev (D.event w t)

theorem unstep {w : List Bool} {t : ℕ} {out : State net (t+1)}
    (hr : D.run w (t+1) = some out) :
    ∃ prev, D.run w t = some prev ∧
      step (D.radius t) D.bias D.eps D.pe (bits w.length (t+1)) 0 w.length D.dmax
        prev (D.event w t) = some out := by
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
    cases D.event w (t+1) with
    | raw x => exact ⟨_,_,rfl,rfl⟩
    | feedback c =>
      simp only [hz,Input.prepare,Option.map_some,bind,Option.bind_some]
      exact ⟨_,_,rfl,rfl⟩

def obs (w : List Bool) (s : ℕ) : Option (Fin d → ℚ) :=
  (D.run w (w.length+2+s)).bind State.hidden

def read (w : List Bool) (s : ℕ) : ℚ := ((D.obs w s).getD 0) D.port

theorem reads (w : List Bool) (s : ℕ) :
    ∃ z, D.obs w s = some z ∧ D.read w s = z D.port := by
  obtain ⟨out,z,h,hz⟩ := D.exists_hidden w (w.length+1+s)
  have ho : D.obs w s = some z := by
    rw [obs, show w.length+2+s = w.length+1+s+1 by omega, h, Option.bind_some, hz]
  exact ⟨z,ho,by rw [read,ho]; rfl⟩

def window (w : List Bool) (H : ℕ) : Bool :=
  (List.range (H+1)).any (fun s => decide (D.high ≤ D.read w s))

theorem window_iff (w : List Bool) (H : ℕ) :
    D.window w H = true ↔ ∃ s ≤ H, D.high ≤ D.read w s := by
  simp [window]

def First (w : List Bool) (s : ℕ) : Prop :=
  D.high ≤ D.read w s ∧ ∀ t < s, D.read w t < D.high

theorem First.windows {D : Decoder net} {w : List Bool} {s : ℕ}
    (h : D.First w s) (H : ℕ) : D.window w H = true ↔ s ≤ H := by
  rw [window_iff]
  refine ⟨?_,fun hs => ⟨s,hs,h.1⟩⟩
  rintro ⟨t,lt,b⟩
  exact (le_of_not_gt (fun e => (not_lt_of_ge b) (h.2 t e))).trans lt

def Seen (deadline : Option (ℕ → ℕ)) (n s : ℕ) : Prop :=
  match deadline with
  | none => True
  | some H => s ≤ H n

structure Recognizes (deadline : Option (ℕ → ℕ)) : Prop where
  gap : D.low < D.high
  yes : ∀ w, FIRST w → ∃ s, Seen deadline w.length s ∧ D.high ≤ D.read w s
  no : ∀ w, ¬ FIRST w → ∀ s, Seen deadline w.length s → D.read w s ≤ D.low

theorem first_of_hit (w : List Bool) (s : ℕ) (hit : D.high ≤ D.read w s) :
    ∃ t ≤ s, D.First w t := by
  have e : ∃ t, D.high ≤ D.read w t := ⟨s, hit⟩
  exact ⟨_, Nat.find_min' e hit, Nat.find_spec e,
    fun t ht => lt_of_not_ge (Nat.find_min e ht)⟩

theorem decision {H : ℕ → ℕ} (hr : D.Recognizes (some H)) (w : List Bool) :
    D.window w (H w.length) = true ↔ FIRST w := by
  rw [window_iff]
  refine ⟨?_,hr.yes w⟩
  rintro ⟨s,hs,h⟩
  by_contra no
  exact (not_le_of_gt hr.gap) (h.trans (hr.no w no s hs))

section Base
variable {vocab : ℕ} (model : StandardModel net vocab) (B : ℚ) (hB : 1 < B)

include hB in
private theorem standardBaseline_nonneg (j : Fin L) : 0 ≤ standardBaseline model B j := by
  unfold standardBaseline
  split
  · exact add_nonneg ((by positivity : (0 : ℚ) ≤ (d : ℚ) + 1).trans
      (normalizedRadius_le_noPERadius model.embedding j))
      (mul_nonneg (Nat.cast_nonneg _) (zero_le_one.trans hB.le))
  · unfold normalizedRadius
    positivity


include hB in
private theorem standardRadius_nonneg (i : Nat) (j : Fin L) :
    0 ≤ standardRadius model B i j := by
  unfold standardRadius windowRadius
  split
  · exact mul_nonneg (standardBaseline_nonneg model B hB j) (Nat.cast_nonneg _)
  · exact standardBaseline_nonneg model B hB j

include hB in
private theorem standardRadius_mono (j : Fin L) :
    Monotone fun i => standardRadius model B i j := by
  intro i k hik
  exact windowRadius_mono (standardBaseline model B) (standardBaseline_nonneg model B hB)
    (Nat.succ_le_succ hik) j

private def offsetModel : WindowModel net where
  bias := model.bias
  eps := model.eps
  baseline := standardBaseline model B
  a := model.a
  k0 := model.k0
  len := model.len
  dmax := model.dmax
  mode := standardMode model

private theorem standard_raw_norm_le (i : Nat) (j : Fin L) (hj : j.val = 0)
    (x : Fin d → ℚ) (hx : standardMode model i = .raw x) :
    ‖realVector x‖ ≤ (noPERadius model.embedding j : ℝ) := by
  cases h : model.rows i with
  | none => simp [standardMode, h] at hx
  | some tok =>
    have he : model.embedding tok = x := by simpa only [standardMode, h, Mode.raw.injEq] using hx
    subst x
    exact rawNorm_le_noPERadius model.embedding j hj tok

private theorem normalizedRadius_le_base (j : Fin L) :
    (normalizedRadius d : ℝ) ≤ (noPERadius model.embedding j : ℝ) := by
  exact Rat.cast_le.mpr (normalizedRadius_le_noPERadius model.embedding j)

private theorem standardOffset_abs_le (i : Nat) :
    |(standardOffset model B hB i : ℝ)| ≤ (i : ℝ) * (B : ℝ) := by
  have hi : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  unfold standardOffset certifiedWindow_offset
  simp only [Rat.cast_neg, Rat.cast_mul, Rat.cast_natCast, abs_neg, abs_mul,
    abs_of_nonneg hi]
  exact mul_le_mul_of_nonneg_left
    (certifiedLog_abs_le_base B hB _ (certifiedWindow_log_returns (offsetModel model B) B hB (i+1) i))
    (Nat.cast_nonneg i)

include hB in
private theorem standard_firstRadius_majorizes (i : Nat) (j : Fin L) (hj : j.val = 0) :
    (noPERadius model.embedding j : ℝ) + Real.sqrt d * ((i : ℝ) * (B : ℝ)) ≤
      (standardRadius model B i j : ℝ) := by
  let A : ℝ := noPERadius model.embedding j
  let D : ℝ := (d : ℝ) * (B : ℝ)
  have hB0 : (0 : ℝ) ≤ (B : ℝ) := by exact_mod_cast zero_le_one.trans hB.le
  have hnormalized : 0 ≤ (normalizedRadius d : ℝ) := by unfold normalizedRadius; positivity
  have hA : 0 ≤ A := hnormalized.trans (normalizedRadius_le_base model j)
  have hD : 0 ≤ D := mul_nonneg (Nat.cast_nonneg _) hB0
  have hi : (0 : ℝ) ≤ i := Nat.cast_nonneg _
  have h1 : (1 : ℝ) ≤ (i : ℝ)+2 := by linarith
  have h2 : (i : ℝ) ≤ (i : ℝ)+2 := by linarith
  calc
    _ ≤ A + (d : ℝ) * ((i : ℝ) * (B : ℝ)) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_right (sqrt_dim_le d) (mul_nonneg hi hB0))
    _ = A * 1 + D * i := by dsimp [D]; ring
    _ ≤ A * ((i : ℝ)+2) + D * ((i : ℝ)+2) :=
      add_le_add (mul_le_mul_of_nonneg_left h1 hA) (mul_le_mul_of_nonneg_left h2 hD)
    _ = (standardRadius model B i j : ℝ) := by
      simp only [standardRadius, windowRadius, standardBaseline, hj, if_pos, Rat.cast_mul,
        Rat.cast_add, Rat.cast_natCast, Nat.cast_add, Nat.cast_one, A, D]
      ring

private theorem standard_numeric_prepared (i : Nat) (j : Fin L) (hj : j.val = 0)
    (last : Option (Fin d → ℚ)) {x : Fin d → ℚ}
    (hlast : ∀ y, last = some y → ‖realVector y‖ ≤ (normalizedRadius d : ℝ))
    (hx : (numericInput (standardMode model i) (standardOffset model B hB i)).prepare last = some x) :
    ‖realVector x‖ ≤ (standardRadius model B i j : ℝ) := by
  have hx' := numeric_prepare_norm_le (standardMode model i) (standardOffset model B hB i)
    (noPERadius model.embedding j) last (standard_raw_norm_le model i j hj)
    (fun y hy => (hlast y hy).trans (normalizedRadius_le_base model j)) hx
  exact hx'.trans ((add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (standardOffset_abs_le model B hB i) (Real.sqrt_nonneg _))).trans
      (standard_firstRadius_majorizes model B hB i j hj))


end Base

theorem nonneg (t : ℕ) (j : Fin L) : 0 ≤ D.radius t j := by
  unfold radius
  split
  · exact standardRadius_nonneg _ _ (by decide) _ _
  · exact (by positivity : (0:ℚ) ≤ (d:ℚ)+1).trans
      (normalizedRadius_le_noPERadius D.embedding j)

theorem mono (j : Fin L) : Monotone fun t => D.radius t j := by
  intro i k hi
  simp only [radius]
  split
  · exact standardRadius_mono _ _ (by decide) _ hi
  · exact le_rfl

private theorem later (i : ℕ) (j : Fin L) (hj : j.val ≠ 0) :
    D.radius i j = normalizedRadius d := by
  unfold radius
  split
  · simp [standardRadius, windowRadius, standardBaseline, hj]
  · simp [noPERadius, hj, normalizedRadius]

/-- Only the radii, biases and row parameters of this descriptor are
used by the single-row lemmas. We never run its constant-precision prefix. -/
noncomputable def descriptor (w : List Bool) (t : ℕ) : Program net :=
  { standardProgram (D.model w t) 4 (by decide) with
    radii := D.radius, pe := D.pe, offset := D.offset w,
    exactOffset := if D.pe then exactWindow_offset 4 else fun _ => 0 }

def Ranges {t : ℕ} (out : State net t) : Prop :=
  NumericRanges (D.descriptor [] 0) out

private theorem raw_radius (w : List Bool) (i : ℕ) (j : Fin L) (hj : j.val = 0)
    (prev : State net i) {x : Fin d → ℚ} (h : D.Ranges prev)
    (hp : (D.event w i).prepare prev.hidden = some x) :
    ‖realVector x‖ ≤ (D.radius i j : ℝ) := by
  unfold event offset at hp
  unfold radius
  split
  · rename_i he
    rw [if_pos he] at hp
    exact standard_numeric_prepared (D.model w i) 4 (by decide) i j hj prev.hidden h.1 hp
  · rename_i he
    rw [if_neg he] at hp
    have hx := numeric_prepare_norm_le (standardMode (D.model w i) i) 0
      (noPERadius D.embedding j) prev.hidden (standard_raw_norm_le (D.model w i) i j hj)
      (fun y hy => (h.1 y hy).trans (normalizedRadius_le_base (D.model w i) j)) hp
    simpa only [Rat.cast_zero, abs_zero, mul_zero, add_zero] using hx

variable [NeZero d]

theorem numeric_radius (v : D.Valid) (w : List Bool) (t : ℕ)
    (prev : State net t) (x : Fin d → ℚ) (h : D.Ranges prev)
    (hp : (D.event w t).prepare prev.hidden = some x) (j : Fin L) :
    ‖realVector (referencePrefix net (D.radius t) D.bias D.eps D.pe
      (bits w.length (t+1)) 0 w.length D.dmax prev.cache x j.val j.isLt.le).hidden‖ ≤
      (D.radius t j : ℝ) := by
  by_cases hj : j.val = 0
  · obtain ⟨k,hk⟩ := j
    change k = 0 at hj
    subst k
    exact D.raw_radius w t ⟨0,hk⟩ rfl prev h hp
  · rw [D.later t j hj]
    exact referencePrefix_positive_radius (D.descriptor w t) prev.cache x j.isLt.le
      (Nat.pos_of_ne_zero hj) (bits_pos _ _) v.pos (D.nonneg t) v.hidden

theorem exact_radius (v : D.Valid) (w : List Bool) (t : ℕ)
    (prev : State net t) (x : Fin d → ℚ) (h : D.Ranges prev)
    (hp : (D.event w t).prepare prev.hidden = some x) (j : Fin L) :
    ‖exactPrefix net D.bias D.eps prev.cache (realVector x) j.val j.isLt.le‖ ≤
      (D.radius t j : ℝ) := by
  obtain ⟨k,hk⟩ := j
  cases k with
  | zero => exact D.raw_radius w t ⟨0,hk⟩ rfl prev h hp
  | succ u =>
    rw [D.later _ _ (Nat.succ_ne_zero u)]
    exact exactPrefix_positive_radius _ _ _ v.pos _ _ u _

theorem ranges (v : D.Valid) (hL : 0 < L) {w : List Bool} {t : ℕ}
    {out : State net t} (hr : D.run w t = some out) : D.Ranges out := by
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
    cases hx : (D.event w n).prepare prev.hidden with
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
          (bits_pos _ _) v.pos (D.nonneg n) v.hidden
      · intro j h slot
        refine Fin.lastCases ?_ (fun k => ?_) slot
        · change ‖realVector (((referencePrefix net (p.radii n) p.bias p.eps p.pe p.a p.k0 p.len
            p.dmax prev.cache x L le_rfl).cache j h (Fin.last n)).key)‖ ≤ _ ∧
            ‖realVector (((referencePrefix net (p.radii n) p.bias p.eps p.pe p.a p.k0 p.len
              p.dmax prev.cache x L le_rfl).cache j h (Fin.last n)).value)‖ ≤ _
          rw [referencePrefix_cache]
          have wide (k : Fin n) := kvBounds_mono ((net j).heads h) (D.mono j k.isLt.le)
          exact rationalLayer_cache_preserves_radii net (p.radii n) j (p.bias j) p.eps p.pe p.a
            p.k0 p.len p.dmax (prev.cache j) _ h (bits_pos _ _) v.pos (D.nonneg n) (hxnorm j)
            (v.keys j h) (v.values j h)
            (fun k => (hbefore.2 j h k).1.trans (wide k).1)
            (fun k => (hbefore.2 j h k).2.trans (wide k).2) (Fin.last n)
        · rw [(hold j h k).1]
          exact hbefore.2 j h k

/-- Error against a local exact row on the old stored cache. The current
slot uses the exact projection on the local exact layer input in this
comparison. The machine itself reads the rounded new entry. -/
theorem local_update (v : D.Valid) (hL : 0 < L) {w : List Bool} {t : ℕ}
    {out : State net (t+1)} (hr : D.run w (t+1) = some out) :
    let η := if D.pe then err w.length (t+1) / 2 else err w.length (t+1)
    ∃ (prev : State net t) (x z : Fin d → ℚ),
      D.run w t = some prev ∧ (D.event w t).prepare prev.hidden = some x ∧
      out.hidden = some z ∧
      dist (realVector z) (exactPrefix net D.bias D.eps prev.cache (realVector x) L le_rfl) ≤ η ∧
      ∀ j h, let head := (net j).heads h
             let y := WithLp.ofLp (exactPrefix net D.bias D.eps prev.cache (realVector x)
               j.val j.isLt.le)
             let entry := out.cache j h (Fin.last t)
             out.birth j h (Fin.last t) = currentBirth (net := net) (D.radius t)
               D.eps D.pe (bits w.length (t+1)) 0 w.length D.dmax t j ∧
             dist (realVector entry.key) (affineProjection head.WK head.bK y) ≤ η ∧
             dist (realVector entry.value) (affineProjection head.WV head.bV y) ≤ η := by
  dsimp only
  obtain ⟨prev,hp,hs⟩ := D.unstep hr
  have hg := D.grid hp
  have hb := (step_cache_spec _ _ _ _ _ _ _ _ hg hs).2.1
  have hprev := D.ranges v hL hp
  cases hx : (D.event w t).prepare prev.hidden with
  | none => simp [step,hx] at hs
  | some x =>
    have hrow := runRow_eq_reference net (D.radius t) D.bias D.eps D.pe
      (bits w.length (t+1)) 0 w.length D.dmax prev.cache prev.birth x hg
    have he := runRow_record_error net (D.radius t) D.bias D.eps D.pe
      (bits w.length (t+1)) 0 w.length D.dmax prev.cache prev.birth x hg
      v.pos (D.nonneg t) v.hidden v.widths v.keys v.values
      (D.numeric_radius v w t prev x hprev hx) (D.exact_radius v w t prev x hprev hx)
      (fun j h i => (hprev.2 j h i).1.trans
        (kvBounds_mono ((net j).heads h) (D.mono j i.isLt.le)).1)
      (fun j h i => (hprev.2 j h i).2.trans
        (kvBounds_mono ((net j).heads h) (D.mono j i.isLt.le)).2) hrow
    simp only [precision] at he
    simp only [step, hx, hrow, bind, Option.bind_some, pure, Option.some.injEq] at hs
    subst out
    exact ⟨prev,x,_,hp,hx,rfl,he.1,fun j h => ⟨hb j h,he.2 j h⟩⟩

end Decoder

/-- The bound used with variance 16 in Appendix L is attained. The two
witnesses below also work with the looser direct coordinate bounds. -/
theorem epsilon_envelope (ε : ℝ) (he : 0 < ε) :
    ε * (16+ε) / (1+ε)^2 ≤ 64/15 ∧
    (ε * (16+ε) / (1+ε)^2 = 64/15 ↔ ε = 8/7) := by
  have hp : (0:ℝ) < (1+ε)^2 := by positivity
  constructor
  · rw [div_le_iff₀ hp]
    nlinarith [sq_nonneg (8-7*ε)]
  · rw [div_eq_iff hp.ne']
    constructor
    · intro eq
      have hz : (8-7*ε)^2 = 0 := by linarith
      linarith [sq_eq_zero_iff.mp hz]
    · intro eq
      rw [eq]
      norm_num

end CoconutDecember.FirstLog
