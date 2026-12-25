import FirstLogRun
import Coconut.T7FirstLower

/-!
# Theorem 7 at the logarithmic precision, NoPE lower bound

147-page manuscript, pp. 29–30, 132–136, 146–147. We reuse the analytic attention estimate
and logarithmic barrier of T7FirstLower (b7984d67) and adapt its
weighted induction to the J.5 evaluator. Every old entry in the local
comparison is the stored entry from its own birth. The current entry
belongs to that comparison's exact layer input. Neither of the two
stored executions is identified with a noiseless trajectory.
-/
namespace CoconutDecember.FirstLog.Lower
open I4 I10 J5 PEJ5KVOnline PEJ5KVRow PEJ6OnlineTrajectoryError
open PEJ6StandardOnlineTrajectory
open PET7FirstEOS (FIRST tokens tokens_eos tokens_feedback)
open Coconut (qmul)
open Coconut.T7FirstLower (Near Bounded radius radius_nonneg radius_le radius_antitone
  radius_mul weight_sum cacheRead cacheRead_estimate qmul_estimate log_barrier)
open scoped BigOperators InnerProductSpace
noncomputable section
set_option maxHeartbeats 1400000

private abbrev Z (d : ℕ) := EuclideanSpace ℝ (Fin d)

private theorem small (n i : ℕ) : err n (i+1) ≤ radius 1 i ∧ radius 1 i ≤ 1 := by
  have hi : 1 ≤ (i : ℝ)+1 := by simp
  have hs : Real.sqrt ((i : ℝ)+1) ≤ (i : ℝ)+1 :=
    Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
  refine ⟨(unit_decay n (i+1)).trans ?_,div_le_self zero_le_one (Real.one_le_sqrt.mpr hi)⟩
  unfold radius
  apply div_le_div₀ zero_le_one (by norm_num) (by positivity)
  push_cast
  nlinarith [Nat.cast_nonneg (α:=ℝ) n, Nat.cast_nonneg (α:=ℝ) i]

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

variable {d L : ℕ} {net : Fin L → LayerWeights d} (D : Decoder net)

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
  ((D.event w t).prepare (atRow D w t).hidden).getD 0

private def z (w : List Bool) (t : ℕ) := (atRow D w (t+1)).hidden.getD 0

private def layer (w : List Bool) (t k : ℕ) (hk : k ≤ L) :=
  exactPrefix net D.bias D.eps (atRow D w t).cache (realVector (prepared D w t)) k hk

private theorem step_ok (w : List Bool) (t : ℕ) :
    step (D.radius t) D.bias D.eps D.pe (bits w.length (t+1)) 0 w.length D.dmax
      (atRow D w t) (D.event w t) = some (atRow D w (t+1)) := by
  have h := state_eq D w (t+1)
  rwa [Decoder.run, state_eq, Option.bind_some] at h

private theorem prep_ok (w : List Bool) (t : ℕ) :
    (D.event w t).prepare (atRow D w t).hidden = some (prepared D w t) := by
  have h := step_ok D w t
  unfold prepared
  cases e : (D.event w t).prepare (atRow D w t).hidden with
  | some x => rfl
  | none => simp [step,e] at h

private theorem raw (no : D.pe = false) {w : List Bool} {i : ℕ} {a : Fin 4}
    (h : tokens w i = some a) : prepared D w i = D.embedding a := by
  simp [prepared, Decoder.event, standardMode, Decoder.model, h, numericInput,
    Input.prepare, Decoder.offset, no]

private theorem feedback (no : D.pe = false) (w : List Bool) {i : ℕ}
    (hi : w.length+1 ≤ i) : prepared D w (i+1) = z D w i := by
  have hi' : w.length+2 ≤ i+1 := by omega
  have h := prep_ok D w (i+1)
  have e : (atRow D w (i+1)).hidden = some (prepared D w (i+1)) := by
    simpa [Decoder.event,standardMode,Decoder.model,tokens_feedback w hi',numericInput,
      Input.prepare,Decoder.offset,no] using h
  rw [z,e,Option.getD_some]

private theorem read_eq (w : List Bool) (s : ℕ) :
    D.read w s = z D w (w.length+1+s) D.port := by
  rw [Decoder.read,Decoder.obs,show w.length+2+s=w.length+1+s+1 by omega,
    state_eq,Option.bind_some]
  rfl

private theorem positive_depth (no : D.pe = false) {deadline : Option (ℕ → ℕ)}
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
  have same (w : List Bool) (s : ℕ) : D.read w s = D.embedding 3 D.port := by
    induction s with
    | zero => rw [read_eq, Nat.add_zero, idrow, raw D no (tokens_eos w)]
    | succ s ih =>
      rw [read_eq, Nat.add_succ, idrow, feedback D no w (Nat.le_add_right _ _), ← read_eq, ih]
  obtain ⟨s,seen,hit⟩ := h.yes [true] ⟨[],rfl⟩
  have lo := h.no [false] (by simp [FIRST]) s seen
  rw [same] at hit lo
  exact (not_le_of_gt h.gap) (hit.trans lo)

variable [NeZero d]

private theorem data (v : D.Valid) (no : D.pe = false) (pos : 0 < L)
    (w : List Bool) (i : ℕ) :
    dist (realVector (z D w i)) (layer D w i L le_rfl) ≤ err w.length (i+1) ∧
    ∀ j h, let H := (net j).heads h
           let x := WithLp.ofLp (layer D w i j.val j.isLt.le)
           let entry := (atRow D w (i+1)).cache j h (Fin.last i)
           dist (realVector entry.key) (affineProjection H.WK H.bK x) ≤ err w.length (i+1) ∧
           dist (realVector entry.value) (affineProjection H.WV H.bV x) ≤ err w.length (i+1) := by
  obtain ⟨prev,x,u,hp,hx,hu,hout,hkv⟩ := D.local_update v pos (state_eq D w (i+1))
  have eq := Option.some.inj (hp.symm.trans (state_eq D w i))
  subst prev
  have ex := Option.some.inj (hx.symm.trans (prep_ok D w i))
  subst x
  simp only [no, Bool.false_eq_true, if_false] at hout hkv
  rw [z,hu,Option.getD_some]
  exact ⟨hout,fun j h => (hkv j h).2⟩

private theorem bound (v : D.Valid) (no : D.pe = false) (pos : 0 < L) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ (j : Fin L) (w : List Bool) (i : ℕ),
      Bounded (WithLp.ofLp (layer D w i j.val j.isLt.le)) R := by
  obtain ⟨R,hR,h⟩ := finite_upper (fun j : Fin L => (D.radius 0 j : ℝ))
  refine ⟨R,hR,?_⟩
  intro j w i l
  have a := D.exact_radius v w i (atRow D w i) _ (D.ranges v pos (state_eq D w i))
    (prep_ok D w i) j
  have eq : D.radius i = D.radius 0 := by simp [Decoder.radius,no]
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

private theorem born (v : D.Valid) (no : D.pe = false) (pos : 0 < L)
    (w : List Bool) (j : Fin L) (h : Fin (net j).headCount) (t : ℕ) (i : Fin (t+1)) :
    let H := (net j).heads h
    let p := (atRow D w t).cache j h
    let x := fun r => layer D w r j.val j.isLt.le
    dist (keys H p (x t) i) (affineProjection H.WK H.bK (WithLp.ofLp (x i))) ≤ radius 1 i ∧
    dist (vals H p (x t) i) (affineProjection H.WV H.bV (WithLp.ofLp (x i))) ≤ radius 1 i := by
  dsimp only
  refine Fin.lastCases ?_ (fun k => ?_) i
  · simp only [keys, vals, Fin.snoc_last, Fin.val_last, dist_self]
    exact ⟨radius_nonneg zero_le_one _,radius_nonneg zero_le_one _⟩
  · have ea : (atRow D w t).cache j h k =
        (atRow D w (k.val+1)).cache j h (Fin.last k.val) :=
      (D.persists k.isLt (state_eq D w (k.val+1)) (state_eq D w t) j h (Fin.last k.val)).1
    simp only [keys,vals,Fin.snoc_castSucc,ea]
    have old := (data D v no pos w k).2 j h
    exact ⟨old.1.trans (small _ _).1,old.2.trans (small _ _).1⟩

private def atLayer (j : Fin L) (w : List Bool) (i : ℕ) := layer D w i j.val j.isLt.le

private def response (j : Fin L) (h : Fin (net j).headCount) (w : List Bool) (i : ℕ) :=
  exactProjectedHead ((net j).heads h) ((atRow D w i).cache j h) (atLayer D j w i)

private def close (x y : ℕ → Z d) (t : ℕ) (E : ℝ) :=
  ∀ i ≤ t, Near (WithLp.ofLp (x i)) (WithLp.ofLp (y i)) (radius E i)

private theorem head_stability (v : D.Valid) (no : D.pe = false) (pos : 0 < L)
    {R : ℝ} (hR : 1 ≤ R) (j : Fin L) (h : Fin (net j).headCount)
    (bnd : ∀ w i, Bounded (WithLp.ofLp (atLayer D j w i)) R) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (u w : List Bool) (t : ℕ) (E : ℝ), 1 ≤ E →
      close (atLayer D j u) (atLayer D j w) t E →
      Near (WithLp.ofLp (response D j h u t)) (WithLp.ofLp (response D j h w t))
        (C * radius E t) := by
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
  have fit (i : ℕ) : radius 1 i ≤ min 1 (radius E i) :=
    le_min (small 0 i).2 (radius_le he i)
  have hz := radius_nonneg he0 t
  have qe (a : Z d) : Near (WithLp.ofLp (query H a))
      (qmul H.WQ (WithLp.ofLp a) + fun i => (H.bQ i : ℝ)) (min 1 (radius E t)) := by
    intro i
    change |query H a i - query H a i| ≤ _
    rw [sub_self,abs_zero]
    exact le_min zero_le_one hz
  obtain ⟨qx,qy,qd⟩ := q _ _ _ _ _ (bnd u t) (bnd w t) (near t le_rfl)
    (qe (x t)) (qe (y t)) hz
  have key (i : Fin (t+1)) := k _ _ (WithLp.ofLp (keys H p (x t) i))
    (WithLp.ofLp (keys H r (y t) i)) _ (bnd u i) (bnd w i)
    (near i (Nat.le_of_lt_succ i.isLt))
    ((from_dist (born D v no pos u j h t i).1).mono (fit i))
    ((from_dist (born D v no pos w j h t i).1).mono (fit i)) (radius_nonneg he0 i)
  have value (i : Fin (t+1)) := val _ _ (WithLp.ofLp (vals H p (x t) i))
    (WithLp.ofLp (vals H r (y t) i)) _ (bnd u i) (bnd w i)
    (near i (Nat.le_of_lt_succ i.isLt))
    ((from_dist (born D v no pos u j h t i).2).mono (fit i))
    ((from_dist (born D v no pos w j h t i).2).mono (fit i)) (radius_nonneg he0 i)
  let a : Fin H.qkDim := ⟨0,v.widths j h⟩
  have hb := read t (WithLp.ofLp (query H (x t))) (WithLp.ofLp (query H (y t)))
    (lane H p (x t) l) (lane H r (y t) l) (fun i => M * radius E i.val)
    (fun m => (qx m).trans mq) (fun m => (qy m).trans mq)
    (fun i m => ((key i).1 m).trans mk) (fun i m => ((key i).2.1 m).trans mk)
    (fun i _ => ((value i).2.1 l).trans mv)
    (fun i m => (qd m).trans (mul_le_mul mq (radius_antitone he0 (Nat.le_of_lt_succ i.isLt))
      (radius_nonneg he0 _) (by linarith)))
    (fun i m => ((key i).2.2 m).trans (mul_le_mul_of_nonneg_right mk (radius_nonneg he0 _)))
    (fun i _ => ((value i).2.2 l).trans (mul_le_mul_of_nonneg_right mv (radius_nonneg he0 _))) a
  change |exactProjectedHead H p (x t) l - exactProjectedHead H r (y t) l| ≤ _
  rw [lane_eq H p (x t) l a,lane_eq H r (y t) l a]
  rw [← Finset.mul_sum, mul_div_assoc] at hb
  have avg := mul_le_mul_of_nonneg_left (radius_average E he0 t) (show 0 ≤ M by linarith)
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

private theorem layer_stability (v : D.Valid) (no : D.pe = false) (pos : 0 < L) (j : Fin L) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (u w : List Bool) (t : ℕ) (E : ℝ), 1 ≤ E →
      close (atLayer D j u) (atLayer D j w) t E →
      close (afterLayer D j u) (afterLayer D j w) t (C*E) := by
  obtain ⟨R,hR,bnd⟩ := bound D v no pos
  choose c _hc heads using fun h => head_stability D v no pos hR j h (bnd j)
  obtain ⟨B,hB,big⟩ := finite_upper c
  obtain ⟨T,hT,tail⟩ := tail_stability (net j) (D.bias j) D.eps v.pos
  refine ⟨T*B,one_le_mul_of_one_le_of_one_le hT hB,?_⟩
  intro u w t E hE near i hi
  let mix (s : List Bool) := concatHeads (net j).valueDims
    (fun h => WithLp.ofLp (response D j h s i))
  have hz := radius_nonneg (zero_le_one.trans hE) i
  have m : Near (mix u) (mix w) (B * radius E i) := by
    intro l
    let a := (finSigmaFinEquiv (n := (net j).valueDims)).symm l
    exact (heads a.1 u w i E hE (fun k hk => near k (hk.trans hi)) a.2).trans
      (mul_le_mul_of_nonneg_right (big a.1) hz)
  rw [radius_mul, mul_assoc]
  exact tail (atLayer D j u i) (atLayer D j w i) (mix u) (mix w) (B * radius E i)
    (mul_nonneg (zero_le_one.trans hB) hz)
    ((near i hi).mono (le_mul_of_one_le_left hz hB)) m

private def entry (w : List Bool) (i : ℕ) := realVector (prepared D w i)

private theorem prefix_stability (v : D.Valid) (no : D.pe = false) (pos : 0 < L)
    (k : ℕ) (hk : k ≤ L) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (u w : List Bool) (t : ℕ) (E : ℝ), 1 ≤ E →
      close (entry D u) (entry D w) t E →
      close (fun i => layer D u i k hk) (fun i => layer D w i k hk) t (C*E) := by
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

private theorem stored_step (v : D.Valid) (no : D.pe = false) (pos : 0 < L) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ (u w : List Bool) (t : ℕ) (E : ℝ), 1 ≤ E →
      close (entry D u) (entry D w) t E →
      Near (WithLp.ofLp (realVector (z D u t))) (WithLp.ofLp (realVector (z D w t)))
        (radius (A * E) t) := by
  obtain ⟨C,hC,pref⟩ := prefix_stability D v no pos L le_rfl
  refine ⟨C+2,by linarith,?_⟩
  intro u w t E hE near l
  have localErr (s : List Bool) := (from_dist (data D v no pos s t).1 l).trans
    ((small _ _).1.trans (radius_le hE t))
  have h := triangle_error (localErr u) (localErr w) (pref u w t E hE near t le_rfl l)
  rw [radius_mul] at h
  rw [radius_mul, add_mul]
  exact h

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

omit [NeZero d] in
private theorem same_prompt (no : D.pe = false) (u : List Bool) (i : ℕ)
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
theorem stored_separation (v : D.Valid) (no : D.pe = false) (pos : 0 < L) :
    ∃ A C : ℝ, 1 ≤ A ∧ 0 < C ∧ ∀ (u : List Bool) (s : ℕ),
      |(D.read (true::u) s : ℝ) - (D.read (false::u) s : ℝ)| ≤
        C * A^s / Real.sqrt (((u.length+1 : ℕ) : ℝ) + 2) := by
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
  have pref (t : ℕ) : close (entry D X) (entry D Y) (m+t) (E t) := by
    induction t with
    | zero =>
      intro i hi
      by_cases h : i = 1
      · subst i
        have hs : Real.sqrt ((1 : ℝ)+1) ≤ 2 := Real.sqrt_le_iff.mpr (by norm_num)
        intro l
        have ht := (abs_sub _ _).trans
          (add_le_add (bnd ⟨0,pos⟩ X 1 l) (bnd ⟨0,pos⟩ Y 1 l))
        refine ht.trans ?_
        simp only [radius, Nat.cast_one, E, pow_zero, mul_one]
        exact (le_div_iff₀ (by positivity)).mpr (by nlinarith)
      unfold entry X Y
      rw [same_prompt D no u i hi h]
      intro l
      rw [sub_self, abs_zero]
      exact radius_nonneg (by linarith [hE 0]) _
    | succ t ih =>
      intro i hi
      have hstep : E (t+1) = 2 * (A * E t) := by dsimp [E]; rw [pow_succ]; ring
      by_cases old : i ≤ m+t
      · apply (ih i old).mono
        apply radius_le
        rw [hstep]
        nlinarith [hE t]
      have heq : i = m+t+1 := by omega
      subst i
      unfold entry
      rw [feedback D no X (Nat.le_add_right m t),feedback D no Y (Nat.le_add_right m t),hstep]
      exact (one t ih).mono (radius_next (mul_nonneg hA0.le (by linarith [hE t])) _)
  rw [read_eq,read_eq]
  have result := one s (pref s) D.port
  refine result.trans ?_
  rw [show A * E s = A * (4*R) * (2*A)^s by dsimp [E]; ring]
  unfold radius
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  apply Real.sqrt_le_sqrt
  dsimp [m]
  push_cast
  linarith

/-- The lower bound on p. 29 applies to any deadline, including none. There
is no premise about a successful run, radii, guard bits or layer errors. -/
theorem first_lower (v : D.Valid) (no : D.pe = false) {deadline : Option (ℕ → ℕ)}
    (recog : D.Recognizes deadline) :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ u : List Bool, n₀ ≤ u.length + 1 →
      ∃ s : ℕ, Decoder.Seen deadline (u.length+1) s ∧ D.First (true::u) s ∧
        (∀ H, D.window (true::u) H = true ↔ s ≤ H) ∧
        c * Real.log (((u.length+1 : ℕ) : ℝ) + 2) ≤ (s : ℝ) := by
  obtain ⟨A,C,hA,hC,sep⟩ := stored_separation D v no (positive_depth D no recog)
  have gap : (0 : ℝ) < (D.high : ℝ) - D.low := sub_pos.mpr (Rat.cast_lt.mpr recog.gap)
  obtain ⟨c,hc,n₀,barrier⟩ := log_barrier hA hC gap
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

end
end CoconutDecember.FirstLog.Lower
