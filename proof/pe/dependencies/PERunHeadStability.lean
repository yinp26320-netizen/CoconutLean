import PEGeometricHeadError
import ExactHeadCompare
import PEFirstBlockError

/-! B.4 and I.6: a comparison of exact geometric reads with the same
frozen cache. The fixed B.4 query removes the key-radius term. -/

namespace CoconutDecember.PERunHeadStability

open I4 I10 PldrLlm
open scoped BigOperators InnerProductSpace

noncomputable section

variable {p N : ℕ}

abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

def shifted (x : E (p+p)) (c : ℝ) : E (p+p) :=
  WithLp.toLp 2 (fun j => x j + c)

theorem shifted_dist (x y : E (p+p)) (c : ℝ) : dist (shifted x c) (shifted y c) = dist x y := by
  have hsub : shifted x c - shifted y c = x - y := by
    ext j
    change (x j + c) - (y j + c) = x j - y j
    ring
  simp only [dist_eq_norm, hsub]

/-- Frozen keys are read unchanged. The current key uses B.5 on the
actual physical row, so a pairing discrepancy can affect its mean. -/
def appendedKeys (hp : 3 ≤ p) (r : ℕ) (past : Fin N → KV p p) (x : E (p+p)) :
    Fin (N+1) → E p :=
  let W := PEGeometricNumeric.weights hp r
  Fin.snoc (fun j => realVector (past j).key) (affineProjection W.WK W.bK (WithLp.ofLp x))

/-- As in J.5, the newly projected value is visible at the current
position in addition to the already-frozen values. -/
def appendedValues (hp : 3 ≤ p) (r : ℕ) (past : Fin N → KV p p) (x : E (p+p)) :
    Fin (N+1) → E p :=
  let W := PEGeometricNumeric.weights hp r
  Fin.snoc (fun j => realVector (past j).value) (affineProjection W.WV W.bV (WithLp.ofLp x))

theorem appended_old (hp : 3 ≤ p) (r : ℕ) (past : Fin N → KV p p) (x : E (p+p)) (j : Fin N) :
    appendedKeys hp r past x j.castSucc = realVector (past j).key ∧
    appendedValues hp r past x j.castSucc = realVector (past j).value := by
  simp [appendedKeys, appendedValues]

/-- B.4 fixes the full query for all physical rows, including
independently rounded feedback rows. -/
theorem affineQuery_const (hp : 3 ≤ p) (r : ℕ) (x : Fin (p+p) → ℝ) :
    affineProjection (PEGeometricNumeric.weights hp r).WQ (PEGeometricNumeric.weights hp r).bQ x =
      WithLp.toLp 2 (fun j : Fin p => if j = PEGeometricNumeric.digitLane hp then (r : ℝ) else 0) := by
  let Q : Matrix (Fin p) (Fin (p+p)) ℚ := (PEGeometricNumeric.weights hp r).WQ
  let b : Fin p → ℚ := (PEGeometricNumeric.weights hp r).bQ
  change affineProjection Q b x = _
  ext j
  change (∑ k, ((0:ℚ):ℝ) * x k) +
      ((if j = PEGeometricNumeric.digitLane hp then (r:ℚ) else 0 : ℚ) : ℝ) =
        if j = PEGeometricNumeric.digitLane hp then (r:ℝ) else 0
  simp only [Rat.cast_zero, zero_mul, Finset.sum_const_zero, zero_add]
  split_ifs <;> simp

/-- The standard square-root scale is compensated by the fixed bias.
This is the exact B.9 score for arbitrary stored or current keys. -/
theorem active_score_eq_key_lane (hp : 3 ≤ p) (r : ℕ) (hr : 0 < r) (hsq : p = r^2)
    (x : Fin (p+p) → ℝ) (ks : Fin N → E p) (j : Fin N) :
    headScores (PEGeometricNumeric.weights hp r).scale
      (affineProjection (PEGeometricNumeric.weights hp r).WQ
        (PEGeometricNumeric.weights hp r).bQ x) ks j = ks j (PEGeometricNumeric.digitLane hp) := by
  rw [affineQuery_const]
  change headScores (1 / Real.sqrt (p : ℝ)) _ ks j = _
  have hs : (p : ℝ) = (r : ℝ)^2 := by exact_mod_cast hsq
  have hr' : 0 < (r : ℝ) := by exact_mod_cast hr
  change (1 / Real.sqrt (p : ℝ)) *
      ⟪WithLp.toLp 2 (fun i : Fin p =>
        if i = PEGeometricNumeric.digitLane hp then (r:ℝ) else 0),
        WithLp.toLp 2 (WithLp.ofLp (ks j))⟫_ℝ = _
  simp only [EuclideanSpace.inner_toLp_toLp, dotProduct, Pi.star_apply, star_trivial]
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [hs, Real.sqrt_sq hr'.le]
  field_simp [hr'.ne']

/-- Exact active-head execution with the native common-mode offset.
The same old cache is an input to both sides of the comparison. -/
def activeHead (hp : 3 ≤ p) (r : ℕ) (past : Fin N → KV p p)
    (x : E (p+p)) (c : ℝ) : E p :=
  exactProjectedHead (PEGeometricNumeric.weights hp r) past (shifted x c)

theorem activeHead_eq (hp : 3 ≤ p) (r : ℕ) (hr : 0 < r) (hsq : p = r^2)
    (past : Fin N → KV p p) (x : E (p+p)) (c : ℝ) :
    activeHead hp r past x c =
      mixture (softmax (fun j => appendedKeys hp r past (shifted x c) j
        (PEGeometricNumeric.digitLane hp)))
        (appendedValues hp r past (shifted x c)) := by
  unfold activeHead exactProjectedHead
  change mixture (softmax (headScores (PEGeometricNumeric.weights hp r).scale _ _)) _ = _
  have hs :
      headScores (PEGeometricNumeric.weights hp r).scale
        (affineProjection (PEGeometricNumeric.weights hp r).WQ
          (PEGeometricNumeric.weights hp r).bQ (WithLp.ofLp (shifted x c)))
        (appendedKeys hp r past (shifted x c)) =
      (fun j => appendedKeys hp r past (shifted x c) j (PEGeometricNumeric.digitLane hp)) := by
    funext j
    exact active_score_eq_key_lane hp r hr hsq _ _ j
  rw [← hs]
  rfl

/-- I.6 with δq=0. This coefficient depends only on the two projection
matrices and the value bound, with no key, score, or position radius. -/
def headGain (hp : 3 ≤ p) (r : ℕ) (V : ℝ) : ℝ :=
  let W := PEGeometricNumeric.weights hp r
  (matrixBound W.WV : ℝ) + 2 * V * (matrixBound W.WK : ℝ)

theorem activeHead_dist_le (hp : 3 ≤ p) (r : ℕ) (hr : 0 < r) (hsq : p = r^2)
    (past : Fin N → KV p p) (x y : E (p+p)) (c V : ℝ) (hV0 : 0 ≤ V)
    (hOldV : ∀ j, ‖realVector (past j).value‖ ≤ V)
    (hCurrentV : ‖appendedValues hp r past (shifted y c) (Fin.last N)‖ ≤ V) :
    dist (activeHead hp r past x c) (activeHead hp r past y c) ≤
      headGain hp r V * dist x y := by
  let W := PEGeometricNumeric.weights hp r
  let kx := appendedKeys hp r past (shifted x c)
  let ky := appendedKeys hp r past (shifted y c)
  let vx := appendedValues hp r past (shifted x c)
  let vy := appendedValues hp r past (shifted y c)
  let d := PEGeometricNumeric.digitLane hp
  let sk := fun j => kx j d
  let tk := fun j => ky j d
  let dk : ℝ := (matrixBound W.WK : ℝ) * dist x y
  let dv : ℝ := (matrixBound W.WV : ℝ) * dist x y
  have hdk0 : 0 ≤ dk := mul_nonneg
    (by exact_mod_cast matrixBound_nonneg W.WK) dist_nonneg
  have hdv0 : 0 ≤ dv := mul_nonneg
    (by exact_mod_cast matrixBound_nonneg W.WV) dist_nonneg
  have hk (j : Fin (N+1)) : dist (kx j) (ky j) ≤ dk := by
    refine Fin.lastCases ?_ (fun i => ?_) j
    · let A : Matrix (Fin p) (Fin (p+p)) ℚ := W.WK
      let b : Fin p → ℚ := W.bK
      have h := dist_affine_le_matrixBound A b
        (WithLp.ofLp (shifted x c)) (WithLp.ofLp (shifted y c))
      rw [WithLp.toLp_ofLp, WithLp.toLp_ofLp, shifted_dist] at h
      simp only [kx, ky, appendedKeys, Fin.snoc_last]
      change dist (affineProjection A b _) (affineProjection A b _) ≤ _
      exact h
    · simpa only [kx, ky, appendedKeys, Fin.snoc_castSucc, dist_self] using hdk0
  have hs (j : Fin (N+1)) : |sk j - tk j| ≤ dk := by
    change |kx j d - ky j d| ≤ dk
    rw [← Real.dist_eq]
    exact (PiLp.dist_apply_le (kx j) (ky j) d).trans (hk j)
  have hv (j : Fin (N+1)) : ‖vx j - vy j‖ ≤ dv := by
    rw [← dist_eq_norm]
    refine Fin.lastCases ?_ (fun i => ?_) j
    · let A : Matrix (Fin p) (Fin (p+p)) ℚ := W.WV
      let b : Fin p → ℚ := W.bV
      have h := dist_affine_le_matrixBound A b
        (WithLp.ofLp (shifted x c)) (WithLp.ofLp (shifted y c))
      rw [WithLp.toLp_ofLp, WithLp.toLp_ofLp, shifted_dist] at h
      simp only [vx, vy, appendedValues, Fin.snoc_last]
      change dist (affineProjection A b _) (affineProjection A b _) ≤ _
      exact h
    · simpa only [vx, vy, appendedValues, Fin.snoc_castSucc, dist_self] using hdv0
  have hb (j : Fin (N+1)) : ‖vy j‖ ≤ V := by
    refine Fin.lastCases hCurrentV (fun i => ?_) j
    simpa only [vy, appendedValues, Fin.snoc_castSucc] using hOldV i
  rw [activeHead_eq hp r hr hsq, activeHead_eq hp r hr hsq]
  change dist (mixture (softmax sk) vx) (mixture (softmax tk) vy) ≤ _
  rw [dist_eq_norm]
  calc
    _ ≤ dv + V * (∑ j, |softmax sk j - softmax tk j|) :=
      mixture_perturb_le (softmax tk) (softmax sk) vy vx dv V
        (fun j => (softmax_pos sk j).le) (softmax_sum_one sk) hv hb
    _ ≤ dv + V * (2*dk) :=
      add_le_add_right (mul_le_mul_of_nonneg_left (softmax_l1_le sk tk dk hdk0 hs) hV0) _
    _ = _ := by dsimp [headGain, dv, dk, W]; ring

/-- The projection onto the two special B.6 lanes annihilates the
common offset for any physical row, without assuming exact pairing. -/
theorem current_value_apply (hp : 3 ≤ p) (r : ℕ) (x : E (p+p)) (c : ℝ) (i : Fin p) :
    let W := PEGeometricNumeric.weights hp r
    affineProjection W.WV W.bV (WithLp.ofLp (shifted x c)) i =
      if i = PEGeometricNumeric.digitLane hp then A7.halfDiff (WithLp.ofLp x) (PEGeometricNumeric.digitSlot hp)
      else if i = PEGeometricNumeric.bosLane hp then A7.halfDiff (WithLp.ofLp x) (PEGeometricNumeric.bosSlot hp)
      else 0 := by
  let W := PEGeometricNumeric.weights hp r
  let z := WithLp.ofLp (shifted x c)
  change (W.WV.map (fun q => (q : ℝ))).mulVec z i + (W.bV i : ℝ) = _
  have hcast (a b : Fin (p+p)) :
      ((if a = b then (1:ℚ)/2 else 0 : ℚ) : ℝ) = if a = b then (1:ℝ)/2 else 0 := by
    split_ifs <;> norm_num
  have hHalf (j : Fin p) :
      (∑ k : Fin (p+p), (((if k = Fin.castAdd p j then (1:ℚ)/2 else 0) -
        (if k = Fin.natAdd p j then (1:ℚ)/2 else 0) : ℚ) : ℝ) * z k) =
        A7.halfDiff (WithLp.ofLp x) j := by
    simp only [Rat.cast_sub, hcast, sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, if_true, z, shifted, A7.halfDiff]
    change 1/2 * (x (Fin.castAdd p j) + c) - 1/2 * (x (Fin.natAdd p j) + c) =
      (x (Fin.castAdd p j) - x (Fin.natAdd p j))/2
    ring
  change (∑ k, (W.WV i k : ℝ) * z k) + ((0:ℚ):ℝ) = _
  rw [Rat.cast_zero, add_zero]
  by_cases hd : i = PEGeometricNumeric.digitLane hp
  · rw [if_pos hd]
    let j := PEGeometricNumeric.digitSlot hp
    have hw (k : Fin (p+p)) : W.WV i k =
        (if k = Fin.castAdd p j then (1:ℚ)/2 else 0) -
        (if k = Fin.natAdd p j then (1:ℚ)/2 else 0) := by
      change (if i = PEGeometricNumeric.digitLane hp then _ else _) = _
      rw [if_pos hd]
      rfl
    simp only [hw]
    exact hHalf j
  · rw [if_neg hd]
    by_cases hb : i = PEGeometricNumeric.bosLane hp
    · rw [if_pos hb]
      let j := PEGeometricNumeric.bosSlot hp
      have hw (k : Fin (p+p)) : W.WV i k =
          (if k = Fin.castAdd p j then (1:ℚ)/2 else 0) -
          (if k = Fin.natAdd p j then (1:ℚ)/2 else 0) := by
        change (if i = PEGeometricNumeric.digitLane hp then _ else _) = _
        rw [if_neg hd, if_pos hb]
        rfl
      simp only [hw]
      exact hHalf j
    · rw [if_neg hb]
      have hw (k : Fin (p+p)) : W.WV i k = 0 := by
        change (if i = PEGeometricNumeric.digitLane hp then _ else _) = _
        rw [if_neg hd, if_neg hb]
      simp only [hw, Rat.cast_zero, zero_mul, Finset.sum_const_zero]

theorem activeHead_clean_dist_le (hp : 3 ≤ p) (r : ℕ) (hr : 0 < r) (hsq : p = r^2)
    (past : Fin N → KV p p) (x y : E (p+p)) (c V : ℝ) (hV0 : 0 ≤ V)
    (hOldV : ∀ j, ‖realVector (past j).value‖ ≤ V)
    (hDigit : A7.halfDiff (WithLp.ofLp y) (PEGeometricNumeric.digitSlot hp) = 0)
    (hBOS : A7.halfDiff (WithLp.ofLp y) (PEGeometricNumeric.bosSlot hp) = 0) :
    dist (activeHead hp r past x c) (activeHead hp r past y c) ≤
      headGain hp r V * dist x y := by
  apply activeHead_dist_le hp r hr hsq past x y c V hV0 hOldV
  have hz : appendedValues hp r past (shifted y c) (Fin.last N) = 0 := by
    ext j
    change appendedValues hp r past (shifted y c) (Fin.last N) j = 0
    simp only [appendedValues, Fin.snoc_last]
    have hv := current_value_apply hp r y c j
    dsimp only at hv
    simp only [hDigit, hBOS, ite_self] at hv
    exact hv
  simpa only [hz, norm_zero] using hV0

/-- B.7 applies the two active lanes to the paired observation slots of
the residual. The zero second head has no output projection. -/
def projectObservations (hp : 5 ≤ p) (o : E p) : E (p+p) :=
  WithLp.toLp 2
    (pair (PEBirthRange.observations (PEEOSReferenceLoad.obsNSlot hp) (PEEOSReferenceLoad.obsBSlot hp)
      (o (PEGeometricNumeric.digitLane (by omega : 3 ≤ p)))
      (o (PEGeometricNumeric.bosLane (by omega : 3 ≤ p)))))

theorem projectObservations_dist_le (hp : 5 ≤ p) (x y : E p) :
    dist (projectObservations hp x) (projectObservations hp y) ≤
      Real.sqrt ((p+p : ℕ) : ℝ) * (2 * dist x y) := by
  let d := PEGeometricNumeric.digitLane (by omega : 3 ≤ p)
  let b := PEGeometricNumeric.bosLane (by omega : 3 ≤ p)
  let obs := PEBirthRange.observations (PEEOSReferenceLoad.obsNSlot hp) (PEEOSReferenceLoad.obsBSlot hp)
  have hd : |x d - y d| ≤ dist x y := by
    rw [← Real.dist_eq]
    exact PiLp.dist_apply_le x y d
  have hb : |x b - y b| ≤ dist x y := by
    rw [← Real.dist_eq]
    exact PiLp.dist_apply_le x y b
  have h0 : 0 ≤ dist x y := dist_nonneg
  have hHalf (j : Fin p) :
      |obs (x d) (x b) j - obs (y d) (y b) j| ≤ 2*dist x y := by
    unfold obs PEBirthRange.observations
    split_ifs <;> simp only [add_zero, zero_add]
    · rw [show x d + x b - (y d + y b) = (x d-y d)+(x b-y b) by ring]
      exact (abs_add_le _ _).trans (by linarith only [hd,hb])
    · linarith only [hd,h0]
    · linarith only [hb,h0]
    · rw [sub_self, abs_zero]
      positivity
  apply PEFirstBlockError.euclidean_le_of_coordinate_le _ _ _ (by positivity)
  intro i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simpa only [pair, Fin.append_left] using hHalf j
  · simpa only [pair, Fin.append_right, neg_sub_neg, abs_sub_comm] using hHalf j

def firstResidual (hp : 5 ≤ p) (r : ℕ) (past : Fin N → KV p p)
    (x : E (p+p)) (c : ℝ) : E (p+p) :=
  shifted x c + projectObservations hp (activeHead (by omega) r past x c)

/-- The same bound after B.7 has added the untouched physical row back.
Both comparisons use the same old cache and the same PE offset. -/
theorem firstResidual_dist_le (hp : 5 ≤ p) (r : ℕ) (hr : 0 < r) (hsq : p = r^2)
    (past : Fin N → KV p p) (x y : E (p+p)) (c V : ℝ) (hV0 : 0 ≤ V)
    (hOldV : ∀ j, ‖realVector (past j).value‖ ≤ V)
    (hDigit : A7.halfDiff (WithLp.ofLp y) (PEGeometricNumeric.digitSlot (by omega : 3 ≤ p)) = 0)
    (hBOS : A7.halfDiff (WithLp.ofLp y) (PEGeometricNumeric.bosSlot (by omega : 3 ≤ p)) = 0) :
    dist (firstResidual hp r past x c) (firstResidual hp r past y c) ≤
      (1 + 2*Real.sqrt ((p+p : ℕ) : ℝ)*headGain (by omega : 3 ≤ p) r V) * dist x y := by
  let hp' : 3 ≤ p := by omega
  let a := activeHead hp' r past x c
  let b := activeHead hp' r past y c
  have h := activeHead_clean_dist_le hp' r hr hsq past x y c V hV0 hOldV hDigit hBOS
  change dist (shifted x c + projectObservations hp a) (shifted y c + projectObservations hp b) ≤ _
  calc
    _ ≤ dist (shifted x c) (shifted y c) + dist (projectObservations hp a) (projectObservations hp b) := by
      simp only [dist_eq_norm, add_sub_add_comm]
      exact norm_add_le _ _
    _ ≤ dist x y + Real.sqrt ((p+p : ℕ) : ℝ) * (2 * dist a b) := by
      rw [shifted_dist]
      exact add_le_add_right (projectObservations_dist_le hp a b) _
    _ ≤ dist x y + Real.sqrt ((p+p : ℕ) : ℝ) * (2 * (headGain hp' r V * dist x y)) := by
      exact add_le_add_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h two_pos.le)
        (Real.sqrt_nonneg _)) _
    _ = _ := by ring

#print axioms shifted_dist
#print axioms affineQuery_const
#print axioms active_score_eq_key_lane
#print axioms activeHead_eq
#print axioms activeHead_dist_le
#print axioms current_value_apply
#print axioms activeHead_clean_dist_le
#print axioms projectObservations_dist_le
#print axioms firstResidual_dist_le

end
end CoconutDecember.PERunHeadStability
