import RationalMatrices
import OnlineNormalize

/-! Appendix I.1, pp. 122–123, (I.1)–(I.2), and I.5, p. 127.
Use executable rational sums of absolute entries for affine radii. -/
namespace CoconutDecember.I4

open PldrLlm

/-- (I.2): choose margin 0 for exact Q and 1 for a stored K or V. -/
def affineRadius {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)
    (R margin : ℚ) : ℚ :=
  matrixBound W * R + biasBound b + margin

theorem affineRadius_nonneg {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)
    {R margin : ℚ} (hR : 0 ≤ R) (hmargin : 0 ≤ margin) : 0 ≤ affineRadius W b R margin :=
  add_nonneg (add_nonneg (mul_nonneg (matrixBound_nonneg W) hR) (biasBound_nonneg b)) hmargin

noncomputable def affineProjection {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)
    (x : Fin n → ℝ) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 (fun i => (W.map (fun w => (w : ℝ))).mulVec x i + (b i : ℝ))

theorem affine_norm_le {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)
    (R : ℚ) (x : Fin n → ℝ)
    (hx : ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin n))‖ ≤ (R : ℝ)) :
    ‖affineProjection W b x‖ ≤ (affineRadius W b R 0 : ℝ) := by
  let y : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 ((W.map (fun w => (w : ℝ))).mulVec x)
  let z : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (fun i => (b i : ℝ))
  have hW : (0 : ℝ) ≤ (matrixBound W : ℝ) := by exact_mod_cast matrixBound_nonneg W
  have hy : ‖y‖ ≤ (matrixBound W : ℝ) * (R : ℝ) :=
    (norm_mulVec_le_matrixBound W x).trans (mul_le_mul_of_nonneg_left hx hW)
  change ‖y + z‖ ≤ _
  simpa [affineRadius] using (norm_add_le y z).trans (add_le_add hy (norm_cast_le_biasBound b))

/-- A write within the indicated Euclidean margin preserves the I.2 radius. -/
theorem stored_affine_norm_le {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)
    (R margin : ℚ) (x : Fin n → ℝ) (stored : EuclideanSpace ℝ (Fin m))
    (hx : ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin n))‖ ≤ (R : ℝ))
    (hwrite : dist stored (affineProjection W b x) ≤ (margin : ℝ)) :
    ‖stored‖ ≤ (affineRadius W b R margin : ℝ) := by
  have h := (norm_le_norm_add_const_of_dist_le hwrite).trans
    (add_le_add_left (affine_norm_le W b R x hx) (margin : ℝ))
  simpa [affineRadius] using h

/-- A rational upper bound for the current J.4 centered-vector norm. -/
def centeredBound {d : ℕ} (x : Fin d → ℚ) : ℚ := biasBound (J4.centered x)

theorem centeredNorm_le_centeredBound {d : ℕ} (x : Fin d → ℚ) :
    J5.centeredNorm x ≤ (centeredBound x : ℝ) := norm_cast_le_biasBound (J4.centered x)

/-- A rational choice for the paper's normalized-output radius with write margin one. -/
def normalizedRadius (d : ℕ) : ℚ := (d : ℚ) + 1

/-- (I.1), using the squared-norm identity for the pinned PLDR implementation. -/
theorem normalized_norm_le_sqrt {d : ℕ} [NeZero d] (x : Fin d → ℝ) (eps : ℝ) (heps : 0 < eps) :
    ‖(WithLp.toLp 2 (lnEps eps (fun _ => 1) (fun _ => 0) x) : EuclideanSpace ℝ (Fin d))‖ ≤
      Real.sqrt (d : ℝ) := by
  apply Real.le_sqrt_of_sq_le
  rw [EuclideanSpace.real_norm_sq_eq]
  simp only [lnEps, one_mul, add_zero]
  rw [sum_sq_normalized x heps]
  apply (div_le_iff₀ (add_pos_of_nonneg_of_pos (rowVar_nonneg x) heps)).2
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right heps.le) (Nat.cast_nonneg d)

theorem stored_normalized_norm_le {d : ℕ} [NeZero d] (x : Fin d → ℝ) (eps : ℝ)
    (heps : 0 < eps) (stored : EuclideanSpace ℝ (Fin d))
    (hwrite : dist stored (WithLp.toLp 2 (lnEps eps (fun _ => 1) (fun _ => 0) x)) ≤ 1) :
    ‖stored‖ ≤ (normalizedRadius d : ℝ) := by
  have hd : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne d)
  have hs : Real.sqrt (d : ℝ) ≤ d := Real.sqrt_le_self_iff.2 (Or.inr hd)
  have hn := (normalized_norm_le_sqrt x eps heps).trans hs
  simpa [normalizedRadius] using
    (norm_le_norm_add_const_of_dist_le hwrite).trans (add_le_add_left hn 1)

#print axioms affine_norm_le
#print axioms stored_affine_norm_le
#print axioms centeredNorm_le_centeredBound
#print axioms normalized_norm_le_sqrt
#print axioms stored_normalized_norm_le

end CoconutDecember.I4
