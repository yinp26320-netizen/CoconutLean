import SameRowCache
import HeadScores
import HeadMixture
import OneSlotSoftmax

/-! (I.10) p. 125, and the same-row KV write / read order of (J.9).
The comparison isolates the error from writing the current K and V.
The numerical evaluator of J.3 can add a separate head evaluation error. -/

namespace CoconutDecember.I10
open I4 J5 PldrLlm
open scoped BigOperators InnerProductSpace

noncomputable def readHead {n k v : ℕ} (σ : ℝ)
    (q : EuclideanSpace ℝ (Fin k)) (cache : Fin n → KV k v) : EuclideanSpace ℝ (Fin v) :=
  mixture (softmax (headScores σ q (fun j => realVector (cache j).key)))
    (fun j => realVector (cache j).value)

noncomputable def writeAndReadHead {n k v : ℕ} (s : ℕ) (σ : ℝ)
    (q : EuclideanSpace ℝ (Fin k)) (past : Fin n → KV k v) (fresh : KV k v) :
    (Fin (n+1) → KV k v) × EuclideanSpace ℝ (Fin v) :=
  let stored := writeCache s past fresh
  (stored, readHead σ q stored)

theorem readHead_norm_le {n k v : ℕ} [NeZero n] (σ : ℝ)
    (q : EuclideanSpace ℝ (Fin k)) (cache : Fin n → KV k v) (V : ℝ)
    (h : ∀ j, ‖realVector (cache j).value‖ ≤ V) :
    ‖readHead σ q cache‖ ≤ V := by
  let scores := headScores σ q (fun j => realVector (cache j).key)
  change ‖∑ j, softmax scores j • realVector (cache j).value‖ ≤ V
  calc
    _ ≤ ∑ j, ‖softmax scores j • realVector (cache j).value‖ := norm_sum_le _ _
    _ ≤ ∑ j, softmax scores j * V := by
      apply Finset.sum_le_sum
      intro j _
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (softmax_pos scores j)]
      exact mul_le_mul_of_nonneg_left (h j) (softmax_pos scores j).le
    _ = V := by rw [← Finset.sum_mul, softmax_sum_one, one_mul]

/-- With only BOS present the exact read is the newly stored value. -/
theorem readHead_bos {k v : ℕ} (s : ℕ) (σ : ℝ)
    (q : EuclideanSpace ℝ (Fin k)) (past : Fin 0 → KV k v) (fresh : KV k v) :
    (writeAndReadHead s σ q past fresh).2 = realVector (roundKV s fresh).value := by
  let scores := headScores σ q (fun j => realVector (writeCache s past fresh j).key)
  change (∑ j : Fin 1, softmax scores j • realVector (writeCache s past fresh j).value) = _
  have h := softmax_sum_one scores
  rw [Fin.sum_univ_one] at h ⊢
  rw [h, one_smul]
  change realVector (writeCache s past fresh (Fin.last 0)).value = _
  rw [writeCache_current]

/-- Equation I.10 for the cache constructed by the actual J.1 write. -/
theorem head_error_after_write {n k v : ℕ} (s : ℕ) (σ Q V ζ : ℝ)
    (q : EuclideanSpace ℝ (Fin k)) (past : Fin n → KV k v) (fresh : KV k v)
    (hσ : 0 ≤ σ) (hQ : ‖q‖ ≤ Q)
    (hV : ∀ j, ‖realVector (idealCache past fresh j).value‖ ≤ V)
    (hk : dist (realVector (roundKV s fresh).key) (realVector fresh.key) ≤ ζ)
    (hv : dist (realVector (roundKV s fresh).value) (realVector fresh.value) ≤ ζ) :
    dist (writeAndReadHead s σ q past fresh).2 (readHead σ q (idealCache past fresh)) ≤
      (1 + 2 * V * σ * Q) * ζ := by
  let j := Fin.last n
  let stored := writeCache s past fresh
  let ideal := idealCache past fresh
  let ks := fun i => realVector (stored i).key
  let kt := fun i => realVector (ideal i).key
  let vs := fun i => realVector (stored i).value
  let vt := fun i => realVector (ideal i).value
  let scoresS := headScores σ q ks
  let scoresT := headScores σ q kt
  have heq (i : Fin (n+1)) (hi : i ≠ j) : stored i = ideal i :=
    writeCache_eq_ideal_off_current s past fresh i hi
  have hsOff (i : Fin (n+1)) (hi : i ≠ j) : scoresS i = scoresT i := by
    change σ * ⟪q, ks i⟫_ℝ = σ * ⟪q, kt i⟫_ℝ
    simp only [ks, kt, heq i hi]
  have hkj : dist (ks j) (kt j) ≤ ζ := by
    simpa only [ks, kt, j, stored, ideal, writeCache_current, idealCache_current] using hk
  have hvj : ‖vs j - vt j‖ ≤ ζ := by
    simpa only [vs, vt, j, stored, ideal, writeCache_current, idealCache_current, dist_eq_norm]
      using hv
  have hgap : |scoresS j - scoresT j| ≤ σ * Q * ζ :=
    headScores_gap σ q ks kt j Q ζ hσ hQ hkj
  have hw := (softmax_one_slot_l1 scoresS scoresT j hsOff).trans
    (mul_le_mul_of_nonneg_left hgap (by norm_num : (0 : ℝ) ≤ 2))
  have hV0 : 0 ≤ V := (norm_nonneg _).trans (hV j)
  change dist (mixture (softmax scoresS) vs) (mixture (softmax scoresT) vt) ≤ _
  rw [dist_eq_norm]
  calc
    _ ≤ ζ + V * ∑ i, |softmax scoresS i - softmax scoresT i| :=
      mixture_write_dist_le (softmax scoresT) (softmax scoresS) vt vs j ζ V
        (fun i => (softmax_pos scoresS i).le) (softmax_sum_one scoresS) hvj
        (fun i hi => by simp only [vs, vt, heq i hi]) hV
    _ ≤ ζ + V * (2 * (σ * Q * ζ)) := add_le_add le_rfl (mul_le_mul_of_nonneg_left hw hV0)
    _ = (1 + 2 * V * σ * Q) * ζ := by ring

#print axioms readHead_norm_le
#print axioms readHead_bos
#print axioms head_error_after_write

/-- The reference query and fresh KV are computed by the model's actual
rational projections. The two old histories are the identical function. -/
theorem projected_head_error_after_write {n d : ℕ}
    (W : HeadWeights d) (R : ℚ) (x : Fin d → ℚ) (s : ℕ) (ζ : ℝ)
    (past : Fin n → KV W.qkDim W.valueDim) (hd : 0 < W.qkDim)
    (hx : ‖realVector x‖ ≤ (R : ℝ))
    (hpast : ∀ j, ‖realVector (past j).value‖ ≤ ((W.bounds R).V : ℝ))
    (hgridK : Real.sqrt (W.qkDim : ℝ) / (2 : ℝ)^s ≤ ζ)
    (hgridV : Real.sqrt (W.valueDim : ℝ) / (2 : ℝ)^s ≤ ζ) :
    dist (writeAndReadHead s W.scale (realVector (projectQuery W x)) past (projectKV W x)).2
      (readHead W.scale (realVector (projectQuery W x)) (idealCache past (projectKV W x))) ≤
      (W.bounds R).analyticG W.scale * ζ := by
  have hQ : ‖realVector (projectQuery W x)‖ ≤ ((W.bounds R).Q : ℝ) := by
    unfold projectQuery
    rw [realVector_rationalAffine]
    exact affine_norm_le W.WQ W.bQ R _ hx
  have hVfresh : ‖realVector (projectKV W x).value‖ ≤ ((W.bounds R).V : ℝ) := by
    change ‖realVector (rationalAffine W.WV W.bV x)‖ ≤ _
    rw [realVector_rationalAffine]
    refine (affine_norm_le W.WV W.bV R _ hx).trans ?_
    change (affineRadius W.WV W.bV R 0 : ℝ) ≤ (affineRadius W.WV W.bV R 1 : ℝ)
    unfold affineRadius
    push_cast
    linarith
  have hv : ∀ j, ‖realVector (idealCache past (projectKV W x) j).value‖ ≤
      ((W.bounds R).V : ℝ) := by
    intro j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simpa only [idealCache_current] using hVfresh
    · simpa only [idealCache_old] using hpast i
  exact head_error_after_write s _ _ _ ζ _ past (projectKV W x)
    (W.scale_bounds hd).1 hQ hv
    ((roundedVector_dist_le s (projectKV W x).key).trans hgridK)
    ((roundedVector_dist_le s (projectKV W x).value).trans hgridV)

/-- Select the persistent grid and layer tolerance using the shared J.5
and J.6 schedule. For PE the model bounds here are evaluated at this row. -/
def headWritePlan {L : ℕ} (pe : Bool) (q dmax : ℕ) (C : ℚ) (M : Fin L → ℚ) (j : Fin L) :
    ℕ × ℚ :=
  if pe then (peStorageBits q dmax C M, peBudget q C (M j))
  else (noPEStorageBits q dmax C M, noPEBudget q C (M j))

private theorem headWritePlan_half {L : ℕ} (pe : Bool) (q d dmax : ℕ) (C : ℚ)
    (M : Fin L → ℚ) (j : Fin L) (hd : d ≤ dmax) (hC : 0 < C) (hM : ∀ j, 0 < M j) :
    Real.sqrt (d : ℝ) / (2 : ℝ)^(headWritePlan pe q dmax C M j).1 ≤
      ((headWritePlan pe q dmax C M j).2 : ℝ) / 2 := by
  cases pe
  · exact noPEStorageBits_halfBudget q d dmax C M j hd hC hM
  · exact peStorageBits_halfBudget q d dmax C M j hd hC hM

/-- With the actual online storage bits the cache-induced head deviation
spends at most G times the storage half-budget. -/
theorem projected_head_online_error {n d L : ℕ}
    (W : HeadWeights d) (R : ℚ) (x : Fin d → ℚ) (pe : Bool) (a k0 len dmax : ℕ)
    (C : ℚ) (M : Fin L → ℚ) (j : Fin L)
    (past : Fin n → KV W.qkDim W.valueDim)
    (hd : 0 < W.qkDim) (hkmax : W.qkDim ≤ dmax) (hvmax : W.valueDim ≤ dmax)
    (hC : 0 < C) (hM : ∀ l, 0 < M l) (hx : ‖realVector x‖ ≤ (R : ℝ))
    (hpast : ∀ j, ‖realVector (past j).value‖ ≤ ((W.bounds R).V : ℝ)) :
    let plan := headWritePlan pe (rowPrecision a k0 len (n+1)) dmax C M j
    dist (writeAndReadHead plan.1 W.scale (realVector (projectQuery W x)) past (projectKV W x)).2
      (readHead W.scale (realVector (projectQuery W x)) (idealCache past (projectKV W x))) ≤
      (W.bounds R).analyticG W.scale * ((plan.2 : ℝ) / 2) := by
  exact projected_head_error_after_write W R x _ _ past hd hx hpast
    (headWritePlan_half pe _ _ dmax C M j hkmax hC hM)
    (headWritePlan_half pe _ _ dmax C M j hvmax hC hM)

/-- Insert the exact read of rounded KV between the numerical J.3 result
and the reference read of exact KV. Its J.3 error is an explicit premise. -/
theorem head_eval_error {d : ℕ} (num stored ref : EuclideanSpace ℝ (Fin d)) (G ζ : ℝ)
    (hEval : dist num stored ≤ ζ) (hWrite : dist stored ref ≤ G * ζ) :
    dist num ref ≤ (G + 1) * ζ := by
  exact (dist_triangle _ _ _).trans ((add_le_add hEval hWrite).trans_eq (by ring))

#print axioms projected_head_error_after_write
#print axioms projected_head_online_error
#print axioms head_eval_error


end CoconutDecember.I10
