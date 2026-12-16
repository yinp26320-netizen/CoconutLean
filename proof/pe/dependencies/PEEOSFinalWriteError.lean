import PEEOSPhase
import PEFirstBlockError

/-! B.4's final output comparison follows from the last-FFN entrance
comparison once that entrance lies in the A.7 plateaus. -/
namespace CoconutDecember.PEEOSFinalWriteError

open A7 PECleanup PEEOSMargins PEFirstFeedback I4 I10 J5
open scoped BigOperators

variable {p L : ℕ}

private theorem clean_error_on_plateaus (l : Layout p) (q : Fin p) (v ref : V p) (δ : ℝ)
    (hr : Reference l q ref) (ha : ¬ kept l l.accept)
    (haRef : ref l.accept = if q ∈ l.accepting then ref l.carrier else 0)
    (hp : Plateaus l q v) (he : ∀ i, |v i - ref i| ≤ δ) (j : Fin p) :
    |clean l v j - ref j| ≤ δ := by
  by_cases hk : kept l j
  · simpa only [clean_preserves l v j hk] using he j
  have hδ : 0 ≤ δ := (abs_nonneg _).trans (he l.carrier)
  by_cases hacc : j = l.accept
  · subst j
    rw [accept_of_plateau l v q ha hp.positive hp.control, haRef]
    split_ifs
    · exact he l.carrier
    · simpa using hδ
  by_cases hcontrol : j ∈ l.controls
  · simp only [clean, hk, hacc, hcontrol, if_false, if_true]
    rw [controls_of_plateau l v q hp.positive hp.control j hcontrol, hr.control j hcontrol]
    split_ifs
    · exact he l.carrier
    · simpa using hδ
  rw [clean_other_plateau l v j hk hacc hcontrol hp.positive hp.total_gt
    (hp.other j hk hacc hcontrol), hr.other j hk hacc hcontrol]
  by_cases hrun : j = l.run
  · simpa only [base, hrun, if_true, one_mul] using he l.carrier
  · simpa only [base, hrun, if_false, zero_mul, sub_self, abs_zero] using hδ

/-- A coordinatewise error δ at the cleanup FFN entrance becomes at most
|K|δ at its paired residual. Both physical halves may err independently. -/
theorem cleanupResidual_error (l : Layout p) (q : Fin p)
    (z : V (p+p)) (ref : V p) (δ K : ℝ)
    (hr : Reference l q ref) (ha : ¬ kept l l.accept)
    (haRef : ref l.accept = if q ∈ l.accepting then ref l.carrier else 0)
    (hδ : δ ≤ ref l.carrier / (32 * ((l.controls.card : ℝ) + 1)))
    (he : ∀ i, |z i - pair ref i| ≤ δ) (i : Fin (p+p)) :
    |residual l K z i - (K • pair ref) i| ≤ |K| * δ := by
  have hp := plateaus_of_physical_error l q z ref δ hr he hδ
  have hv (j : Fin p) : |halfDiff z j - ref j| ≤ δ := by
    have h := halfDiff_error z (pair ref) δ he j
    rwa [show halfDiff (pair ref) j = ref j by
      simp only [halfDiff, pair, Fin.append_left, Fin.append_right]
      ring] at h
  have hclean (j : Fin p) : |clean l (halfDiff z) j - ref j| ≤ δ :=
    clean_error_on_plateaus l q _ ref δ hr ha haRef hp hv j
  rw [residual_clean]
  simp only [Pi.smul_apply, smul_eq_mul, ← mul_sub, abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg K)
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simpa only [pair, Fin.append_left] using hclean j
  · simpa only [pair, Fin.append_right, neg_sub_neg, abs_sub_comm (ref _)] using hclean j

/-- A.7 plus the actual final J.6 stored normalization derives the
post-cleanup output comparison from the pre-FFN entrance certificate. -/
theorem eosWrite_from_entrance (l : Layout p) (q : Fin p) (K eps : ℚ)
    (z : Fin (p+p) → ℚ) (a n dmax : ℕ)
    (C : ℕ → ℚ) (M : ℕ → Fin L → ℚ) (layer : Fin L) (ref : V p) (δ : ℝ)
    (hd : 0 < p+p) (hmax : p+p ≤ dmax) (heps : 0 < eps)
    (hC : 0 < C (n+2)) (hM : ∀ k, 0 < M (n+2) k)
    (hr : Reference l q ref) (ha : ¬ kept l l.accept)
    (haRef : ref l.accept = if q ∈ l.accepting then ref l.carrier else 0)
    (hδ : δ ≤ ref l.carrier / (32 * ((l.controls.card : ℝ) + 1)))
    (he : ∀ i, |(z i : ℝ) - pair ref i| ≤ δ) :
    let τ := (peBudget (rowPrecision a 2 n (n+2)) (C (n+2)) (M (n+2) layer) : ℝ)
    dist (realVector (PEEOSHandoff.eosWrite l K eps z a n dmax C M layer))
      (exactNormalize eps (WithLp.toLp 2 ((K : ℝ) • pair ref))) ≤
      τ + Real.sqrt (p+p : ℕ) * (|(K : ℝ)| * δ) / Real.sqrt eps := by
  have : NeZero (p+p) := ⟨hd.ne'⟩
  let x := residual l (K : ℝ) (fun k => (z k : ℝ))
  let y := (K : ℝ) • pair ref
  have hδ0 := (abs_nonneg _).trans (he (⟨0, hd⟩ : Fin (p+p)))
  have hdist := PEFirstBlockError.euclidean_le_of_coordinate_le x y
    (|(K : ℝ)| * δ) (mul_nonneg (abs_nonneg _) hδ0)
    (cleanupResidual_error l q _ ref δ K hr ha haRef hδ he)
  have hexact := exactNormalize_dist_le (eps : ℝ) (by exact_mod_cast heps)
    (WithLp.toLp 2 x) (WithLp.toLp 2 y)
  have hwrite := PEOnlineCleanup.cleanupPERow_error l K eps z a 2 n (n+2) dmax C M layer
    hd hmax heps hC hM
  exact (dist_triangle _ (exactNormalize eps (WithLp.toLp 2 x)) _).trans
    (add_le_add hwrite (hexact.trans (div_le_div_of_nonneg_right hdist (Real.sqrt_nonneg _))))

/-- Both stack ratios and the actual positive carrier now follow from
one entrance certificate and the exact post-cleanup scale margin. -/
theorem eosWrite_handoff_from_entrance [NeZero p] (l : Layout p) (q : Fin p) (K eps : ℚ)
    (z : Fin (p+p) → ℚ) (a n dmax : ℕ)
    (C : ℕ → ℚ) (M : ℕ → Fin L → ℚ) (layer : Fin L) (ref : V p) (δ left right : ℝ)
    (hmax : p+p ≤ dmax) (heps : 0 < eps) (hC : 0 < C (n+2)) (hM : ∀ k, 0 < M (n+2) k)
    (hr : Reference l q ref) (ha : ¬ kept l l.accept)
    (haRef : ref l.accept = if q ∈ l.accepting then ref l.carrier else 0)
    (hlayout : ∀ k, kept l k ∨ k = l.accept ∨ k ∈ l.controls ∨ k = l.run → 5 ≤ k.val)
    (hleft : ref l.leftStack = ref l.carrier * left)
    (hright : ref l.rightStack = ref l.carrier * right) (hl : |left| ≤ 1) (hs : |right| ≤ 1)
    (hδ : δ ≤ ref l.carrier / (32 * ((l.controls.card : ℝ) + 1)))
    (he : ∀ i, |(z i : ℝ) - pair ref i| ≤ δ) :
    let κ := scale eps 1 (K : ℝ) (halfMoment ref) * ref l.carrier
    let τ := (peBudget (rowPrecision a 2 n (n+2)) (C (n+2)) (M (n+2) layer) : ℝ)
    let η := τ + Real.sqrt (p+p : ℕ) * (|(K : ℝ)| * δ) / Real.sqrt eps
    let yQ := PEEOSHandoff.eosWrite l K eps z a n dmax C M layer
    let y : V (p+p) := fun i => yQ i
    1/2 ≤ κ → η ≤ 1/4 →
    (∀ k : Fin p, k.val < 5 → yQ (Fin.castAdd p k) = 0 ∧ yQ (Fin.natAdd p k) = 0) ∧
    (1/4 ≤ positive y l.carrier ∧
      |positive y l.leftStack / positive y l.carrier - left| ≤ 8*η ∧
      |positive y l.rightStack / positive y l.carrier - right| ≤ 8*η) ∧
    PEObservation.readout l yQ = if q ∈ l.accepting then yQ (Fin.castAdd p l.carrier) else 0 := by
  dsimp only
  intro hκ hη
  have hd : 0 < p+p := by have := Nat.pos_of_ne_zero (NeZero.ne p); omega
  let γ := scale eps 1 (K : ℝ) (halfMoment ref)
  let κ := γ * ref l.carrier
  let η := (peBudget (rowPrecision a 2 n (n+2)) (C (n+2)) (M (n+2) layer) : ℝ) +
    Real.sqrt (p+p : ℕ) * (|(K : ℝ)| * δ) / Real.sqrt eps
  let yQ := PEEOSHandoff.eosWrite l K eps z a n dmax C M layer
  let y : V (p+p) := fun i => yQ i
  have hout := eosWrite_from_entrance l q K eps z a n dmax C M layer ref δ hd hmax heps hC hM
    hr ha haRef hδ he
  have hscale : exactNormalize eps (WithLp.toLp 2 ((K : ℝ) • pair ref)) =
      (WithLp.toLp 2 (γ • pair ref) : EuclideanSpace ℝ (Fin (p+p))) := by
    exact congrArg (WithLp.toLp 2) (paired_layerNorm ref eps 1 (K : ℝ))
  dsimp only at hout
  rw [hscale] at hout
  have hcoord (k : Fin p) : |positive y k - γ * ref k| ≤ η := by
    have h := (PiLp.dist_apply_le (realVector yQ)
      (WithLp.toLp 2 (γ • pair ref) : EuclideanSpace ℝ (Fin (p+p))) (Fin.castAdd p k)).trans hout
    simpa only [Real.dist_eq, realVector, PiLp.toLp_apply, Pi.smul_apply, smul_eq_mul,
      pair, Fin.append_left, positive] using h
  apply PEEOSHandoff.eosWrite_handoff l K eps z a n dmax C M layer q ref δ η κ left right
    hr hlayout ha hδ he hκ hη hl hs (hcoord l.carrier)
  · simpa only [hleft, ← mul_assoc, κ] using hcoord l.leftStack
  · simpa only [hright, ← mul_assoc, κ] using hcoord l.rightStack

/-- The last-FFN entrance certificate also supplies the exact zero
premise of the first actual feedback, with no extra write certificate. -/
theorem feedbackOnline_from_entrance {n : ℕ} (plan : PEGeometricPrefix.Plan p L)
    (w : Fin n → Bool) (B Cpe : ℚ) (l : Layout p) (q : Fin p) (eps K : ℚ)
    (z : Fin (p+p) → ℚ) (last : Fin L) (ref : V p) (δ : ℝ)
    (hm : 2 ≤ plan.m) (hr : Reference l q ref)
    (hlayout : ∀ k, kept l k ∨ k = l.accept ∨ k ∈ l.controls ∨ k = l.run → 5 ≤ k.val)
    (hδ : δ ≤ ref l.carrier / (32 * ((l.controls.card : ℝ) + 1)))
    (he : ∀ i, |(z i : ℝ) - pair ref i| ≤ δ) :
    let res := PEGeometricOnline.feedbackOnline plan w B Cpe l eps K z last
    (∀ k : Fin (n+2), res.1 k.castSucc =
      PEGeometricPrefix.promptCache (PEGeometricOnline.withOnlineOffset plan B Cpe n) w k) ∧
    (∀ i, (res.1 (Fin.last (n+2))).value i = 0) ∧ PEGeometricNumeric.Good plan.hp res.2 := by
  refine PEGeometricOnline.feedbackOnline_clean plan w B Cpe l eps K z last hm ?_
  let v := halfDiff (fun i => (z i : ℝ))
  have hp := plateaus_of_physical_error l q (fun i => (z i : ℝ)) ref δ hr he hδ
  intro k hk
  have hreserved := leading_reserved l hlayout k hk
  have hv : |v k| < 2 * v l.carrier := by
    obtain ⟨hkeep, hacc, hcontrol, hrun⟩ := hreserved
    have h := hp.other k hkeep hacc hcontrol
    simpa only [v, base, hrun, if_false, zero_mul, sub_zero] using h
  exact PEOnlineCleanup.cleanupPERow_written_zero l K eps z plan.a 2 n (n+2) plan.dmax
    plan.C plan.M last k hreserved hp.positive hp.total_gt hv

#print axioms cleanupResidual_error
#print axioms eosWrite_from_entrance
#print axioms eosWrite_handoff_from_entrance
#print axioms feedbackOnline_from_entrance

end CoconutDecember.PEEOSFinalWriteError
