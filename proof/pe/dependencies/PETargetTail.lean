import PETargetGroup
import PEEOSScaleBudget
import PEEOSFinalWriteError

/-! J.5 propagation through three fixed target computation blocks and
the first LayerNorm of the cleanup block, all on the EOS row. -/
namespace CoconutDecember.PETargetTail

open A7 I4 I10 J5 PETargetGroup
open scoped BigOperators

variable {p r r₁ r₂ r₃ L : ℕ}

def planAtEOS (a n dmax : ℕ) (C : ℚ) (M : Fin L → ℚ) (j : Fin L) : ℕ × ℚ :=
  headWritePlan true (rowPrecision a 2 n (n+2)) dmax C M j

def layerQ (g : Circuit p r) (K eps : ℚ) (a n dmax : ℕ) (C : ℚ)
    (M : Fin L → ℚ) (j : Fin L) (x : Fin (p+p) → ℚ) : Fin (p+p) → ℚ :=
  rationalLayerTail (g.layer K) (LayerBiases.zero _) eps (planAtEOS a n dmax C M j) false x

noncomputable def dyadicUnit (a n : ℕ) : ℝ := 1 / (2:ℝ)^(a*(n+2)^2)

theorem eosBudget_le_dyadicUnit (a n dmax : ℕ) (C : ℚ) (M : Fin L → ℚ) (j : Fin L)
    (hC : 1 ≤ C) (hM : ∀ i, 1 ≤ M i) :
    ((planAtEOS a n dmax C M j).2 : ℝ) ≤ dyadicUnit a n := by
  let q := rowPrecision a 2 n (n+2)
  have hC0 : 0 < C := zero_lt_one.trans_le hC
  have hrow : 0 ≤ rowUnit q := by unfold rowUnit; positivity
  have hτQ : peBudget q C (M j) ≤ rowUnit q := by
    unfold peBudget
    exact (div_le_self (by positivity : 0 ≤ rowUnit q / 2 / C) (hM j)).trans
      ((div_le_self (by positivity : 0 ≤ rowUnit q / 2) hC).trans
        (div_le_self hrow (by norm_num)))
  exact (show ((planAtEOS a n dmax C M j).2 : ℝ) ≤ (rowUnit q : ℝ) from
    by exact_mod_cast hτQ).trans (PEPrefillBound.row_error_unit_le a n (n+1))

def propagateGain (g : Circuit p r) (K eps E : ℚ) : ℚ :=
  let W := g.layer K
  1 + residualGain (matrixBound W.W1) (matrixBound W.W2) * max 1 (1/eps) +
    twoNormGain eps (matrixBound W.W1) (matrixBound W.W2) * E

/-- The local J.5 comparison for the two actual normalizations and the
rational A.7 FFN. The coefficient depends on the model and the previous
coefficient only. -/
theorem layer_error [NeZero (p+p)] (g : Circuit p r) (K eps E : ℚ)
    (a n dmax : ℕ) (C : ℚ) (M : Fin L → ℚ) (j : Fin L)
    (x : Fin (p+p) → ℚ) (y : EuclideanSpace ℝ (Fin (p+p)))
    (hmax : p+p ≤ dmax) (heps : 0 < eps) (hC : 1 ≤ C) (hM : ∀ l, 1 ≤ M l)
    (hxy : dist (realVector x) y ≤ (E : ℝ) * dyadicUnit a n) :
    dist (realVector (layerQ g K eps a n dmax C M j x))
      (exactLayerTail (g.layer K) (LayerBiases.zero _) eps y) ≤
      (propagateGain g K eps E : ℝ) * dyadicUnit a n := by
  let W := g.layer K
  let τ : ℝ := (planAtEOS a n dmax C M j).2
  let G : ℝ := residualGain (matrixBound W.W1) (matrixBound W.W2)
  let T : ℝ := twoNormGain eps (matrixBound W.W1) (matrixBound W.W2)
  let δ := dyadicUnit a n
  have hτ : τ ≤ δ := eosBudget_le_dyadicUnit a n dmax C M j hC hM
  have he : 0 < (eps : ℝ) := by exact_mod_cast heps
  have hδ : 0 ≤ δ := by dsimp [δ, dyadicUnit]; positivity
  have h₁ := matrixBound_nonneg W.W1
  have h₂ := matrixBound_nonneg W.W2
  have hG : 0 ≤ G := by
    dsimp only [G]
    exact_mod_cast (show 0 ≤ residualGain (matrixBound W.W1) (matrixBound W.W2) by
      unfold residualGain
      positivity)
  have hT : 0 ≤ T := by
    dsimp only [T]
    exact_mod_cast twoNormGain_nonneg eps _ _ heps.le h₁ h₂
  have hLocal : G*τ/Real.sqrt eps ≤ G*max 1 (1/(eps:ℝ))*δ := by
    rw [div_eq_mul_one_div]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hτ hG)
        (by positivity : 0 ≤ 1 / Real.sqrt (eps:ℝ))).trans
      ((mul_le_mul_of_nonneg_left (invSqrt_le_rational eps he) (mul_nonneg hG hδ)).trans_eq
        (by ring))
  have hn := rationalLayerTail_error W (LayerBiases.zero W) true a 2 n (n+2) dmax C M j
    false eps x hmax heps (zero_lt_one.trans_le hC) (fun l => zero_lt_one.trans_le (hM l))
  have he' := (exactLayerTail_dist_le W (LayerBiases.zero W) eps heps (realVector x) y).trans
    (mul_le_mul_of_nonneg_left hxy hT)
  refine (dist_triangle _ (exactLayerTail W (LayerBiases.zero W) eps (realVector x)) _).trans
    ((add_le_add (hn.trans (add_le_add hτ hLocal)) he').trans_eq ?_)
  dsimp only [G, T, δ]
  unfold propagateGain
  push_cast
  ring

def layersQ (g₁ : Circuit p r₁) (g₂ : Circuit p r₂) (g₃ : Circuit p r₃)
    (K eps : ℚ) (a n dmax : ℕ) (C : ℚ) (M : Fin L → ℚ) (j₁ j₂ j₃ : Fin L)
    (x : Fin (p+p) → ℚ) : Fin (p+p) → ℚ :=
  layerQ g₃ K eps a n dmax C M j₃
    (layerQ g₂ K eps a n dmax C M j₂ (layerQ g₁ K eps a n dmax C M j₁ x))

noncomputable def layers (g₁ : Circuit p r₁) (g₂ : Circuit p r₂) (g₃ : Circuit p r₃)
    (K eps : ℚ) (x : EuclideanSpace ℝ (Fin (p+p))) : EuclideanSpace ℝ (Fin (p+p)) :=
  exactLayerTail (g₃.layer K) (LayerBiases.zero _) eps
    (exactLayerTail (g₂.layer K) (LayerBiases.zero _) eps
      (exactLayerTail (g₁.layer K) (LayerBiases.zero _) eps x))

def layersGain (g₁ : Circuit p r₁) (g₂ : Circuit p r₂) (g₃ : Circuit p r₃)
    (K eps E : ℚ) : ℚ :=
  propagateGain g₃ K eps (propagateGain g₂ K eps (propagateGain g₁ K eps E))

theorem layers_error [NeZero (p+p)] (g₁ : Circuit p r₁) (g₂ : Circuit p r₂)
    (g₃ : Circuit p r₃) (K eps E : ℚ) (a n dmax : ℕ) (C : ℚ) (M : Fin L → ℚ)
    (j₁ j₂ j₃ : Fin L) (x : Fin (p+p) → ℚ) (y : EuclideanSpace ℝ (Fin (p+p)))
    (hmax : p+p ≤ dmax) (heps : 0 < eps) (hC : 1 ≤ C) (hM : ∀ l, 1 ≤ M l)
    (hxy : dist (realVector x) y ≤ (E : ℝ) * dyadicUnit a n) :
    dist (realVector (layersQ g₁ g₂ g₃ K eps a n dmax C M j₁ j₂ j₃ x))
      (layers g₁ g₂ g₃ K eps y) ≤ (layersGain g₁ g₂ g₃ K eps E : ℝ) * dyadicUnit a n :=
  layer_error g₃ K eps _ a n dmax C M j₃ _ _ hmax heps hC hM
    (layer_error g₂ K eps _ a n dmax C M j₂ _ _ hmax heps hC hM
      (layer_error g₁ K eps E a n dmax C M j₁ x y hmax heps hC hM hxy))

def cleanupInputQ (g₁ : Circuit p r₁) (g₂ : Circuit p r₂) (g₃ : Circuit p r₃)
    (K eps : ℚ) (a n dmax : ℕ) (C : ℚ) (M : Fin L → ℚ) (j₁ j₂ j₃ last : Fin L)
    (x : Fin (p+p) → ℚ) : Fin (p+p) → ℚ :=
  normalizeWithPlan (planAtEOS a n dmax C M last) false eps
    (layersQ g₁ g₂ g₃ K eps a n dmax C M j₁ j₂ j₃ x)

def cleanupInputGain (g₁ : Circuit p r₁) (g₂ : Circuit p r₂) (g₃ : Circuit p r₃)
    (K eps E : ℚ) : ℚ :=
  1 + max 1 (1/eps) * layersGain g₁ g₂ g₃ K eps E

/-- Error at the input to the final cleanup FFN, after the cleanup
block's first work-grid normalization. -/
theorem cleanupInput_error [NeZero (p+p)] (g₁ : Circuit p r₁) (g₂ : Circuit p r₂)
    (g₃ : Circuit p r₃) (K eps E : ℚ) (a n dmax : ℕ) (C : ℚ) (M : Fin L → ℚ)
    (j₁ j₂ j₃ last : Fin L) (x : Fin (p+p) → ℚ) (y : EuclideanSpace ℝ (Fin (p+p)))
    (hmax : p+p ≤ dmax) (heps : 0 < eps) (hC : 1 ≤ C) (hM : ∀ l, 1 ≤ M l)
    (hxy : dist (realVector x) y ≤ (E : ℝ) * dyadicUnit a n) :
    dist (realVector (cleanupInputQ g₁ g₂ g₃ K eps a n dmax C M j₁ j₂ j₃ last x))
      (exactNormalize eps (layers g₁ g₂ g₃ K eps y)) ≤
      (cleanupInputGain g₁ g₂ g₃ K eps E : ℝ) * dyadicUnit a n := by
  let rx := layersQ g₁ g₂ g₃ K eps a n dmax C M j₁ j₂ j₃ x
  let ry := layers g₁ g₂ g₃ K eps y
  let δ := dyadicUnit a n
  let G : ℝ := layersGain g₁ g₂ g₃ K eps E
  have he : 0 < (eps : ℝ) := by exact_mod_cast heps
  have hxy' : dist (realVector rx) ry ≤ G * δ :=
    layers_error g₁ g₂ g₃ K eps E a n dmax C M j₁ j₂ j₃ x y hmax heps hC hM hxy
  have hG : 0 ≤ G * δ := dist_nonneg.trans hxy'
  have hLoc := normalizeWithPlan_error true a 2 n (n+2) dmax C M last false eps rx
    hmax heps (zero_lt_one.trans_le hC) (fun l => zero_lt_one.trans_le (hM l))
  have hτ := eosBudget_le_dyadicUnit a n dmax C M last hC hM
  have hExact := exactNormalize_dist_le eps he (realVector rx) ry
  have hChange : dist (exactNormalize eps (realVector rx)) (exactNormalize eps ry) ≤
      max 1 (1/(eps:ℝ)) * (G * δ) := by
    apply hExact.trans
    rw [div_eq_mul_one_div]
    exact (mul_le_mul_of_nonneg_right hxy' (by positivity : 0 ≤ 1 / Real.sqrt (eps:ℝ))).trans
      ((mul_le_mul_of_nonneg_left (invSqrt_le_rational eps he) hG).trans_eq (mul_comm _ _))
  refine (dist_triangle _ (exactNormalize eps (realVector rx)) _).trans
    ((add_le_add (hLoc.trans hτ) hChange).trans_eq ?_)
  dsimp only [G, δ]
  unfold cleanupInputGain
  push_cast
  ring

theorem halfMoment_le_one [NeZero p] (v : V p) (hv : ∀ i, |v i| ≤ 1) : halfMoment v ≤ 1 := by
  have hp : 0 < (p : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (NeZero.ne p))
  unfold halfMoment
  apply (div_le_iff₀ hp).2
  rw [one_mul]
  calc
    _ ≤ ∑ _ : Fin p, (1:ℝ) := by
      apply Finset.sum_le_sum
      intro i _
      simpa only [sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg _) (hv i) 2
    _ = _ := by simp

private theorem layer_on_pair_margin [NeZero p] (g : Circuit p r) (K eps : ℚ)
    (x : V p) (κ : ℝ) (heps : 0 < eps) (hK : 0 < K) (hκ : 0 < κ)
    (hκ₂ : κ⁻¹^2 ≤ 2) (hx : halfMoment x ≤ 1) (hy : halfMoment (g.logical x) ≤ 1)
    (hg : 4*(eps:ℝ) ≤ (K:ℝ)^2) (hge : 4*(eps:ℝ)^2 ≤ (K:ℝ)^2) :
    ∃ κ' : ℝ, 0 < κ' ∧ κ'⁻¹^2 ≤ 2 ∧
      exactLayerTail (g.layer K) (LayerBiases.zero _) eps (WithLp.toLp 2 (κ • pair x)) =
        WithLp.toLp 2 (κ' • pair (g.logical x)) := by
  obtain ⟨κ', hp, hy', heq⟩ := exactTail_on_pair g eps K κ x heps hK hκ
  have he : 0 < (eps:ℝ) := by exact_mod_cast heps
  have hk : 0 < (K:ℝ) := by exact_mod_cast hK
  have hs := doublePostLN_A5 x (g.logical x) eps K κ he hk hκ
  have hm := (PEEOSScaleBudget.pureCompute_margin x (g.logical x) eps K κ
    he hk hκ hx hy hg hge hκ₂).2
  exact ⟨κ', hp, (heq.trans hs.symm).trans_le hm, hy'⟩

/-- Three actual POST-LN groups preserve the B.3 bound whenever their
four successive logical states have half-moment at most one. -/
theorem layers_on_pair [NeZero p] (g₁ : Circuit p r₁) (g₂ : Circuit p r₂)
    (g₃ : Circuit p r₃) (K eps : ℚ) (x : V p) (κ : ℝ)
    (heps : 0 < eps) (hK : 0 < K) (hκ : 0 < κ) (hκ₂ : κ⁻¹^2 ≤ 2)
    (h₀ : halfMoment x ≤ 1) (h₁ : halfMoment (g₁.logical x) ≤ 1)
    (h₂ : halfMoment (g₂.logical (g₁.logical x)) ≤ 1)
    (h₃ : halfMoment (g₃.logical (g₂.logical (g₁.logical x))) ≤ 1)
    (hg : 4*(eps:ℝ) ≤ (K:ℝ)^2) (hge : 4*(eps:ℝ)^2 ≤ (K:ℝ)^2) :
    ∃ κ' : ℝ, 0 < κ' ∧ κ'⁻¹^2 ≤ 2 ∧
      layers g₁ g₂ g₃ K eps (WithLp.toLp 2 (κ • pair x)) =
        WithLp.toLp 2 (κ' • pair (g₃.logical (g₂.logical (g₁.logical x)))) := by
  obtain ⟨κ₁, hp₁, hb₁, hy₁⟩ := layer_on_pair_margin g₁ K eps x κ heps hK hκ hκ₂ h₀ h₁ hg hge
  obtain ⟨κ₂, hp₂, hb₂, hy₂⟩ := layer_on_pair_margin g₂ K eps (g₁.logical x) κ₁ heps hK
    hp₁ hb₁ h₁ h₂ hg hge
  obtain ⟨κ₃, hp₃, hb₃, hy₃⟩ := layer_on_pair_margin g₃ K eps (g₂.logical (g₁.logical x)) κ₂
    heps hK hp₂ hb₂ h₂ h₃ hg hge
  exact ⟨κ₃, hp₃, hb₃, by unfold layers; rw [hy₁, hy₂, hy₃]⟩

/-- A single precision coefficient for a fixed base, error majorant and
tolerance. The factor B^(n+4) is reserved for the stack handoff. -/
def eosCoefficient (B E tol : ℚ) : ℕ := guardBits B + dyadicBits (tol / max 1 E)

theorem eosCoefficient_error (B E tol : ℚ) (hB : 1 ≤ B) (htol : 0 < tol) (n : ℕ) :
    (E : ℝ) * dyadicUnit (eosCoefficient B E tol) n ≤ (tol : ℝ) / (B : ℝ)^(n+4) := by
  let G : ℚ := max 1 E
  let b := guardBits B
  let s := dyadicBits (tol / G)
  let N := (n+2)^2
  have hGQ : 0 < G := zero_lt_one.trans_le (le_max_left _ _)
  have hG : 0 < (G : ℝ) := by exact_mod_cast hGQ
  have hBr : 0 < (B : ℝ) := by exact_mod_cast zero_lt_one.trans_le hB
  have hbp : (B : ℝ) ≤ (2 : ℝ)^b := by exact_mod_cast guardBits_spec B
  have hsp : (1:ℝ) / (2:ℝ)^s ≤ (tol : ℝ) / (G : ℝ) := by
    have h := dyadicBits_spec (tol / G) (div_pos htol hGQ)
    change (1:ℚ) / (2:ℚ)^s ≤ tol / G at h
    simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_pow, Rat.cast_ofNat] using
      (Rat.cast_le (K := ℝ)).2 h
  have hN : n+4 ≤ N := by
    unfold N
    nlinarith only [Nat.zero_le n, Nat.zero_le (n^2)]
  have hN' : 1 ≤ N := (by omega : 1 ≤ n+4).trans hN
  have hExp : b*(n+4)+s ≤ (b+s)*N := by
    rw [Nat.add_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_left b hN)
      (by simpa only [Nat.mul_one] using Nat.mul_le_mul_left s hN')
  have hden : (2:ℝ)^s * (B:ℝ)^(n+4) ≤ (2:ℝ)^((b+s)*N) := by
    calc
      _ ≤ (2:ℝ)^s * ((2:ℝ)^b)^(n+4) := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hBr.le hbp _) (by positivity)
      _ = (2:ℝ)^(b*(n+4)+s) := by rw [← pow_mul, pow_add, mul_comm]
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) hExp
  have hδ : dyadicUnit (eosCoefficient B E tol) n ≤ (1/(2:ℝ)^s)/(B:ℝ)^(n+4) := by
    change (1:ℝ) / (2:ℝ)^((b+s)*N) ≤ _
    rw [div_div]
    exact one_div_le_one_div_of_le (by positivity) hden
  calc
    _ ≤ (G:ℝ) * dyadicUnit (eosCoefficient B E tol) n :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast le_max_right (1:ℚ) E)
        (by unfold dyadicUnit; positivity)
    _ ≤ (G:ℝ) * ((1/(2:ℝ)^s)/(B:ℝ)^(n+4)) := mul_le_mul_of_nonneg_left hδ hG.le
    _ = ((G:ℝ) * (1/(2:ℝ)^s))/(B:ℝ)^(n+4) := by ring
    _ ≤ _ := div_le_div_of_nonneg_right
      ((mul_le_mul_of_nonneg_left hsp hG.le).trans_eq (by field_simp)) (by positivity)

def finalWriteGain (p : ℕ) (K eps E : ℚ) : ℚ :=
  1 + ((p+p : ℕ) : ℚ) * |K| * max 1 E * max 1 (1/eps)

theorem finalWriteGain_bound (hp : 0 < p) (K eps E : ℚ) (heps : 0 < eps)
    (δ τ : ℝ) (hδ : 0 ≤ δ) (hτ : τ ≤ δ) :
    τ + Real.sqrt (p+p : ℕ) * (|(K : ℝ)| * ((E:ℝ)*δ)) / Real.sqrt eps ≤
      (finalWriteGain p K eps E : ℝ) * δ := by
  let d := ((p+p : ℕ) : ℝ)
  let g : ℝ := (max 1 E : ℚ)
  have hd : 1 ≤ d := by dsimp only [d]; exact_mod_cast (show 1 ≤ p+p by omega)
  have hg : 0 ≤ g := (Rat.cast_nonneg (K := ℝ)).2 (le_trans zero_le_one (le_max_left _ _))
  have he : 0 < (eps : ℝ) := by exact_mod_cast heps
  have hcoe : (E:ℝ) ≤ g := (Rat.cast_le (K := ℝ)).2 (le_max_right (1:ℚ) E)
  have hmul : Real.sqrt d * (|(K : ℝ)| * ((E:ℝ)*δ)) ≤ d * (|(K:ℝ)| * (g*δ)) := by
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hcoe hδ) (abs_nonneg _)) (Real.sqrt_nonneg _)).trans ?_
    exact mul_le_mul_of_nonneg_right (Real.sqrt_le_self_iff.2 (Or.inr hd)) (by positivity)
  change τ + Real.sqrt d * (|(K : ℝ)| * ((E:ℝ)*δ)) / Real.sqrt eps ≤ _
  rw [div_eq_mul_one_div]
  refine (add_le_add hτ ((mul_le_mul_of_nonneg_right hmul
    (by positivity : 0 ≤ 1 / Real.sqrt (eps:ℝ))).trans
    (mul_le_mul_of_nonneg_left (invSqrt_le_rational eps he) (by positivity)))).trans_eq ?_
  dsimp only [d, g]
  unfold finalWriteGain
  push_cast
  ring

def eosSchedule (p controls : ℕ) (B K eps E : ℚ) : ℕ :=
  eosCoefficient B (max E (finalWriteGain p K eps E)) (PEEOSMargins.handoffTarget eps controls)

/-- Both EOS precision checks use the same coefficient at every input
length. The output tolerance retains the exponential stack margin. -/
theorem eosSchedule_margins (hp : 0 < p) (controls : ℕ) (B K eps E : ℚ)
    (n dmax : ℕ) (C : ℚ) (M : Fin L → ℚ) (last : Fin L)
    (hB : 1 ≤ B) (heps : 0 < eps) (hC : 1 ≤ C) (hM : ∀ i, 1 ≤ M i) :
    let a := eosSchedule p controls B K eps E
    let δ := dyadicUnit a n
    let tol : ℝ := PEEOSMargins.handoffTarget eps controls
    let τ := ((planAtEOS a n dmax C M last).2 : ℝ)
    let η := τ + Real.sqrt (p+p : ℕ) * (|(K:ℝ)| * ((E:ℝ)*δ)) / Real.sqrt eps
    (E:ℝ)*δ ≤ tol ∧ η ≤ tol / (B:ℝ)^(n+4) ∧ η ≤ 1/4 := by
  let a := eosSchedule p controls B K eps E
  let δ := dyadicUnit a n
  let tol : ℚ := PEEOSMargins.handoffTarget eps controls
  let G := finalWriteGain p K eps E
  let τ : ℝ := (planAtEOS a n dmax C M last).2
  have hδ : 0 ≤ δ := by dsimp [δ, dyadicUnit]; positivity
  have ht := PEEOSMargins.handoffTarget_bounds eps controls (1/(2+2*(eps:ℝ))) heps le_rfl
  have hgoal : (max E G : ℚ) * δ ≤ (tol:ℝ) / (B:ℝ)^(n+4) :=
    eosCoefficient_error B (max E G) tol hB ht.1 n
  have hBr : (1:ℝ) ≤ B := by exact_mod_cast hB
  have htol : (tol:ℝ) / (B:ℝ)^(n+4) ≤ (tol:ℝ) :=
    div_le_self (by exact_mod_cast ht.1.le) (one_le_pow₀ hBr)
  have hE : (E:ℝ)*δ ≤ (tol:ℝ) :=
    ((mul_le_mul_of_nonneg_right (by exact_mod_cast le_max_left E G) hδ).trans hgoal).trans htol
  have hτ : τ ≤ δ := eosBudget_le_dyadicUnit a n dmax C M last hC hM
  have hη := (finalWriteGain_bound hp K eps E heps δ τ hδ hτ).trans
    ((mul_le_mul_of_nonneg_right (by exact_mod_cast le_max_right E G) hδ).trans hgoal)
  exact ⟨hE, hη, hη.trans (htol.trans ht.2.1)⟩

private def pairedIdentity : Circuit 1 0 := ⟨1, 0, 0⟩

-- Exercise the full-input matrix FFN between two actual J.5 work-grid writes.
private def checkLayer := layerQ pairedIdentity 2 1 0 0 2 1
  (fun _ : Fin 1 => 1) 0 ![1, -1]

#guard 0 < checkLayer 0 ∧ checkLayer 1 < 0

#print axioms eosBudget_le_dyadicUnit
#print axioms layer_error
#print axioms layers_error
#print axioms cleanupInput_error
#print axioms halfMoment_le_one
#print axioms layers_on_pair
#print axioms eosCoefficient_error
#print axioms finalWriteGain_bound
#print axioms eosSchedule_margins

end CoconutDecember.PETargetTail
