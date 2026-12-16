import NormalizeJ4Vector
import RowBudget

/-! §§J.4–J.6 (pp. 129–133). Compute the J.4 parameters for a layer from
its centered norm bound and the per-position budget. The last normalization
uses the shared persistent grid. A working normalization uses the least grid
that meets the vector half-budget. -/

namespace CoconutDecember.J5
open J4 PldrLlm
open scoped BigOperators

noncomputable def centeredNorm {d : ℕ} (x : Fin d → ℚ) : ℝ :=
  ‖(WithLp.toLp 2 (fun i => (centered x i : ℝ)) : EuclideanSpace ℝ (Fin d))‖

private theorem radicand_le_of_norm {d : ℕ} (eps B : ℚ) (x : Fin d → ℚ)
    (hd : 0 < d) (hB : centeredNorm x ≤ (B : ℝ)) :
    radicand eps x ≤ eps + B^2 := by
  have hdq : (1 : ℚ) ≤ (d : ℚ) := by exact_mod_cast hd
  have hsq : centeredNorm x ^ 2 ≤ (B : ℝ)^2 :=
    pow_le_pow_left₀ (norm_nonneg _) hB 2
  rw [centeredNorm, EuclideanSpace.real_norm_sq_eq] at hsq
  change (∑ j, (centered x j : ℝ)^2) ≤ (B : ℝ)^2 at hsq
  have hsum : (∑ j, (centered x j)^2) ≤ B^2 := by exact_mod_cast hsq
  have hs : 0 ≤ ∑ j, (centered x j)^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  unfold radicand
  rw [add_comm eps]
  exact add_le_add ((div_le_self hs hdq).trans hsum) le_rfl

/-- A positive inverse power of two, at most both 1 and ε. -/
def lowerRoot (eps : ℚ) : ℚ := rowUnit (dyadicBits eps)

/-- A power of two that dominates both 2 and the bound ε + B². -/
def upperRoot (eps B : ℚ) : ℚ := 2 ^ guardBits (max 2 (eps + B^2))

def rootTolerance (eps B τ : ℚ) : ℚ :=
  rowUnit (dyadicBits (τ * lowerRoot eps ^ 2 / (2 * max 1 B)))

/-- All coordinates use one rational endpoint and the same output grid. -/
def normalizeOnGrid {d : ℕ} (eps B τ : ℚ) (s : ℕ) (x : Fin d → ℚ) : Fin d → ℚ :=
  let L := lowerRoot eps
  let U := upperRoot eps B
  let δ := rootTolerance eps B τ
  normalize eps x L U δ (bisectionFuel δ L U) s

theorem normalizeOnGrid_error {d : ℕ} (eps B τ : ℚ) (s : ℕ) (x : Fin d → ℚ)
    (hd : 0 < d) (heps : 0 < eps) (hτ : 0 < τ) (hB : centeredNorm x ≤ (B : ℝ))
    (hgrid : Real.sqrt (d : ℝ) / (2 : ℝ)^s ≤ (τ : ℝ)/2) :
    dist (WithLp.toLp 2 (fun i => (normalizeOnGrid eps B τ s x i : ℝ)) :
        EuclideanSpace ℝ (Fin d))
      (WithLp.toLp 2 (lnEps (eps : ℝ) (fun _ => 1) (fun _ => 0) (fun j => (x j : ℝ)))) ≤
      (τ : ℝ) := by
  let L := lowerRoot eps
  let U := upperRoot eps B
  let δ := rootTolerance eps B τ
  have hL : 0 < L := by dsimp [L, lowerRoot, rowUnit]; positivity
  have hLleOne : L ≤ 1 := by
    change 1 / (2 : ℚ)^dyadicBits eps ≤ 1
    apply (div_le_iff₀ (show (0 : ℚ) < 2 ^ dyadicBits eps by positivity)).2
    have hOne : (1 : ℚ) ≤ 2 ^ dyadicBits eps := one_le_pow₀ (by norm_num)
    simpa only [one_mul] using hOne
  have hLeps : L ≤ eps := (dyadicBits_le_iff eps _ heps).1 le_rfl
  have hLsq : L^2 ≤ L := by
    simpa only [pow_two, one_mul] using mul_le_mul_of_nonneg_right hLleOne hL.le
  have hlo : L^2 ≤ eps := hLsq.trans hLeps
  have hUpper : max 2 (eps + B^2) ≤ U :=
    (guardBits_le_iff _ _).1 le_rfl
  have hU : (2 : ℚ) ≤ U := (le_max_left _ _).trans hUpper
  have hhi : radicand eps x ≤ U^2 := by
    have hu0 : 0 ≤ U := by linarith
    have hu1 : 0 ≤ U - 1 := by linarith
    have hu2 : U ≤ U^2 := by nlinarith only [mul_nonneg hu0 hu1]
    exact ((radicand_le_of_norm eps B x hd hB).trans
      ((le_max_right _ _).trans hUpper)).trans hu2
  have hLU : L ≤ U := by linarith
  have hδ : 0 < δ := by dsimp [δ, rootTolerance, rowUnit]; positivity
  have hTol : 0 < τ * L^2 / (2 * max 1 B) := by positivity
  have hBudgetQ : δ ≤ τ * L^2 / (2 * max 1 B) :=
    (dyadicBits_le_iff _ _ hTol).1 le_rfl
  have hbudget : (δ : ℝ) ≤ (τ : ℝ) * (L : ℝ)^2 / (2 * max 1 (B : ℝ)) := by
    exact_mod_cast hBudgetQ
  exact normalize_auto_vector_error eps x L U δ s τ B hL hLU hlo hhi hδ hbudget
    (by simpa only [div_eq_mul_inv, one_mul] using hgrid) hB

/-- The first normalization and intermediate outputs can use the least work
grid for the current layer's tolerance. -/
def normalizeWork {d : ℕ} (eps B τ : ℚ) (x : Fin d → ℚ) : Fin d → ℚ :=
  normalizeOnGrid eps B τ (vectorBits d τ) x

theorem normalizeWork_error {d : ℕ} (eps B τ : ℚ) (x : Fin d → ℚ)
    (hd : 0 < d) (heps : 0 < eps) (hτ : 0 < τ) (hB : centeredNorm x ≤ (B : ℝ)) :
    dist (WithLp.toLp 2 (fun i => (normalizeWork eps B τ x i : ℝ)) :
        EuclideanSpace ℝ (Fin d))
      (WithLp.toLp 2 (lnEps (eps : ℝ) (fun _ => 1) (fun _ => 0) (fun j => (x j : ℝ)))) ≤
      (τ : ℝ) :=
  normalizeOnGrid_error eps B τ _ x hd heps hτ hB ((vectorBits_le_iff d τ _ hτ).1 le_rfl)

/-- J.12 at the current absolute position i. This tolerance is for log B,
before multiplying its error by the PE sensitivity. -/
def peLogTolerance (q i : ℕ) (Cpe : ℚ) : ℚ :=
  rowUnit q / (2 * Cpe * ((i : ℚ) + 1)^3)

def peLogBits (q i : ℕ) (Cpe : ℚ) : ℕ := dyadicBits (peLogTolerance q i Cpe)

theorem peLogBits_le_iff (q i : ℕ) (Cpe : ℚ) (b : ℕ) (hC : 0 < Cpe) :
    peLogBits q i Cpe ≤ b ↔ rowUnit b ≤ peLogTolerance q i Cpe :=
  dyadicBits_le_iff _ _ (by unfold peLogTolerance rowUnit; positivity)

theorem pe_split_budget (q i : ℕ) (Cpe eLog eEval : ℚ) (hC : 0 < Cpe)
    (hLog : eLog ≤ rowUnit (peLogBits q i Cpe)) (hEval : eEval ≤ rowUnit q / 2) :
    Cpe * ((i : ℚ) + 1)^3 * eLog + eEval ≤ rowUnit q := by
  have hBound : eLog ≤ peLogTolerance q i Cpe :=
    hLog.trans ((peLogBits_le_iff q i Cpe _ hC).1 le_rfl)
  unfold peLogTolerance at hBound
  have hHalf := (le_div_iff₀ (show 0 < 2 * Cpe * ((i : ℚ) + 1)^3 by positivity)).1 hBound
  nlinarith only [hHalf, hEval]

/-- The first (or an internal) normalization uses a work grid. Only the
last normalization at the row's output selects the persistent grid. -/
def layerGrid (last : Bool) (d : ℕ) (τ : ℚ) (storageBits : ℕ) : ℕ :=
  if last then storageBits else vectorBits d τ

private theorem layerGrid_halfBudget (last : Bool) (d : ℕ) (τ : ℚ) (storageBits : ℕ)
    (hτ : 0 < τ) (hstorage : Real.sqrt (d : ℝ) / (2 : ℝ)^storageBits ≤ (τ : ℝ)/2) :
    Real.sqrt (d : ℝ) / (2 : ℝ)^(layerGrid last d τ storageBits) ≤ (τ : ℝ)/2 := by
  cases last
  · exact (vectorBits_le_iff d τ _ hτ).1 le_rfl
  · exact hstorage

/-- NoPE effective constants are fixed once for the model. Only q changes
with the prompt length and absolute position. -/
def normalizeNoPERow {d ℓ : ℕ} (a k0 n i dmax : ℕ) (C : ℚ) (M : Fin ℓ → ℚ)
    (j : Fin ℓ) (last : Bool) (eps B : ℚ) (x : Fin d → ℚ) : Fin d → ℚ :=
  let q := rowPrecision a k0 n i
  let τ := noPEBudget q C (M j)
  normalizeOnGrid eps B τ (layerGrid last d τ (noPEStorageBits q dmax C M)) x

theorem normalizeNoPERow_error {d ℓ : ℕ} (a k0 n i dmax : ℕ) (C : ℚ) (M : Fin ℓ → ℚ)
    (j : Fin ℓ) (last : Bool) (eps B : ℚ) (x : Fin d → ℚ)
    (hd : 0 < d) (hmax : d ≤ dmax) (heps : 0 < eps)
    (hC : 0 < C) (hM : ∀ l, 0 < M l) (hB : centeredNorm x ≤ (B : ℝ)) :
    dist (WithLp.toLp 2 (fun k => (normalizeNoPERow a k0 n i dmax C M j last eps B x k : ℝ)) :
        EuclideanSpace ℝ (Fin d))
      (WithLp.toLp 2 (lnEps (eps : ℝ) (fun _ => 1) (fun _ => 0) (fun k => (x k : ℝ)))) ≤
      (noPEBudget (rowPrecision a k0 n i) C (M j) : ℝ) := by
  let q := rowPrecision a k0 n i
  have hMj := hM j
  have hτ : 0 < noPEBudget q C (M j) := by unfold noPEBudget rowUnit; positivity
  exact normalizeOnGrid_error eps B _ _ x hd heps hτ hB
    (layerGrid_halfBudget last _ _ _ hτ (noPEStorageBits_halfBudget q d dmax C M j hmax hC hM))

/-- Geometric PE evaluates the effective bounds at i. The layer allocation
uses half of the row budget, with the other half reserved for PE. -/
def normalizePERow {d ℓ : ℕ} (a k0 n i dmax : ℕ)
    (C : ℕ → ℚ) (M : ℕ → Fin ℓ → ℚ) (j : Fin ℓ) (last : Bool)
    (eps B : ℚ) (x : Fin d → ℚ) : Fin d → ℚ :=
  let q := rowPrecision a k0 n i
  let τ := peBudget q (C i) (M i j)
  normalizeOnGrid eps B τ (layerGrid last d τ (peStorageBits q dmax (C i) (M i))) x

theorem normalizePERow_error {d ℓ : ℕ} (a k0 n i dmax : ℕ)
    (C : ℕ → ℚ) (M : ℕ → Fin ℓ → ℚ) (j : Fin ℓ) (last : Bool)
    (eps B : ℚ) (x : Fin d → ℚ)
    (hd : 0 < d) (hmax : d ≤ dmax) (heps : 0 < eps)
    (hC : 0 < C i) (hM : ∀ l, 0 < M i l) (hB : centeredNorm x ≤ (B : ℝ)) :
    dist (WithLp.toLp 2 (fun k => (normalizePERow a k0 n i dmax C M j last eps B x k : ℝ)) :
        EuclideanSpace ℝ (Fin d))
      (WithLp.toLp 2 (lnEps (eps : ℝ) (fun _ => 1) (fun _ => 0) (fun k => (x k : ℝ)))) ≤
      (peBudget (rowPrecision a k0 n i) (C i) (M i j) : ℝ) := by
  let q := rowPrecision a k0 n i
  have hMj := hM j
  have hτ : 0 < peBudget q (C i) (M i j) := by unfold peBudget rowUnit; positivity
  exact normalizeOnGrid_error eps B _ _ x hd heps hτ hB
    (layerGrid_halfBudget last _ _ _ hτ (peStorageBits_halfBudget q d dmax (C i) (M i) j hmax hC hM))

-- Same prompt parameters and layer, with a fixed NoPE guard and a growing
-- PE guard at the next row. Also execute the last-normalization entry point.
#guard noPEStorageBits (rowPrecision 1 1 0 1) 2 1 (fun _ : Fin 1 => 1) = 5
#guard noPEStorageBits (rowPrecision 1 1 0 2) 2 1 (fun _ : Fin 1 => 1) = 6
#guard peStorageBits (rowPrecision 1 1 0 1) 2 1 (fun _ : Fin 1 => 1) = 6
#guard peStorageBits (rowPrecision 1 1 0 2) 2 2 (fun _ : Fin 1 => 1) = 8
#guard normalizeNoPERow 1 1 0 1 2 1 (fun _ : Fin 1 => 1) 0 true 3 2 (![1, -1]) 1 = -(1/2)
#guard normalizePERow 1 1 0 2 2 (fun i => (i : ℚ)) (fun _ (_ : Fin 1) => 1)
  0 true 3 2 (![1, -1]) 1 = -(1/2)

#print axioms normalizeNoPERow_error
#print axioms normalizePERow_error
#print axioms normalizeOnGrid_error
#print axioms normalizeWork_error
#print axioms peLogBits_le_iff
#print axioms pe_split_budget

end CoconutDecember.J5
