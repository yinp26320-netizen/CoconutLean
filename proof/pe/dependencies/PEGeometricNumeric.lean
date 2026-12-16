import CertifiedHead
import PEEOSHandoff

/-! B.4–B.6 at a numerical geometric PE row. The first head evaluates
the rational projection matrices on the actual stored hidden input plus
a common rational position coordinate. J.3 reads the inclusive cache
after writing the current K/V on its own online grid. -/

namespace CoconutDecember.PEGeometricNumeric
open scoped BigOperators
open I4 I10 J3 J5

variable {p L : ℕ}

def digitLane (hp : 3 ≤ p) : Fin p := ⟨0, by omega⟩
def bosLane (hp : 3 ≤ p) : Fin p := ⟨1, by omega⟩
def bosSlot (hp : 3 ≤ p) : Fin p := ⟨1, by omega⟩
def digitSlot (hp : 3 ≤ p) : Fin p := ⟨2, by omega⟩

def shifted (y : Fin (p+p) → ℚ) (c : ℚ) : Fin (p+p) → ℚ := fun i => y i + c

private def halfCoeff (k : Fin p) (j : Fin (p+p)) : ℚ :=
  (if j = Fin.castAdd p k then 1/2 else 0) -
    (if j = Fin.natAdd p k then 1/2 else 0)

/-- B.4–B.6, with the paper's one-based coordinate numbers shifted down
by one. The decoder chooses `p = r^2`, where `r` is its fixed query bias. -/
def weights (hp : 3 ≤ p) (r : ℕ) : HeadWeights (p+p) where
  qkDim := p
  valueDim := p
  WQ := 0
  WK := fun i _ => if i = digitLane hp then 1 / ((p+p : ℕ) : ℚ) else 0
  WV := fun i j => if i = digitLane hp then halfCoeff (digitSlot hp) j
    else if i = bosLane hp then halfCoeff (bosSlot hp) j else 0
  bQ := fun i => if i = digitLane hp then (r : ℚ) else 0
  bK := fun _ => 0
  bV := fun _ => 0

theorem projectQuery_const (hp : 3 ≤ p) (r : ℕ) (y : Fin (p+p) → ℚ) (c : ℚ) (i : Fin p) :
    projectQuery (weights hp r) (shifted y c) i = if i = digitLane hp then (r : ℚ) else 0 := by
  simp [projectQuery, rationalAffine, weights]

theorem projectKey_mean (hp : 3 ≤ p) (r : ℕ) (y : Fin (p+p) → ℚ) (c : ℚ) (i : Fin p) :
    (projectKV (weights hp r) (shifted y c)).key i =
      if i = digitLane hp then (∑ j, shifted y c j) / ((p+p : ℕ) : ℚ) else 0 := by
  by_cases hi : i = digitLane hp
  · simp [projectKV, rationalAffine, weights, hi, Matrix.mulVec, dotProduct, ← Finset.mul_sum]
    ring
  · simp [projectKV, rationalAffine, weights, hi, Matrix.mulVec, dotProduct]

private theorem halfCoeff_dot (k : Fin p) (y : Fin (p+p) → ℚ) (c : ℚ) :
    ∑ j, halfCoeff k j * shifted y c j = (y (Fin.castAdd p k) - y (Fin.natAdd p k))/2 := by
  simp [halfCoeff, shifted, sub_mul, Finset.sum_sub_distrib, ite_mul]
  ring

/-- The common offset cancels from the value projection even for a stored
input whose two halves have independent rounding errors. -/
theorem projectValue_halfDiff (hp : 3 ≤ p) (r : ℕ) (y : Fin (p+p) → ℚ)
    (c : ℚ) (i : Fin p) :
    (projectKV (weights hp r) (shifted y c)).value i =
      if i = digitLane hp then PECleanupQ.halfDiffQ y (digitSlot hp)
      else if i = bosLane hp then PECleanupQ.halfDiffQ y (bosSlot hp) else 0 := by
  by_cases hd : i = digitLane hp
  · simp [projectKV, rationalAffine, weights, hd, Matrix.mulVec, dotProduct,
      halfCoeff_dot, PECleanupQ.halfDiffQ]
  · by_cases hb : i = bosLane hp
    · simp [projectKV, rationalAffine, weights, hb, Matrix.mulVec, dotProduct,
        halfCoeff_dot, PECleanupQ.halfDiffQ]
    · simp [projectKV, rationalAffine, weights, hd, hb, Matrix.mulVec, dotProduct]

/-- The executable head uses the shared J.2/J.3/J.4 approximators and the
zero-based history count determines the current one-based row `N+1`. -/
def firstHead {N : ℕ} (hp : 3 ≤ p) (r : ℕ) (R : ℚ) (y : Fin (p+p) → ℚ) (c : ℚ)
    (a len dmax : ℕ) (C : ℕ → ℚ) (M : ℕ → Fin L → ℚ) (j : Fin L)
    (past : Fin N → KV p p) : (Fin (N+1) → KV p p) × (Fin p → ℚ) :=
  certifiedProjectedOnline (weights hp r) R (shifted y c) true a 2 len dmax
    (C (N+1)) (M (N+1)) j past

theorem firstHead_old {N : ℕ} (hp : 3 ≤ p) (r : ℕ) (R : ℚ) (y : Fin (p+p) → ℚ) (c : ℚ)
    (a len dmax : ℕ) (C : ℕ → ℚ) (M : ℕ → Fin L → ℚ) (j : Fin L)
    (past : Fin N → KV p p) (k : Fin N) :
    (firstHead hp r R y c a len dmax C M j past).1 k.castSucc = past k := by
  unfold firstHead certifiedProjectedOnline certifiedHeadStep
  exact writeCache_old _ _ _ _

theorem firstHead_current {N : ℕ} (hp : 3 ≤ p) (r : ℕ) (R : ℚ) (y : Fin (p+p) → ℚ)
    (c : ℚ) (a len dmax : ℕ) (C : ℕ → ℚ) (M : ℕ → Fin L → ℚ) (j : Fin L)
    (past : Fin N → KV p p) :
    (firstHead hp r R y c a len dmax C M j past).1 (Fin.last N) =
      roundKV (PEOnlineCleanup.rowGrid a 2 len (N+1) dmax C M)
        (projectKV (weights hp r) (shifted y c)) := by
  unfold firstHead certifiedProjectedOnline certifiedHeadStep
  exact writeCache_current _ _ _

theorem firstHead_generated_current_zero {N : ℕ} (hp : 3 ≤ p) (r : ℕ) (R : ℚ)
    (y : Fin (p+p) → ℚ) (c : ℚ) (a len dmax : ℕ) (C : ℕ → ℚ)
    (M : ℕ → Fin L → ℚ) (j : Fin L) (past : Fin N → KV p p)
    (hd : y (Fin.castAdd p (digitSlot hp)) = y (Fin.natAdd p (digitSlot hp)))
    (hb : y (Fin.castAdd p (bosSlot hp)) = y (Fin.natAdd p (bosSlot hp))) (i : Fin p) :
    ((firstHead hp r R y c a len dmax C M j past).1 (Fin.last N)).value i = 0 := by
  rw [firstHead_current]
  change J1.roundDown _ ((projectKV (weights hp r) (shifted y c)).value i) = 0
  rw [projectValue_halfDiff]
  simp [PECleanupQ.halfDiffQ, hd, hb]

/-- Nonnegative digit/BOS coordinates with total at most one, in head-lane
order. The shared birth-range proof operates on their real casts. -/
def Good (hp : 3 ≤ p) (v : Fin p → ℚ) : Prop :=
  PEBirthRange.Good ((v (digitLane hp) : ℝ), (v (bosLane hp) : ℝ))

theorem roundKV_good (hp : 3 ≤ p) (bits : ℕ) (fresh : KV p p)
    (h : Good hp fresh.value) : Good hp (roundKV bits fresh).value := by
  unfold Good roundKV
  rw [J4.roundDown_cast, J4.roundDown_cast]
  simpa only [J1.roundDown, PEBirthRange.writeBirth, PEBirthRange.roundDown] using
    (PEBirthRange.writeBirth_good bits h)

theorem certifiedHead_good {N : ℕ} (hp : 3 ≤ p) (τ V : ℚ) (q : Fin p → ℚ)
    (cache : Fin (N+1) → KV p p) (hcache : ∀ j, Good hp (cache j).value) :
    Good hp (certifiedHead τ V q cache) := by
  let scores := headRationalScores τ V q cache
  let b := exponentialBits (N+1) τ V
  let w := expWeights (J2.rationalExp b) scores
  have hw (j : Fin (N+1)) : (0 : ℝ) ≤ (w j : ℝ) := by
    exact_mod_cast expWeights_nonneg _ scores j
  have hpos : ∃ j, 0 < (w j : ℝ) := by
    obtain ⟨j, hj⟩ := shiftScores_exists_zero scores
    exact ⟨j, by simp [w, expWeights, hj]⟩
  have hgood := PEBirthRange.J3_mixedRounded_good (fun j => (w j : ℝ))
    (fun j => (((cache j).value (digitLane hp) : ℝ), ((cache j).value (bosLane hp) : ℝ)))
    hw hpos hcache (vectorBits p τ)
  have hc (i : Fin p) : (certifiedHead τ V q cache i : ℝ) =
      PEBirthRange.roundDown (vectorBits p τ)
        (PEBirthRange.mixChannel (fun j => (w j : ℝ)) (fun j => ((cache j).value i : ℝ))) := by
    change ((J1.roundDown (vectorBits p τ) (ratioRead w (fun j => (cache j).value) i) : ℚ) : ℝ) = _
    rw [J4.roundDown_cast]
    simp [J1.roundDown, PEBirthRange.roundDown, PEBirthRange.mixChannel, ratioRead, Rat.cast_sum]
  unfold Good
  rw [hc, hc]
  exact hgood

/-- A new projected value satisfying the range invariant gives a valid
extended prefix and a bounded executed head result. -/
theorem firstHead_good {N : ℕ} (hp : 3 ≤ p) (r : ℕ) (R : ℚ)
    (y : Fin (p+p) → ℚ) (c : ℚ) (a len dmax : ℕ) (C : ℕ → ℚ)
    (M : ℕ → Fin L → ℚ) (j : Fin L) (past : Fin N → KV p p)
    (hFresh : Good hp (projectKV (weights hp r) (shifted y c)).value)
    (hPast : ∀ k, Good hp (past k).value) :
    let result := firstHead hp r R y c a len dmax C M j past
    (∀ k, Good hp (result.1 k).value) ∧ Good hp result.2 := by
  let result := firstHead hp r R y c a len dmax C M j past
  have hc (k : Fin (N+1)) : Good hp (result.1 k).value := by
    refine Fin.lastCases ?_ (fun i => ?_) k
    · dsimp only [result]
      rw [firstHead_current]
      exact roundKV_good hp _ _ hFresh
    · dsimp only [result]
      rw [firstHead_old]
      exact hPast i
  exact ⟨hc, certifiedHead_good hp _ _ _ result.1 hc⟩

/-- First feedback keeps all historical keys and values, reads the new
zero value on the same row, and preserves the B.4 simplex bound. -/
theorem firstHead_generated {N : ℕ} (hp : 3 ≤ p) (r : ℕ) (R : ℚ)
    (y : Fin (p+p) → ℚ) (c : ℚ) (a len dmax : ℕ) (C : ℕ → ℚ)
    (M : ℕ → Fin L → ℚ) (j : Fin L) (past : Fin N → KV p p)
    (hd : y (Fin.castAdd p (digitSlot hp)) = y (Fin.natAdd p (digitSlot hp)))
    (hb : y (Fin.castAdd p (bosSlot hp)) = y (Fin.natAdd p (bosSlot hp)))
    (hPast : ∀ k, Good hp (past k).value) :
    let result := firstHead hp r R y c a len dmax C M j past
    (∀ k : Fin N, result.1 k.castSucc = past k) ∧
    (∀ i, (result.1 (Fin.last N)).value i = 0) ∧ Good hp result.2 := by
  let result := firstHead hp r R y c a len dmax C M j past
  have ho := firstHead_old hp r R y c a len dmax C M j past
  have hz := firstHead_generated_current_zero hp r R y c a len dmax C M j past hd hb
  have hc (k : Fin (N+1)) : Good hp (result.1 k).value := by
    refine Fin.lastCases ?_ (fun i => ?_) k
    · unfold Good
      rw [hz, hz]
      norm_num [PEBirthRange.Good]
    · dsimp only [result]
      rw [ho]
      exact hPast i
  refine ⟨ho, hz, ?_⟩
  exact certifiedHead_good hp _ _ _ result.1 hc

/-- At EOS there are exactly `n+2` historical entries. Feedback uses the
same actual rational hidden vector produced by `eosWrite` at that row. -/
def firstAfterEOS (hp : 3 ≤ p) (r : ℕ) (R : ℚ) (l : PECleanup.Layout p)
    (K eps : ℚ) (z : Fin (p+p) → ℚ) (c : ℚ) (a n dmax : ℕ) (C : ℕ → ℚ)
    (M : ℕ → Fin L → ℚ) (jLast jFirst : Fin L) (past : Fin (n+2) → KV p p) :
    (Fin (n+2+1) → KV p p) × (Fin p → ℚ) :=
  firstHead hp r R (PEEOSHandoff.eosWrite l K eps z a n dmax C M jLast)
    c a n dmax C M jFirst past

theorem firstAfterEOS_generated (hp : 3 ≤ p) (r : ℕ) (R : ℚ) (l : PECleanup.Layout p)
    (K eps : ℚ) (z : Fin (p+p) → ℚ) (c : ℚ) (a n dmax : ℕ) (C : ℕ → ℚ)
    (M : ℕ → Fin L → ℚ) (jLast jFirst : Fin L) (past : Fin (n+2) → KV p p)
    (hClean : ∀ k : Fin p, k.val < 5 →
      PEEOSHandoff.eosWrite l K eps z a n dmax C M jLast (Fin.castAdd p k) = 0 ∧
      PEEOSHandoff.eosWrite l K eps z a n dmax C M jLast (Fin.natAdd p k) = 0)
    (hPast : ∀ k, Good hp (past k).value) :
    let result := firstAfterEOS hp r R l K eps z c a n dmax C M jLast jFirst past
    (∀ k : Fin (n+2), result.1 k.castSucc = past k) ∧
    (∀ i, (result.1 (Fin.last (n+2))).value i = 0) ∧ Good hp result.2 := by
  have hd := hClean (digitSlot hp) (by norm_num [digitSlot])
  have hb := hClean (bosSlot hp) (by norm_num [bosSlot])
  exact firstHead_generated hp r R _ c a n dmax C M jFirst past
    (hd.1.trans hd.2.symm) (hb.1.trans hb.2.symm) hPast

private def examplePast (i : Fin 2) : KV 4 4 :=
  if i = 0 then ⟨![0, 0, 0, 0], ![0, 1, 0, 0]⟩ else ⟨![-1/4, 0, 0, 0], ![0, 0, 0, 0]⟩

private def exampleHead : (Fin 3 → KV 4 4) × (Fin 4 → ℚ) :=
  firstHead (p := 4) (L := 1) (by decide) 2 1 (fun _ => 0) (-1/3)
    1 0 8 (fun _ => 1) (fun _ _ => 1) 0 examplePast

-- Empty prompt payload has BOS and EOS cache entries. The current key is
-- floored down on row 3's grid, and the old negative key survives unchanged.
#guard (exampleHead.1 1).key 0 = -1/4
#guard (exampleHead.1 2).key 0 < -1/3
#guard (exampleHead.1 2).value 1 = 0
#guard exampleHead.2 0 = 0 ∧ exampleHead.2 1 > 0

#print axioms projectQuery_const
#print axioms projectKey_mean
#print axioms projectValue_halfDiff
#print axioms firstHead_old
#print axioms firstHead_current
#print axioms firstHead_generated_current_zero
#print axioms roundKV_good
#print axioms certifiedHead_good
#print axioms firstHead_good
#print axioms firstHead_generated
#print axioms firstAfterEOS_generated

end CoconutDecember.PEGeometricNumeric
