import EffectiveNetwork

/-! The inclusive source set in I.4 (p. 125) and J.5 (p. 130).
A row appends its rounded key and value, then reads the extended prefix.
Past coordinates retain the rational values written at their own rows. -/

namespace CoconutDecember.I10
open scoped BigOperators

structure KV (k v : ℕ) where
  key : Fin k → ℚ
  value : Fin v → ℚ

def rationalAffine {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)
    (x : Fin n → ℚ) : Fin m → ℚ :=
  fun i => W.mulVec x i + b i

noncomputable def realVector {n : ℕ} (x : Fin n → ℚ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i => (x i : ℝ))

theorem realVector_rationalAffine {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ) (x : Fin n → ℚ) :
    realVector (rationalAffine W b x) = I4.affineProjection W b (fun j => (x j : ℝ)) := by
  ext i
  change ((W.mulVec x i + b i : ℚ) : ℝ) =
    (W.map (fun y => (y : ℝ))).mulVec (fun j => (x j : ℝ)) i + (b i : ℝ)
  simp [Matrix.mulVec, dotProduct, Rat.cast_sum]

def projectKV {d : ℕ} (W : I4.HeadWeights d) (x : Fin d → ℚ) : KV W.qkDim W.valueDim :=
  ⟨rationalAffine W.WK W.bK x, rationalAffine W.WV W.bV x⟩

def projectQuery {d : ℕ} (W : I4.HeadWeights d) (x : Fin d → ℚ) : Fin W.qkDim → ℚ :=
  rationalAffine W.WQ W.bQ x

def roundKV {k v : ℕ} (s : ℕ) (fresh : KV k v) : KV k v :=
  ⟨fun j => J1.roundDown s (fresh.key j), fun j => J1.roundDown s (fresh.value j)⟩

def idealCache {n k v : ℕ} (past : Fin n → KV k v) (fresh : KV k v) : Fin (n+1) → KV k v :=
  Fin.snoc past fresh

def writeCache {n k v : ℕ} (s : ℕ) (past : Fin n → KV k v) (fresh : KV k v) :
    Fin (n+1) → KV k v :=
  Fin.snoc past (roundKV s fresh)

@[simp] theorem idealCache_old {n k v : ℕ} (past : Fin n → KV k v) (fresh : KV k v) (j : Fin n) :
    idealCache past fresh j.castSucc = past j := Fin.snoc_castSucc _ _ _

@[simp] theorem idealCache_current {n k v : ℕ} (past : Fin n → KV k v) (fresh : KV k v) :
    idealCache past fresh (Fin.last n) = fresh := Fin.snoc_last _ _

@[simp] theorem writeCache_old {n k v : ℕ} (s : ℕ) (past : Fin n → KV k v)
    (fresh : KV k v) (j : Fin n) :
    writeCache s past fresh j.castSucc = past j := Fin.snoc_castSucc _ _ _

@[simp] theorem writeCache_current {n k v : ℕ} (s : ℕ) (past : Fin n → KV k v)
    (fresh : KV k v) :
    writeCache s past fresh (Fin.last n) = roundKV s fresh := Fin.snoc_last _ _

theorem writeCache_eq_ideal_off_current {n k v : ℕ} (s : ℕ) (past : Fin n → KV k v)
    (fresh : KV k v) (j : Fin (n+1)) (h : j ≠ Fin.last n) :
    writeCache s past fresh j = idealCache past fresh j := by
  revert h
  refine Fin.lastCases ?_ (fun i _ => ?_) j
  · exact fun h => False.elim (h rfl)
  · simp

private def exampleFresh : KV 1 1 := ⟨![1/3], ![-(1/3)]⟩
private def examplePast : Fin 1 → KV 1 1 := fun _ => ⟨![1/3], ![1/3]⟩

-- The earlier key stays at its old value while the current key and value
-- use the same new grid, including the negative floor case.
#guard (writeCache 2 examplePast exampleFresh (0 : Fin 2)).key 0 = 1/3
#guard (writeCache 2 examplePast exampleFresh (Fin.last 1)).key 0 = 1/4
#guard (writeCache 2 examplePast exampleFresh (Fin.last 1)).value 0 = -(1/2)

#print axioms realVector_rationalAffine
#print axioms writeCache_old
#print axioms writeCache_current
#print axioms writeCache_eq_ideal_off_current

end CoconutDecember.I10
