import Coconut.PostLN
import Mathlib.Analysis.Complex.Exponential

/-! A standard one-head incremental block. Fin (t+1) includes the current position.
The immutable prefix is extended with KV computed from the layer input before reading.
This is exact-real semantics only; no floating point or rational approximation occurs. -/
namespace Coconut

open scoped BigOperators

structure KV (d : ℕ) where
  key : Vec d
  value : Vec d

abbrev Cache (t d : ℕ) := Fin t → KV d

structure Head (p d : ℕ) where
  width_pos : 0 < d
  WQ : Matrix (Fin d) (Fin p ⊕ Fin p) ℚ
  WK : Matrix (Fin d) (Fin p ⊕ Fin p) ℚ
  WV : Matrix (Fin d) (Fin p ⊕ Fin p) ℚ
  bQ : Fin d → ℚ
  bK : Fin d → ℚ
  bV : Fin d → ℚ

noncomputable def query {p d : ℕ} (h : Head p d) (x : Phys p) : Vec d :=
  qmul h.WQ x + fun i => (h.bQ i : ℝ)

noncomputable def bornKV {p d : ℕ} (h : Head p d) (x : Phys p) : KV d :=
  ⟨qmul h.WK x + fun i => (h.bK i : ℝ), qmul h.WV x + fun i => (h.bV i : ℝ)⟩

def appendKV {t d : ℕ} (old : Cache t d) (current : KV d) : Cache (t + 1) d :=
  Fin.lastCases current old

theorem appendKV_old {t d : ℕ} (old : Cache t d) (current : KV d) (j : Fin t) :
    appendKV old current j.castSucc = old j := by simp [appendKV]

theorem appendKV_current {t d : ℕ} (old : Cache t d) (current : KV d) :
    appendKV old current (Fin.last t) = current := by simp [appendKV]

noncomputable def score {d : ℕ} (q k : Vec d) : ℝ :=
  (∑ i, q i * k i) / Real.sqrt (d : ℝ)

noncomputable def partition {t : ℕ} (s : Fin (t + 1) → ℝ) : ℝ := ∑ j, Real.exp (s j)

noncomputable def softmax {t : ℕ} (s : Fin (t + 1) → ℝ) (j : Fin (t + 1)) : ℝ :=
  Real.exp (s j) / partition s

theorem partition_pos {t : ℕ} (s : Fin (t + 1) → ℝ) : 0 < partition s := by
  apply Finset.sum_pos
  · intro i _
    exact Real.exp_pos _
  · exact ⟨Fin.last t, Finset.mem_univ _⟩

theorem softmax_pos {t : ℕ} (s : Fin (t + 1) → ℝ) (j : Fin (t + 1)) :
    0 < softmax s j := div_pos (Real.exp_pos _) (partition_pos s)

theorem softmax_sum {t : ℕ} (s : Fin (t + 1) → ℝ) : ∑ j, softmax s j = 1 := by
  simp only [softmax, div_eq_mul_inv, ← Finset.sum_mul]
  exact mul_inv_cancel₀ (ne_of_gt (partition_pos s))

noncomputable def attention {t p d : ℕ} (h : Head p d) (old : Cache t d) (x : Phys p) : Vec d :=
  let written := appendKV old (bornKV h x)
  let scores := fun j => score (query h x) (written j).key
  fun i => ∑ j, softmax scores j * (written j).value i

noncomputable def standardBlock {t p d r : ℕ} (eps K : ℚ) (h : Head p d)
    (WO : Matrix (Fin p ⊕ Fin p) (Fin d) ℚ)
    (A : Matrix (Fin p) (Fin p) ℚ) (C : Matrix (Fin r) (Fin p) ℚ)
    (D : Matrix (Fin p) (Fin r) ℚ) (old : Cache t d) (x : Phys p) : Phys p × Cache (t + 1) d :=
  let y := layerNorm eps (x + qmul WO (attention h old x))
  (layerNorm eps (y + ffn K A C D y), appendKV old (bornKV h x))

theorem standardBlock_cache_old {t p d r : ℕ} (eps K : ℚ) (h : Head p d)
    (WO : Matrix (Fin p ⊕ Fin p) (Fin d) ℚ)
    (A : Matrix (Fin p) (Fin p) ℚ) (C : Matrix (Fin r) (Fin p) ℚ)
    (D : Matrix (Fin p) (Fin r) ℚ) (old : Cache t d) (x : Phys p) (j : Fin t) :
    (standardBlock eps K h WO A C D old x).2 j.castSucc = old j := by
  exact appendKV_old old (bornKV h x) j

theorem standardBlock_cache_current {t p d r : ℕ} (eps K : ℚ) (h : Head p d)
    (WO : Matrix (Fin p ⊕ Fin p) (Fin d) ℚ)
    (A : Matrix (Fin p) (Fin p) ℚ) (C : Matrix (Fin r) (Fin p) ℚ)
    (D : Matrix (Fin p) (Fin r) ℚ) (old : Cache t d) (x : Phys p) :
    (standardBlock eps K h WO A C D old x).2 (Fin.last t) = bornKV h x := by
  exact appendKV_current old (bornKV h x)

theorem standardBlock_zero_projection {t p d r : ℕ} (eps K : ℚ) (h : Head p d)
    (A : Matrix (Fin p) (Fin p) ℚ) (C : Matrix (Fin r) (Fin p) ℚ)
    (D : Matrix (Fin p) (Fin r) ℚ) (old : Cache t d) (x : Phys p) :
    (standardBlock eps K h 0 A C D old x).1 = computationBlock eps K A C D x := by
  have hz : qmul (0 : Matrix (Fin p ⊕ Fin p) (Fin d) ℚ) (attention h old x) = 0 := by
    funext i
    simp [qmul]
  simp only [standardBlock, hz, add_zero, computationBlock]

theorem standardBlock_pair {t p d r : ℕ} (hp : 0 < p) {eps K : ℚ}
    (heps : 0 < eps) (hK : 0 < K) (h : Head p d)
    (A : Matrix (Fin p) (Fin p) ℚ) (C : Matrix (Fin r) (Fin p) ℚ)
    (D : Matrix (Fin p) (Fin r) ℚ) (old : Cache t d) {c : ℝ} (hc : 0 < c) (v : Vec p) :
    (standardBlock eps K h 0 A C D old (c • pair v)).1 =
      nextScale eps K A C D c v • pair (source A C D v) := by
  rw [standardBlock_zero_projection]
  exact computationBlock_pair hp heps hK A C D hc v

/-- The entire hidden vector is copied without rescaling or interpretation. -/
def feedback {p : ℕ} (x : Phys p) : Phys p := x

theorem feedback_all_coordinates {p : ℕ} (x : Phys p) (i : Fin p ⊕ Fin p) :
    feedback x i = x i := rfl

end Coconut
