import Coconut.Semantics

/-! A finite sequence of fixed rational groups. Each physical group is the actual
two-normalization block already proved in PostLN. No source state is a parameter
of compilation, and no assertion is made about nonzero history-reading blocks. -/
namespace Coconut.Groups

structure Group (p r : ℕ) where
  A : Matrix (Fin p) (Fin p) ℚ
  C : Matrix (Fin r) (Fin p) ℚ
  D : Matrix (Fin p) (Fin r) ℚ

noncomputable def eval {p r : ℕ} (g : Group p r) (v : Vec p) : Vec p :=
  source g.A g.C g.D v

def weights {p r : ℕ} (K : ℚ) (g : Group p r) :
    Matrix (Hidden p r) (Fin p ⊕ Fin p) ℚ × Matrix (Fin p ⊕ Fin p) (Hidden p r) ℚ :=
  (firstWeights g.C, secondWeights K g.A g.D)

noncomputable def run {p r : ℕ} : List (Group p r) → Vec p → Vec p
  | [], v => v
  | g :: gs, v => run gs (eval g v)

noncomputable def runBlocks {p r : ℕ} (eps K : ℚ) : List (Group p r) → Phys p → Phys p
  | [], x => x
  | g :: gs, x => runBlocks eps K gs (computationBlock eps K g.A g.C g.D x)

noncomputable def runScale {p r : ℕ} (eps K : ℚ) : List (Group p r) → ℝ → Vec p → ℝ
  | [], c, _ => c
  | g :: gs, c, v => runScale eps K gs (nextScale eps K g.A g.C g.D c v) (eval g v)

theorem run_append {p r : ℕ} (xs ys : List (Group p r)) (v : Vec p) :
    run (xs ++ ys) v = run ys (run xs v) := by
  induction xs generalizing v with
  | nil => rfl
  | cons g gs ih => exact ih (eval g v)

theorem runBlocks_append {p r : ℕ} (eps K : ℚ) (xs ys : List (Group p r)) (x : Phys p) :
    runBlocks eps K (xs ++ ys) x = runBlocks eps K ys (runBlocks eps K xs x) := by
  induction xs generalizing x with
  | nil => rfl
  | cons g gs ih => exact ih (computationBlock eps K g.A g.C g.D x)

theorem runScale_pos {p r : ℕ} (eps K : ℚ) (heps : 0 < eps) (hK : 0 < K)
    (gs : List (Group p r)) {c : ℝ} (hc : 0 < c) (v : Vec p) :
    0 < runScale eps K gs c v := by
  induction gs generalizing c v with
  | nil => exact hc
  | cons g gs ih => exact ih (nextScale_pos heps hK g.A g.C g.D hc v) (eval g v)

theorem runBlocks_pair {p r : ℕ} (hp : 0 < p) (eps K : ℚ) (heps : 0 < eps) (hK : 0 < K)
    (gs : List (Group p r)) {c : ℝ} (hc : 0 < c) (v : Vec p) :
    runBlocks eps K gs (c • pair v) = runScale eps K gs c v • pair (run gs v) := by
  induction gs generalizing c v with
  | nil => rfl
  | cons g gs ih =>
    simp only [runBlocks, run, runScale]
    rw [computationBlock_pair hp heps hK g.A g.C g.D hc]
    exact ih (nextScale_pos heps hK g.A g.C g.D hc v) (eval g v)

/-- Literal standard one-head blocks with a distinct old cache for each layer.
New caches are retained. This models one position through these computation groups,
not multi-position loading or a proof that arbitrary supplied histories are reachable. -/
noncomputable def runStandard {t p r d : ℕ} (eps K : ℚ)
    (heads : ℕ → Head p d) (past : ℕ → Cache t d) :
    List (Group p r) → ℕ → Phys p → Phys p × List (Cache (t + 1) d)
  | [], _, x => (x, [])
  | g :: gs, offset, x =>
    let current := standardBlock eps K (heads offset) 0 g.A g.C g.D (past offset) x
    let rest := runStandard eps K heads past gs (offset + 1) current.1
    (rest.1, current.2 :: rest.2)

theorem runStandard_output {t p r d : ℕ} (eps K : ℚ)
    (heads : ℕ → Head p d) (past : ℕ → Cache t d) (gs : List (Group p r))
    (offset : ℕ) (x : Phys p) :
    (runStandard eps K heads past gs offset x).1 = runBlocks eps K gs x := by
  induction gs generalizing offset x with
  | nil => rfl
  | cons g gs ih =>
    simp only [runStandard, runBlocks]
    rw [ih, standardBlock_zero_projection]

theorem runStandard_cache_count {t p r d : ℕ} (eps K : ℚ)
    (heads : ℕ → Head p d) (past : ℕ → Cache t d) (gs : List (Group p r))
    (offset : ℕ) (x : Phys p) :
    (runStandard eps K heads past gs offset x).2.length = gs.length := by
  induction gs generalizing offset x with
  | nil => rfl
  | cons g gs ih => simp only [runStandard, List.length_cons, ih]

theorem runStandard_pair {t p r d : ℕ} (hp : 0 < p) (eps K : ℚ)
    (heps : 0 < eps) (hK : 0 < K) (heads : ℕ → Head p d) (past : ℕ → Cache t d)
    (gs : List (Group p r)) (offset : ℕ) {c : ℝ} (hc : 0 < c) (v : Vec p) :
    (runStandard eps K heads past gs offset (c • pair v)).1 =
      runScale eps K gs c v • pair (run gs v) := by
  rw [runStandard_output]
  exact runBlocks_pair hp eps K heps hK gs hc v

theorem physical_dimension (p : ℕ) : Fintype.card (Fin p ⊕ Fin p) = 2 * p := by simp; omega

theorem hidden_dimension (p r : ℕ) : Fintype.card (Hidden p r) = 2 * p + r := by
  simp [Hidden]
  omega

end Coconut.Groups
