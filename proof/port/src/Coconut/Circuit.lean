import Coconut.Groups

/-! A finite layered source-circuit interface and its actual matrix compiler.
Each layer reads the previous register vector and simultaneously writes a fixed set.
Compilation masks matrix rows, preserving all other registers. Final commit copies
selected old values and clears the rest simultaneously. No correctness field is stored. -/
namespace Coconut.Circuit

open scoped BigOperators

structure Layer (p r : ℕ) where
  writes : Finset (Fin p)
  linear : Matrix (Fin p) (Fin p) ℚ
  reluInput : Matrix (Fin r) (Fin p) ℚ
  reluOutput : Matrix (Fin p) (Fin r) ℚ

/-- Independent source semantics: a parallel assignment from a snapshot of v. -/
noncomputable def evalLayer {p r : ℕ} (L : Layer p r) (v : Vec p) : Vec p :=
  fun i => if i ∈ L.writes then
    qmul L.linear v i + qmul L.reluOutput (fun j => relu (qmul L.reluInput v j)) i
  else v i

/-- Unwritten rows become identity rows with zero nonlinear contribution. -/
def compileLayer {p r : ℕ} (L : Layer p r) : Groups.Group p r where
  A i j := if i ∈ L.writes then L.linear i j else if i = j then 1 else 0
  C := L.reluInput
  D i j := if i ∈ L.writes then L.reluOutput i j else 0

theorem compileLayer_eval {p r : ℕ} (L : Layer p r) (v : Vec p) :
    Groups.eval (compileLayer L) v = evalLayer L v := by
  funext i
  by_cases hi : i ∈ L.writes
  · simp [Groups.eval, source, compileLayer, evalLayer, qmul, hi]
  · simp [Groups.eval, source, compileLayer, evalLayer, qmul, hi]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      simp [Ne.symm hji]
    · simp

theorem layer_keeps {p r : ℕ} (L : Layer p r) (i : Fin p) (hi : i ∉ L.writes) (v : Vec p) :
    evalLayer L v i = v i := by simp [evalLayer, hi]

noncomputable def runLayers {p r : ℕ} : List (Layer p r) → Vec p → Vec p
  | [], v => v
  | L :: ls, v => runLayers ls (evalLayer L v)

theorem compileLayers_eval {p r : ℕ} (ls : List (Layer p r)) (v : Vec p) :
    Groups.run (ls.map compileLayer) v = runLayers ls v := by
  induction ls generalizing v with
  | nil => rfl
  | cons L ls ih =>
    simp only [List.map_cons, Groups.run, runLayers]
    rw [compileLayer_eval, ih]

theorem runLayers_append {p r : ℕ} (xs ys : List (Layer p r)) (v : Vec p) :
    runLayers (xs ++ ys) v = runLayers ys (runLayers xs v) := by
  induction xs generalizing v with
  | nil => rfl
  | cons L ls ih => exact ih (evalLayer L v)

theorem runLayers_keeps {p r : ℕ} (ls : List (Layer p r)) (i : Fin p) :
    (∀ L ∈ ls, i ∉ L.writes) → ∀ v : Vec p, runLayers ls v i = v i := by
  induction ls with
  | nil => intro _ v; rfl
  | cons L ls ih =>
    intro hkeep v
    have ht : ∀ L' ∈ ls, i ∉ L'.writes := by
      intro L' hL'
      exact hkeep L' (List.mem_cons_of_mem L hL')
    change runLayers ls (evalLayer L v) i = v i
    rw [ih ht, layer_keeps L i (hkeep L (List.mem_cons_self))]

theorem prefix_keeps {p r : ℕ} (ls : List (Layer p r)) (i : Fin p)
    (hkeep : ∀ L ∈ ls, i ∉ L.writes) (n : ℕ) (v : Vec p) :
    runLayers (ls.take n) v i = v i := by
  apply runLayers_keeps
  intro L hL
  exact hkeep L (List.mem_of_mem_take hL)

/-- Some j copies the pre-commit register j; none clears the destination. -/
abbrev Commit (p : ℕ) := Fin p → Option (Fin p)

def evalCommit {p : ℕ} (f : Commit p) (v : Vec p) : Vec p :=
  fun i => match f i with | none => 0 | some j => v j

def commitMatrix {p : ℕ} (f : Commit p) : Matrix (Fin p) (Fin p) ℚ :=
  fun i j => match f i with | none => 0 | some k => if k = j then 1 else 0

def compileCommit {p r : ℕ} (f : Commit p) : Groups.Group p r :=
  ⟨commitMatrix f, 0, 0⟩

theorem compileCommit_eval {p r : ℕ} (f : Commit p) (v : Vec p) :
    Groups.eval (compileCommit (r := r) f) v = evalCommit f v := by
  funext i
  cases hi : f i <;>
    simp [Groups.eval, source, compileCommit, commitMatrix, evalCommit, qmul, hi, apply_ite]

structure Program (p r : ℕ) where
  layers : List (Layer p r)
  commit : Commit p

noncomputable def eval {p r : ℕ} (P : Program p r) (v : Vec p) : Vec p :=
  evalCommit P.commit (runLayers P.layers v)

def compile {p r : ℕ} (P : Program p r) : List (Groups.Group p r) :=
  P.layers.map compileLayer ++ [compileCommit P.commit]

theorem compile_eval {p r : ℕ} (P : Program p r) (v : Vec p) :
    Groups.run (compile P) v = eval P v := by
  rw [compile, Groups.run_append, compileLayers_eval]
  simp only [Groups.run, compileCommit_eval, eval]

theorem compile_length {p r : ℕ} (P : Program p r) : (compile P).length = P.layers.length + 1 := by
  simp [compile]

/-- These are actual rational W1/W2 arrays. P and K are the only compiler inputs. -/
def compileWeights {p r : ℕ} (K : ℚ) (P : Program p r) :
    List (Matrix (Hidden p r) (Fin p ⊕ Fin p) ℚ ×
      Matrix (Fin p ⊕ Fin p) (Hidden p r) ℚ) :=
  (compile P).map (Groups.weights K)

theorem compiled_shape {p r : ℕ} (K : ℚ) (P : Program p r) :
    (compileWeights K P).length = P.layers.length + 1 ∧
    Fintype.card (Fin p ⊕ Fin p) = 2 * p ∧
    Fintype.card (Hidden p r) = 2 * p + r := by
  exact ⟨by simp [compileWeights, compile_length], Groups.physical_dimension p, Groups.hidden_dimension p r⟩

theorem commit_copies {p r : ℕ} (P : Program p r) (v : Vec p) (i j : Fin p)
    (hf : P.commit i = some j) : eval P v i = runLayers P.layers v j := by
  simp [eval, evalCommit, hf]

theorem commit_clears {p r : ℕ} (P : Program p r) (v : Vec p) (i : Fin p)
    (hf : P.commit i = none) : eval P v i = 0 := by simp [eval, evalCommit, hf]

theorem carrier_invariant {p r : ℕ} (P : Program p r) (h : Fin p)
    (hkeep : ∀ L ∈ P.layers, h ∉ L.writes) (hcommit : P.commit h = some h)
    (v : Vec p) (hv : v h = 1) : eval P v h = 1 := by
  rw [commit_copies P v h h hcommit, runLayers_keeps P.layers h hkeep, hv]

/-- Register preservation before commit is preservation up to the new common
physical scale, not equality of the old and new unnormalized coordinates. -/
theorem prefix_physical_keeps {p r : ℕ} (hp : 0 < p) (eps K : ℚ)
    (heps : 0 < eps) (hK : 0 < K) (ls : List (Layer p r)) (i : Fin p)
    (hkeep : ∀ L ∈ ls, i ∉ L.writes) (n : ℕ) {c : ℝ} (hc : 0 < c) (v : Vec p) :
    Groups.runBlocks eps K ((ls.take n).map compileLayer) (c • pair v) (.inl i) =
      Groups.runScale eps K ((ls.take n).map compileLayer) c v * v i := by
  rw [Groups.runBlocks_pair hp eps K heps hK _ hc, compileLayers_eval]
  simp only [Pi.smul_apply, smul_eq_mul, pair_inl, prefix_keeps ls i hkeep n v]

/-- Generic source-to-standard-block preservation for the actually compiled list. -/
theorem compiled_standard_correct {t p r d : ℕ} (hp : 0 < p) (eps K : ℚ)
    (heps : 0 < eps) (hK : 0 < K) (P : Program p r)
    (heads : ℕ → Head p d) (past : ℕ → Cache t d) {c : ℝ} (hc : 0 < c) (v : Vec p) :
    ∃ c' : ℝ, 0 < c' ∧
      (Groups.runStandard eps K heads past (compile P) 0 (c • pair v)).1 =
        c' • pair (eval P v) := by
  refine ⟨Groups.runScale eps K (compile P) c v,
    Groups.runScale_pos eps K heps hK (compile P) hc v, ?_⟩
  rw [Groups.runStandard_pair hp eps K heps hK heads past _ 0 hc, compile_eval]

theorem compiled_standard_carrier {t p r d : ℕ} (hp : 0 < p) (eps K : ℚ)
    (heps : 0 < eps) (hK : 0 < K) (P : Program p r) (h : Fin p)
    (hkeep : ∀ L ∈ P.layers, h ∉ L.writes) (hcommit : P.commit h = some h)
    (heads : ℕ → Head p d) (past : ℕ → Cache t d) {c : ℝ} (hc : 0 < c)
    (v : Vec p) (hv : v h = 1) :
    ∃ c' : ℝ, 0 < c' ∧
      (Groups.runStandard eps K heads past (compile P) 0 (c • pair v)).1 =
        c' • pair (eval P v) ∧
      (Groups.runStandard eps K heads past (compile P) 0 (c • pair v)).1 (.inl h) = c' := by
  obtain ⟨c', hc', hout⟩ := compiled_standard_correct hp eps K heps hK P heads past hc v
  refine ⟨c', hc', hout, ?_⟩
  rw [hout]
  simp [carrier_invariant P h hkeep hcommit v hv]

/-- A fixed rational width-one head for the compiled computation blocks. The
output projection in Groups.runStandard is zero. This head is not a loader. -/
def computationHead (p : ℕ) : Head p 1 where
  width_pos := by decide
  WQ := 0
  WK := 0
  WV := 0
  bQ := 0
  bK := 0
  bV := 0

/-- Total extension for the recursive runner. Starting at zero, only the
finite slots below layers.length + 1 are used, where this is the identity. -/
def layerSlot {p r : ℕ} (P : Program p r) (n : ℕ) : Fin (P.layers.length + 1) :=
  ⟨n % (P.layers.length + 1), Nat.mod_lt _ (Nat.zero_lt_succ _)⟩

theorem layerSlot_val {p r : ℕ} (P : Program p r) (n : ℕ)
    (hn : n < P.layers.length + 1) : (layerSlot P n).val = n := Nat.mod_eq_of_lt hn

/-- A fully finite compiled computation pass. All head parameters are generated
as rational zeros; only the source program and rational K determine FFN weights.
The finite cache family is runtime state, not a parameter of the compiler. -/
noncomputable def execute {t p r : ℕ} (eps K : ℚ) (P : Program p r)
    (past : Fin (P.layers.length + 1) → Cache t 1) (x : Phys p) :
    Phys p × List (Cache (t + 1) 1) :=
  Groups.runStandard eps K (fun _ => computationHead p)
    (fun n => past (layerSlot P n)) (compile P) 0 x

theorem execute_cache_count {t p r : ℕ} (eps K : ℚ) (P : Program p r)
    (past : Fin (P.layers.length + 1) → Cache t 1) (x : Phys p) :
    (execute eps K P past x).2.length = P.layers.length + 1 := by
  rw [execute, Groups.runStandard_cache_count, compile_length]

theorem execute_correct {t p r : ℕ} (hp : 0 < p) (eps K : ℚ)
    (heps : 0 < eps) (hK : 0 < K) (P : Program p r)
    (past : Fin (P.layers.length + 1) → Cache t 1) {c : ℝ} (hc : 0 < c) (v : Vec p) :
    (execute eps K P past (c • pair v)).1 =
      Groups.runScale eps K (compile P) c v • pair (eval P v) := by
  rw [execute, Groups.runStandard_pair hp eps K heps hK _ _ _ 0 hc, compile_eval]

theorem execute_carrier {t p r : ℕ} (hp : 0 < p) (eps K : ℚ)
    (heps : 0 < eps) (hK : 0 < K) (P : Program p r) (h : Fin p)
    (hkeep : ∀ L ∈ P.layers, h ∉ L.writes) (hcommit : P.commit h = some h)
    (past : Fin (P.layers.length + 1) → Cache t 1) {c : ℝ} (hc : 0 < c)
    (v : Vec p) (hv : v h = 1) :
    0 < Groups.runScale eps K (compile P) c v ∧
      (execute eps K P past (c • pair v)).1 (.inl h) =
        Groups.runScale eps K (compile P) c v := by
  refine ⟨Groups.runScale_pos eps K heps hK _ hc v, ?_⟩
  rw [execute_correct hp eps K heps hK P past hc v]
  simp [carrier_invariant P h hkeep hcommit v hv]

end Coconut.Circuit
