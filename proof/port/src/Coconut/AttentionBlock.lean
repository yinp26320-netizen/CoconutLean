import Coconut.AttentionPrefix

/-! A rational multihead standard POST-LN block. Head outputs are concatenated
with product indices before the arbitrary output matrix. Both normalizations
use all 2p physical coordinates. The one-head old block is an exact instance. -/
namespace Coconut.AttentionBlock

open scoped BigOperators
open AttentionPrefix

structure Parameters (p H d r : ℕ) where
  physical_pos : 0 < p
  head_count_pos : 0 < H
  eps : ℚ
  eps_pos : 0 < eps
  heads : Fin H → Head p d
  WO : Matrix (Fin p ⊕ Fin p) (Fin H × Fin d) ℚ
  bO : (Fin p ⊕ Fin p) → ℚ
  W1 : Matrix (Hidden p r) (Fin p ⊕ Fin p) ℚ
  b1 : Hidden p r → ℚ
  W2 : Matrix (Fin p ⊕ Fin p) (Hidden p r) ℚ
  b2 : (Fin p ⊕ Fin p) → ℚ

abbrev History (H t d : ℕ) := Fin H → Cache t d

noncomputable def feedForward {p H d r : ℕ} (B : Parameters p H d r) (x : Phys p) : Phys p :=
  qmul B.W2 (fun j => relu (qmul B.W1 x j + (B.b1 j : ℝ))) + fun i => (B.b2 i : ℝ)

noncomputable def mix {p H d r : ℕ} (B : Parameters p H d r) (a : Fin H → Vec d) : Phys p :=
  qmul B.WO (fun j => a j.1 j.2) + fun i => (B.bO i : ℝ)

noncomputable def finish {p H d r : ℕ} (B : Parameters p H d r) (x : Phys p)
    (a : Fin H → Vec d) : Phys p :=
  let y := layerNorm B.eps (x + mix B a)
  layerNorm B.eps (y + feedForward B y)

noncomputable def write {p H d r t : ℕ} (B : Parameters p H d r) (past : History H t d)
    (x : Phys p) : History H (t + 1) d := fun a => appendKV (past a) (bornKV (B.heads a) x)

/-- Every head appends current KV before its inclusive attention read. -/
noncomputable def step {p H d r t : ℕ} (B : Parameters p H d r) (past : History H t d)
    (x : Phys p) : Phys p × History H (t + 1) d :=
  (finish B x (fun a => attention (B.heads a) (past a) x), write B past x)

/-- Independent full-prefix recomputation at one layer, with all heads. -/
noncomputable def full {p H d r : ℕ} (B : Parameters p H d r) (x : Stream p) : Stream p :=
  fun n => finish B (x n) (fun a => AttentionPrefix.full (B.heads a) x n)

noncomputable def history {p H d r : ℕ} (B : Parameters p H d r) (x : Stream p) (n : ℕ) : History H n d :=
  fun a => bornPrefix (B.heads a) x n

theorem write_history {p H d r : ℕ} (B : Parameters p H d r) (x : Stream p) (n : ℕ) :
    write B (history B x n) (x n) = history B x (n + 1) := by
  funext a
  exact bornPrefix_append (B.heads a) x n

theorem step_history {p H d r : ℕ} (B : Parameters p H d r) (x : Stream p) (n : ℕ) :
    step B (history B x n) (x n) = (full B x n, history B x (n + 1)) := by
  apply Prod.ext
  · simp only [step, full, history, attention_full]
  · exact write_history B x n

theorem step_old {p H d r t : ℕ} (B : Parameters p H d r) (past : History H t d)
    (x : Phys p) (a : Fin H) (j : Fin t) : (step B past x).2 a j.castSucc = past a j :=
  appendKV_old _ _ j

theorem step_current {p H d r t : ℕ} (B : Parameters p H d r) (past : History H t d)
    (x : Phys p) (a : Fin H) : (step B past x).2 a (Fin.last t) = bornKV (B.heads a) x :=
  appendKV_current _ _

theorem full_causal {p H d r : ℕ} (B : Parameters p H d r) (x y : Stream p) (n : ℕ)
    (hxy : ∀ j ≤ n, x j = y j) : full B x n = full B y n := by
  have ha : (fun a => AttentionPrefix.full (B.heads a) x n) =
      (fun a => AttentionPrefix.full (B.heads a) y n) := by
    funext a
    exact AttentionPrefix.full_causal _ x y n hxy
  simp only [full, hxy n (le_refl n), ha]

theorem history_congr {p H d r n : ℕ} (B : Parameters p H d r) (x y : Stream p)
    (hxy : ∀ j < n, x j = y j) : history B x n = history B y n := by
  funext a
  exact bornPrefix_congr _ x y hxy

/-- Specialization to the previously checked single-head compiled FFN. -/
def single {p d r : ℕ} (hp : 0 < p) (eps K : ℚ) (heps : 0 < eps) (h : Head p d)
    (WO : Matrix (Fin p ⊕ Fin p) (Fin d) ℚ)
    (A : Matrix (Fin p) (Fin p) ℚ) (C : Matrix (Fin r) (Fin p) ℚ)
    (D : Matrix (Fin p) (Fin r) ℚ) : Parameters p 1 d r where
  physical_pos := hp
  head_count_pos := by decide
  eps := eps
  eps_pos := heps
  heads := fun _ => h
  WO i j := WO i j.2
  bO := 0
  W1 := firstWeights C
  b1 := 0
  W2 := secondWeights K A D
  b2 := 0

theorem single_ffn {p d r : ℕ} (hp : 0 < p) (eps K : ℚ) (heps : 0 < eps) (h : Head p d)
    (WO : Matrix (Fin p ⊕ Fin p) (Fin d) ℚ)
    (A : Matrix (Fin p) (Fin p) ℚ) (C : Matrix (Fin r) (Fin p) ℚ)
    (D : Matrix (Fin p) (Fin r) ℚ) (x : Phys p) :
    feedForward (single hp eps K heps h WO A C D) x = ffn K A C D x := by
  simp [feedForward, single, ffn]
  rfl

theorem single_mix {p d r : ℕ} (hp : 0 < p) (eps K : ℚ) (heps : 0 < eps) (h : Head p d)
    (WO : Matrix (Fin p ⊕ Fin p) (Fin d) ℚ)
    (A : Matrix (Fin p) (Fin p) ℚ) (C : Matrix (Fin r) (Fin p) ℚ)
    (D : Matrix (Fin p) (Fin r) ℚ) (v : Vec d) :
    mix (single hp eps K heps h WO A C D) (fun _ => v) = qmul WO v := by
  funext i
  simp [mix, single, qmul, Fintype.sum_prod_type]

theorem single_compatible {p d r t : ℕ} (hp : 0 < p) (eps K : ℚ) (heps : 0 < eps) (h : Head p d)
    (WO : Matrix (Fin p ⊕ Fin p) (Fin d) ℚ)
    (A : Matrix (Fin p) (Fin p) ℚ) (C : Matrix (Fin r) (Fin p) ℚ)
    (D : Matrix (Fin p) (Fin r) ℚ) (past : Cache t d) (x : Phys p) :
    let result := step (single hp eps K heps h WO A C D) (fun _ => past) x
    (result.1, result.2 0) = standardBlock eps K h WO A C D past x := by
  dsimp only
  apply Prod.ext
  · change finish (single hp eps K heps h WO A C D) x (fun _ => attention h past x) = _
    simp only [finish, single_mix, single_ffn]
    rfl
  · rfl

end Coconut.AttentionBlock
