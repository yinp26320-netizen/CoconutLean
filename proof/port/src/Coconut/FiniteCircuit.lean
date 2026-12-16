import Coconut.Circuit
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Rat.BigOperators

/-! Rational rows and explicit finite reindexing for machine-generated layers.
Reindexing changes only matrix labels; all numerical entries are constructed. -/
namespace Coconut.FiniteCircuit

open scoped BigOperators

def basis {ι : Type*} [DecidableEq ι] (i : ι) : ι → ℚ := fun j => if i = j then 1 else 0

noncomputable def dot {ι : Type*} [Fintype ι] (a : ι → ℚ) (x : ι → ℝ) : ℝ :=
  ∑ i, (a i : ℝ) * x i

@[simp] theorem dot_basis {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) (x : ι → ℝ) :
    dot (basis i) x = x i := by
  unfold dot basis
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [Ne.symm hji]
  · simp

@[simp] theorem dot_zero {ι : Type*} [Fintype ι] (x : ι → ℝ) : dot 0 x = 0 := by
  simp [dot]

@[simp] theorem dot_add {ι : Type*} [Fintype ι] (a b : ι → ℚ) (x : ι → ℝ) :
    dot (a + b) x = dot a x + dot b x := by
  simp [dot, add_mul, Finset.sum_add_distrib]

@[simp] theorem dot_sub {ι : Type*} [Fintype ι] (a b : ι → ℚ) (x : ι → ℝ) :
    dot (a - b) x = dot a x - dot b x := by
  simp [dot, sub_mul, Finset.sum_sub_distrib]

@[simp] theorem dot_neg {ι : Type*} [Fintype ι] (a : ι → ℚ) (x : ι → ℝ) :
    dot (-a) x = -dot a x := by simp [dot]

@[simp] theorem dot_smul {ι : Type*} [Fintype ι] (a : ℚ) (b : ι → ℚ) (x : ι → ℝ) :
    dot (a • b) x = (a : ℝ) * dot b x := by
  simp [dot, Finset.mul_sum, mul_assoc]

@[simp] theorem dot_sum {ι κ : Type*} [Fintype ι] [Fintype κ]
    (a : κ → ι → ℚ) (x : ι → ℝ) : dot (∑ j, a j) x = ∑ j, dot (a j) x := by
  simp only [dot, Finset.sum_apply, Rat.cast_sum, Finset.sum_mul]
  exact Finset.sum_comm

def encode {ι : Type*} {p : ℕ} (e : ι ≃ Fin p) (x : ι → ℝ) : Vec p := fun i => x (e.symm i)

theorem dot_reindex {ι κ : Type*} [Fintype ι] [Fintype κ] (e : ι ≃ κ)
    (a : ι → ℚ) (x : ι → ℝ) :
    dot (fun k => a (e.symm k)) (fun k => x (e.symm k)) = dot a x := by
  exact e.symm.sum_comp (fun i => (a i : ℝ) * x i)

structure Layer (ι κ : Type*) [Fintype ι] [Fintype κ] where
  writes : Finset ι
  linear : ι → ι → ℚ
  reluInput : κ → ι → ℚ
  reluOutput : ι → κ → ℚ

noncomputable def evalLayer {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (L : Layer ι κ) (x : ι → ℝ) : ι → ℝ :=
  fun i => if i ∈ L.writes then
    dot (L.linear i) x + dot (L.reluOutput i) (fun j => relu (dot (L.reluInput j) x))
  else x i

def lower {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] {p r : ℕ}
    (e : ι ≃ Fin p) (f : κ ≃ Fin r) (L : Layer ι κ) : Circuit.Layer p r where
  writes := L.writes.map e.toEmbedding
  linear i j := L.linear (e.symm i) (e.symm j)
  reluInput i j := L.reluInput (f.symm i) (e.symm j)
  reluOutput i j := L.reluOutput (e.symm i) (f.symm j)

theorem lower_eval {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] {p r : ℕ}
    (e : ι ≃ Fin p) (f : κ ≃ Fin r) (L : Layer ι κ) (x : ι → ℝ) :
    Circuit.evalLayer (lower e f L) (encode e x) = encode e (evalLayer L x) := by
  funext i
  have hm : i ∈ L.writes.map e.toEmbedding ↔ e.symm i ∈ L.writes := by simp
  simp only [Circuit.evalLayer, lower, encode, evalLayer, hm]
  split_ifs
  · change dot (fun j => L.linear (e.symm i) (e.symm j)) (fun j => x (e.symm j)) +
      dot (fun j => L.reluOutput (e.symm i) (f.symm j))
        (fun j => relu (dot (fun k => L.reluInput (f.symm j) (e.symm k)) (fun k => x (e.symm k)))) = _
    simp only [dot_reindex]
    congr 1
    exact dot_reindex f (L.reluOutput (e.symm i)) (fun j => relu (dot (L.reluInput j) x))
  · rfl

noncomputable def run {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] :
    List (Layer ι κ) → (ι → ℝ) → (ι → ℝ)
  | [], x => x
  | L :: ls, x => run ls (evalLayer L x)

theorem lower_run {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] {p r : ℕ}
    (e : ι ≃ Fin p) (f : κ ≃ Fin r) (ls : List (Layer ι κ)) (x : ι → ℝ) :
    Circuit.runLayers (ls.map (lower e f)) (encode e x) = encode e (run ls x) := by
  induction ls generalizing x with
  | nil => rfl
  | cons L ls ih =>
    simp only [List.map_cons, Circuit.runLayers, run]
    rw [lower_eval, ih]

def lowerCommit {ι : Type*} {p : ℕ} (e : ι ≃ Fin p) (f : ι → Option ι) : Circuit.Commit p :=
  fun i => (f (e.symm i)).map e

theorem lower_commit {ι : Type*} {p : ℕ} (e : ι ≃ Fin p) (f : ι → Option ι) (x : ι → ℝ) :
    Circuit.evalCommit (lowerCommit e f) (encode e x) =
      encode e (fun i => match f i with | none => 0 | some j => x j) := by
  funext i
  cases hf : f (e.symm i) <;> simp [Circuit.evalCommit, lowerCommit, encode, hf]

end Coconut.FiniteCircuit
