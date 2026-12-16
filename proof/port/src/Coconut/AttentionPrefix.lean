import Coconut.Semantics

/-! Exact causal attention for arbitrary rational heads. The batch expression
computes keys and values directly from the supplied input prefix, independently
of the incremental append operation. No zero-projection assumption occurs. -/
namespace Coconut.AttentionPrefix

open scoped BigOperators

/-- A stream is an interface to arbitrarily long finite prefixes, not an infinite
sum or an extra runtime memory. Every query below reads only indices up to n. -/
abbrev Stream (p : ℕ) := ℕ → Phys p

noncomputable def bornPrefix {p d : ℕ} (h : Head p d) (x : Stream p) (n : ℕ) : Cache n d :=
  fun j => bornKV h (x j.val)

/-- Direct inclusive masked sum, including the query position n. -/
noncomputable def full {p d : ℕ} (h : Head p d) (x : Stream p) (n : ℕ) : Vec d :=
  let entries := bornPrefix h x (n + 1)
  let scores := fun j => Coconut.score (query h (x n)) (entries j).key
  fun i => ∑ j, softmax scores j * (entries j).value i

theorem bornPrefix_append {p d : ℕ} (h : Head p d) (x : Stream p) (n : ℕ) :
    appendKV (bornPrefix h x n) (bornKV h (x n)) = bornPrefix h x (n + 1) := by
  funext j
  refine Fin.lastCases ?_ (fun k => ?_) j
  · exact appendKV_current _ _
  · exact appendKV_old _ _ k

theorem attention_full {p d : ℕ} (h : Head p d) (x : Stream p) (n : ℕ) :
    attention h (bornPrefix h x n) (x n) = full h x n := by
  unfold attention
  rw [bornPrefix_append]
  rfl

theorem bornPrefix_congr {p d n : ℕ} (h : Head p d) (x y : Stream p)
    (hxy : ∀ j < n, x j = y j) : bornPrefix h x n = bornPrefix h y n := by
  funext j
  exact congrArg (bornKV h) (hxy j.val j.isLt)

theorem full_causal {p d : ℕ} (h : Head p d) (x y : Stream p) (n : ℕ)
    (hxy : ∀ j ≤ n, x j = y j) : full h x n = full h y n := by
  have hp := bornPrefix_congr (n := n + 1) h x y (fun j hj => hxy j (Nat.lt_succ_iff.mp hj))
  simp only [full, hp, hxy n (le_refl n)]

/-- Only newly born entries are written; no earlier KV is recomputed here. -/
noncomputable def accumulated {p d : ℕ} (h : Head p d) (x : Stream p) : (n : ℕ) → Cache n d
  | 0 => Fin.elim0
  | n + 1 => appendKV (accumulated h x n) (bornKV h (x n))

theorem accumulated_eq {p d : ℕ} (h : Head p d) (x : Stream p) (n : ℕ) :
    accumulated h x n = bornPrefix h x n := by
  induction n with
  | zero => funext j; exact Fin.elim0 j
  | succ n ih => rw [accumulated, ih, bornPrefix_append]

theorem incremental_eq_full {p d : ℕ} (h : Head p d) (x : Stream p) (n : ℕ) :
    attention h (accumulated h x n) (x n) = full h x n := by
  rw [accumulated_eq, attention_full]

theorem accumulated_birth {p d : ℕ} (h : Head p d) (x : Stream p) (n : ℕ) :
    accumulated h x (n + 1) (Fin.last n) = bornKV h (x n) :=
  appendKV_current _ _

theorem accumulated_frozen {p d : ℕ} (h : Head p d) (x : Stream p) (n k : ℕ) (j : Fin n) :
    accumulated h x (n + k) (j.castAdd k) = accumulated h x n j := by
  rw [accumulated_eq, accumulated_eq]
  rfl

/-- Zero extension is used only to give finite input arrays a stream interface.
Causality proves that no evaluated position reads the artificial suffix. -/
def extend {p n : ℕ} (x : Fin n → Phys p) : Stream p :=
  fun j => if hj : j < n then x ⟨j, hj⟩ else 0

@[simp] theorem extend_at {p n : ℕ} (x : Fin n → Phys p) (j : Fin n) : extend x j.val = x j := by
  simp [extend, j.isLt]

/-- Single-head finite-prefix equivalence for every position of the array. -/
theorem finite_prefix_eq {p d n : ℕ} (h : Head p d) (x : Fin n → Phys p) (j : Fin n) :
    attention h (accumulated h (extend x) j.val) (x j) = full h (extend x) j.val := by
  simpa only [extend_at] using incremental_eq_full h (extend x) j.val

end Coconut.AttentionPrefix
