import Coconut.AttentionBlock

/-! Layer-major full-batch evaluation and position-major cached evaluation are
independent algorithms. Their equality is proved for arbitrary finite networks
of rational multihead blocks, including nonzero attention output projections. -/
namespace Coconut.CausalNetwork

open AttentionPrefix

abbrev Network (p H d r : ℕ) := List (AttentionBlock.Parameters p H d r)

def Caches {p H d r : ℕ} : Network p H d r → ℕ → Type
  | [], _ => PUnit
  | _ :: bs, n => AttentionBlock.History H n d × Caches bs n

def empty {p H d r : ℕ} : (bs : Network p H d r) → Caches bs 0
  | [] => PUnit.unit
  | _ :: bs => (fun _ => Fin.elim0, empty bs)

/-- One position traverses the fixed layers. Each layer uses its own old cache,
and stores KV from that layer's current input before reading. -/
noncomputable def pass {p H d r n : ℕ} : (bs : Network p H d r) → Caches bs n → Phys p →
    Phys p × Caches bs (n + 1)
  | [], _, x => (x, PUnit.unit)
  | B :: bs, past, x =>
    let first := AttentionBlock.step B past.1 x
    let rest := pass bs past.2 first.1
    (rest.1, (first.2, rest.2))

/-- Recompute an entire layer at every position, then feed those results to the
next layer. This definition uses no incremental cache or pass. -/
noncomputable def full {p H d r : ℕ} : Network p H d r → Stream p → Stream p
  | [], x => x
  | B :: bs, x => full bs (AttentionBlock.full B x)

/-- Proof-side reference: the KV born from each layer's full-batch inputs. -/
noncomputable def history {p H d r : ℕ} : (bs : Network p H d r) → Stream p → (n : ℕ) → Caches bs n
  | [], _, _ => PUnit.unit
  | B :: bs, x, n => (AttentionBlock.history B x n, history bs (AttentionBlock.full B x) n)

theorem history_zero {p H d r : ℕ} (bs : Network p H d r) (x : Stream p) : history bs x 0 = empty bs := by
  induction bs generalizing x with
  | nil => rfl
  | cons B bs ih =>
    apply Prod.ext
    · funext a j
      exact Fin.elim0 j
    · exact ih _

theorem pass_history {p H d r : ℕ} (bs : Network p H d r) (x : Stream p) (n : ℕ) :
    pass bs (history bs x n) (x n) = (full bs x n, history bs x (n + 1)) := by
  induction bs generalizing x with
  | nil => rfl
  | cons B bs ih =>
    simp only [pass, history, AttentionBlock.step_history, full]
    rw [ih]

theorem full_causal {p H d r : ℕ} (bs : Network p H d r) (x y : Stream p) (n : ℕ)
    (hxy : ∀ j ≤ n, x j = y j) : full bs x n = full bs y n := by
  induction bs generalizing x y with
  | nil => exact hxy n (le_refl n)
  | cons B bs ih =>
    apply ih
    intro j hj
    apply AttentionBlock.full_causal
    intro k hk
    exact hxy k (le_trans hk hj)

theorem history_causal {p H d r : ℕ} (bs : Network p H d r) (x y : Stream p) (n : ℕ)
    (hxy : ∀ j < n, x j = y j) : history bs x n = history bs y n := by
  induction bs generalizing x y with
  | nil => rfl
  | cons B bs ih =>
    apply Prod.ext
    · exact AttentionBlock.history_congr B x y hxy
    · apply ih
      intro j hj
      apply AttentionBlock.full_causal
      intro k hk
      exact hxy k (lt_of_le_of_lt hk hj)

/-- Actual incremental runtime starts with empty caches and appends one new
entry per head/layer per position. No reference history is called here. -/
noncomputable def accumulated {p H d r : ℕ} (bs : Network p H d r) (x : Stream p) : (n : ℕ) → Caches bs n
  | 0 => empty bs
  | n + 1 => (pass bs (accumulated bs x n) (x n)).2

noncomputable def output {p H d r : ℕ} (bs : Network p H d r) (x : Stream p) (n : ℕ) : Phys p :=
  (pass bs (accumulated bs x n) (x n)).1

theorem accumulated_eq {p H d r : ℕ} (bs : Network p H d r) (x : Stream p) (n : ℕ) :
    accumulated bs x n = history bs x n := by
  induction n with
  | zero => exact (history_zero bs x).symm
  | succ n ih => rw [accumulated, ih, pass_history]

theorem output_eq_full {p H d r : ℕ} (bs : Network p H d r) (x : Stream p) (n : ℕ) :
    output bs x n = full bs x n := by
  rw [output, accumulated_eq, pass_history]

/-- Finite batch implementation. At each layer, all positions are recomputed
from this layer's complete finite input array with the inclusive causal mask. -/
noncomputable def prefixLayer {p H d r n : ℕ} (B : AttentionBlock.Parameters p H d r)
    (x : Fin n → Phys p) : Fin n → Phys p := fun i => AttentionBlock.full B (extend x) i.val

noncomputable def batch {p H d r n : ℕ} : Network p H d r → (Fin n → Phys p) → Fin n → Phys p
  | [], x => x
  | B :: bs, x => batch bs (prefixLayer B x)

theorem prefix_eq_full {p H d r n : ℕ} (bs : Network p H d r) (x : Fin n → Phys p) (i : Fin n) :
    batch bs x i = full bs (extend x) i.val := by
  induction bs generalizing x with
  | nil => exact (extend_at x i).symm
  | cons B bs ih =>
    change batch bs (prefixLayer B x) i = full bs (AttentionBlock.full B (extend x)) i.val
    rw [ih]
    apply full_causal
    intro j hj
    have hjn : j < n := lt_of_le_of_lt hj i.isLt
    simp [extend, hjn, prefixLayer]

/-- Every position of every finite input array has exactly the same hidden
vector under actual incremental caches and independent full batch evaluation. -/
theorem finite_prefix_equivalence {p H d r n : ℕ} (bs : Network p H d r)
    (x : Fin n → Phys p) (i : Fin n) : output bs (extend x) i.val = batch bs x i := by
  rw [output_eq_full, prefix_eq_full]

theorem prefix_old {p H d r n : ℕ} (bs : Network p H d r)
    (x : Fin (n + 1) → Phys p) (i : Fin n) :
    batch bs x i.castSucc = batch bs (fun j : Fin n => x j.castSucc) i := by
  rw [prefix_eq_full, prefix_eq_full]
  apply full_causal
  intro j hj
  have hjn : j < n := lt_of_le_of_lt hj i.isLt
  have hjs : j < n + 1 := Nat.lt_trans hjn (Nat.lt_succ_self n)
  simp [extend, hjn, hjs]

/-- Cache lookup is defined only at an existing layer, with no default entry. -/
def cacheAt {p H d r n : ℕ} : (bs : Network p H d r) → Caches bs n → Fin bs.length → AttentionBlock.History H n d
  | [], _, i => Fin.elim0 i
  | _ :: bs, cs, i => Fin.cases cs.1 (fun j => cacheAt bs cs.2 j) i

noncomputable def layerInput {p H d r : ℕ} : (bs : Network p H d r) → Stream p → Fin bs.length → Stream p
  | [], _, i => Fin.elim0 i
  | B :: bs, x, i => Fin.cases x (fun j => layerInput bs (AttentionBlock.full B x) j) i

def layerHead {p H d r : ℕ} (bs : Network p H d r) (i : Fin bs.length) (a : Fin H) : Head p d :=
  (bs.get i).heads a

theorem cacheAt_history {p H d r : ℕ} (bs : Network p H d r) (x : Stream p) (n : ℕ)
    (i : Fin bs.length) (a : Fin H) (j : Fin n) :
    cacheAt bs (history bs x n) i a j = bornKV (layerHead bs i a) (layerInput bs x i j.val) := by
  induction bs generalizing x with
  | nil => exact Fin.elim0 i
  | cons B bs ih =>
    refine Fin.cases ?_ (fun k => ?_) i
    · rfl
    · exact ih (AttentionBlock.full B x) k

theorem accumulated_birth {p H d r : ℕ} (bs : Network p H d r) (x : Stream p) (n : ℕ)
    (i : Fin bs.length) (a : Fin H) :
    cacheAt bs (accumulated bs x (n + 1)) i a (Fin.last n) =
      bornKV (layerHead bs i a) (layerInput bs x i n) := by
  rw [accumulated_eq, cacheAt_history]
  rfl

theorem accumulated_frozen {p H d r : ℕ} (bs : Network p H d r) (x : Stream p) (n k : ℕ)
    (i : Fin bs.length) (a : Fin H) (j : Fin n) :
    cacheAt bs (accumulated bs x (n + k)) i a (j.castAdd k) = cacheAt bs (accumulated bs x n) i a j := by
  rw [accumulated_eq, accumulated_eq, cacheAt_history, cacheAt_history]
  rfl

/-- Actual internal layer inputs in one incremental pass. -/
noncomputable def passInput {p H d r n : ℕ} : (bs : Network p H d r) → Caches bs n → Phys p → Fin bs.length → Phys p
  | [], _, _, i => Fin.elim0 i
  | B :: bs, past, x, i => Fin.cases x
      (fun j => passInput bs past.2 (AttentionBlock.step B past.1 x).1 j) i

theorem pass_old {p H d r n : ℕ} (bs : Network p H d r) (past : Caches bs n) (x : Phys p)
    (i : Fin bs.length) (a : Fin H) (j : Fin n) :
    cacheAt bs (pass bs past x).2 i a j.castSucc = cacheAt bs past i a j := by
  induction bs generalizing x with
  | nil => exact Fin.elim0 i
  | cons B bs ih =>
    refine Fin.cases ?_ (fun k => ?_) i
    · exact AttentionBlock.step_old B past.1 x a j
    · exact ih past.2 (AttentionBlock.step B past.1 x).1 k

theorem pass_current {p H d r n : ℕ} (bs : Network p H d r) (past : Caches bs n) (x : Phys p)
    (i : Fin bs.length) (a : Fin H) :
    cacheAt bs (pass bs past x).2 i a (Fin.last n) = bornKV (layerHead bs i a) (passInput bs past x i) := by
  induction bs generalizing x with
  | nil => exact Fin.elim0 i
  | cons B bs ih =>
    refine Fin.cases ?_ (fun k => ?_) i
    · exact AttentionBlock.step_current B past.1 x a
    · exact ih past.2 (AttentionBlock.step B past.1 x).1 k

theorem passInput_history {p H d r : ℕ} (bs : Network p H d r) (x : Stream p) (n : ℕ)
    (i : Fin bs.length) : passInput bs (history bs x n) (x n) i = layerInput bs x i n := by
  induction bs generalizing x with
  | nil => exact Fin.elim0 i
  | cons B bs ih =>
    refine Fin.cases ?_ (fun k => ?_) i
    · rfl
    · change passInput bs (history bs (AttentionBlock.full B x) n)
        (AttentionBlock.step B (AttentionBlock.history B x n) (x n)).1 k = _
      rw [AttentionBlock.step_history]
      exact ih (AttentionBlock.full B x) k

end Coconut.CausalNetwork
