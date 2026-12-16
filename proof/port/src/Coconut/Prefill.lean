import Coconut.FeedbackPrefix

/-! Arbitrary finite prompt prefill followed by full-hidden feedback. The seed
is used only for an empty prompt; a nonempty prompt's last output is the first
feedback input, with no extra token or reset at the boundary. -/
namespace Coconut.Prefill

open AttentionPrefix CausalNetwork

/-- Each supplied prompt vector is run once, in order. While prefilling, the
next supplied token replaces the prior output as input, but retains all caches. -/
noncomputable def prefill {p H d r : ℕ} (bs : Network p H d r) (seed : Phys p) :
    {n : ℕ} → (Fin n → Phys p) → FeedbackPrefix.State bs n
  | 0, _ => ⟨seed, empty bs⟩
  | n + 1, x =>
    let previous := prefill bs seed (fun j : Fin n => x j.castSucc)
    let result := pass bs previous.caches (x (Fin.last n))
    ⟨feedback result.1, result.2⟩

theorem history_take {p H d r n : ℕ} (bs : Network p H d r) (x : Fin (n + 1) → Phys p) :
    history bs (extend (fun j : Fin n => x j.castSucc)) n = history bs (extend x) n := by
  apply history_causal
  intro j hj
  have hjs : j < n + 1 := Nat.lt_trans hj (Nat.lt_succ_self n)
  simp [extend, hj, hjs]

theorem prefill_caches {p H d r n : ℕ} (bs : Network p H d r) (seed : Phys p) (x : Fin n → Phys p) :
    (prefill bs seed x).caches = history bs (extend x) n := by
  induction n with
  | zero => exact (history_zero bs _).symm
  | succ n ih =>
    change (pass bs (prefill bs seed (fun j : Fin n => x j.castSucc)).caches (x (Fin.last n))).2 = _
    rw [ih, history_take]
    have he : x (Fin.last n) = extend x n := (extend_at x (Fin.last n)).symm
    rw [he, pass_history]

theorem prefill_hidden {p H d r n : ℕ} (bs : Network p H d r) (seed : Phys p) (x : Fin (n + 1) → Phys p) :
    (prefill bs seed x).hidden = batch bs x (Fin.last n) := by
  change feedback (pass bs (prefill bs seed (fun j : Fin n => x j.castSucc)).caches (x (Fin.last n))).1 = _
  rw [prefill_caches, history_take]
  have he : x (Fin.last n) = extend x n := (extend_at x (Fin.last n)).symm
  rw [he, pass_history, prefix_eq_full]
  rfl

theorem prefill_seed_irrelevant {p H d r n : ℕ} (bs : Network p H d r) (s t : Phys p)
    (x : Fin (n + 1) → Phys p) :
    (prefill bs s x).hidden = (prefill bs t x).hidden ∧
    (prefill bs s x).caches = (prefill bs t x).caches := by
  rw [prefill_hidden, prefill_hidden, prefill_caches, prefill_caches]
  exact ⟨rfl, rfl⟩

noncomputable def continueRun {p H d r n : ℕ} (bs : Network p H d r) (initial : FeedbackPrefix.State bs n) :
    (k : ℕ) → FeedbackPrefix.State bs (n + k)
  | 0 => initial
  | k + 1 => FeedbackPrefix.advance bs (continueRun bs initial k)

theorem empty_first_input {p H d r : ℕ} (bs : Network p H d r) (seed : Phys p) (x : Fin 0 → Phys p) :
    (continueRun bs (prefill bs seed x) 0).hidden = seed := rfl

theorem nonempty_first_input {p H d r n : ℕ} (bs : Network p H d r) (seed : Phys p) (x : Fin (n + 1) → Phys p) :
    (continueRun bs (prefill bs seed x) 0).hidden = batch bs x (Fin.last n) := prefill_hidden bs seed x

/-- The prompt occupies 0..n-1; generated input k occupies n+k. This is a
proof-side view, not a runtime field or an externally supplied future. -/
noncomputable def combined {p H d r n : ℕ} (bs : Network p H d r) (seed : Phys p) (x : Fin n → Phys p) : Stream p :=
  fun j => if hj : j < n then x ⟨j, hj⟩ else (continueRun bs (prefill bs seed x) (j - n)).hidden

theorem combined_prompt {p H d r n : ℕ} (bs : Network p H d r) (seed : Phys p)
    (x : Fin n → Phys p) (j : Fin n) : combined bs seed x j.val = x j := by
  simp [combined, j.isLt]

theorem combined_generated {p H d r n : ℕ} (bs : Network p H d r) (seed : Phys p)
    (x : Fin n → Phys p) (k : ℕ) :
    combined bs seed x (n + k) = (continueRun bs (prefill bs seed x) k).hidden := by
  simp only [combined, dif_neg (Nat.not_lt.mpr (Nat.le_add_right n k))]
  have he : n + k - n = k := by omega
  rw [he]

theorem continue_caches {p H d r n : ℕ} (bs : Network p H d r) (seed : Phys p)
    (x : Fin n → Phys p) (k : ℕ) :
    (continueRun bs (prefill bs seed x) k).caches = history bs (combined bs seed x) (n + k) := by
  induction k with
  | zero =>
    rw [continueRun, prefill_caches]
    apply history_causal
    intro j hj
    have hjn : j < n := by omega
    simp [extend, combined, hjn]
  | succ k ih =>
    change (pass bs (continueRun bs (prefill bs seed x) k).caches
      (continueRun bs (prefill bs seed x) k).hidden).2 = _
    rw [ih, ← combined_generated, pass_history]
    rfl

theorem continue_hidden_succ {p H d r n : ℕ} (bs : Network p H d r) (seed : Phys p)
    (x : Fin n → Phys p) (k : ℕ) :
    (continueRun bs (prefill bs seed x) (k + 1)).hidden = full bs (combined bs seed x) (n + k) := by
  change feedback (pass bs (continueRun bs (prefill bs seed x) k).caches
    (continueRun bs (prefill bs seed x) k).hidden).1 = _
  rw [continue_caches, ← combined_generated, pass_history]
  rfl

noncomputable def actualPrefix {p H d r n : ℕ} (bs : Network p H d r) (seed : Phys p)
    (x : Fin n → Phys p) (k : ℕ) : Fin (n + k) → Phys p := fun j => combined bs seed x j.val

theorem actualPrefix_zero {p H d r n : ℕ} (bs : Network p H d r) (seed : Phys p) (x : Fin n → Phys p) :
    actualPrefix bs seed x 0 = x := by
  funext j
  exact combined_prompt bs seed x j

theorem batch_actual {p H d r n : ℕ} (bs : Network p H d r) (seed : Phys p)
    (x : Fin n → Phys p) (k : ℕ) (i : Fin (n + k)) :
    batch bs (actualPrefix bs seed x k) i = full bs (combined bs seed x) i.val := by
  rw [prefix_eq_full]
  apply CausalNetwork.full_causal
  intro j hj
  have hlt : j < n + k := lt_of_le_of_lt hj i.isLt
  simp [extend, hlt, actualPrefix]

/-- Independent full-recomputation boundary rule: empty prefix uses the explicit
seed; otherwise the last supplied/generated input's output is copied in full. -/
noncomputable def nextInput {p H d r : ℕ} (bs : Network p H d r) (seed : Phys p) :
    {n : ℕ} → (Fin n → Phys p) → Phys p
  | 0, _ => seed
  | n + 1, x => feedback (batch bs x (Fin.last n))

theorem next_actual {p H d r n : ℕ} (bs : Network p H d r) (seed : Phys p)
    (x : Fin n → Phys p) (k : ℕ) :
    nextInput bs seed (actualPrefix bs seed x k) = (continueRun bs (prefill bs seed x) k).hidden := by
  cases k with
  | zero =>
    rw [actualPrefix_zero]
    cases n with
    | zero => rfl
    | succ n => exact (prefill_hidden bs seed x).symm
  | succ k =>
    change batch bs (actualPrefix bs seed x (k + 1)) (Fin.last (n + k)) = _
    rw [batch_actual]
    exact (continue_hidden_succ bs seed x k).symm

/-- Recompute all layers on the whole finite prefix before every append. This
algorithm calls neither prefill nor pass nor continueRun and stores no KV. -/
noncomputable def recomputed {p H d r n : ℕ} (bs : Network p H d r) (seed : Phys p) (x : Fin n → Phys p) :
    (k : ℕ) → Fin (n + k) → Phys p
  | 0 => x
  | k + 1 => Fin.lastCases (nextInput bs seed (recomputed bs seed x k)) (recomputed bs seed x k)

theorem recomputed_eq {p H d r n : ℕ} (bs : Network p H d r) (seed : Phys p)
    (x : Fin n → Phys p) (k : ℕ) : recomputed bs seed x k = actualPrefix bs seed x k := by
  induction k with
  | zero => exact (actualPrefix_zero bs seed x).symm
  | succ k ih =>
    funext j
    refine Fin.lastCases ?_ (fun a => ?_) j
    · simp only [recomputed, Fin.lastCases_last]
      rw [ih, next_actual]
      exact (combined_generated bs seed x k).symm
    · simpa [recomputed, actualPrefix] using congrFun ih a

/-- Arbitrary finite prompt prefill plus any number of complete hidden feedback
steps agrees with independent finite-prefix recomputation, including empty input. -/
theorem prefill_feedback_equivalence {p H d r n : ℕ} (bs : Network p H d r) (seed : Phys p)
    (x : Fin n → Phys p) (k : ℕ) :
    (continueRun bs (prefill bs seed x) k).hidden = nextInput bs seed (recomputed bs seed x k) := by
  rw [recomputed_eq, next_actual]

theorem continue_birth {p H d r n : ℕ} (bs : Network p H d r) (seed : Phys p)
    (x : Fin n → Phys p) (k : ℕ) (i : Fin bs.length) (a : Fin H) :
    cacheAt bs (continueRun bs (prefill bs seed x) (k + 1)).caches i a (Fin.last (n + k)) =
      bornKV (layerHead bs i a) (passInput bs (continueRun bs (prefill bs seed x) k).caches
        (continueRun bs (prefill bs seed x) k).hidden i) :=
  pass_current bs _ _ i a

theorem prompt_frozen {p H d r n : ℕ} (bs : Network p H d r) (seed : Phys p)
    (x : Fin n → Phys p) (k : ℕ) (i : Fin bs.length) (a : Fin H) (j : Fin n) :
    cacheAt bs (continueRun bs (prefill bs seed x) k).caches i a (j.castAdd k) =
      cacheAt bs (prefill bs seed x).caches i a j := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change cacheAt bs (pass bs (continueRun bs (prefill bs seed x) k).caches
      (continueRun bs (prefill bs seed x) k).hidden).2 i a (j.castAdd (k + 1)) = _
    have he : j.castAdd (k + 1) = (j.castAdd k).castSucc := by apply Fin.ext; rfl
    rw [he, pass_old, ih]

end Coconut.Prefill
