import Coconut.Stack

/-! The post-handoff logical layer only. The exact reference determines the
selected branch; this file does not identify a rounded attention row or a loader. -/
namespace Coconut.NoPETargetWeightedCertificate

open Stack

inductive Op (m : ℕ) where
  | hold
  | pop
  | push (d : Fin m)

def runOp {m : ℕ} (op : Op m) (s : List (Fin m)) : List (Fin m) :=
  match op with
  | .hold => s
  | .pop => s.tail
  | .push d => d :: s

noncomputable def approxOp {m : ℕ} (op : Op m) (s : List (Fin m)) (z : ℝ) : ℝ :=
  match op with
  | .hold => z
  | .pop => match s with
    | [] => 0
    | d :: _ => base m * z - digit d
  | .push d => (digit d + z) / base m

noncomputable def err {m : ℕ} (s : List (Fin m)) (z : ℝ) : ℝ :=
  base m ^ s.length * |z - encode s|

theorem selected_exact {m : ℕ} (op : Op m) (s : List (Fin m)) :
    approxOp op s (encode s) = encode (runOp op s) := by
  cases op with
  | hold => rfl
  | push d => rfl
  | pop =>
    cases s with
    | nil => rfl
    | cons d ds => exact pop_cons d ds

theorem selected_weighted {m : ℕ} (op : Op m) (s : List (Fin m)) (z : ℝ) :
    err (runOp op s) (approxOp op s z) ≤ err s z := by
  rw [err, ← selected_exact op s]
  cases op with
  | hold => exact le_rfl
  | pop =>
    cases s with
    | nil =>
      simp [approxOp, err, runOp, encode]
    | cons d ds =>
      simp only [runOp, List.tail_cons, List.length_cons, approxOp, err]
      rw [show base m * z - digit d - (base m * encode (d :: ds) - digit d) =
        base m * (z - encode (d :: ds)) by ring, abs_mul, abs_of_pos (base_pos m), pow_succ]
      ring_nf
      exact le_rfl
  | push d =>
    simp only [runOp, List.length_cons, approxOp, err]
    rw [show (digit d + z) / base m - (digit d + encode s) / base m =
      (z - encode s) / base m by ring, abs_div, abs_of_pos (base_pos m), pow_succ]
    have hb : base m ≠ 0 := ne_of_gt (base_pos m)
    apply le_of_eq
    field_simp

def runBranch {m : ℕ} (ops : List (Op m)) (s : List (Fin m)) : List (Fin m) :=
  match ops with
  | [] => s
  | op :: tail => runBranch tail (runOp op s)

noncomputable def approxBranch {m : ℕ} (ops : List (Op m)) (s : List (Fin m)) (z : ℝ) : ℝ :=
  match ops with
  | [] => z
  | op :: tail => approxBranch tail (runOp op s) (approxOp op s z)

theorem branch_exact {m : ℕ} (ops : List (Op m)) (s : List (Fin m)) :
    approxBranch ops s (encode s) = encode (runBranch ops s) := by
  induction ops generalizing s with
  | nil => rfl
  | cons op ops ih =>
    rw [approxBranch, selected_exact, ih]
    rfl

theorem branch_weighted {m : ℕ} (ops : List (Op m)) (s : List (Fin m)) (z : ℝ) :
    err (runBranch ops s) (approxBranch ops s z) ≤ err s z := by
  induction ops generalizing s z with
  | nil => exact le_rfl
  | cons op ops ih =>
    exact (ih (runOp op s) (approxOp op s z)).trans (selected_weighted op s z)

theorem with_row_error {m : ℕ} (ops : List (Op m)) (s : List (Fin m))
    (z z' ε : ℝ) (h : |z' - approxBranch ops s z| ≤ ε) :
    err (runBranch ops s) z' ≤ err s z + base m ^ (runBranch ops s).length * ε := by
  let t := runBranch ops s
  have ht : |z' - encode t| ≤ |z' - approxBranch ops s z| +
      |approxBranch ops s z - encode t| := by
    simpa only [show z' - approxBranch ops s z + (approxBranch ops s z - encode t) =
      z' - encode t by ring] using
      (abs_add_le (z' - approxBranch ops s z) (approxBranch ops s z - encode t))
  change err t z' ≤ err s z + base m ^ t.length * ε
  have hmul : 0 ≤ base m ^ t.length := pow_nonneg (base_pos m).le _
  calc
    err t z' ≤ base m ^ t.length * (ε + |approxBranch ops s z - encode t|) :=
      mul_le_mul_of_nonneg_left (ht.trans (add_le_add_left h _)) hmul
    _ = err t (approxBranch ops s z) + base m ^ t.length * ε := by unfold err; ring
    _ ≤ _ := add_le_add_left (branch_weighted ops s z) _

theorem absolute_le_weighted {m : ℕ} (s : List (Fin m)) (z : ℝ) :
    |z - encode s| ≤ err s z := by
  simpa [err] using (mul_le_mul_of_nonneg_right
    (one_le_pow₀ (base_gt_one m).le (n := s.length)) (abs_nonneg (z - encode s)))

/-- A bootstrapped error estimate: the one-step bound is needed only inside
the decoding neighborhood, not for erroneous out-of-neighborhood runs. -/
theorem geometric_bootstrap (U : ℕ → ℝ) (u g q γ : ℝ)
    (hg : 0 ≤ g) (hq : 0 ≤ q) (hcap : u + g ≤ γ) (hinit : U 0 ≤ u)
    (hstep : ∀ t, U t ≤ γ → U (t+1) ≤ U t + g * (1-q) * q^t) :
    ∀ t, U t ≤ u + g*(1-q^t) ∧ U t ≤ γ := by
  intro t
  induction t with
  | zero =>
    constructor
    · simpa using hinit
    · linarith
  | succ t ih =>
    have hn := hstep t ih.2
    have hb : U (t+1) ≤ u + g*(1-q^(t+1)) := by
      calc
        U (t+1) ≤ (u + g*(1-q^t)) + g*(1-q)*q^t :=
          hn.trans (add_le_add_left ih.1 _)
        _ = u + g*(1-q^(t+1)) := by rw [pow_succ]; ring
    exact ⟨hb, hb.trans (by nlinarith [mul_nonneg hg (pow_nonneg hq (t+1))])⟩

/-- The two stack coordinates share one decoding budget. The local row
obligation must come from the actual rounded trajectory, and is needed
only when both current stacks are within their decoding neighborhoods. -/
theorem two_stacks_online {m : ℕ}
    (S : ℕ → Fin 2 → List (Fin m)) (z : ℕ → Fin 2 → ℝ)
    (ops : ℕ → Fin 2 → List (Op m)) (ε : ℕ → Fin 2 → ℝ)
    (u g q γ : ℝ) (hg : 0 ≤ g) (hq : 0 ≤ q) (hcap : u + g ≤ γ)
    (hinit : ∀ j, err (S 0 j) (z 0 j) ≤ u)
    (hreference : ∀ t j, S (t+1) j = runBranch (ops t j) (S t j))
    (hnoise : ∀ t, (∀ j, err (S t j) (z t j) ≤ γ) → ∀ j,
      |z (t+1) j - approxBranch (ops t j) (S t j) (z t j)| ≤ ε t j)
    (hbudget : ∀ t j, base m ^ (S (t+1) j).length * ε t j ≤ g*(1-q)*q^t) :
    ∀ t j, err (S t j) (z t j) ≤ u + g*(1-q^t) ∧
      |z t j - encode (S t j)| ≤ γ := by
  let U := fun t => max (err (S t 0) (z t 0)) (err (S t 1) (z t 1))
  have hmax : ∀ t j, err (S t j) (z t j) ≤ U t := by
    intro t j
    have hcases : j = 0 ∨ j = 1 := by
      have hj : j.val < 2 := j.isLt
      rcases show j.val = 0 ∨ j.val = 1 by omega with g | g
      · left
        exact Fin.ext g
      · right
        exact Fin.ext g
    rcases hcases with rfl | rfl
    · exact le_max_left _ _
    · exact le_max_right _ _
  have hu : U 0 ≤ u := max_le (hinit 0) (hinit 1)
  have hs : ∀ t, U t ≤ γ → U (t+1) ≤ U t + g*(1-q)*q^t := by
    intro t ht
    have hnext : ∀ j, err (S (t+1) j) (z (t+1) j) ≤ U t + g*(1-q)*q^t := by
      intro j
      have hn := hnoise t (fun k => (hmax t k).trans ht) j
      have hb := hbudget t j
      rw [hreference] at hb ⊢
      exact (with_row_error _ _ _ _ _ hn).trans (add_le_add (hmax t j) hb)
    exact max_le (hnext 0) (hnext 1)
  intro t j
  have ht := geometric_bootstrap U u g q γ hg hq hcap hu hs t
  exact ⟨(hmax t j).trans ht.1, (absolute_le_weighted _ _).trans ((hmax t j).trans ht.2)⟩

/-- A sufficient row-local precision budget; the initial factor can be tied
to input length, while the contraction is independent of the target time. -/
theorem weighted_decay {m n c t L : ℕ} {e d ε : ℝ}
    (he : 0 ≤ e) (hd : 0 ≤ d) (hL : L ≤ n+c+2*t)
    (hη : ε ≤ e*d^t) :
    base m ^ L * ε ≤ (base m ^ (n+c)*e) * (base m ^ 2*d)^t := by
  have hp : 0 ≤ base m ^ L := pow_nonneg (base_pos m).le _
  have hb : base m ^ L ≤ base m ^ (n+c+2*t) :=
    pow_le_pow_right₀ (base_gt_one m).le hL
  calc
    base m ^ L * ε ≤ base m ^ L * (e*d^t) := mul_le_mul_of_nonneg_left hη hp
    _ ≤ base m ^ (n+c+2*t) * (e*d^t) :=
      mul_le_mul_of_nonneg_right hb (mul_nonneg he (pow_nonneg hd _))
    _ = (base m ^ (n+c)*e) * (base m ^ 2*d)^t := by
      rw [pow_add, pow_mul, mul_pow]
      ring

end Coconut.NoPETargetWeightedCertificate
