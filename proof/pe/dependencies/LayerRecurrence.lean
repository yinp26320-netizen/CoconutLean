import RowBudget

/-! Appendix I.4, p. 126. Index layers from zero. Thus at layer j the
incoming error multiplier is r_j, and the outgoing multiplier is r_(j+1).
Constants are rational, while errors and tolerances are real. -/
namespace CoconutDecember.I4
open J5
variable {L : ℕ} {heads : Fin L → ℕ}

/-- The first L steps compute the paper's recurrence, starting from zero.
Only indices n ≤ L occur in record estimates. -/
def layerScale (A : Fin L → ℚ) : ℕ → ℚ
  | 0 => 0
  | n + 1 => (if h : n < L then A ⟨n, h⟩ else 0) * layerScale A n + 1

theorem layerScale_next (A : Fin L → ℚ) (j : Fin L) :
    layerScale A (j.val + 1) = A j * layerScale A j.val + 1 := by
  simp [layerScale, j.isLt]

/-- Finite maximum in I.4: old cache, last hidden state, and both new
cache entries at each head of each layer. -/
def evalConstant (A : Fin L → ℚ) (aK aV : (j : Fin L) → Fin (heads j) → ℚ) : ℚ :=
  max (max 1 (layerScale A L))
    (layerMax fun j => layerMax fun a =>
      max (aK j a * layerScale A j.val + 1) (aV j a * layerScale A j.val + 1))

variable (A : Fin L → ℚ) (aK aV : (j : Fin L) → Fin (heads j) → ℚ)

theorem one_le_evalConstant : 1 ≤ evalConstant A aK aV :=
  (le_max_left ..).trans (le_max_left ..)

theorem final_le_evalConstant : layerScale A L ≤ evalConstant A aK aV :=
  (le_max_right ..).trans (le_max_left ..)

theorem kv_le_evalConstant (j : Fin L) (a : Fin (heads j)) :
    max (aK j a * layerScale A j.val + 1) (aV j a * layerScale A j.val + 1)
      ≤ evalConstant A aK aV := by
  unfold evalConstant
  let entry (l : Fin L) (b : Fin (heads l)) :=
    max (aK l b * layerScale A l.val + 1) (aV l b * layerScale A l.val + 1)
  have hh := layer_le_max (entry j) a
  have hl := layer_le_max (fun l => layerMax (entry l)) j
  exact (hh.trans hl).trans (le_max_right ..)

/-- Insert the exact block evaluated on the numerical input (middle).
Applies to hidden, key, or value outputs in their respective norm metrics. -/
theorem local_compare {X : Type*} [PseudoMetricSpace X] (num middle ref : X)
    (ξ a E : ℝ) (hnum : dist num middle ≤ ξ) (href : dist middle ref ≤ a * E) :
    dist num ref ≤ a * E + ξ :=
  (dist_triangle num middle ref).trans (by linarith)

theorem hidden_error (e : Fin (L+1) → ℝ) (ξ : ℝ)
    (hA : ∀ j, 0 ≤ A j) (hzero : e 0 = 0)
    (hstep : ∀ j : Fin L, e j.succ ≤ (A j : ℝ) * e j.castSucc + ξ)
    (i : Fin (L+1)) : e i ≤ (layerScale A i.val : ℝ) * ξ := by
  refine Fin.induction ?_ (fun j ih => ?_) i
  · simp [hzero, layerScale]
  · rw [Fin.val_succ, layerScale_next]
    push_cast
    calc
      e j.succ ≤ (A j : ℝ) * e j.castSucc + ξ := hstep j
      _ ≤ (A j : ℝ) * ((layerScale A j.val : ℝ) * ξ) + ξ :=
        add_le_add_left (mul_le_mul_of_nonneg_left ih (by exact_mod_cast hA j)) _
      _ = _ := by ring

/-- Error for the returned entries when every local block has tolerance
η/Cev. Old entries, copied identically, have zero error. The hypotheses
`hstep`, `hkey` and `hvalue` are the per-block comparisons of I.4. -/
theorem record_error (e : Fin (L+1) → ℝ)
    (keyErr valueErr : (j : Fin L) → Fin (heads j) → ℝ) (η : ℝ)
    (hη : 0 ≤ η) (hA : ∀ j, 0 ≤ A j)
    (hK : ∀ j a, 0 ≤ aK j a) (hV : ∀ j a, 0 ≤ aV j a) (hzero : e 0 = 0)
    (hstep : ∀ j : Fin L, e j.succ ≤ (A j : ℝ) * e j.castSucc + η / evalConstant A aK aV)
    (hkey : ∀ j a, keyErr j a ≤ (aK j a : ℝ) * e j.castSucc + η / evalConstant A aK aV)
    (hvalue : ∀ j a, valueErr j a ≤ (aV j a : ℝ) * e j.castSucc + η / evalConstant A aK aV) :
    e (Fin.last L) ≤ η ∧ ∀ j a, keyErr j a ≤ η ∧ valueErr j a ≤ η := by
  let C := evalConstant A aK aV
  let ξ := η / (C : ℝ)
  have hC1 : (1 : ℝ) ≤ C := by exact_mod_cast one_le_evalConstant A aK aV
  have hC : 0 < (C : ℝ) := by linarith
  have hξ : 0 ≤ ξ := div_nonneg hη hC.le
  have hbudget : (C : ℝ) * ξ = η := by dsimp [ξ]; field_simp
  have he := hidden_error A e ξ hA hzero hstep
  constructor
  · have hlast : (layerScale A L : ℝ) ≤ C := by exact_mod_cast final_le_evalConstant A aK aV
    exact (he (Fin.last L)).trans ((mul_le_mul_of_nonneg_right hlast hξ).trans_eq hbudget)
  · intro j a
    have bound (b : ℚ) (hb : 0 ≤ b) (hbC : b * layerScale A j.val + 1 ≤ C) :
        (b : ℝ) * e j.castSucc + ξ ≤ η := by
      have hbC' : (b : ℝ) * (layerScale A j.val : ℝ) + 1 ≤ (C : ℝ) := by exact_mod_cast hbC
      calc
        _ ≤ (b : ℝ) * ((layerScale A j.val : ℝ) * ξ) + ξ :=
          add_le_add_left (mul_le_mul_of_nonneg_left (he _) (by exact_mod_cast hb)) _
        _ = ((b : ℝ) * (layerScale A j.val : ℝ) + 1) * ξ := by ring
        _ ≤ (C : ℝ) * ξ := mul_le_mul_of_nonneg_right hbC' hξ
        _ = η := hbudget
    have h := kv_le_evalConstant A aK aV j a
    exact ⟨(hkey j a).trans (bound _ (hK j a) ((le_max_left ..).trans h)),
      (hvalue j a).trans (bound _ (hV j a) ((le_max_right ..).trans h))⟩

/-- With zero input error, changing only the first layer's amplification
factor leaves every r and hence the full-record multiplier unchanged. -/
theorem evalConstant_eq_of_after_first (A B : Fin L → ℚ)
    (aK aV : (j : Fin L) → Fin (heads j) → ℚ)
    (h : ∀ j : Fin L, 0 < j.val → A j = B j) :
    evalConstant A aK aV = evalConstant B aK aV := by
  have hscale (n : ℕ) : layerScale A n = layerScale B n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      by_cases hn : n < L
      · simp only [layerScale, dif_pos hn, ih]
        by_cases hn0 : n = 0
        · subst n
          simp [layerScale]
        · rw [h ⟨n, hn⟩ (Nat.pos_of_ne_zero hn0)]
      · simp [layerScale, hn]
  simp only [evalConstant, hscale]

#print axioms evalConstant_eq_of_after_first
#print axioms layerScale_next
#print axioms one_le_evalConstant
#print axioms kv_le_evalConstant
#print axioms local_compare
#print axioms hidden_error
#print axioms record_error

end CoconutDecember.I4
