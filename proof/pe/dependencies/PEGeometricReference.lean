import Residual
import PEBirthLocal
import PldrLlmMathFoundations.Softmax
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! The B.8–B.15 exact reference head. Prefix coordinates are zero-based,
so the first input digit is at index one and EOS is at index n+1. -/

namespace CoconutDecember.PEGeometricReference

open scoped BigOperators
open PEBirthRange PldrLlm

noncomputable section

def offset (B : ℝ) (j : ℕ) : ℝ := -(j : ℝ) * Real.log B

def digit (b : Bool) : ℝ := if b then 2 else 1

def prompt {n : ℕ} (w : Fin n → Bool) (j : Fin (n+2)) : Birth :=
  Fin.cases .bos (Fin.lastCases .eos (fun k => if w k then .one else .zero)) j

/-- The three physical slots are e₁ (EOS), e₂ (BOS), and e₃ (digit). -/
def basis {p : ℕ} (j : Fin p) : Fin p → ℝ := fun k => if k = j then 1 else 0

def slot {p : ℕ} (hp : 3 ≤ p) (j : Fin 3) : Fin p := Fin.castLE hp j

def rawHalf {p : ℕ} (hp : 3 ≤ p) (m : ℝ) (t : Birth) : Fin p → ℝ :=
  match t with
  | .eos => basis (slot hp 0)
  | .bos => basis (slot hp 1)
  | .zero => fun j => basis (slot hp 2) j / m
  | .one => fun j => 2 * basis (slot hp 2) j / m
  | .generated => fun _ => 0

def physicalInput {p : ℕ} (hp : 3 ≤ p) (m B : ℝ) (j : ℕ) (t : Birth) :
    Fin (p+p) → ℝ := fun i => pair (rawHalf hp m t) i + offset B j

def query {p : ℕ} (hp : 3 ≤ p) (rh : ℝ) : Fin p → ℝ :=
  fun i => rh * basis (slot hp 0) i

def key {p : ℕ} (hp : 3 ≤ p) (z : Fin (p+p) → ℝ) : Fin p → ℝ :=
  fun i => rowMean z * basis (slot hp 0) i

def value {p : ℕ} (hp : 3 ≤ p) (z : Fin (p+p) → ℝ) : ℝ × ℝ :=
  (A7.halfDiff z (slot hp 2), A7.halfDiff z (slot hp 1))

def score {p : ℕ} (q k : Fin p → ℝ) : ℝ :=
  (∑ i, q i * k i) / Real.sqrt (p : ℝ)

theorem reference_key {p : ℕ} (hp : 3 ≤ p) (m B : ℝ) (j : ℕ) (t : Birth) :
    key hp (physicalInput hp m B j t) = (fun i => offset B j * basis (slot hp 0) i) := by
  have : NeZero (p+p) := ⟨by omega⟩
  have hm : rowMean (pair (rawHalf hp m t)) = 0 := by
    simpa only [one_mul] using mean_scaled_pair (rawHalf hp m t) 1
  funext i
  unfold key physicalInput
  rw [rowMean_shift, hm, zero_add]

theorem reference_value {p : ℕ} (hp : 3 ≤ p) (m B : ℝ) (j : ℕ) (t : Birth) :
    value hp (physicalInput hp m B j t) = idealValues m t := by
  have hcoord (k : Fin p) :
      A7.halfDiff (physicalInput hp m B j t) k = rawHalf hp m t k := by
    simp only [A7.halfDiff, physicalInput, pair, Fin.append_left, Fin.append_right]
    ring
  have h01 : slot hp 0 ≠ slot hp 1 := by intro h; have := congrArg Fin.val h; simp [slot] at this
  have h02 : slot hp 0 ≠ slot hp 2 := by intro h; have := congrArg Fin.val h; simp [slot] at this
  have h12 : slot hp 1 ≠ slot hp 2 := by intro h; have := congrArg Fin.val h; simp [slot] at this
  cases t <;> simp [value, hcoord, rawHalf, basis, idealValues, h12, Ne.symm h01,
    Ne.symm h02, Ne.symm h12]

/-- B.8–B.9. A positive square-width bias cancels the standard
square-root scaling in scaled dot-product attention. -/
theorem reference_score {p : ℕ} (hp : 3 ≤ p) (rh m B : ℝ)
    (hrh : 0 < rh) (hsquare : (p:ℝ) = rh^2) (j : ℕ) (t : Birth) :
    score (query hp rh) (key hp (physicalInput hp m B j t)) = offset B j := by
  rw [reference_key, score, hsquare, Real.sqrt_sq hrh.le]
  rw [show (∑ i, query hp rh i * (offset B j * basis (slot hp 0) i)) =
      rh * offset B j by
    simp only [query, basis, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]]
  field_simp

theorem exp_offset {B : ℝ} (hB : 0 < B) (j : ℕ) :
    Real.exp (offset B j) = (B⁻¹)^j := by
  rw [offset, neg_mul, Real.exp_neg, Real.exp_nat_mul, Real.exp_log hB, inv_pow]

def denominator (B : ℝ) (N : ℕ) : ℝ := ∑ j : Fin N, (B⁻¹)^j.val

theorem denominator_succ (B : ℝ) (N : ℕ) :
    denominator B (N+1) = 1 + B⁻¹ * denominator B N := by
  unfold denominator
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, pow_zero, Fin.val_succ, pow_succ', Finset.mul_sum]

theorem denominator_ge_one {B : ℝ} (hB : 0 < B) (N : ℕ) :
    1 ≤ denominator B (N+1) := by
  rw [denominator_succ]
  have hs : 0 ≤ denominator B N := by unfold denominator; positivity
  exact le_add_of_nonneg_right (mul_nonneg (inv_nonneg.mpr hB.le) hs)

theorem denominator_telescope (B : ℝ) (N : ℕ) :
    (1-B⁻¹) * denominator B N = 1 - (B⁻¹)^N := by
  induction N with
  | zero => simp [denominator]
  | succ N ih =>
      rw [denominator_succ, pow_succ]
      linear_combination (B⁻¹) * ih

def weights (B : ℝ) (N : ℕ) : Fin N → ℝ := PldrLlm.softmax (fun j => offset B j.val)

theorem geometric_weights {B : ℝ} (hB : 0 < B) {N : ℕ} (j : Fin N) :
    weights B N j = (B⁻¹)^j.val / denominator B N := by
  unfold weights PldrLlm.softmax denominator
  simp only [exp_offset hB]

def weightedRead {N : ℕ} (scores : Fin N → ℝ) (vals : Fin N → ℝ × ℝ) : ℝ × ℝ :=
  (∑ j, PldrLlm.softmax scores j * (vals j).1,
   ∑ j, PldrLlm.softmax scores j * (vals j).2)

/-- Exact EOS observation from the inclusive prefix BOS, all bits, EOS. -/
def observations {n : ℕ} (m B : ℝ) (w : Fin n → Bool) : ℝ × ℝ :=
  weightedRead (fun j : Fin (n+2) => offset B j.val) (fun j => idealValues m (prompt w j))

/-- Reference EOS attention is the same computation on the concrete
projected prompt vectors. -/
theorem observations_eq_projected {p n : ℕ} (hp : 3 ≤ p) (rh m B : ℝ)
    (hrh : 0 < rh) (hsquare : (p:ℝ) = rh^2) (w : Fin n → Bool) :
    weightedRead
      (fun j : Fin (n+2) => score (query hp rh) (key hp (physicalInput hp m B j.val (prompt w j))))
      (fun j => value hp (physicalInput hp m B j.val (prompt w j))) = observations m B w := by
  simp only [reference_score hp rh m B hrh hsquare, reference_value, observations]

def stackEncoding {n : ℕ} (B : ℝ) (w : Fin n → Bool) : ℝ :=
  ∑ j, digit (w j) * (B⁻¹)^(j.val+1)

private theorem bit_digit (m : ℝ) (b : Bool) :
    (idealValues m (if b then Birth.one else Birth.zero)).1 = digit b / m := by
  cases b <;> simp [idealValues, digit]

private theorem bit_bos (m : ℝ) (b : Bool) :
    (idealValues m (if b then Birth.one else Birth.zero)).2 = 0 := by
  cases b <;> rfl

/-- B.11/B.14. The BOS and EOS numerator values are zero, and only
BOS contributes to the anchor numerator. -/
theorem eos_observations {n : ℕ} (m B : ℝ) (hB : 0 < B) (w : Fin n → Bool) :
    observations m B w =
      (stackEncoding B w / (m * denominator B (n+2)), 1 / denominator B (n+2)) := by
  change ((∑ j : Fin (n+2), weights B (n+2) j * (idealValues m (prompt w j)).1),
      ∑ j : Fin (n+2), weights B (n+2) j * (idealValues m (prompt w j)).2) = _
  apply Prod.ext
  · rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
    simp only [prompt, Fin.cases_zero, Fin.cases_succ, Fin.lastCases_castSucc, Fin.lastCases_last,
      bit_digit]
    simp only [idealValues, mul_zero, zero_add, add_zero]
    unfold stackEncoding
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro j _
    rw [geometric_weights hB]
    simp only [Fin.val_succ, Fin.val_castSucc]
    ring
  · change (∑ j : Fin (n+2), weights B (n+2) j * (idealValues m (prompt w j)).2) =
      1 / denominator B (n+2)
    conv_lhs => rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
    simp only [prompt, Fin.cases_zero, Fin.cases_succ, Fin.lastCases_castSucc, Fin.lastCases_last,
      bit_bos]
    simp only [idealValues, mul_zero, mul_one, add_zero, Finset.sum_const_zero]
    rw [geometric_weights hB]
    simp

/-- B.15. The anchor bound is independent of prompt length, including n=0. -/
theorem eos_observation_bounds {n : ℕ} (m B : ℝ) (hm : 2 ≤ m) (hB : 1 < B)
    (w : Fin n → Bool) :
    0 ≤ (observations m B w).1 ∧ (observations m B w).1 ≤ 1 ∧
      (B-1)/B ≤ (observations m B w).2 ∧ (observations m B w).2 ≤ 1 ∧
      m * (observations m B w).1 / (observations m B w).2 = stackEncoding B w := by
  have hB0 : 0 < B := lt_trans zero_lt_one hB
  have hDen := denominator_ge_one hB0 (n+1)
  have hDen0 : 0 < denominator B (n+2) := zero_lt_one.trans_le hDen
  have hm0 : 0 < m := by linarith
  have hgood (j : Fin (n+2)) := ideal_good hm (prompt w j)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · change 0 ≤ ∑ j : Fin (n+2),
      PldrLlm.softmax (fun k : Fin (n+2) => offset B k.val) j * (idealValues m (prompt w j)).1
    exact Finset.sum_nonneg fun j _ => mul_nonneg (PldrLlm.softmax_pos (fun k : Fin (n+2) =>
      offset B k.val) j).le (hgood j).1
  · apply PldrLlm.softmax_avg_le
    intro j
    have h := hgood j
    exact (le_add_of_nonneg_right h.2.1).trans h.2.2
  · rw [eos_observations m B hB0 w]
    change (B-1)/B ≤ 1 / denominator B (n+2)
    apply (le_div_iff₀ hDen0).2
    rw [show (B-1)/B = 1-B⁻¹ by field_simp, denominator_telescope]
    have hnonneg : 0 ≤ (B⁻¹)^(n+2) := by positivity
    linarith
  · rw [eos_observations m B hB0 w]
    exact (div_le_iff₀ hDen0).2 (by simpa only [one_mul] using hDen)
  · rw [eos_observations m B hB0 w]
    change m * (stackEncoding B w / (m * denominator B (n+2))) /
      (1 / denominator B (n+2)) = stackEncoding B w
    field_simp

theorem eos_empty {m B : ℝ} (hB : 0 < B) (w : Fin 0 → Bool) :
    observations m B w = (0, 1 / (1+B⁻¹)) := by
  rw [eos_observations m B hB w]
  simp [stackEncoding, denominator]

theorem eos_anchor_pos {n : ℕ} (m B : ℝ) (hB : 0 < B) (w : Fin n → Bool) :
    0 < (observations m B w).2 := by
  rw [eos_observations m B hB w]
  exact one_div_pos.mpr (zero_lt_one.trans_le (denominator_ge_one hB (n+1)))

/-- B.14's running example, with the stack base eight. -/
theorem stackEncoding_110 :
    stackEncoding 8 (![true, true, false] : Fin 3 → Bool) = (145 : ℝ) / 512 := by
  norm_num [stackEncoding, Fin.sum_univ_succ, digit]

#print axioms reference_key
#print axioms reference_value
#print axioms reference_score
#print axioms geometric_weights
#print axioms observations_eq_projected
#print axioms eos_observations
#print axioms eos_observation_bounds
#print axioms eos_empty
#print axioms eos_anchor_pos
#print axioms stackEncoding_110

end

end CoconutDecember.PEGeometricReference
