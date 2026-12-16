import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! PE, Appendix B.2/B.3/B.6/B.12 and J.1/J.3/J.6, 136-page PDF.
History entries retain their own birth grid. This module bounds the stored
values, not the numerical head's approximation to the exact weighted read. -/
namespace CoconutDecember.PEBirthRange
open scoped BigOperators
open Finset

/-- Explicit formula from J.1. This is definitionally the same scalar
floor rule as CoconutDecember.J1.roundDown. -/
noncomputable def roundDown (s : ℕ) (x : ℝ) : ℝ :=
  (⌊(2:ℝ)^s * x⌋ : ℝ) / 2^s

theorem roundDown_le (s : ℕ) (x : ℝ) : roundDown s x ≤ x := by
  have hm : 0 < (2:ℝ)^s := by positivity
  apply (div_le_iff₀ hm).mpr
  simpa only [mul_comm x] using Int.floor_le ((2:ℝ)^s * x)

/-- For an inclusive history indexed by Fin(n+1), each visible score
has positive Softmax weight. Both channels use this identical row. -/
noncomputable def softmax {n : ℕ} (s : Fin (n+1) → ℝ) (j : Fin (n+1)) : ℝ :=
  Real.exp (s j) / (∑ i, Real.exp (s i))

theorem expSum_pos {n : ℕ} (s : Fin (n+1) → ℝ) :
    0 < ∑ i, Real.exp (s i) := by
  exact Finset.sum_pos (fun i _ => Real.exp_pos (s i)) ⟨0, Finset.mem_univ _⟩

theorem softmax_pos {n : ℕ} (s : Fin (n+1) → ℝ) (j : Fin (n+1)) :
    0 < softmax s j := div_pos (Real.exp_pos _) (expSum_pos s)

theorem softmax_sum_one {n : ℕ} (s : Fin (n+1) → ℝ) :
    ∑ j, softmax s j = 1 := by
  simp only [softmax, ← Finset.sum_div]
  exact div_self (ne_of_gt (expSum_pos s))

noncomputable def readChannel {n : ℕ} (s v : Fin (n+1) → ℝ) : ℝ :=
  ∑ j, softmax s j * v j

theorem softmax_avg_le {n : ℕ} (s v : Fin (n+1) → ℝ)
    (hv : ∀ j, v j ≤ 1) : readChannel s v ≤ 1 := by
  rw [← softmax_sum_one s]
  exact Finset.sum_le_sum fun j _ => by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (hv j) (softmax_pos s j).le

/-- B.18's scalar gate. -/
def eosGate (x e : ℝ) : ℝ := max 0 x - max 0 (x - e)

theorem eosGate_disabled (x : ℝ) : eosGate x 0 = 0 := by simp [eosGate]

theorem eosGate_pass (x e : ℝ) (hx : 0 ≤ x) (hle : x ≤ e) :
    eosGate x e = x := by
  simp [eosGate, max_eq_right hx, max_eq_left (sub_nonpos.mpr hle)]

inductive Birth where
  | bos | zero | one | eos | generated
  deriving DecidableEq

/-- The two relevant positive halves of (B.2), in B.6 head order. -/
noncomputable def idealValues (m : ℝ) : Birth → ℝ × ℝ
  | .bos => (0, 1)
  | .zero => (1/m, 0)
  | .one => (2/m, 0)
  | .eos => (0, 0)
  | .generated => (0, 0)

/-- The two actual active B.6 lanes, before the frozen write. No
pairedness premise on the incoming physical vector. -/
noncomputable def birthValues (xNpos xNneg xBpos xBneg c : ℝ) : ℝ × ℝ :=
  (((xNpos + c) - (xNneg + c)) / 2,
   ((xBpos + c) - (xBneg + c)) / 2)

theorem physical_birth (m c : ℝ) (t : Birth) :
    let v := idealValues m t
    birthValues v.1 (-v.1) v.2 (-v.2) c = v := by
  dsimp only
  apply Prod.ext
  · change ((_ + c) - (_ + c)) / 2 = _
    ring
  · change ((_ + c) - (_ + c)) / 2 = _
    ring

/-- A generated row requires the two physical halves of each lane to
agree, not global exact pairedness (which J.1 need not preserve). -/
theorem generated_birth (xN xB c : ℝ) :
    birthValues xN xN xB xB c = (0, 0) := by simp [birthValues]

theorem roundDown_nonneg_real {x : ℝ} (hx : 0 ≤ x) (s : ℕ) :
    0 ≤ roundDown s x := by
  have hm : 0 < (2 : ℝ)^s := by positivity
  have hfloor : 0 ≤ ⌊(2 : ℝ)^s * x⌋ := Int.floor_nonneg.mpr (mul_nonneg hm.le hx)
  unfold roundDown
  exact div_nonneg (by exact_mod_cast hfloor) hm.le

def Good (v : ℝ × ℝ) : Prop := 0 ≤ v.1 ∧ 0 ≤ v.2 ∧ v.1 + v.2 ≤ 1

theorem ideal_good {m : ℝ} (hm : 2 ≤ m) (t : Birth) :
    Good (idealValues m t) := by
  have hp : 0 < m := by linarith
  have h1 : m⁻¹ ≤ (1 : ℝ) := by
    simpa only [one_div] using ((div_le_iff₀ hp).mpr (by linarith) : (1:ℝ) / m ≤ 1)
  have h2 : 2 / m ≤ (1 : ℝ) := (div_le_iff₀ hp).mpr (by linarith)
  cases t <;> simp [idealValues, Good, h1, h2, div_nonneg, hp.le]

noncomputable def writeBirth (s : ℕ) (v : ℝ × ℝ) : ℝ × ℝ :=
  (roundDown s v.1, roundDown s v.2)

theorem writeBirth_good (s : ℕ) {v : ℝ × ℝ} (hv : Good v) :
    Good (writeBirth s v) := by
  rcases hv with ⟨hx,hy,hxy⟩
  have hrx := roundDown_le s v.1
  have hry := roundDown_le s v.2
  exact ⟨roundDown_nonneg_real hx s, roundDown_nonneg_real hy s, by
    change roundDown s v.1 + roundDown s v.2 ≤ 1
    linarith⟩

theorem readBirth_simplex {n : ℕ} {m : ℝ} (hm : 2 ≤ m)
    (tags : Fin (n+1) → Birth) (birthGrid : Fin (n+1) → ℕ)
    (scores : Fin (n+1) → ℝ) :
    Good (readChannel scores (fun j => (writeBirth (birthGrid j) (idealValues m (tags j))).1),
          readChannel scores (fun j => (writeBirth (birthGrid j) (idealValues m (tags j))).2)) := by
  let v := fun j => writeBirth (birthGrid j) (idealValues m (tags j))
  have hv (j) : Good (v j) := writeBirth_good _ (ideal_good hm _)
  change Good (readChannel scores (fun j => (v j).1), readChannel scores (fun j => (v j).2))
  unfold Good readChannel
  dsimp only
  constructor
  · exact Finset.sum_nonneg fun j _ => mul_nonneg (softmax_pos scores j).le (hv j).1
  constructor
  · exact Finset.sum_nonneg fun j _ => mul_nonneg (softmax_pos scores j).le (hv j).2.1
  · rw [← Finset.sum_add_distrib]
    simp only [← mul_add]
    exact softmax_avg_le scores (fun j => (v j).1+(v j).2) (fun j => (hv j).2.2)

/-- With the concrete raw halves (and zero values for generated rows),
substituting each actual common-mode shift before each birth write
does not change the bounded inclusive read. -/
theorem readPhysicalBirth_simplex {n : ℕ} {m : ℝ} (hm : 2 ≤ m)
    (tags : Fin (n+1) → Birth) (birthGrid : Fin (n+1) → ℕ)
    (shift scores : Fin (n+1) → ℝ) :
    let vals := fun j =>
      let u := idealValues m (tags j)
      writeBirth (birthGrid j) (birthValues u.1 (-u.1) u.2 (-u.2) (shift j))
    Good (readChannel scores (fun j => (vals j).1),
          readChannel scores (fun j => (vals j).2)) := by
  dsimp only
  simp only [physical_birth]
  exact readBirth_simplex hm tags birthGrid scores

theorem read_energy_of_good (u : ℝ × ℝ) (h : Good u) :
    u.1^2 + u.2^2 ≤ 1 := by
  rcases h with ⟨hx,hy,hs⟩
  have he := mul_nonneg hx hy
  have hh := mul_nonneg (by linarith : 0 ≤ 1 - (u.1 + u.2))
    (by linarith : 0 ≤ 1 + (u.1 + u.2))
  nlinarith

/-- The J.5 head uses one list of nonnegative coefficients for
both lanes. At least one coefficient is positive (the max-shifted
score has exact exponential one). Positivity and normalization,
not accuracy of the exponential approximants, give this range. -/
noncomputable def mixChannel {n : ℕ} (a v : Fin (n+1) → ℝ) : ℝ :=
  (∑ j, a j * v j) / (∑ j, a j)

theorem J3_mixedRounded_good {n : ℕ} (a : Fin (n+1) → ℝ)
    (v : Fin (n+1) → ℝ × ℝ) (ha : ∀ j, 0 ≤ a j)
    (hj : ∃ j, 0 < a j) (hv : ∀ j, Good (v j)) (s : ℕ) :
    Good (writeBirth s (mixChannel a (fun j => (v j).1),
                        mixChannel a (fun j => (v j).2))) := by
  obtain ⟨j, hp⟩ := hj
  have hz : 0 < ∑ i, a i := lt_of_lt_of_le hp
    (Finset.single_le_sum (fun i _ => ha i) (Finset.mem_univ j))
  apply writeBirth_good s
  change 0 ≤ mixChannel a (fun j => (v j).1) ∧
    0 ≤ mixChannel a (fun j => (v j).2) ∧
    mixChannel a (fun j => (v j).1) + mixChannel a (fun j => (v j).2) ≤ 1
  unfold mixChannel
  constructor
  · exact div_nonneg (Finset.sum_nonneg fun i _ => mul_nonneg (ha i) (hv i).1) hz.le
  constructor
  · exact div_nonneg (Finset.sum_nonneg fun i _ => mul_nonneg (ha i) (hv i).2.1) hz.le
  · rw [← add_div, ← Finset.sum_add_distrib]
    apply (div_le_iff₀ hz).mpr
    simp only [one_mul, ← mul_add]
    exact Finset.sum_le_sum fun i _ => by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (hv i).2.2 (ha i)

/-- B.7 / B.12: two distinct observation coordinates are written
into each half, with opposite signs. All other coordinates are zero.
The only data read here are the two active components of the first head. -/
noncomputable def observations {p : ℕ} (iN iB : Fin p) (uN uB : ℝ) : Fin p → ℝ :=
  fun j => (if j = iN then uN else 0) + (if j = iB then uB else 0)

theorem obs_at_N {p : ℕ} (iN iB : Fin p) (hne : iN ≠ iB) (uN uB : ℝ) :
    observations iN iB uN uB iN = uN := by
  simp [observations, hne]

theorem obs_at_B {p : ℕ} (iN iB : Fin p) (hne : iN ≠ iB) (uN uB : ℝ) :
    observations iN iB uN uB iB = uB := by
  simp [observations, Ne.symm hne]

theorem obs_off {p : ℕ} (iN iB j : Fin p) (hN : j ≠ iN) (hB : j ≠ iB)
    (uN uB : ℝ) : observations iN iB uN uB j = 0 := by
  simp [observations, hN, hB]

/-- B.19 at a generated row. The first three raw slots and both read
slots are projected away; the zero EOS flag disables both additions,
irrespective of the observed values. `transient` represents the first five
coordinates, and the instantiation fixes the program coordinates outside it. -/
noncomputable def initialMap {p : ℕ} (transient : Fin p → Bool)
    (v t0 rs : Fin p → ℝ) (uN uB e m : ℝ) : Fin p → ℝ :=
  fun j => (if transient j then 0 else v j) +
    eosGate uB e * t0 j + m * eosGate uN e * rs j

theorem generated_B19 {p : ℕ} (transient : Fin p → Bool)
    (v t0 rs : Fin p → ℝ) (uN uB m : ℝ) (j : Fin p) :
    initialMap transient v t0 rs uN uB 0 m j =
      (if transient j then 0 else v j) := by
  simp [initialMap, eosGate_disabled]

theorem eos_B19 {p : ℕ} (transient : Fin p → Bool)
    (v t0 rs : Fin p → ℝ) (uN uB e m : ℝ)
    (hzero : ∀ j, transient j = false → v j = 0)
    (hN : 0 ≤ uN) (hNe : uN ≤ e) (hB : 0 ≤ uB) (hBe : uB ≤ e)
    (j : Fin p) :
    initialMap transient v t0 rs uN uB e m j = uB * t0 j + m * uN * rs j := by
  have hp : (if transient j then 0 else v j) = 0 := by
    cases h : transient j
    · simp [hzero j h]
    · simp
  simp only [initialMap, hp, eosGate_pass uN e hN hNe, eosGate_pass uB e hB hBe,
    zero_add]

#print axioms J3_mixedRounded_good
#print axioms obs_at_N
#print axioms obs_at_B
#print axioms obs_off
#print axioms generated_B19
#print axioms eos_B19
#print axioms physical_birth
#print axioms generated_birth
#print axioms writeBirth_good
#print axioms readBirth_simplex
#print axioms readPhysicalBirth_simplex
#print axioms read_energy_of_good
end CoconutDecember.PEBirthRange
