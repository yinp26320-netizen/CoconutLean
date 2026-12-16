import Coconut.MomentSyntheticQuotient
import Coconut.MomentReconstruction
import Coconut.IntegerProductTable
import Mathlib.Data.Rat.Floor
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Appendix F.2, Lemma F.3. Positions are zero-based. Each approximate
term is rounded down after clearing its dyadic weight denominator.
The integer sum is rounded down once more before returning the coefficient. -/

namespace Coconut.MomentSignedRounding

open scoped BigOperators

def dyadic (num bits : ℕ) : ℚ := (num : ℚ) / (2 : ℚ)^bits

def term (n : ℕ) (q d : ℤ) (num bits : ℕ) : ℚ :=
  (n : ℚ) * ((q : ℚ) / (d : ℚ)) / dyadic num bits

/-- Clear the weight denominator before division. The node-difference
product can have either sign, so use signed flooring division. -/
def roundTerm (n ell : ℕ) (q d : ℤ) (num bits : ℕ) : ℤ :=
  Int.fdiv ((2 : ℤ)^(ell + bits) * (n : ℤ) * q) (d * (num : ℤ))

private theorem fdiv_eq_floor (a b : ℤ) : a.fdiv b = ⌊(a : ℚ) / (b : ℚ)⌋ := by
  have positive (a b : ℤ) (hb : 0 ≤ b) : a.fdiv b = ⌊(a : ℚ) / (b : ℚ)⌋ := by
    have hcast : (b.toNat : ℤ) = b := Int.toNat_of_nonneg hb
    have hrat : (b.toNat : ℚ) = (b : ℚ) := by exact_mod_cast hcast
    rw [Int.fdiv_eq_ediv_of_nonneg _ hb]
    simpa only [hcast, hrat] using (Rat.floor_intCast_div_natCast a b.toNat).symm
  by_cases hb : 0 ≤ b
  · exact positive a b hb
  · simpa only [Int.neg_fdiv_neg, Int.cast_neg, neg_div_neg_eq] using
      positive (-a) (-b) (by omega)

theorem roundTerm_spec (n ell : ℕ) (q d : ℤ) (hd : d ≠ 0) (num bits : ℕ) (hnum : 0 < num) :
    roundTerm n ell q d num bits = ⌊(2 : ℚ)^ell * term n q d num bits⌋ := by
  rw [roundTerm, fdiv_eq_floor]
  apply congrArg Int.floor
  push_cast
  have hdQ : (d : ℚ) ≠ 0 := by exact_mod_cast hd
  have hnQ : (num : ℚ) ≠ 0 := by exact_mod_cast hnum.ne'
  rw [term, dyadic, pow_add]
  field_simp

def accumulate {n : ℕ} (entries : Fin n → ℤ) : ℤ :=
  ∑ i, (4 : ℤ)^i.val * entries i

def finish (n ell : ℕ) (total : ℤ) : ℚ :=
  ((total.fdiv ((4 : ℤ)^n) : ℤ) : ℚ) / (2 : ℚ)^ell

theorem finish_spec (n ell : ℕ) (total : ℤ) :
    finish n ell total = (⌊(total : ℚ) / (4 : ℚ)^n⌋ : ℤ) / (2 : ℚ)^ell := by
  simp only [finish, fdiv_eq_floor, Int.cast_pow, Int.cast_ofNat]

def run {n : ℕ} (ell : ℕ) (q d : Fin n → ℤ) (num bits : Fin n → ℕ) : ℚ :=
  finish n ell (accumulate fun i => roundTerm n ell (q i) (d i) (num i) (bits i))

def fromSynthetic {n : ℕ} (s ell r : ℕ) (nodes : Fin (n+1) → ℤ)
    (table : ℕ → ℤ) (num bits : Fin (n+1) → ℕ) : ℚ :=
  run ell (fun i => MomentSyntheticQuotient.quotientCoeff table s (nodes i) (n+1) r)
    (MomentSyntheticQuotient.denominator nodes) num bits

/-- The actual signed integer program returns the nested floors of the
approximate Lagrange terms. -/
theorem fromSynthetic_spec {n : ℕ} (s ell r : ℕ) (hr : r < n+1)
    (nodes : Fin (n+1) → ℤ) (hinj : Function.Injective nodes)
    (table : ℕ → ℤ) (hP : ∀ i ≤ n+1, table i = (MomentSyntheticQuotient.fullProduct s nodes).coeff i)
    (num bits : Fin (n+1) → ℕ) (hnum : ∀ i, 0 < num i) :
    let entries := fun i => ⌊(2 : ℚ)^ell *
      MomentReconstruction.isolateCoeff (MomentSyntheticQuotient.approximateNode s nodes)
        (fun j => dyadic (num j) (bits j)) i r⌋
    fromSynthetic s ell r nodes table num bits =
      (⌊(accumulate entries : ℚ) / (4 : ℚ)^(n+1)⌋ : ℤ) / (2 : ℚ)^ell := by
  have rows :
      (fun i => roundTerm (n+1) ell
        (MomentSyntheticQuotient.quotientCoeff table s (nodes i) (n+1) r)
        (MomentSyntheticQuotient.denominator nodes i) (num i) (bits i)) =
      (fun i => ⌊(2 : ℚ)^ell *
        MomentReconstruction.isolateCoeff (MomentSyntheticQuotient.approximateNode s nodes)
          (fun j => dyadic (num j) (bits j)) i r⌋) := by
    funext i
    rw [roundTerm_spec _ _ _ _ (MomentSyntheticQuotient.denominator_spec s nodes hinj i).2
      _ _ (hnum i)]
    simp only [term, MomentReconstruction.isolateCoeff, MomentReconstruction.lagrangeCoeff,
      MomentSyntheticQuotient.lagrangeCoeff_spec s nodes hinj i table hP r hr]
  dsimp only
  rw [fromSynthetic, run, rows, finish_spec]


def weight {n : ℕ} (i : Fin n) : ℚ := (4 : ℚ)^i.val / (4 : ℚ)^n

private theorem weight_nonneg {n : ℕ} (i : Fin n) : 0 ≤ weight i := by
  unfold weight
  positivity

private theorem weight_mass_le (n : ℕ) : (∑ i : Fin n, weight i) ≤ 1/3 := by
  unfold weight
  simp_rw [div_eq_mul_inv]
  rw [← Finset.sum_mul, Fin.sum_univ_eq_sum_range, geom_sum_eq (by norm_num : (4 : ℚ) ≠ 1)]
  norm_num
  have hp : 0 < (4 : ℚ)^n := by positivity
  rw [← div_eq_mul_inv, div_le_iff₀ hp, div_le_iff₀ (by norm_num : (0 : ℚ) < 3)]
  linarith

/-- The integer alignment weight represents the same base-four weight
used by the moment reconstruction. -/
theorem weight_eq_codeWeight {n : ℕ} (i : Fin n) :
    (weight i : ℝ) = MomentReconstruction.codeWeight (K := ℝ) i := by
  unfold weight MomentReconstruction.codeWeight
  push_cast
  rw [div_pow, one_pow]
  have he : i.val + (n - i.val) = n := by omega
  calc
    _ = (4 : ℝ)^i.val / ((4 : ℝ)^i.val * (4 : ℝ)^(n-i.val)) := by
      rw [← pow_add, he]
    _ = _ := by field_simp

private theorem floorGrid_loss (ell : ℕ) (z : ℚ) :
    let rounded := (⌊(2 : ℚ)^ell * z⌋ : ℤ) / (2 : ℚ)^ell
    0 ≤ z - rounded ∧ z - rounded < 1 / (2 : ℚ)^ell := by
  let p := (2 : ℚ)^ell
  have hp : 0 < p := by dsimp [p]; positivity
  have hlo := Int.floor_le (p * z)
  have hhi := Int.lt_floor_add_one (p * z)
  change 0 ≤ z - ((⌊p * z⌋ : ℤ) : ℚ) / p ∧
    z - ((⌊p * z⌋ : ℤ) : ℚ) / p < 1 / p
  constructor
  · rw [sub_nonneg, div_le_iff₀ hp]
    simpa only [mul_comm z p] using hlo
  · rw [sub_lt_iff_lt_add, ← add_div, lt_div_iff₀ hp]
    simpa only [mul_comm z p, add_comm (1 : ℚ)] using hhi

/-- Both floors are downward. Their combined loss is at most a weighted
sum of first-grid units plus one final-grid unit, strictly below 4/3 units. -/
theorem roundingLoss {n : ℕ} (ell : ℕ) (q d : Fin n → ℤ) (num bits : Fin n → ℕ)
    (hd : ∀ i, d i ≠ 0) (hnum : ∀ i, 0 < num i) :
    let ideal := ∑ i, weight i * term n (q i) (d i) (num i) (bits i)
    0 ≤ ideal - run ell q d num bits ∧
      ideal - run ell q d num bits < (4/3 : ℚ) * (1 / (2 : ℚ)^ell) := by
  let entries := fun i => roundTerm n ell (q i) (d i) (num i) (bits i)
  let exactTerm := fun i => term n (q i) (d i) (num i) (bits i)
  let unit := 1 / (2 : ℚ)^ell
  let ideal := ∑ i, weight i * exactTerm i
  let mid := ∑ i, weight i * ((entries i : ℚ) / (2 : ℚ)^ell)
  have hunit : 0 ≤ unit := by dsimp [unit]; positivity
  have hrows (i : Fin n) :
      0 ≤ exactTerm i - (entries i : ℚ) / (2 : ℚ)^ell ∧
        exactTerm i - (entries i : ℚ) / (2 : ℚ)^ell < unit := by
    dsimp only [entries, exactTerm, unit]
    rw [roundTerm_spec _ _ _ _ (hd i) _ _ (hnum i)]
    exact floorGrid_loss ell _
  have hdiff : ideal - mid =
      ∑ i, weight i * (exactTerm i - (entries i : ℚ) / (2 : ℚ)^ell) := by
    simp only [ideal, mid, mul_sub, Finset.sum_sub_distrib]
  have hfirst0 : 0 ≤ ideal - mid := by
    rw [hdiff]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (weight_nonneg i) (hrows i).1
  have hfirst : ideal - mid ≤ (1/3 : ℚ) * unit := by
    rw [hdiff]
    calc
      _ ≤ ∑ i, weight i * unit :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hrows i).2.le (weight_nonneg i)
      _ = (∑ i : Fin n, weight i) * unit := (Finset.sum_mul _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right (weight_mass_le n) hunit
  have hmid : mid = (accumulate entries : ℚ) / (4 : ℚ)^n / (2 : ℚ)^ell := by
    dsimp only [mid, weight, accumulate]
    push_cast
    simp only [div_eq_mul_inv, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hlast : 0 ≤ mid - run ell q d num bits ∧ mid - run ell q d num bits < unit := by
    have hp : (2 : ℚ)^ell ≠ 0 := by positivity
    change 0 ≤ mid - finish n ell (accumulate entries) ∧
      mid - finish n ell (accumulate entries) < unit
    rw [finish_spec, hmid]
    simpa only [unit, mul_div_cancel₀ _ hp, mul_comm ((2 : ℚ)^ell)] using
      floorGrid_loss ell ((accumulate entries : ℚ) / (4 : ℚ)^n / (2 : ℚ)^ell)
  exact ⟨by linarith [hlast.1], by linarith [hlast.2]⟩

/-- A per-position perturbation budget of θ/8, combined with the two
proved flooring losses, gives the paper's total coefficient error. -/
theorem roundingError {n : ℕ} (ell : ℕ) (q d : Fin n → ℤ) (num bits : Fin n → ℕ)
    (hd : ∀ i, d i ≠ 0) (hnum : ∀ i, 0 < num i) (reference : Fin n → ℝ)
    (θ : ℝ) (hθ : 0 < θ) (hunit : 1 / (2 : ℝ)^ell ≤ θ/8)
    (hperturb : ∀ i, |(term n (q i) (d i) (num i) (bits i) : ℝ) - reference i| ≤ θ/8) :
    |(run ell q d num bits : ℝ) -
        ∑ i, MomentReconstruction.codeWeight (K := ℝ) i * reference i| ≤ 5 * θ / 24 ∧
      5 * θ / 24 < θ := by
  let approximate := ∑ i, weight i * term n (q i) (d i) (num i) (bits i)
  let target := ∑ i, MomentReconstruction.codeWeight (K := ℝ) i * reference i
  obtain ⟨hlo, hhi⟩ := roundingLoss ell q d num bits hd hnum
  have hloR : 0 ≤ (approximate : ℝ) - (run ell q d num bits : ℝ) := by exact_mod_cast hlo
  have hhiR : (approximate : ℝ) - (run ell q d num bits : ℝ) <
      (4/3 : ℝ) * (1 / (2 : ℝ)^ell) := by
    have h := (Rat.cast_lt (K := ℝ)).mpr hhi
    push_cast at h
    dsimp only [approximate]
    push_cast
    exact h
  have hfloor : |(run ell q d num bits : ℝ) - (approximate : ℝ)| ≤ θ/6 := by
    rw [abs_of_nonpos (by linarith)]
    linarith
  have hmass : (∑ i : Fin n, (weight i : ℝ)) ≤ 1/3 := by
    have h : ((∑ i : Fin n, weight i : ℚ) : ℝ) ≤ ((1/3 : ℚ) : ℝ) :=
      Rat.cast_le.mpr (weight_mass_le n)
    push_cast at h
    exact h
  have happrox : |(approximate : ℝ) - target| ≤ θ/24 := by
    dsimp only [approximate, target]
    push_cast
    simp only [← weight_eq_codeWeight, ← Finset.sum_sub_distrib, ← mul_sub]
    calc
      _ ≤ ∑ i, |(weight i : ℝ) * ((term n (q i) (d i) (num i) (bits i) : ℝ) - reference i)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, (weight i : ℝ) * (θ/8) := by
        apply Finset.sum_le_sum
        intro i _
        have hw : 0 ≤ (weight i : ℝ) := by exact_mod_cast weight_nonneg i
        rw [abs_mul, abs_of_nonneg hw]
        exact mul_le_mul_of_nonneg_left (hperturb i) hw
      _ = (∑ i : Fin n, (weight i : ℝ)) * (θ/8) := (Finset.sum_mul _ _ _).symm
      _ ≤ (1/3 : ℝ) * (θ/8) := mul_le_mul_of_nonneg_right hmass (by positivity)
      _ = θ/24 := by ring
  change |(run ell q d num bits : ℝ) - target| ≤ 5 * θ / 24 ∧ _
  constructor
  · calc
      _ ≤ |(run ell q d num bits : ℝ) - (approximate : ℝ)| +
          |(approximate : ℝ) - target| := abs_sub_le _ _ _
      _ ≤ _ := by linarith
  · linarith

/-- The complete extraction and rounding routine applied to the supplied
F.2 table. The perturbation hypothesis compares the two exact, unrounded
terms, one at the approximate nodes and one at the ideal nodes. -/
theorem fromSynthetic_error {n : ℕ} (s ell r : ℕ) (hr : r < n+1)
    (nodes : Fin (n+1) → ℤ) (hinj : Function.Injective nodes)
    (table : ℕ → ℤ) (hP : ∀ i ≤ n+1, table i = (MomentSyntheticQuotient.fullProduct s nodes).coeff i)
    (num bits : Fin (n+1) → ℕ) (hnum : ∀ i, 0 < num i)
    (x ω : Fin (n+1) → ℝ) (θ : ℝ) (hθ : 0 < θ) (hunit : 1 / (2 : ℝ)^ell ≤ θ/8)
    (hperturb : ∀ i,
      |(MomentReconstruction.isolateCoeff (K := ℚ) (MomentSyntheticQuotient.approximateNode s nodes)
          (fun j => dyadic (num j) (bits j)) i r : ℝ) -
        MomentReconstruction.isolateCoeff x ω i r| ≤ θ/8) :
    |(fromSynthetic s ell r nodes table num bits : ℝ) - MomentReconstruction.codeCoeff x ω r| ≤
        5 * θ / 24 ∧ 5 * θ / 24 < θ := by
  let q := fun i => MomentSyntheticQuotient.quotientCoeff table s (nodes i) (n+1) r
  let d := MomentSyntheticQuotient.denominator nodes
  have hd : ∀ i, d i ≠ 0 := fun i => (MomentSyntheticQuotient.denominator_spec s nodes hinj i).2
  have hterm (i : Fin (n+1)) :
      |(term (n+1) (q i) (d i) (num i) (bits i) : ℝ) -
        MomentReconstruction.isolateCoeff x ω i r| ≤ θ/8 := by
    simpa only [term, q, d, MomentReconstruction.isolateCoeff, MomentReconstruction.lagrangeCoeff,
      MomentSyntheticQuotient.lagrangeCoeff_spec s nodes hinj i table hP r hr] using hperturb i
  exact roundingError ell q d num bits hd hnum (fun i => MomentReconstruction.isolateCoeff x ω i r)
    θ hθ hunit hterm

/-- Build the ascending table using the F.2 array program and consume it
with the F.3 synthetic quotient and rounding program. -/
def fromNodes {n : ℕ} (s ell r : ℕ) (nodes : Fin (n+1) → ℤ)
    (num bits : Fin (n+1) → ℕ) : ℚ :=
  let table := (IntegerProductTable.execute s (Array.ofFn nodes)).2.1
  fromSynthetic s ell r nodes (IntegerProductTable.read table) num bits

/-- Starting from the integer node table suffices. The coefficient
semantics of the generated table follow from the actual F.2 program. -/
theorem fromNodes_error {n : ℕ} (s ell r : ℕ) (hr : r < n+1)
    (nodes : Fin (n+1) → ℤ) (hinj : Function.Injective nodes)
    (num bits : Fin (n+1) → ℕ) (hnum : ∀ i, 0 < num i)
    (x ω : Fin (n+1) → ℝ) (θ : ℝ) (hθ : 0 < θ) (hunit : 1 / (2 : ℝ)^ell ≤ θ/8)
    (hperturb : ∀ i,
      |(MomentReconstruction.isolateCoeff (K := ℚ) (MomentSyntheticQuotient.approximateNode s nodes)
          (fun j => dyadic (num j) (bits j)) i r : ℝ) -
        MomentReconstruction.isolateCoeff x ω i r| ≤ θ/8) :
    |(fromNodes s ell r nodes num bits : ℝ) - MomentReconstruction.codeCoeff x ω r| ≤
        5 * θ / 24 ∧ 5 * θ / 24 < θ := by
  apply fromSynthetic_error s ell r hr nodes hinj _ ?_ num bits hnum x ω θ hθ hunit hperturb
  intro i _
  simpa only [Array.toList_ofFn, IntegerProductTable.product, List.map_ofFn, List.prod_ofFn,
    MomentSyntheticQuotient.fullProduct, Function.comp_apply] using!
    (IntegerProductTable.productTable_spec s (Array.ofFn nodes)).2.2 i

#print axioms roundTerm_spec
#print axioms finish_spec
#print axioms fromSynthetic_spec
#print axioms weight_eq_codeWeight
#print axioms roundingLoss
#print axioms roundingError
#print axioms fromSynthetic_error
#print axioms fromNodes_error

-- For two nodes 3 and 0 at scale 4, choose degree 1 and weights 3/8.
-- The terms have opposite signs, and both stages must round down.
private def exampleNumerators (_ : Fin 2) : ℤ := 4
private def exampleDenominators (i : Fin 2) : ℤ := if i.val = 0 then 3 else -3

#guard roundTerm 2 3 4 3 3 3 == 56
#guard roundTerm 2 3 4 (-3) 3 3 == -57
#guard accumulate (fun i => roundTerm 2 3 (exampleNumerators i)
    (exampleDenominators i) 3 3) == -172
#guard run 3 exampleNumerators exampleDenominators (fun _ => 3) (fun _ => 3) == -11/8

-- The same result from the ascending product table [0, -12, 16].
private def exampleTable : ℕ → ℤ
  | 0 => 0
  | 1 => -12
  | _ => 16

#guard fromSynthetic 2 3 1 (fun i : Fin 2 => if i.val = 0 then 3 else 0)
    exampleTable (fun _ => 3) (fun _ => 3) == -11/8
#guard fromNodes 2 3 1 (fun i : Fin 2 => if i.val = 0 then 3 else 0)
    (fun _ => 3) (fun _ => 3) == -11/8

-- A negative grid point is preserved exactly at the last division.
#guard finish 2 3 (-176) == -11/8
-- A single position contributes weight 1/4.
#guard run (n := 1) 3 (fun _ => 1) (fun _ => 1) (fun _ => 1) (fun _ => 1) == 1/2

end Coconut.MomentSignedRounding
