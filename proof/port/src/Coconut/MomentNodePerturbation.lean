import Coconut.MomentReconstruction

/-! Appendix F.2, Lemma F.3. Replace the normalized linear factors at the
approximate nodes one at a time and bound the resulting change in each
requested coefficient. -/
namespace Coconut.MomentNodePerturbation

open Finset Polynomial MomentReconstruction
open scoped BigOperators

private noncomputable def mass (n : ℕ) (P : Polynomial ℝ) : ℝ :=
  ∑ r ∈ range n, |P.coeff r|

private theorem mass_nonneg (n : ℕ) (P : Polynomial ℝ) : 0 ≤ mass n P :=
  sum_nonneg fun r _ => abs_nonneg (P.coeff r)

private theorem mass_add_le (n : ℕ) (P Q : Polynomial ℝ) :
    mass n (P + Q) ≤ mass n P + mass n Q := by
  unfold mass
  rw [← sum_add_distrib]
  exact sum_le_sum fun _ _ => by rw [coeff_add]; exact abs_add_le _ _

private theorem mass_C_mul (n : ℕ) (a : ℝ) (P : Polynomial ℝ) :
    mass n (C a * P) = |a| * mass n P := by
  simp only [mass, coeff_C_mul, abs_mul, mul_sum]

private theorem mass_mul_X_le (n : ℕ) (P : Polynomial ℝ) :
    mass n (P * X) ≤ mass n P := by
  cases n with
  | zero => simp [mass]
  | succ n =>
    unfold mass
    rw [sum_range_succ', coeff_mul_X_zero, abs_zero, add_zero, sum_range_succ]
    simp only [coeff_mul_X]
    exact le_add_of_nonneg_right (abs_nonneg _)

-- Store the constant and linear coefficients in increasing exponent order.
private noncomputable def linear (u : ℝ × ℝ) : Polynomial ℝ :=
  C u.1 + C u.2 * X

private theorem linear_sub (u v : ℝ × ℝ) :
    linear u - linear v = linear (u.1 - v.1, u.2 - v.2) := by
  simp only [linear, map_sub]
  ring

private theorem mass_linear_mul_le (n : ℕ) (u : ℝ × ℝ) (P : Polynomial ℝ) :
    mass n (linear u * P) ≤ (|u.1| + |u.2|) * mass n P := by
  rw [linear, add_mul, mul_assoc, mul_comm X P]
  calc
    _ ≤ mass n (C u.1 * P) + mass n (C u.2 * (P * X)) := mass_add_le _ _ _
    _ = |u.1| * mass n P + |u.2| * mass n (P * X) := by rw [mass_C_mul, mass_C_mul]
    _ ≤ _ := by
      rw [add_mul]
      exact add_le_add_right (mul_le_mul_of_nonneg_left (mass_mul_X_le n P) (abs_nonneg _)) _

private theorem mass_prod_le {ι : Type*} [DecidableEq ι] (n : ℕ)
    (s : Finset ι) (f : ι → ℝ × ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hf : ∀ i ∈ s, |(f i).1| + |(f i).2| ≤ M) :
    mass n (∏ i ∈ s, linear (f i)) ≤ M^s.card := by
  induction s using Finset.induction_on with
  | empty =>
    cases n <;> simp [mass, sum_range_succ', coeff_one]
  | @insert i s hi ih =>
    have htail := ih (fun j hj => hf j (mem_insert_of_mem hj))
    rw [prod_insert hi, card_insert_of_notMem hi, pow_succ, mul_comm (M^s.card) M]
    exact (mass_linear_mul_le _ _ _).trans
      (mul_le_mul (hf i (mem_insert_self _ _)) htail (mass_nonneg _ _) hM)

private theorem mass_prod_sub_le {ι : Type*} [DecidableEq ι] (n : ℕ)
    (s : Finset ι) (f g : ι → ℝ × ℝ) (M D : ℝ) (hM : 0 ≤ M) (hD : 0 ≤ D)
    (hf : ∀ i ∈ s, |(f i).1| + |(f i).2| ≤ M)
    (hg : ∀ i ∈ s, |(g i).1| + |(g i).2| ≤ M)
    (hd : ∀ i ∈ s, |(f i).1 - (g i).1| + |(f i).2 - (g i).2| ≤ D) :
    mass n ((∏ i ∈ s, linear (f i)) - (∏ i ∈ s, linear (g i))) ≤
      (s.card : ℝ) * M^(s.card-1) * D := by
  induction s using Finset.induction_on with
  | empty => simp [mass]
  | @insert i s hi ih =>
    let P := ∏ j ∈ s, linear (f j)
    let Q := ∏ j ∈ s, linear (g j)
    have hp : mass n P ≤ M^s.card :=
      mass_prod_le n s f M hM (fun j hj => hf j (mem_insert_of_mem hj))
    have hsub : mass n (P-Q) ≤ (s.card : ℝ) * M^(s.card-1) * D :=
      ih (fun j hj => hf j (mem_insert_of_mem hj))
        (fun j hj => hg j (mem_insert_of_mem hj))
        (fun j hj => hd j (mem_insert_of_mem hj))
    rw [prod_insert hi, prod_insert hi, card_insert_of_notMem hi]
    change mass n (linear (f i) * P - linear (g i) * Q) ≤ _
    rw [show linear (f i) * P - linear (g i) * Q =
      (linear (f i) - linear (g i)) * P + linear (g i) * (P-Q) by ring, linear_sub]
    refine (mass_add_le _ _ _).trans ?_
    have hfirst := (mass_linear_mul_le n ((f i).1-(g i).1,(f i).2-(g i).2) P).trans
      (mul_le_mul (hd i (mem_insert_self _ _)) hp (mass_nonneg _ _) hD)
    have hsecond := (mass_linear_mul_le n (g i) (P-Q)).trans
      (mul_le_mul (hg i (mem_insert_self _ _)) hsub (mass_nonneg _ _) hM)
    refine (add_le_add hfirst hsecond).trans ?_
    change D * M^s.card + M * ((s.card : ℝ) * M^(s.card-1) * D) ≤
      ((s.card+1 : ℕ) : ℝ) * M^(s.card+1-1) * D
    have hpow : M * ((s.card : ℝ) * M^(s.card-1) * D) = (s.card : ℝ) * M^s.card * D := by
      cases hs : s.card with
      | zero => simp
      | succ k => rw [pow_succ M k]; simp only [Nat.add_sub_cancel]; ring
    rw [hpow]
    simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel]
    ring_nf
    exact le_rfl

private noncomputable def factor (x y : ℝ) : ℝ × ℝ :=
  (-y * (x-y)⁻¹, (x-y)⁻¹)

private theorem linear_factor (x y : ℝ) : linear (factor x y) = Lagrange.basisDivisor x y := by
  simp only [linear, factor, Lagrange.basisDivisor, mul_sub, ← C_mul]
  rw [show -y * (x-y)⁻¹ = -((x-y)⁻¹ * y) by ring, map_neg]
  ring

private theorem factor_mass_le (x y δ : ℝ) (hy : |y| ≤ 1)
    (hδ : 0 < δ) (hsep : δ/2 ≤ |x-y|) :
    |(factor x y).1| + |(factor x y).2| ≤ 4/δ := by
  calc
    _ = (1+|y|) / |x-y| := by
      simp only [factor, abs_mul, abs_neg, abs_inv, div_eq_mul_inv]
      ring
    _ ≤ 2 / (δ/2) :=
      (div_le_div_of_nonneg_right (by linarith) (abs_nonneg _)).trans
        (div_le_div_of_nonneg_left (by norm_num) (by linarith) hsep)
    _ = _ := by rw [div_div_eq_mul_div]; ring


private theorem factorDelta (x y d e δ ζ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hζ : 0 ≤ ζ) (hx : |x| ≤ 1) (hxy : |y-x| ≤ ζ) (hd : δ ≤ |d|)
    (he : δ/2 ≤ |e|) (hgap : |e-d| ≤ 2*ζ) :
    |e⁻¹-d⁻¹| + |(-y*e⁻¹)-(-x*d⁻¹)| ≤ 10*ζ/δ^2 := by
  have hp : 0 < |e| := by linarith
  have hq : 0 < |d| := lt_of_lt_of_le hδ hd
  have ei : |e⁻¹| ≤ 2/δ := by
    rw [abs_inv, inv_eq_one_div, div_le_div_iff₀ hp hδ]
    linarith
  have di : |d⁻¹| ≤ 1/δ := by
    rw [abs_inv, inv_eq_one_div, div_le_div_iff₀ hq hδ]
    linarith
  have invDiff : |e⁻¹-d⁻¹| ≤ 4*ζ/δ^2 := calc
    |e⁻¹-d⁻¹| = |d-e| * |e⁻¹| * |d⁻¹| := by
      rw [← abs_mul, ← abs_mul]
      congr 1
      field_simp [abs_pos.mp hp, abs_pos.mp hq]
    _ ≤ (2*ζ) * (2/δ) * (1/δ) :=
      mul_le_mul (mul_le_mul (by simpa only [abs_sub_comm d e] using hgap)
        ei (abs_nonneg _) (by linarith)) di (abs_nonneg _) (by positivity)
    _ = 4*ζ/δ^2 := by ring
  have extra : ζ * (2/δ) ≤ 2*ζ/δ^2 := by
    rw [le_div_iff₀ (sq_pos_of_pos hδ)]
    calc
      ζ * (2/δ) * δ^2 = 2*ζ*δ := by field_simp
      _ ≤ 2*ζ := by simpa using mul_le_mul_of_nonneg_left hδ1 (show 0 ≤ 2*ζ by linarith)
  calc
    _ = |e⁻¹-d⁻¹| + |-(y-x)*e⁻¹ + (-x)*(e⁻¹-d⁻¹)| := by ring_nf
    _ ≤ |e⁻¹-d⁻¹| + (|-(y-x)*e⁻¹| + |(-x)*(e⁻¹-d⁻¹)|) :=
      add_le_add_right (abs_add_le _ _) _
    _ ≤ 4*ζ/δ^2 + (ζ*(2/δ) + 1*(4*ζ/δ^2)) := by
      simp only [abs_mul, abs_neg]
      exact add_le_add invDiff (add_le_add
        (mul_le_mul hxy ei (abs_nonneg _) hζ)
        (mul_le_mul hx invDiff (abs_nonneg _) zero_le_one))
    _ ≤ 4*ζ/δ^2 + (2*ζ/δ^2 + 1*(4*ζ/δ^2)) := by gcongr
    _ = 10*ζ/δ^2 := by ring

private theorem sub_gap_le {n : ℕ} (x y : Fin n → ℝ) (ζ : ℝ)
    (hnear : ∀ i, |y i - x i| ≤ ζ) (i j : Fin n) :
    |(y i - y j) - (x i - x j)| ≤ 2 * ζ := by
  obtain ⟨hi₁, hi₂⟩ := abs_le.mp (hnear i)
  obtain ⟨hj₁, hj₂⟩ := abs_le.mp (hnear j)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- The quarter-gap precision leaves at least half the exact separation. -/
theorem approx_separation {n : ℕ} (x y : Fin n → ℝ) (δ ζ : ℝ)
    (hδ : 0 < δ) (hsep : ∀ i j, i ≠ j → δ ≤ |x i - x j|)
    (hnear : ∀ i, |y i - x i| ≤ ζ) (hquarter : ζ ≤ δ/4) :
    (∀ i j, i ≠ j → δ/2 ≤ |y i-y j|) ∧ Function.Injective y := by
  have sep (i j : Fin n) (hne : i ≠ j) : δ/2 ≤ |y i - y j| := by
    have habs := abs_sub_abs_le_abs_sub (x i - x j) (y i - y j)
    rw [abs_sub_comm (x i - x j) (y i - y j)] at habs
    linarith [sub_gap_le x y ζ hnear i j, hsep i j hne]
  refine ⟨sep, ?_⟩
  intro i j hij
  by_contra hne
  have h := sep i j hne
  rw [hij, sub_self, abs_zero] at h
  linarith

private theorem separation_le_one {n : ℕ} (hn : 2 ≤ n) (x : Fin n → ℝ) (δ : ℝ)
    (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1)
    (hsep : ∀ i j, i ≠ j → δ ≤ |x i - x j|) : δ ≤ 1 := by
  let i : Fin n := ⟨0, by omega⟩
  let j : Fin n := ⟨1, by omega⟩
  have hij : i ≠ j := fun h => Nat.zero_ne_one (congrArg Fin.val h)
  refine (hsep i j hij).trans (abs_le.mpr ⟨?_, ?_⟩)
  · linarith [(hx i).1, (hx j).2]
  · linarith [(hx i).2, (hx j).1]

/-- Replacing each of the n−1 factors gives the product bound used
in the first inequality of the paper's coefficient perturbation estimate. -/
theorem lagrangeCoeff_sub_le {n : ℕ} (hn : 2 ≤ n) (x y : Fin n → ℝ) (δ ζ : ℝ)
    (hδ : 0 < δ) (hx : ∀ k, x k ∈ Set.Icc (0 : ℝ) 1)
    (hy : ∀ k, y k ∈ Set.Icc (0 : ℝ) 1)
    (hsep : ∀ j k, j ≠ k → δ ≤ |x j - x k|)
    (hnear : ∀ k, |y k - x k| ≤ ζ) (hquarter : ζ ≤ δ/4)
    (i : Fin n) (r : ℕ) (hr : r < n) :
    |lagrangeCoeff y i r - lagrangeCoeff x i r| ≤
      ((n-1 : ℕ) : ℝ) * (4/δ)^(n-2) * (10*ζ/δ^2) := by
  have hζ := (abs_nonneg _).trans (hnear i)
  have hδ1 := separation_le_one hn x δ hx hsep
  have hysep := (approx_separation x y δ ζ hδ hsep hnear hquarter).1
  have hxabs (k : Fin n) : |x k| ≤ 1 := by rw [abs_of_nonneg (hx k).1]; exact (hx k).2
  have hyabs (k : Fin n) : |y k| ≤ 1 := by rw [abs_of_nonneg (hy k).1]; exact (hy k).2
  have h := mass_prod_sub_le n (univ.erase i)
    (fun k => factor (y i) (y k)) (fun k => factor (x i) (x k))
    (4/δ) (10*ζ/δ^2) (by positivity) (by positivity)
    (fun k hk => factor_mass_le _ _ _ (hyabs k) hδ (hysep i k (Ne.symm (mem_erase.mp hk).1)))
    (fun k hk => factor_mass_le _ _ _ (hxabs k) hδ
      ((by linarith : δ/2 ≤ δ).trans (hsep i k (Ne.symm (mem_erase.mp hk).1))))
    (fun k hk => by
      have hik : i ≠ k := Ne.symm (mem_erase.mp hk).1
      have habs := factorDelta (x k) (y k) (x i-x k) (y i-y k) δ ζ
        hδ hδ1 hζ (hxabs k) (hnear k) (hsep i k hik) (hysep i k hik)
        (sub_gap_le x y ζ hnear i k)
      exact (add_comm _ _).le.trans habs)
  have hdeg : (univ.erase i : Finset (Fin n)).card = n - 1 := by
    rw [card_erase_of_mem (mem_univ i)]
    simp
  rw [hdeg, show n - 1 - 1 = n - 2 by omega] at h
  simp only [linear_factor] at h
  change mass n (Lagrange.basis univ y i - Lagrange.basis univ x i) ≤ _ at h
  refine le_trans ?_ h
  unfold mass
  rw [lagrangeCoeff, lagrangeCoeff, ← coeff_sub]
  exact single_le_sum
    (f := fun j : ℕ => |((Lagrange.basis univ y i) - (Lagrange.basis univ x i)).coeff j|)
    (fun j _ => abs_nonneg _) (mem_range.mpr hr)

private theorem paperBudget (n : ℕ) (hn : 2 ≤ n) (δ ζ θ : ℝ)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hζ : 0 ≤ ζ)
    (hprec : ζ ≤ θ / (640 * (n : ℝ)^2 * (4/δ)^(n+1))) :
    ((n-1 : ℕ) : ℝ) * (4/δ)^(n-2) * (10*ζ/δ^2) ≤ θ/(64*(n : ℝ)) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hnm : ((n-1 : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n 1
  have hs : 1 / δ^2 ≤ (4/δ)^3 := by
    rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    calc
      1 * δ^3 = δ * δ^2 := by ring
      _ ≤ 4^3 * δ^2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg δ)
  have hpow : (4/δ)^(n-2) * (4/δ)^3 = (4/δ)^(n+1) := by
    rw [← pow_add, show n-2+3 = n+1 by omega]
  calc
    _ = ((n-1 : ℕ) : ℝ) * ((4/δ)^(n-2) * (1/δ^2)) * (10*ζ) := by
      simp only [div_eq_mul_inv]
      ring
    _ ≤ (n : ℝ) * ((4/δ)^(n-2) * (4/δ)^3) * (10*ζ) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact mul_le_mul hnm (mul_le_mul_of_nonneg_left hs (by positivity))
        (by positivity) (by positivity)
    _ = (n : ℝ) * (4/δ)^(n+1) * (10*ζ) := by rw [hpow]
    _ ≤ θ / (64 * (n : ℝ)) := by
      apply (le_div_iff₀ (by positivity)).2
      have h := (le_div_iff₀ (by positivity)).1 hprec
      nlinarith only [h]

/-- The node part of the requested precision in (F.4) is sufficient
for each coefficient used in Lemma F.3. -/
theorem lagrangeCoeff_sub_le_budget {n : ℕ} (hn : 2 ≤ n) (x y : Fin n → ℝ)
    (δ ζ θ : ℝ) (hδ : 0 < δ)
    (hx : ∀ k, x k ∈ Set.Icc (0 : ℝ) 1) (hy : ∀ k, y k ∈ Set.Icc (0 : ℝ) 1)
    (hsep : ∀ j k, j ≠ k → δ ≤ |x j - x k|)
    (hnear : ∀ k, |y k - x k| ≤ ζ)
    (hprec : ζ ≤ min (δ/4) (θ / (640 * (n : ℝ)^2 * (4/δ)^(n+1))))
    (i : Fin n) (r : ℕ) (hr : r < n) :
    |lagrangeCoeff y i r - lagrangeCoeff x i r| ≤ θ/(64 * (n : ℝ)) :=
  (lagrangeCoeff_sub_le hn x y δ ζ hδ hx hy hsep hnear
    (hprec.trans (min_le_left _ _)) i r hr).trans
    (paperBudget n hn δ ζ θ hδ (separation_le_one hn x δ hx hsep)
      ((abs_nonneg _).trans (hnear i)) (hprec.trans (min_le_right _ _)))

/-- For one node the basis is the constant 1, irrespective of its position. -/
theorem lagrangeCoeff_singleton (x y : Fin 1 → ℝ) (i : Fin 1) (r : ℕ) :
    lagrangeCoeff y i r - lagrangeCoeff x i r = 0 := by
  have hi : i = 0 := Subsingleton.elim _ _
  subst i
  have hu : (univ : Finset (Fin 1)) = {0} := Finset.univ_unique
  simp only [lagrangeCoeff, hu, Lagrange.basis_singleton, sub_self]

private noncomputable def twoNodes (ε : ℝ) (i : Fin 2) : ℝ :=
  if i = 0 then ε else 1-ε

-- Moving both nodes by δ/4 leaves the approximate separation exactly δ/2.
example : |twoNodes (1/4) 0 - twoNodes (1/4) 1| = (1/2 : ℝ) := by
  norm_num [twoNodes, abs_of_nonpos]

-- At those two approximate nodes the actual constant coefficient changes by 1/2.
example : |lagrangeCoeff (twoNodes (1/4)) 0 0 - lagrangeCoeff (twoNodes 0) 0 0| =
    (1/2 : ℝ) := by
  have hu : (univ : Finset (Fin 2)) = {0,1} := by decide
  simp only [lagrangeCoeff, hu, Lagrange.basis_pair_left (by decide : (0 : Fin 2) ≠ 1),
    Lagrange.basisDivisor, mul_sub, coeff_sub, coeff_C_mul, coeff_X_zero, coeff_C_zero]
  norm_num [twoNodes, abs_of_nonneg]

-- With identical tables the budget applies without any positive node error.
example : |lagrangeCoeff (twoNodes 0) 0 1 - lagrangeCoeff (twoNodes 0) 0 1| ≤
    (1 : ℝ) / (64*2) := by
  apply lagrangeCoeff_sub_le_budget (by decide) _ _ 1 0 1
  · norm_num
  · intro k
    fin_cases k <;> norm_num [twoNodes, Set.mem_Icc]
  · intro k
    fin_cases k <;> norm_num [twoNodes, Set.mem_Icc]
  · intro j k h
    fin_cases j <;> fin_cases k <;> norm_num [twoNodes, abs_of_nonneg, abs_of_nonpos] at *
  · simp
  · norm_num
  · decide

#print axioms approx_separation
#print axioms lagrangeCoeff_sub_le
#print axioms lagrangeCoeff_sub_le_budget
#print axioms lagrangeCoeff_singleton

end Coconut.MomentNodePerturbation
