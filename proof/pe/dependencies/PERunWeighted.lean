import PERunStep

/-! Appendix K.1 and K.2: transport under the selected affine branch,
then charge the new rounded write error at the successor word lengths. -/
namespace CoconutDecember.PERunWeighted

open scoped BigOperators
open PECleanup PETargetDetect PETargetCommit PETargetEOS
open PERunStack PERunStep

variable {p m s : ℕ}

/-- The maximum of the left and right length-weighted stack errors. -/
noncomputable def maxError (left right : Stack m) (x y : ℝ) : ℝ :=
  max (weightedError left x) (weightedError right y)

/-- A bound on the actual outgoing ratio relative to the selected
affine candidate adds one weighted write error to K.1. -/
theorem selected_branch_weighted_injection {l : Layout p}
    (w : Wiring l m s) (tbl : TransitionTable w)
    (q : {q : Fin p // q ∈ l.controls}) (left right : Stack m)
    (x y x' y' defect : ℝ) (side : Bool)
    (hwrite : |(if side then y' else x') -
      candidate (stackBase m : ℝ) w.blank
        (w.rules (tbl.branch q (top left) (top right))) 1 x y side| ≤ defect) :
    let next := tbl.step q left right
    let word := if side then next.2.2 else next.2.1
    weightedError word (if side then y' else x') ≤
      (if side then weightedError right y else weightedError left x) +
        (stackBase m : ℝ)^word.length * defect := by
  let next := tbl.step q left right
  let word := if side then next.2.2 else next.2.1
  let z := if side then y' else x'
  let c := candidate (stackBase m : ℝ) w.blank
    (w.rules (tbl.branch q (top left) (top right))) 1 x y side
  let W := (stackBase m : ℝ)^word.length
  have hW : 0 ≤ W := pow_nonneg (stackBase_pos m).le _
  have h₁ : W * |z - c| ≤ W * defect := mul_le_mul_of_nonneg_left hwrite hW
  have h₂ : weightedError word c ≤
      if side then weightedError right y else weightedError left x :=
    selected_branch_K1 w tbl q left right x y side
  have ht : |z - encode word| ≤ |z - c| + |c - encode word| := by
    simpa only [sub_add_sub_cancel] using abs_add_le (z - c) (c - encode word : ℝ)
  change W * |z - encode word| ≤ _
  calc
    _ ≤ W * (|z - c| + |c - encode word|) := mul_le_mul_of_nonneg_left ht hW
    _ = weightedError word c + W * |z - c| := by
      change W * (_ + _) = W * _ + _
      rw [mul_add, add_comm]
    _ ≤ _ := add_le_add h₂ h₁

/-- Every A.2 rule grows either word by at most two symbols. -/
theorem step_lengths_le {l : Layout p} {w : Wiring l m s} (tbl : TransitionTable w)
    (q : {q : Fin p // q ∈ l.controls}) (left right : Stack m) :
    let next := tbl.step q left right
    next.2.1.length ≤ left.length + 2 ∧ next.2.2.length ≤ right.length + 2 := by
  dsimp only [TransitionTable.step]
  cases (w.rules (tbl.branch q (top left) (top right))).motion <;>
    simp only [moveWords, List.length_cons, List.length_tail] <;> omega

/-- K.1 on both stacks, with one upper bound on the successor length
multiplying the new max-coordinate write error. -/
theorem selected_branch_max_injection {l : Layout p} (w : Wiring l m s)
    (tbl : TransitionTable w) (q : {q : Fin p // q ∈ l.controls}) (left right : Stack m)
    (x y x' y' defect : ℝ) (bound : ℕ)
    (hLeft : left.length ≤ bound) (hRight : right.length ≤ bound)
    (hwriteL : |x' - candidate (stackBase m : ℝ) w.blank
      (w.rules (tbl.branch q (top left) (top right))) 1 x y false| ≤ defect)
    (hwriteR : |y' - candidate (stackBase m : ℝ) w.blank
      (w.rules (tbl.branch q (top left) (top right))) 1 x y true| ≤ defect) :
    let next := tbl.step q left right
    maxError next.2.1 next.2.2 x' y' ≤
      maxError left right x y + (stackBase m : ℝ)^(bound+2) * defect := by
  let next := tbl.step q left right
  have hdefect : 0 ≤ defect := (abs_nonneg _).trans hwriteL
  have hbase : (1 : ℝ) ≤ stackBase m := by
    unfold stackBase
    have hm : 0 ≤ (m : ℝ) := Nat.cast_nonneg _
    linarith
  obtain ⟨hlenL, hlenR⟩ := step_lengths_le tbl q left right
  change next.2.1.length ≤ left.length + 2 at hlenL
  change next.2.2.length ≤ right.length + 2 at hlenR
  have hpL : (stackBase m : ℝ)^next.2.1.length ≤ (stackBase m : ℝ)^(bound+2) :=
    pow_le_pow_right₀ hbase (by omega)
  have hpR : (stackBase m : ℝ)^next.2.2.length ≤ (stackBase m : ℝ)^(bound+2) :=
    pow_le_pow_right₀ hbase (by omega)
  have hL := selected_branch_weighted_injection w tbl q left right x y x' y'
    defect false (by simpa using hwriteL)
  have hR := selected_branch_weighted_injection w tbl q left right x y x' y'
    defect true (by simpa using hwriteR)
  change maxError next.2.1 next.2.2 x' y' ≤ _
  refine max_le ?_ ?_
  · exact hL.trans (add_le_add (le_max_left _ _) (mul_le_mul_of_nonneg_right hpL hdefect))
  · exact hR.trans (add_le_add (le_max_right _ _) (mul_le_mul_of_nonneg_right hpR hdefect))

/-- Weighted closeness is sufficient for the same radius in each
decoded ratio, since the stack base is at least one. -/
theorem ratios_le_of_maxError_le (left right : Stack m) (x y radius : ℝ)
    (h : maxError left right x y ≤ radius) :
    |x - encode left| ≤ radius ∧ |y - encode right| ≤ radius := by
  have hbase : (1 : ℝ) ≤ stackBase m := by
    unfold stackBase
    have hm : 0 ≤ (m : ℝ) := Nat.cast_nonneg _
    linarith
  have h₁ (word : Stack m) (z : ℝ) : |z - encode word| ≤ weightedError word z := by
    rw [weightedError]
    conv_lhs => rw [← one_mul |z - encode word|]
    exact mul_le_mul_of_nonneg_right (one_le_pow₀ hbase) (abs_nonneg _)
  exact ⟨(h₁ left x).trans ((le_max_left _ _).trans h),
    (h₁ right y).trans ((le_max_right _ _).trans h)⟩

/-- The actual reference words and control, after any finite number of
A.2 transitions in the same table. -/
def referenceAt {l : Layout p} {w : Wiring l m s} (tbl : TransitionTable w)
    (q : {q : Fin p // q ∈ l.controls}) (left right : Stack m) :
    ℕ → {q : Fin p // q ∈ l.controls} × Stack m × Stack m
  | 0 => (q, left, right)
  | t+1 =>
    let previous := referenceAt tbl q left right t
    tbl.step previous.1 previous.2.1 previous.2.2

/-- Reference word lengths through arbitrary finite prefixes. In K.2,
a handoff bound of `n+2` gives the required `n+2*t+2` bound. -/
theorem reference_lengths_le {l : Layout p} {w : Wiring l m s} (tbl : TransitionTable w)
    (q : {q : Fin p // q ∈ l.controls}) (left right : Stack m)
    (n : ℕ) (hleft : left.length ≤ n) (hright : right.length ≤ n) (t : ℕ) :
    let config := referenceAt tbl q left right t
    config.2.1.length ≤ n+2*t ∧ config.2.2.length ≤ n+2*t := by
  induction t with
  | zero =>
    simpa only [referenceAt, Nat.mul_zero, Nat.add_zero] using And.intro hleft hright
  | succ t ih =>
    let previous := referenceAt tbl q left right t
    let next := tbl.step previous.1 previous.2.1 previous.2.2
    change previous.2.1.length ≤ n+2*t ∧ previous.2.2.length ≤ n+2*t at ih
    change next.2.1.length ≤ n+2*(t+1) ∧ next.2.2.length ≤ n+2*(t+1)
    have hstep := step_lengths_le tbl previous.1 previous.2.1 previous.2.2
    change next.2.1.length ≤ previous.2.1.length+2 ∧
      next.2.2.length ≤ previous.2.2.length+2 at hstep
    omega

/-- Convert unweighted bounds at the handoff into the initial weighted
maximum with the common bound on the two reference word lengths. -/
theorem maxError_le_of_ratios_le (left right : Stack m) (x y defect : ℝ) (bound : ℕ)
    (hleft : left.length ≤ bound) (hright : right.length ≤ bound)
    (hx : |x-encode left| ≤ defect) (hy : |y-encode right| ≤ defect) :
    maxError left right x y ≤ (stackBase m : ℝ)^bound*defect := by
  have hbase : (1 : ℝ) ≤ stackBase m := by
    unfold stackBase
    have hm : 0 ≤ (m : ℝ) := Nat.cast_nonneg _
    linarith
  have hdefect : 0 ≤ defect := (abs_nonneg _).trans hx
  have boundWord (word : Stack m) (z : ℝ) (hlen : word.length ≤ bound)
      (hz : |z-encode word| ≤ defect) :
      weightedError word z ≤ (stackBase m : ℝ)^bound*defect :=
    (mul_le_mul_of_nonneg_left hz (pow_nonneg (zero_le_one.trans hbase) _)).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hbase hlen) hdefect)
  exact max_le (boundWord left x hleft hx) (boundWord right y hright hy)

/-- K.2 bootstrapping for a recurrence available inside the decoding
radius. The uniform finite-prefix sum makes every next step applicable. -/
theorem bounded_recurrence (U charge : ℕ → ℝ) (initial radius : ℝ)
    (hinitial : U 0 ≤ initial)
    (hstep : ∀ t, U t ≤ radius → U (t+1) ≤ U t + charge t)
    (hbudget : ∀ t, initial + ∑ j ∈ Finset.range t, charge j ≤ radius) :
    ∀ t, U t ≤ initial + ∑ j ∈ Finset.range t, charge j := by
  intro t
  induction t with
  | zero => simpa using hinitial
  | succ t ih =>
      rw [Finset.sum_range_succ]
      calc
        U (t+1) ≤ U t + charge t := hstep t (ih.trans (hbudget t))
        _ ≤ (initial + ∑ j ∈ Finset.range t, charge j) + charge t :=
          add_le_add_left ih _
        _ = _ := add_assoc _ _ _

open J5

private theorem rowUnit_le_geometric (a n i d : ℕ) (hd : d ≤ n+i+2) :
    (rowUnit (rowPrecision a 2 n i) : ℝ) ≤ (1/(2:ℝ)^a)^d := by
  have hprec : a*d ≤ rowPrecision a 2 n i := by
    unfold rowPrecision
    exact Nat.mul_le_mul_left a (hd.trans (Nat.le_self_pow (by decide) _))
  rw [rowUnit, Rat.cast_div, Rat.cast_one, Rat.cast_pow, Rat.cast_ofNat,
    div_pow, one_pow, ← pow_mul]
  exact one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hprec)

/-- A later RUN charge is at most a geometric term with a fixed ratio.
The summation starts at transition zero, whose previous row is the
handoff row; the separate handoff error can be allocated to the base. -/
theorem weighted_dyadic_term_le (B : ℝ) (hB : 1 ≤ B) (a n I t : ℕ)
    (hI : n+2 ≤ I) (hdecay : B^2 * (1/(2:ℝ)^a) ≤ 1/2) :
    B^(n+2*t+4) * ((rowUnit (rowPrecision a 2 n (I+t)) : ℝ) +
      (rowUnit (rowPrecision a 2 n (I+t+1)) : ℝ)) ≤
    (2*B^4*(1/(2:ℝ)^a)^4) * (B^2*(1/(2:ℝ)^a))^t := by
  let q : ℝ := 1/(2:ℝ)^a
  have hq : 0 < q := by positivity
  have hB0 : 0 ≤ B := zero_le_one.trans hB
  have hprev := rowUnit_le_geometric a n (I+t) (n+t+4) (by omega)
  have hcur := rowUnit_le_geometric a n (I+t+1) (n+t+4) (by omega)
  have hbase_sq : B ≤ B^2 := le_self_pow₀ hB (by decide)
  have hbase_q : B*q ≤ 1 :=
    (mul_le_mul_of_nonneg_right hbase_sq hq.le).trans
      (hdecay.trans (by norm_num))
  have hfactor : (B*q)^n ≤ 1 := pow_le_one₀ (mul_nonneg hB0 hq.le) hbase_q
  calc
    _ ≤ B^(n+2*t+4) * (q^(n+t+4) + q^(n+t+4)) :=
      mul_le_mul_of_nonneg_left (add_le_add hprev hcur) (pow_nonneg hB0 _)
    _ = (2*B^4*q^4) * (B^2*q)^t * (B*q)^n := by
      rw [pow_add B (n+2*t) 4, pow_add B n (2*t), pow_mul B 2 t,
        pow_add q (n+t) 4, pow_add q n t, mul_pow, mul_pow]
      ring
    _ ≤ (2*B^4*q^4) * (B^2*q)^t := by
      exact mul_le_of_le_one_right (by positivity) hfactor

private theorem half_geom_sum_le_two (r : ℝ) (hr : 0 ≤ r) (hr' : r ≤ 1/2) (t : ℕ) :
    (∑ j ∈ Finset.range t, r^j) ≤ 2 := by
  have hstrong : (∑ j ∈ Finset.range t, r^j) + 2*r^t ≤ 2 := by
    induction t with
    | zero => norm_num
    | succ t ih =>
      rw [Finset.sum_range_succ, pow_succ]
      have ht := mul_le_mul_of_nonneg_left hr' (pow_nonneg hr t)
      linarith
  exact (le_add_of_nonneg_right (mul_nonneg two_pos.le (pow_nonneg hr _))).trans hstrong

/-- The K.2 dyadic charge has a uniform bound over all input lengths
and finite prefixes, with a single geometric PE precision multiplier. -/
theorem weighted_dyadic_sum_le (B : ℝ) (hB : 1 ≤ B) (a n I t : ℕ)
    (hI : n+2 ≤ I) (hdecay : B^2 * (1/(2:ℝ)^a) ≤ 1/2) :
    (∑ j ∈ Finset.range t, B^(n+2*j+4) *
      ((rowUnit (rowPrecision a 2 n (I+j)) : ℝ) +
        (rowUnit (rowPrecision a 2 n (I+j+1)) : ℝ))) ≤ 4*B^4*(1/(2:ℝ)^a)^4 := by
  let q : ℝ := 1/(2:ℝ)^a
  have hq : 0 < q := by positivity
  have hB0 : 0 ≤ B := zero_le_one.trans hB
  calc
    _ ≤ ∑ j ∈ Finset.range t, (2*B^4*q^4)*(B^2*q)^j :=
      Finset.sum_le_sum (fun j _ => weighted_dyadic_term_le B hB a n I j hI hdecay)
    _ = (2*B^4*q^4) * ∑ j ∈ Finset.range t, (B^2*q)^j := (Finset.mul_sum _ _ _).symm
    _ ≤ (2*B^4*q^4) * 2 := mul_le_mul_of_nonneg_left
      (half_geom_sum_le_two _ (by positivity) hdecay t) (by positivity)
    _ = _ := by change _ = 4*B^4*q^4; ring

#print axioms selected_branch_weighted_injection
#print axioms step_lengths_le
#print axioms selected_branch_max_injection
#print axioms ratios_le_of_maxError_le
#print axioms reference_lengths_le
#print axioms maxError_le_of_ratios_le
#print axioms bounded_recurrence
#print axioms weighted_dyadic_term_le
#print axioms weighted_dyadic_sum_le

end CoconutDecember.PERunWeighted
