import Coconut.G5FixedPrice

/-! Appendix G.5. The same exponent that is written into the fixed program
leaves a factor of four for every prefix, including the raw prompt. -/
namespace Coconut.G5BudgetQuarter

open G5SharpLoadTime G5SingleClock G5FixedPrice G2DeployedParameters
open LoaderBudgetSearch LoaderPrefixBudget ReferenceLoaderCost ConstantParserPrefixCost
open G5DeployedSetup.Effective (physicalWidth ordinaryCount)

set_option maxRecDepth 10000
set_option maxHeartbeats 800000

-- The stage itself fits in the coefficient supplied to the budget search.
-- Keep the factor of four instead of spending it on the stage estimate.
private theorem scalar (P : Program) (p R : ℕ)
    (rate : P.rate ≤ R * (P.sigma+1)^3)
    (stage : 1 + 3 * major P.fields p R ≤ P.stage) :
    4 * (1 + 3 * P.D p) ≤ 2^P.sigma := by
  let D := coefficient P
  have fits : 4 * D * (P.sigma+12)^8 ≤ 2^P.sigma :=
    (firstBudgetExponent_spec D).2.2.1
  have base : P.stage ≤ D := by
    have h : P.stage ≤ (P.setup+P.close+1)*P.stage := Nat.le_mul_of_pos_left _ (by omega)
    unfold D coefficient
    omega
  have hp : (P.sigma+1)^(3+2) ≤ (P.sigma+12)^8 :=
    (Nat.pow_le_pow_left (show P.sigma+1 ≤ P.sigma+12 by omega) _).trans
      (Nat.pow_le_pow_right (by omega) (by decide))
  rw [Nat.mul_assoc] at fits
  apply le_trans _ fits
  apply Nat.mul_le_mul_left
  apply le_trans _ (Nat.mul_le_mul (stage.trans base) hp)
  rw [Nat.add_mul,Nat.mul_assoc 3]
  exact Nat.add_le_add (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega)))
    (Nat.mul_le_mul_left _ (D_le P p R 3 rate))

private theorem chosen (p G F L : ℕ) (eps : ℚ) :
    let P := config (G5FixedPrice.choose p G eps F L) p G eps
    4 * (1 + 3 * P.D p) ≤ 2^P.sigma := by
  intro P
  let f := fixed p (gain eps) G eps
  let R := preRate f p F L
  let b : Costs := ⟨initialization f,128*R^3,1,1,0⟩
  have rate : P.rate = R * (P.sigma+1)^3 := retime b p G R eps
  exact scalar P p R rate.le (major_bound f p F L)

private theorem word (P : Program) (p n : ℕ) (paid : 4 * (1+3*P.D p) ≤ 2^P.sigma) :
    4 * (n+2 + P.D p*(n+2)^7*logN n^2) ≤ positionBudget (n+2) P.sigma := by
  have step : (n+2)^8 ≤ (n+2)^9 := Nat.pow_le_pow_right (by omega) (by decide)
  apply le_trans _ (Nat.mul_le_mul_right ((n+2)^9) paid)
  rw [Nat.mul_assoc 4]
  apply Nat.mul_le_mul_left
  rw [Nat.add_mul,one_mul]
  refine Nat.add_le_add (Nat.le_self_pow (by decide) _) ?_
  apply (Nat.mul_le_mul_left _ (log_square n)).trans
  exact le_trans (le_of_eq (show P.D p*(n+2)^7*(3*(n+2)) = 3*P.D p*(n+2)^8 by ring))
    (Nat.mul_le_mul_left _ step)

/-- No input word, unfinished-stage estimate or chosen cutoff is a premise.
The profile and the schedule come from the actual price construction. -/
theorem profile_bound (eps : ℚ) (b w count d extra after q m : ℕ) :
    let f := Binding.profile eps b w count d extra after q m
    let p := physicalWidth f q m
    let P := G5DeployedSetup.Effective.plan f eps q m
    ∀ n, 4 * (n+2 + P.D p*(n+2)^7*logN n^2) ≤ positionBudget (n+2) P.sigma := by
  intro f p P n
  let h := Binding.family b (G2ExitGainBits.radiusCoeff w count) d
  let G := ordinaryCount f
  have eq : P = config (G5FixedPrice.plan eps h p G) p G eps :=
    (Binding.price eps b w count d extra after q m).1
  apply word
  rw [eq]
  exact chosen p G (setupCost h.J p) (allowance h p G) eps

/-- The local timing fields suffice. The handoff is included in the cost;
the first simulated target transition is the immediately following row. -/
theorem prefix_and_handoff (eps : ℚ) (b w count d extra after q m : ℕ) :
    let f := Binding.profile eps b w count d extra after q m
    let p := physicalWidth f q m
    let P := G5DeployedSetup.Effective.plan f eps q m
    ∀ {n s : ℕ} (nodes : Fin n → ℤ) (num bits : Fin n → ℕ) (c : Timing n),
      LocalClocks P p s nodes num bits c →
      c.parseConstants + c.recoverLength ≤
        parserTicks P.payloads + C7R7Loader.publicationCoefficient * C7R5Sizes.L (n+2)^5 →
      let a := referenceSchedule p s nodes c
      let V := positionBudget (n+2) P.sigma
      let τ := a.handoffPosition - (n+2)
      (∀ fuel, 4 * a.prefixPosition fuel ≤ V) ∧ a.handoffPosition < V ∧
      τ < V ∧ τ ≤ P.D p*(n+2)^7*logN n^2 ∧ τ ≤ P.C p*(n+1)^8 ∧
      elapsed a.throughFirst = a.handoffPosition+1 := by
  intro f p P n s nodes num bits c clocks parse a V τ
  have sharp := sharp_load_time P p s nodes num bits c clocks parse
  have total : a.handoffPosition ≤ n+2 + P.D p*(n+2)^7*logN n^2 := by
    rw [Nat.add_comm (n+2)]
    exact Nat.sub_le_iff_le_add.mp sharp
  have quarter : 4 * a.handoffPosition ≤ V := (Nat.mul_le_mul_left 4 total).trans
    (profile_bound eps b w count d extra after q m n)
  have pos : 0 < V := Nat.mul_pos (Nat.two_pow_pos _) (Nat.pow_pos (by omega))
  have strict : a.handoffPosition < V := by omega
  refine ⟨?_,strict,lt_of_le_of_lt (Nat.sub_le _ _) strict,sharp,
    sharp.trans (polynomial_deadline P p n),firstTarget_position a⟩
  intro fuel
  rw [schedulePrefix_elapsed]
  exact (Nat.mul_le_mul_left _ (min_le_right _ _)).trans quarter

#print axioms profile_bound
#print axioms prefix_and_handoff
end Coconut.G5BudgetQuarter
