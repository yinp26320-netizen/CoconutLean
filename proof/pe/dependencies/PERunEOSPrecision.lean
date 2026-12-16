import PETargetEOS

/-! The EOS handoff's precision bounds persist when the shared schedule
coefficient is increased for later RUN rows. -/
namespace CoconutDecember.PERunEOSPrecision

open PETargetTail

variable {p m s L : ℕ}

theorem eos_dyadicUnit_antitone (a₀ a n : ℕ) (ha : a₀ ≤ a) :
    dyadicUnit a n ≤ dyadicUnit a₀ n := by
  unfold dyadicUnit
  exact one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right _ ha))

/-- The same lower bound on the precision coefficient works at every
prompt length. A smaller fixed tolerance can be selected for K.2. -/
theorem eosCoefficient_margins_of_le (hp : 0 < p) (B K eps E tol : ℚ)
    (a n dmax : ℕ) (C : ℚ) (M : Fin L → ℚ) (last : Fin L)
    (hB : 1 ≤ B) (heps : 0 < eps) (htol : 0 < tol)
    (hC : 1 ≤ C) (hM : ∀ i, 1 ≤ M i)
    (ha : eosCoefficient B (max E (finalWriteGain p K eps E)) tol ≤ a) :
    let δ := dyadicUnit a n
    let τ := ((planAtEOS a n dmax C M last).2 : ℝ)
    let η := τ + Real.sqrt (p+p : ℕ) * (|(K:ℝ)| * ((E:ℝ)*δ)) / Real.sqrt eps
    (E:ℝ)*δ ≤ (tol:ℝ) ∧ η ≤ (tol:ℝ) / (B:ℝ)^(n+4) := by
  let G := finalWriteGain p K eps E
  let δ := dyadicUnit a n
  let τ : ℝ := (planAtEOS a n dmax C M last).2
  have hG : 0 ≤ G := by
    unfold G finalWriteGain
    have hE : 0 ≤ max 1 E := zero_le_one.trans (le_max_left _ _)
    have hε : 0 ≤ max 1 (1/eps) := zero_le_one.trans (le_max_left _ _)
    positivity
  have hδ : 0 ≤ δ := by dsimp [δ, dyadicUnit]; positivity
  have hmax : (0 : ℝ) ≤ ((max E G : ℚ) : ℝ) := by
    exact_mod_cast hG.trans (le_max_right E G)
  have hgoal : ((max E G : ℚ) : ℝ) * δ ≤ (tol:ℝ) / (B:ℝ)^(n+4) :=
    (mul_le_mul_of_nonneg_left (eos_dyadicUnit_antitone _ a n ha) hmax).trans
      (eosCoefficient_error B (max E G) tol hB htol n)
  have hBr : (1:ℝ) ≤ B := by exact_mod_cast hB
  have htr : (0:ℝ) ≤ tol := by exact_mod_cast htol.le
  have htot : (tol:ℝ) / (B:ℝ)^(n+4) ≤ (tol:ℝ) :=
    div_le_self htr (one_le_pow₀ hBr)
  have hE : (E:ℝ) * δ ≤ (tol:ℝ) :=
    ((mul_le_mul_of_nonneg_right (by exact_mod_cast le_max_left E G) hδ).trans hgoal).trans htot
  have hτ : τ ≤ δ := eosBudget_le_dyadicUnit a n dmax C M last hC hM
  have hη := (finalWriteGain_bound hp K eps E heps δ τ hδ hτ).trans
    ((mul_le_mul_of_nonneg_right (by exact_mod_cast le_max_right E G) hδ).trans hgoal)
  exact ⟨hE, hη⟩

/-- The prior handoff entry point can use any larger schedule coefficient,
including a common coefficient also chosen for RUN and K.2. -/
theorem eosPrecision_suffices_of_le {l : PECleanup.Layout p} (hp : 5 ≤ p)
    (w : PETargetEOS.Wiring l m s) (plan : PEGeometricPrefix.Plan p L)
    (init q : Fin p) (eps : ℚ) (n : ℕ) (last : Fin L)
    (heps : 0 < eps) (hC : 1 ≤ plan.C (n+2)) (hM : ∀ j, 1 ≤ plan.M (n+2) j)
    (ha : PETargetEOS.eosPrecision hp w plan init q eps ≤ plan.a) :
    let B : ℚ := PETargetDetect.stackBase m
    let K : ℚ := PEEOSScaleBudget.fixedGain p eps B
    let δ := (PETargetEOS.eosCleanupGain hp w plan init q eps : ℝ) * dyadicUnit plan.a n
    let τ := (J5.peBudget (J5.rowPrecision plan.a 2 n (n+2)) (plan.C (n+2)) (plan.M (n+2) last) : ℝ)
    let η := τ + Real.sqrt (p+p : ℕ) * (|(K : ℝ)| * δ) / Real.sqrt eps
    δ ≤ (PEEOSMargins.handoffTarget eps l.controls.card : ℝ) ∧
      η ≤ (PEEOSMargins.handoffTarget eps l.controls.card : ℝ) / (B : ℝ)^(n+4) ∧
      η ≤ 1/4 := by
  let B : ℚ := PETargetDetect.stackBase m
  let K := PEEOSScaleBudget.fixedGain p eps B
  let E := PETargetEOS.eosCleanupGain hp w plan init q eps
  let tol := PEEOSMargins.handoffTarget eps l.controls.card
  have hB : 1 ≤ B := by
    unfold B PETargetDetect.stackBase
    have hm : (0 : ℚ) ≤ m := Nat.cast_nonneg m
    linarith only [hm]
  have hBr : (1:ℝ) ≤ B := by exact_mod_cast hB
  have ht := PEEOSMargins.handoffTarget_bounds eps l.controls.card (1/(2+2*(eps:ℝ))) heps le_rfl
  have h := eosCoefficient_margins_of_le (show 0 < p by omega) B K eps E tol plan.a n plan.dmax
    (plan.C (n+2)) (plan.M (n+2)) last hB heps ht.1 hC hM ha
  dsimp only at h ⊢
  refine ⟨h.1, h.2, h.2.trans ?_⟩
  exact (div_le_self (by exact_mod_cast ht.1.le) (one_le_pow₀ hBr)).trans ht.2.1

#print axioms eos_dyadicUnit_antitone
#print axioms eosCoefficient_margins_of_le
#print axioms eosPrecision_suffices_of_le

end CoconutDecember.PERunEOSPrecision
