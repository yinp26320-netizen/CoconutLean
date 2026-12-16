import RationalHeadScores
import J3HeadBudget

/-! The actual J.3 reciprocal head scale uses the J.4 dyadic bracket.
An early exit can be encoded on the grid of the full fuel. -/
namespace CoconutDecember.PEJ3ScaleBits

open J3 J4 J5

/-- A nonnegative endpoint written with the indicated dyadic denominator. -/
def OnGrid (e : ℕ) (x : ℚ) : Prop :=
  ∃ u : ℕ, x = (u : ℚ) / (2 : ℚ)^e

theorem onGrid_mono {e f : ℕ} {x : ℚ} (h : e ≤ f) (hx : OnGrid e x) :
    OnGrid f x := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  obtain ⟨u, rfl⟩ := hx
  refine ⟨u * 2^k, ?_⟩
  push_cast
  rw [pow_add]
  field_simp

/-- The next J.4 test uses this midpoint before making its branch choice. -/
theorem midpoint_onGrid {e : ℕ} {L U : ℚ} (hL : OnGrid e L) (hU : OnGrid e U) :
    OnGrid (e+1) ((L+U)/2) := by
  obtain ⟨l, rfl⟩ := hL
  obtain ⟨u, rfl⟩ := hU
  refine ⟨l+u, ?_⟩
  push_cast
  rw [← add_div, div_div, pow_succ]

/-- In the actual midpoint comparison, squaring doubles the dyadic
denominator exponent and squares the sum of the endpoint numerators. -/
theorem midpoint_square_rep (e l u : ℕ) :
    (((l : ℚ)/(2:ℚ)^e + (u : ℚ)/(2:ℚ)^e)/2)^2 =
      (((l+u)^2 : ℕ) : ℚ)/(2:ℚ)^(2*(e+1)) := by
  rw [← add_div, div_div, ← pow_succ, div_pow, Nat.mul_comm 2 (e+1), pow_mul]
  push_cast
  rfl

private theorem sqrtBracket_le_endpoints (A δ L U : ℚ) (fuel : ℕ) (hLU : L ≤ U) :
    let bounds := sqrtBracket A δ L U fuel
    L ≤ bounds.1 ∧ bounds.1 ≤ bounds.2 ∧ bounds.2 ≤ U := by
  induction fuel generalizing L U with
  | zero => exact ⟨le_rfl, hLU, le_rfl⟩
  | succ n ih =>
    let mid := (L+U)/2
    have hLm : L ≤ mid := by dsimp [mid]; linarith only [hLU]
    have hmU : mid ≤ U := by dsimp [mid]; linarith only [hLU]
    dsimp only [sqrtBracket]
    split
    · exact ⟨le_rfl, hLU, le_rfl⟩
    · split
      · exact ⟨hLm, le_rfl, hmU⟩
      · split
        · obtain ⟨hl, ho, hu⟩ := ih mid U hmU
          exact ⟨hLm.trans hl, ho, hu⟩
        · obtain ⟨hl, ho, hu⟩ := ih L mid hLm
          exact ⟨hl, ho, hu.trans hmU⟩

/-- Both endpoints of the actual bracket remain on the dyadic grid after
at most `fuel` halvings, even when the search terminates early. -/
theorem sqrtBracket_onGrid (A δ : ℚ) (fuel : ℕ) {e : ℕ} {L U : ℚ}
    (hL : OnGrid e L) (hU : OnGrid e U) :
    let bounds := sqrtBracket A δ L U fuel
    OnGrid (e+fuel) bounds.1 ∧ OnGrid (e+fuel) bounds.2 := by
  induction fuel generalizing e L U with
  | zero => simpa only [Nat.add_zero, sqrtBracket] using And.intro hL hU
  | succ n ih =>
    let mid := (L+U)/2
    have hm : OnGrid (e+1) mid := midpoint_onGrid hL hU
    have hl' : OnGrid (e+1) L := onGrid_mono (by omega) hL
    have hu' : OnGrid (e+1) U := onGrid_mono (by omega) hU
    have hGrid : e+1+n = e+(n+1) := by omega
    dsimp only [sqrtBracket]
    split
    · exact ⟨onGrid_mono (by omega) hL, onGrid_mono (by omega) hU⟩
    · split
      · exact ⟨onGrid_mono (by omega) hm, onGrid_mono (by omega) hm⟩
      · split
        · simpa only [hGrid] using ih hm hu'
        · simpa only [hGrid] using ih hl' hm

/-- Exact hit or a width test can use fewer halvings than this fuel. -/
def scaleFuel (d : ℕ) (tol D₀ : ℚ) : ℕ :=
  bisectionFuel (scaleWidth tol D₀) 1 ((d : ℚ)+1)

theorem scaleDen_rep (d : ℕ) (tol D₀ : ℚ) :
    ∃ u : ℕ, 2^(scaleFuel d tol D₀) ≤ u ∧ u ≤ (d+1)*2^(scaleFuel d tol D₀) ∧
      scaleDen d (scaleWidth tol D₀) = (u : ℚ)/(2 : ℚ)^(scaleFuel d tol D₀) := by
  let f := scaleFuel d tol D₀
  let bracket := sqrtBracket (d : ℚ) (scaleWidth tol D₀) 1 ((d : ℚ)+1) f
  obtain ⟨_, hEnd⟩ := sqrtBracket_onGrid (d : ℚ) (scaleWidth tol D₀) f
    (e := 0) (L := 1) (U := (d : ℚ)+1) ⟨1, by norm_num⟩ ⟨d+1, by push_cast; simp⟩
  obtain ⟨u, hu⟩ := hEnd
  simp only [Nat.zero_add] at hu
  change bracket.2 = (u : ℚ)/(2 : ℚ)^f at hu
  obtain ⟨hl, ho, hh⟩ := sqrtBracket_le_endpoints (d : ℚ) (scaleWidth tol D₀)
    1 ((d : ℚ)+1) f (le_add_of_nonneg_left (Nat.cast_nonneg d))
  change 1 ≤ bracket.1 at hl
  change bracket.1 ≤ bracket.2 at ho
  change bracket.2 ≤ (d : ℚ)+1 at hh
  have hlo := hl.trans ho
  rw [hu, le_div_iff₀ (by positivity), one_mul] at hlo
  rw [hu, div_le_iff₀ (by positivity)] at hh
  exact ⟨u, by exact_mod_cast hlo, by exact_mod_cast hh, hu⟩

/-- A common positive denominator for the scaled row. It comes from the
actual upper endpoint rather than an independently chosen rational scale. -/
theorem headScale_rep (d : ℕ) (tol D₀ : ℚ) :
    ∃ u : ℕ, 0 < u ∧ u ≤ (d+1)*2^(scaleFuel d tol D₀) ∧
      headScale d tol D₀ = ((2^scaleFuel d tol D₀ : ℕ) : ℚ)/(u:ℚ) := by
  obtain ⟨u, hlo, hi, he⟩ := scaleDen_rep d tol D₀
  refine ⟨u, lt_of_lt_of_le (by positivity) hlo, hi, ?_⟩
  rw [headScale, he, one_div_div]
  push_cast
  rfl

theorem scaleFuel_le (d : ℕ) (tol D₀ : ℚ) :
    scaleFuel d tol D₀ ≤ J5.dyadicBits (tol / max 1 D₀) + J5.guardBits d := by
  let t := J5.dyadicBits (tol / max 1 D₀)
  let k := J5.guardBits (d:ℚ)
  apply (bisectionFuel_le_iff (scaleWidth tol D₀) 1 ((d:ℚ)+1) (t+k)
    (by unfold scaleWidth rowUnit; positivity)).2
  change ((d:ℚ)+1-1) / (2:ℚ)^(t+k) ≤ 1/(2:ℚ)^t
  rw [add_sub_cancel_right, Nat.add_comm t k, pow_add, ← div_div]
  exact div_le_div_of_nonneg_right ((div_le_one (by positivity)).2
    (guardBits_spec (d:ℚ))) (by positivity)

/-- Separate the requested tolerance, dot-product bound and fixed head
dimension in the fuel for the actual scalar bisection. -/
theorem scaleFuel_le_guards (d : ℕ) (tol D₀ : ℚ) (htol : 0 < tol) :
    scaleFuel d tol D₀ ≤ J5.dyadicBits tol + J5.guardBits (max 1 D₀) + J5.guardBits d := by
  have h₀ : 0 < max 1 D₀ := zero_lt_one.trans_le (le_max_left _ _)
  have h := (dyadicBits_le_iff (tol / max 1 D₀)
      (dyadicBits tol + guardBits (max 1 D₀)) (div_pos htol h₀)).2
  apply (scaleFuel_le d tol D₀).trans
  apply Nat.add_le_add_right
  apply h
  rw [pow_add, ← div_div]
  exact (div_le_div_of_nonneg_right (dyadicBits_spec tol htol) (by positivity)).trans
    (div_le_div_of_nonneg_left htol.le h₀ (guardBits_spec (max 1 D₀)))

/-- The chosen J.3 exponential precision already dominates the head
score tolerance. The bisection adds guards for the dot bound and width. -/
theorem scaleFuel_le_expBits (d sources : ℕ) (τ V D₀ : ℚ)
    (hs : 0 < sources) (hτ : 0 < τ) :
    scaleFuel d (scoreTolerance τ V) D₀ ≤
      exponentialBits sources τ V + guardBits (max 1 D₀) + guardBits d := by
  have hsQ : (1 : ℚ) ≤ sources := by exact_mod_cast hs
  have htol := scoreTolerance_pos τ V hτ
  have hexp := (exponentialBits_le_iff sources τ V _ hs hτ).1 le_rfl
  have hscore : dyadicBits (scoreTolerance τ V) ≤ exponentialBits sources τ V := by
    apply (dyadicBits_le_iff _ _ htol).2
    change rowUnit _ ≤ scoreTolerance τ V
    apply hexp.trans
    unfold scoreTolerance
    apply div_le_div_of_nonneg_left hτ.le (by positivity)
    exact mul_le_mul_of_nonneg_right (by linarith only [hsQ]) (by positivity)
  exact (scaleFuel_le_guards d _ D₀ htol).trans
    (Nat.add_le_add_right (Nat.add_le_add_right hscore _) _)

#print axioms onGrid_mono
#print axioms midpoint_onGrid
#print axioms midpoint_square_rep
#print axioms sqrtBracket_onGrid
#print axioms scaleDen_rep
#print axioms headScale_rep
#print axioms scaleFuel_le
#print axioms scaleFuel_le_guards
#print axioms scaleFuel_le_expBits

end CoconutDecember.PEJ3ScaleBits
