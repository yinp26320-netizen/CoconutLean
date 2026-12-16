import PECleanup
import NormalizeJ4

/-! Executable rational entrance: evaluate the algebraically reduced A.7
residual exactly, then call the existing J.4 bisection/floor evaluator.
The reduction is certified equal to the displayed FFN matrices over reals. -/
namespace CoconutDecember.PECleanupQ
open scoped BigOperators
open A7 PECleanup

variable {p : ℕ} (l : Layout p)

def controlQ (h x : ℚ) : ℚ := max (2*x-h/2) 0 - max (2*x-3*h/2) 0
def eraseQ (y T : ℚ) : ℚ := max (y-8*T) 0 - max (-y-8*T) 0
def baseQ (j : Fin p) : ℚ := if j = l.run then 1 else 0
def totalQ (v : Fin p → ℚ) : ℚ := ∑ j, if j ∈ l.controls then v j else 0

def cleanQ (v : Fin p → ℚ) (j : Fin p) : ℚ :=
  if kept l j then v j
  else if j = l.accept then
    ∑ k, if k ∈ l.accepting then controlQ (v l.carrier) (v k) else 0
  else if j ∈ l.controls then controlQ (v l.carrier) (v j)
  else baseQ l j * v l.carrier + eraseQ (v j - baseQ l j * v l.carrier) (totalQ l v)

theorem cleanQ_cast (v : Fin p → ℚ) :
    (fun j => (cleanQ l v j : ℝ)) = clean l (fun j => (v j : ℝ)) := by
  funext j
  simp only [cleanQ, clean]
  split_ifs <;>
    simp [controlQ, controlGate, eraseQ, eraseGate, baseQ, base, totalQ, total, Rat.cast_sum]
  by_cases hr : j = l.run <;> simp_all

def halfDiffQ (z : Fin (p+p) → ℚ) (j : Fin p) : ℚ :=
  (z (Fin.castAdd p j) - z (Fin.natAdd p j))/2

def residualQ (K : ℚ) (z : Fin (p+p) → ℚ) : Fin (p+p) → ℚ :=
  Fin.append (fun j => K * cleanQ l (halfDiffQ z) j)
    (fun j => -(K * cleanQ l (halfDiffQ z) j))

/-- This removes the cast-identification premise from the local rational
normalization theorem: rational computation is the A.7 matrix residual. -/
theorem residualQ_cast (K : ℚ) (z : Fin (p+p) → ℚ) :
    (fun i => (residualQ l K z i : ℝ)) = residual l (K : ℝ) (fun i => (z i : ℝ)) := by
  rw [residual_clean]
  have hhalf : (fun j => (halfDiffQ z j : ℝ)) = halfDiff (fun i => (z i : ℝ)) := by
    funext j
    simp [halfDiffQ, halfDiff]
  have hc := cleanQ_cast l (halfDiffQ z)
  rw [hhalf] at hc
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
    simp only [residualQ, Fin.append_left, Fin.append_right, Rat.cast_mul,
      Rat.cast_neg, Pi.smul_apply, smul_eq_mul, pair, congrFun hc j, mul_neg]

def cleanupNormalize (K eps L U δ : ℚ) (z : Fin (p+p) → ℚ) (steps s : ℕ) :
    Fin (p+p) → ℚ := J4.normalize eps (residualQ l K z) L U δ steps s

theorem cleanupNormalize_cast (K eps L U δ : ℚ) (z : Fin (p+p) → ℚ) (steps s : ℕ)
    (hden : 0 < (J4.sharedDenominator eps (residualQ l K z) L U δ steps : ℝ)) :
    (fun i => (cleanupNormalize l K eps L U δ z steps s i : ℝ)) =
      stored l (K : ℝ) (fun i => (z i : ℝ)) s
        ⟨(J4.sharedDenominator eps (residualQ l K z) L U δ steps : ℝ), hden⟩ := by
  funext i
  unfold cleanupNormalize
  rw [J4.normalize_eq_writeRow _ _ _ _ _ _ _ hden,
    residualQ_cast]
  rfl

/-- The real J.1 result is also a theorem about the rational J.4 evaluator.
`hx` identifies its rational input with the exact cleaning residual. The
fully rational affine/FFN cast bridge is deliberately an exposed obligation. -/
theorem rational_normalize_reserved_zero (K : ℝ) (z : V (p+p))
    (x : Fin (p+p) → ℚ) (hx : (fun i => (x i : ℝ)) = residual l K z)
    (eps L U δ : ℚ) (steps s : ℕ)
    (hden : 0 < (J4.sharedDenominator eps x L U δ steps : ℝ))
    (j : Fin p) (hj : Reserved l j)
    (hh : 0 < halfDiff z l.carrier) (hT : halfDiff z l.carrier/2 < total l (halfDiff z))
    (hv : |halfDiff z j| < 2*halfDiff z l.carrier) :
    J4.normalize eps x L U δ steps s (Fin.castAdd p j) = 0 ∧
    J4.normalize eps x L U δ steps s (Fin.natAdd p j) = 0 := by
  have hz := stored_reserved_zero l K z s
    ⟨(J4.sharedDenominator eps x L U δ steps : ℝ), hden⟩ j hj hh hT hv
  constructor
  · have he := J4.normalize_eq_writeRow eps x L U δ steps s hden (Fin.castAdd p j)
    rw [hx] at he
    have hc : (J4.normalize eps x L U δ steps s (Fin.castAdd p j) : ℝ) = 0 := he.trans hz.1
    exact_mod_cast hc
  · have he := J4.normalize_eq_writeRow eps x L U δ steps s hden (Fin.natAdd p j)
    rw [hx] at he
    have hc : (J4.normalize eps x L U δ steps s (Fin.natAdd p j) : ℝ) = 0 := he.trans hz.2
    exact_mod_cast hc

theorem cleanupNormalize_zero (K eps L U δ : ℚ) (z : Fin (p+p) → ℚ) (steps s : ℕ)
    (hden : 0 < (J4.sharedDenominator eps (residualQ l K z) L U δ steps : ℝ))
    (j : Fin p) (hj : Reserved l j)
    (hh : 0 < halfDiff (fun i => (z i : ℝ)) l.carrier)
    (hT : halfDiff (fun i => (z i : ℝ)) l.carrier/2 < total l (halfDiff (fun i => (z i : ℝ))))
    (hv : |halfDiff (fun i => (z i : ℝ)) j| <
      2*halfDiff (fun i => (z i : ℝ)) l.carrier) :
    cleanupNormalize l K eps L U δ z steps s (Fin.castAdd p j) = 0 ∧
    cleanupNormalize l K eps L U δ z steps s (Fin.natAdd p j) = 0 := by
  exact rational_normalize_reserved_zero l (K : ℝ) (fun i => (z i : ℝ))
    (residualQ l K z) (residualQ_cast l K z) eps L U δ steps s hden j hj hh hT hv

/-- The J.4 interval hypotheses supply positivity of the actual computed
denominator. They concern this residual, and make no prefill claim. -/
theorem cleanupNormalize_zero_of_bracket (K eps L U δ : ℚ)
    (z : Fin (p+p) → ℚ) (steps s : ℕ)
    (hL : 0 < L) (hLU : L ≤ U) (hlo : L^2 ≤ eps)
    (hhi : J4.radicand eps (residualQ l K z) ≤ U^2)
    (hδ : 0 ≤ δ) (hsteps : (U-L)/2^steps ≤ δ)
    (j : Fin p) (hj : Reserved l j)
    (hh : 0 < halfDiff (fun i => (z i : ℝ)) l.carrier)
    (hT : halfDiff (fun i => (z i : ℝ)) l.carrier/2 < total l (halfDiff (fun i => (z i : ℝ))))
    (hv : |halfDiff (fun i => (z i : ℝ)) j| <
      2*halfDiff (fun i => (z i : ℝ)) l.carrier) :
    cleanupNormalize l K eps L U δ z steps s (Fin.castAdd p j) = 0 ∧
    cleanupNormalize l K eps L U δ z steps s (Fin.natAdd p j) = 0 := by
  have hb := J4.sharedDenominator_spec eps (residualQ l K z) L U δ steps
    hL hLU hlo hhi hδ hsteps
  have hL' : (0:ℝ) < (L:ℝ) := by exact_mod_cast hL
  exact cleanupNormalize_zero l K eps L U δ z steps s
    (hL'.trans_le (hb.1.trans hb.2.1)) j hj hh hT hv

private def exampleLayout : Layout 16 where
  carrier := 5
  leftStack := 6
  rightStack := 7
  accept := 11
  run := 10
  controls := {8}
  accepting := {8}
  accepting_sub := by intro i hi; exact hi

-- The incoming physical halves are deliberately not exact opposites.
private def exampleInput : Fin (16+16) → ℚ :=
  Fin.append (fun j => if j = 5 ∨ j = 8 ∨ j = 10 ∨ j = 11 then 1 else 1/8)
    (fun j => if j = 5 ∨ j = 8 ∨ j = 10 ∨ j = 11 then -1 else -1/16)

-- Exercise the same rational entrance certified above, including root
-- bisection and the final negative floor write, at a coarse output grid.
#guard (List.finRange 5).all (fun j =>
  let pos : Fin 32 := ⟨j.val, by omega⟩
  let neg : Fin 32 := ⟨16+j.val, by omega⟩
  decide (cleanupNormalize exampleLayout 2 1 1 4 (1/32) exampleInput 7 5 pos = 0 ∧
  cleanupNormalize exampleLayout 2 1 1 4 (1/32) exampleInput 7 5 neg = 0))

#guard cleanupNormalize exampleLayout 2 1 1 4 (1/32) exampleInput 7 5 5 > 0
#guard cleanupNormalize exampleLayout 2 1 1 4 (1/32) exampleInput 7 5 8 =
  cleanupNormalize exampleLayout 2 1 1 4 (1/32) exampleInput 7 5 5
#guard cleanupNormalize exampleLayout 2 1 1 4 (1/32) exampleInput 7 5 10 =
  cleanupNormalize exampleLayout 2 1 1 4 (1/32) exampleInput 7 5 5
#guard cleanupNormalize exampleLayout 2 1 1 4 (1/32) exampleInput 7 5 11 =
  cleanupNormalize exampleLayout 2 1 1 4 (1/32) exampleInput 7 5 5

#guard J1.roundDown 0 (1/8 : ℚ) = 0

#print axioms rational_normalize_reserved_zero
#print axioms cleanQ_cast
#print axioms residualQ_cast
#print axioms cleanupNormalize_cast
#print axioms cleanupNormalize_zero
#print axioms cleanupNormalize_zero_of_bracket
end CoconutDecember.PECleanupQ
