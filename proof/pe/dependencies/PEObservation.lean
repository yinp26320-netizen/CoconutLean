import PECleanupQ

/-! Section 2.2, (2.5), and Appendix K. The test reads the rational
positive acceptance slot written by the final normalization. Its first
observation is the EOS row at absolute index `n + 2`. -/

namespace CoconutDecember.PEObservation
open A7 PECleanup PECleanupQ

variable {p : ℕ}

/-- The fixed acceptance coordinate of the numerical decoder. -/
def readout (l : Layout p) (y : Fin (p+p) → ℚ) : ℚ :=
  y (Fin.castAdd p l.accept)

/-- An active one-hot control plateau makes the final rational acceptance
write agree exactly with the carrier for an accepting state, and with zero
for every other state. This applies at EOS as well as at a feedback row. -/
theorem cleanupNormalize_readout (l : Layout p) (K eps L U δ : ℚ)
    (z : Fin (p+p) → ℚ) (steps s : ℕ) (q : Fin p) (ha : ¬ kept l l.accept)
    (hden : 0 < (J4.sharedDenominator eps (residualQ l K z) L U δ steps : ℝ))
    (hh : 0 < halfDiff (fun i => (z i : ℝ)) l.carrier)
    (hv : ∀ j ∈ l.controls,
      |halfDiff (fun i => (z i : ℝ)) j -
        (if j = q then halfDiff (fun i => (z i : ℝ)) l.carrier else 0)| ≤
        halfDiff (fun i => (z i : ℝ)) l.carrier / 8) :
    let y := cleanupNormalize l K eps L U δ z steps s
    readout l y = if q ∈ l.accepting then y (Fin.castAdd p l.carrier) else 0 := by
  let v : V (p+p) := fun i => (z i : ℝ)
  let y := cleanupNormalize l K eps L U δ z steps s
  let den : {a : ℝ // 0 < a} :=
    ⟨(J4.sharedDenominator eps (residualQ l K z) L U δ steps : ℝ), hden⟩
  have hcast (i : Fin (p+p)) : (y i : ℝ) = stored l (K : ℝ) v s den i :=
    congrFun (cleanupNormalize_cast l K eps L U δ z steps s hden) i
  have hplateau := accept_of_plateau l (halfDiff v) q ha hh hv
  change readout l y = _
  unfold readout
  by_cases hq : q ∈ l.accepting
  · rw [if_pos hq] at hplateau ⊢
    exact_mod_cast (hcast (Fin.castAdd p l.accept)).trans
      ((stored_equal_carrier l K v s den l.accept hplateau).trans
        (hcast (Fin.castAdd p l.carrier)).symm)
  · rw [if_neg hq] at hplateau ⊢
    have hz : (y (Fin.castAdd p l.accept) : ℝ) = 0 := by
      rw [hcast, stored_positive_half, hplateau, mul_zero, zero_div, J1.roundDown_zero]
    exact_mod_cast hz

theorem reachesThreshold_iff (l : Layout p) (y : Fin (p+p) → ℚ) (q : Fin p)
    (high : ℚ) (hpos : 0 < high)
    (hcarrier : high ≤ y (Fin.castAdd p l.carrier))
    (hread : readout l y = if q ∈ l.accepting then y (Fin.castAdd p l.carrier) else 0) :
    high ≤ readout l y ↔ q ∈ l.accepting := by
  by_cases hq : q ∈ l.accepting
  · simp [hread, hq, hcarrier]
  · simp [hread, hq, not_le.mpr hpos]

/-- Observe `H + 1` stored rows, at `n + 2` through `n + 2 + H`. -/
def acceptsThrough (l : Layout p) (y : ℕ → Fin (p+p) → ℚ) (n H : ℕ) (high : ℚ) : Bool :=
  (List.range (H+1)).any (fun step => decide (high ≤ readout l (y (n+2+step))))

theorem acceptsThrough_iff (l : Layout p) (y : ℕ → Fin (p+p) → ℚ) (n H : ℕ) (high : ℚ) :
    acceptsThrough l y n H high = true ↔ ∃ step ≤ H, high ≤ readout l (y (n+2+step)) := by
  simp [acceptsThrough, List.mem_range]

theorem acceptsThrough_zero (l : Layout p) (y : ℕ → Fin (p+p) → ℚ) (n : ℕ) (high : ℚ) :
    acceptsThrough l y n 0 high = decide (high ≤ readout l (y (n+2))) := by
  simp [acceptsThrough]

theorem zero_deadline_iff (l : Layout p) (y : ℕ → Fin (p+p) → ℚ) (n : ℕ) (high : ℚ)
    (initial : Fin p) (hpos : 0 < high) (hcarrier : high ≤ y (n+2) (Fin.castAdd p l.carrier))
    (hread : readout l (y (n+2)) =
      if initial ∈ l.accepting then y (n+2) (Fin.castAdd p l.carrier) else 0) :
    acceptsThrough l y n 0 high = true ↔ initial ∈ l.accepting := by
  rw [acceptsThrough_zero, decide_eq_true_eq]
  exact reachesThreshold_iff l _ initial high hpos hcarrier hread

/-- Pointwise row invariants give both clauses of (2.5) on the same window.
`states 0` is the initial machine state, observed at EOS. -/
theorem deadline_gap (l : Layout p) (y : ℕ → Fin (p+p) → ℚ) (n H : ℕ) (low high : ℚ)
    (states : ℕ → Fin p) (hlo : 0 ≤ low) (hgap : low < high)
    (hcarrier : ∀ step ≤ H, high ≤ y (n+2+step) (Fin.castAdd p l.carrier))
    (hread : ∀ step ≤ H, readout l (y (n+2+step)) =
      if states step ∈ l.accepting then y (n+2+step) (Fin.castAdd p l.carrier) else 0) :
    (acceptsThrough l y n H high = true ↔ ∃ step ≤ H, states step ∈ l.accepting) ∧
    ((∀ step ≤ H, states step ∉ l.accepting) →
      ∀ step ≤ H, readout l (y (n+2+step)) ≤ low) := by
  refine ⟨?_, ?_⟩
  · rw [acceptsThrough_iff]
    constructor
    · rintro ⟨step, hs, hit⟩
      exact ⟨step, hs, (reachesThreshold_iff l _ _ high (hlo.trans_lt hgap)
        (hcarrier step hs) (hread step hs)).mp hit⟩
    · rintro ⟨step, hs, ha⟩
      exact ⟨step, hs, (reachesThreshold_iff l _ _ high (hlo.trans_lt hgap)
        (hcarrier step hs) (hread step hs)).mpr ha⟩
  · intro hrejected step hs
    simpa only [hread step hs, if_neg (hrejected step hs)] using hlo

private def exampleLayout : Layout 6 where
  carrier := 0
  leftStack := 1
  rightStack := 2
  accept := 3
  run := 4
  controls := {5}
  accepting := {5}
  accepting_sub := fun _ hx => hx

private def exampleRows (hitAt row : ℕ) (j : Fin (6+6)) : ℚ :=
  if row = hitAt ∧ j = Fin.castAdd 6 exampleLayout.accept then 1/2 else 0

-- Exact equality at EOS accepts even at deadline zero. An earlier high
-- value is outside the window, and the last row is included when H = 1.
#guard acceptsThrough exampleLayout (exampleRows 2) 0 0 (1/2)
#guard !acceptsThrough exampleLayout (exampleRows 1) 0 0 (1/2)
#guard acceptsThrough exampleLayout (exampleRows 3) 0 1 (1/2)

#print axioms cleanupNormalize_readout
#print axioms reachesThreshold_iff
#print axioms acceptsThrough_iff
#print axioms acceptsThrough_zero
#print axioms zero_deadline_iff
#print axioms deadline_gap

end CoconutDecember.PEObservation
