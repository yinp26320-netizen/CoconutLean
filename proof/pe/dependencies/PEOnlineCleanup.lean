import PECleanupQ
import ProjectionRadii

/-! B.4's rational cleanup residual, evaluated with the existing J.5/J.6
last-layer normalization and persistent precision. The actual prefill
trajectory and its closeness to the EOS reference are separate obligations. -/

namespace CoconutDecember.PEOnlineCleanup

open A7 PECleanup PECleanupQ J4 J5 PldrLlm

variable {p ℓ : ℕ}

/-- The final output shares the row's persistent KV grid. -/
def rowGrid (a k0 n i dmax : ℕ) (C : ℕ → ℚ) (M : ℕ → Fin ℓ → ℚ) : ℕ :=
  peStorageBits (rowPrecision a k0 n i) dmax (C i) (M i)

/-- The last normalization consumes the certified A.7 residual and derives a
rational norm bound from its actual coordinates. At EOS take `i = n + 2`. -/
def cleanupPERow (l : Layout p) (K eps : ℚ) (z : Fin (p+p) → ℚ)
    (a k0 n i dmax : ℕ) (C : ℕ → ℚ) (M : ℕ → Fin ℓ → ℚ) (j : Fin ℓ) : Fin (p+p) → ℚ :=
  let x := residualQ l K z
  normalizePERow a k0 n i dmax C M j true eps (I4.centeredBound x) x

theorem cleanupPERow_eq_cleanupNormalize (l : Layout p) (K eps : ℚ) (z : Fin (p+p) → ℚ)
    (a k0 n i dmax : ℕ) (C : ℕ → ℚ) (M : ℕ → Fin ℓ → ℚ) (j : Fin ℓ) :
    let B := I4.centeredBound (residualQ l K z)
    let τ := peBudget (rowPrecision a k0 n i) (C i) (M i j)
    let L := lowerRoot eps
    let U := upperRoot eps B
    let δ := rootTolerance eps B τ
    cleanupPERow l K eps z a k0 n i dmax C M j =
      cleanupNormalize l K eps L U δ z (bisectionFuel δ L U) (rowGrid a k0 n i dmax C M) := by
  rfl

/-- With positive ordered input endpoints, every path through bisection
returns a positive right endpoint. The approximation guarantee needs the
stronger radicand and tolerance hypotheses of J.4. -/
private theorem sqrtBracket_snd_pos (A δ L U : ℚ) (steps : ℕ)
    (hL : 0 < L) (hLU : L ≤ U) : 0 < (sqrtBracket A δ L U steps).2 := by
  induction steps generalizing L U with
  | zero => exact hL.trans_le hLU
  | succ steps ih =>
    let m := (L + U) / 2
    have hLm : L ≤ m := by dsimp [m]; linarith
    have hmU : m ≤ U := by dsimp [m]; linarith
    simp only [sqrtBracket]
    split
    · exact hL.trans_le hLU
    · split
      · exact hL.trans_le hLm
      · split
        · exact ih m U (hL.trans_le hLm) hmU
        · exact ih L m hL hLm

private theorem normalizeDenominator_pos {d : ℕ} (eps B τ : ℚ) (x : Fin d → ℚ) :
    0 < sharedDenominator eps x (lowerRoot eps) (upperRoot eps B) (rootTolerance eps B τ)
      (bisectionFuel (rootTolerance eps B τ) (lowerRoot eps) (upperRoot eps B)) := by
  unfold sharedDenominator
  apply sqrtBracket_snd_pos
  · unfold lowerRoot rowUnit
    positivity
  · have hLower : lowerRoot eps ≤ 1 := by
      unfold lowerRoot rowUnit
      have hPower : (1 : ℚ) ≤ 2 ^ dyadicBits eps := one_le_pow₀ (by norm_num)
      exact (div_le_iff₀ (by positivity)).2 (by simpa only [one_mul] using hPower)
    have hUpper : (2 : ℚ) ≤ upperRoot eps B :=
      (le_max_left _ _).trans ((guardBits_le_iff _ _).1 le_rfl)
    linarith

/-- Store the output of the actual rational online normalization with its
chosen positive endpoint, on the grid prescribed for the last layer. -/
theorem cleanupPERow_stored (l : Layout p) (K eps : ℚ) (z : Fin (p+p) → ℚ)
    (a k0 n i dmax : ℕ) (C : ℕ → ℚ) (M : ℕ → Fin ℓ → ℚ) (j : Fin ℓ) :
    ∃ den : {x : ℝ // 0 < x}, (fun k => (cleanupPERow l K eps z a k0 n i dmax C M j k : ℝ)) =
      stored l (K : ℝ) (fun k => (z k : ℝ)) (rowGrid a k0 n i dmax C M) den := by
  let x := residualQ l K z
  let B := I4.centeredBound x
  let τ := peBudget (rowPrecision a k0 n i) (C i) (M i j)
  let L := lowerRoot eps
  let U := upperRoot eps B
  let δ := rootTolerance eps B τ
  let fuel := bisectionFuel δ L U
  let den := sharedDenominator eps x L U δ fuel
  have hDenQ : 0 < den := normalizeDenominator_pos eps B τ x
  have hDen : (0 : ℝ) < (den : ℝ) := by exact_mod_cast hDenQ
  exact ⟨⟨(den : ℝ), hDen⟩,
    cleanupNormalize_cast l K eps L U δ z fuel (rowGrid a k0 n i dmax C M) hDen⟩

/-- In the cleaning plateau, both halves of a reserved slot are zero in the
executed rational output. The grid and denominator come from the online call. -/
theorem cleanupPERow_written_zero (l : Layout p) (K eps : ℚ) (z : Fin (p+p) → ℚ)
    (a k0 n i dmax : ℕ) (C : ℕ → ℚ) (M : ℕ → Fin ℓ → ℚ) (j : Fin ℓ)
    (k : Fin p) (hk : Reserved l k)
    (hh : 0 < halfDiff (fun m => (z m : ℝ)) l.carrier)
    (hT : halfDiff (fun m => (z m : ℝ)) l.carrier / 2 <
      total l (halfDiff (fun m => (z m : ℝ))))
    (hv : |halfDiff (fun m => (z m : ℝ)) k| < 2 * halfDiff (fun m => (z m : ℝ)) l.carrier) :
    cleanupPERow l K eps z a k0 n i dmax C M j (Fin.castAdd p k) = 0 ∧
      cleanupPERow l K eps z a k0 n i dmax C M j (Fin.natAdd p k) = 0 := by
  obtain ⟨den, hcast⟩ := cleanupPERow_stored l K eps z a k0 n i dmax C M j
  obtain ⟨hpos, hneg⟩ := stored_reserved_zero l K (fun m => (z m : ℝ))
    (rowGrid a k0 n i dmax C M) den k hk hh hT hv
  have hp : (cleanupPERow l K eps z a k0 n i dmax C M j (Fin.castAdd p k) : ℝ) = 0 :=
    (congrFun hcast _).trans hpos
  have hn : (cleanupPERow l K eps z a k0 n i dmax C M j (Fin.natAdd p k) : ℝ) = 0 :=
    (congrFun hcast _).trans hneg
  exact ⟨by exact_mod_cast hp, by exact_mod_cast hn⟩

/-- The actual paired comparison has a coordinate error no larger than
the base row tolerance, because the persistent grid includes guard bits. -/
theorem cleanupPERow_comparison_error (l : Layout p) (K eps : ℚ) (z : Fin (p+p) → ℚ)
    (a k0 n i dmax : ℕ) (C : ℕ → ℚ) (M : ℕ → Fin ℓ → ℚ) (j : Fin ℓ) (k : Fin (p+p)) :
    let y : V (p+p) := fun m => (cleanupPERow l K eps z a k0 n i dmax C M j m : ℝ)
    |comparison y k - y k| ≤ (rowUnit (rowPrecision a k0 n i) : ℝ) := by
  let s := rowGrid a k0 n i dmax C M
  let q := rowPrecision a k0 n i
  have hqs : q ≤ s := Nat.le_add_right q _
  have hpow := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hqs
  obtain ⟨den, hcast⟩ := cleanupPERow_stored l K eps z a k0 n i dmax C M j
  dsimp only
  rw [hcast, congrFun hcast k]
  refine (comparison_coordinate_error l (K : ℝ) (fun m => (z m : ℝ)) s den k).trans ?_
  simpa only [rowUnit, Rat.cast_div, Rat.cast_one, Rat.cast_pow, Rat.cast_ofNat] using
    one_div_le_one_div_of_le (by positivity : (0:ℝ) < 2^q) hpow

/-- Local numerical comparison to the last exact LayerNorm on the same
physical FFN input. Its tolerance is the existing PE layer budget. -/
theorem cleanupPERow_error (l : Layout p) (K eps : ℚ) (z : Fin (p+p) → ℚ)
    (a k0 n i dmax : ℕ) (C : ℕ → ℚ) (M : ℕ → Fin ℓ → ℚ) (j : Fin ℓ)
    (hd : 0 < p+p) (hmax : p+p ≤ dmax) (heps : 0 < eps)
    (hC : 0 < C i) (hM : ∀ k, 0 < M i k) :
    dist (WithLp.toLp 2 (fun k => (cleanupPERow l K eps z a k0 n i dmax C M j k : ℝ)) :
        EuclideanSpace ℝ (Fin (p+p)))
      (WithLp.toLp 2 (lnEps (eps : ℝ) (fun _ => 1) (fun _ => 0)
        (residual l (K : ℝ) (fun k => (z k : ℝ))))) ≤
      (peBudget (rowPrecision a k0 n i) (C i) (M i j) : ℝ) := by
  let x := residualQ l K z
  have h := normalizePERow_error a k0 n i dmax C M j true eps (I4.centeredBound x) x
    hd hmax heps hC hM (I4.centeredNorm_le_centeredBound x)
  change dist (WithLp.toLp 2 (fun k => (cleanupPERow l K eps z a k0 n i dmax C M j k : ℝ)) :
      EuclideanSpace ℝ (Fin (p+p)))
    (WithLp.toLp 2 (lnEps (eps : ℝ) (fun _ => 1) (fun _ => 0) (fun k => (residualQ l K z k : ℝ)))) ≤ _ at h
  rwa [residualQ_cast] at h

#print axioms cleanupPERow_eq_cleanupNormalize
#print axioms cleanupPERow_stored
#print axioms cleanupPERow_written_zero
#print axioms cleanupPERow_comparison_error
#print axioms cleanupPERow_error

end CoconutDecember.PEOnlineCleanup
