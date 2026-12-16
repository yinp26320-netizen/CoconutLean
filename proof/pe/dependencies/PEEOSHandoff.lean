import PEEOSMargins
import PEPrefillBound
import PEOnlineCleanup
import PEObservation

/-! B.4 and K: the numerical EOS cleanup samples the shared PE precision
at the absolute EOS row. These theorems consume reference/trajectory
bounds at the entrance to this block and at the output. -/
namespace CoconutDecember.PEEOSHandoff
open A7 PECleanup PEFirstFeedback PEEOSMargins PEOnlineCleanup
open PldrLlm J5
noncomputable section

variable {p ℓ : ℕ}

def eosWrite (l : Layout p) (K eps : ℚ) (z : Fin (p+p) → ℚ)
    (a n dmax : ℕ) (C : ℕ → ℚ) (M : ℕ → Fin ℓ → ℚ) (j : Fin ℓ) :
    Fin (p+p) → ℚ :=
  cleanupPERow l K eps z a 2 n (n+2) dmax C M j

/-- Compare the output with a reference using the certified numerical
normalization error on the actual residual and an exact-row comparison.
The latter is the propagation obligation from B.4's reference. -/
theorem eosWrite_output_error (l : Layout p) (K eps : ℚ) (z : Fin (p+p) → ℚ)
    (a n dmax : ℕ) (C : ℕ → ℚ) (M : ℕ → Fin ℓ → ℚ) (j : Fin ℓ)
    (hd : 0 < p+p) (hmax : p+p ≤ dmax) (heps : 0 < eps)
    (hC : 0 < C (n+2)) (hM : ∀ k, 0 < M (n+2) k)
    (ref : V (p+p)) (η : ℝ)
    (he : ∀ i, |lnEps (eps : ℝ) (fun _ => 1) (fun _ => 0)
      (residual l (K : ℝ) (fun k => (z k : ℝ))) i - ref i| ≤ η)
    (i : Fin (p+p)) :
    |(eosWrite l K eps z a n dmax C M j i : ℝ) - ref i| ≤
      (peBudget (rowPrecision a 2 n (n+2)) (C (n+2)) (M (n+2) j) : ℝ) + η := by
  let t := lnEps (eps : ℝ) (fun _ => 1) (fun _ => 0)
    (residual l (K : ℝ) (fun k => (z k : ℝ)))
  let y : V (p+p) := fun k => (eosWrite l K eps z a n dmax C M j k : ℝ)
  let e := (peBudget (rowPrecision a 2 n (n+2)) (C (n+2)) (M (n+2) j) : ℝ)
  have h₁ : dist (WithLp.toLp 2 y : EuclideanSpace ℝ (Fin (p+p)))
      (WithLp.toLp 2 t) ≤ e :=
    cleanupPERow_error l K eps z a 2 n (n+2) dmax C M j hd hmax heps hC hM
  have h₂ : |y i - t i| ≤ e := by
    rw [← Real.dist_eq]
    exact (PiLp.dist_apply_le (WithLp.toLp 2 y : EuclideanSpace ℝ (Fin (p+p)))
      (WithLp.toLp 2 t) i).trans h₁
  exact (abs_sub_le (y i) (t i) (ref i)).trans (add_le_add h₂ (he i))

/-- The actual stored EOS handoff. `δ` bounds the incoming physical
coordinates; `η` bounds the final comparison to the reference output.
The first feedback reads this same stored vector. -/
theorem eosWrite_handoff (l : Layout p) (K eps : ℚ) (z : Fin (p+p) → ℚ)
    (a n dmax : ℕ) (C : ℕ → ℚ) (M : ℕ → Fin ℓ → ℚ) (j : Fin ℓ)
    (q : Fin p) (ref : V p) (δ η κ left right : ℝ)
    (hr : Reference l q ref)
    (hlayout : ∀ k, kept l k ∨ k = l.accept ∨ k ∈ l.controls ∨ k = l.run → 5 ≤ k.val)
    (ha : ¬ kept l l.accept)
    (hδ : δ ≤ ref l.carrier / (32 * ((l.controls.card : ℝ) + 1)))
    (he : ∀ i, |(z i : ℝ) - pair ref i| ≤ δ)
    (hκ : 1/2 ≤ κ) (hη : η ≤ 1/4) (hl : |left| ≤ 1) (hs : |right| ≤ 1) :
    let yQ := eosWrite l K eps z a n dmax C M j
    let y : V (p+p) := fun i => yQ i
    |positive y l.carrier - κ| ≤ η →
    |positive y l.leftStack - κ*left| ≤ η →
    |positive y l.rightStack - κ*right| ≤ η →
    (∀ k : Fin p, k.val < 5 → yQ (Fin.castAdd p k) = 0 ∧ yQ (Fin.natAdd p k) = 0) ∧
    (1/4 ≤ positive y l.carrier ∧
      |positive y l.leftStack / positive y l.carrier - left| ≤ 8*η ∧
      |positive y l.rightStack / positive y l.carrier - right| ≤ 8*η) ∧
    PEObservation.readout l yQ = if q ∈ l.accepting then yQ (Fin.castAdd p l.carrier) else 0 := by
  dsimp only
  intro houtH houtL houtR
  let zR : V (p+p) := fun i => z i
  let yQ := eosWrite l K eps z a n dmax C M j
  let y : V (p+p) := fun i => yQ i
  let s := rowGrid a 2 n (n+2) dmax C M
  have hp := plateaus_of_physical_error l q zR ref δ hr he hδ
  obtain ⟨den, hcast⟩ := cleanupPERow_stored l K eps z a 2 n (n+2) dmax C M j
  change y = stored l (K : ℝ) zR s den at hcast
  refine ⟨?_, output_handoff l y κ left right η hκ hη hl hs houtH houtL houtR, ?_⟩
  · intro k hk
    obtain ⟨h₁, h₂⟩ := hp.leading_zero (K : ℝ) s den hlayout k hk
    have hpos : (yQ (Fin.castAdd p k) : ℝ) = 0 := (congrFun hcast _).trans h₁
    have hneg : (yQ (Fin.natAdd p k) : ℝ) = 0 := (congrFun hcast _).trans h₂
    exact ⟨by exact_mod_cast hpos, by exact_mod_cast hneg⟩
  · have hgate := accept_of_plateau l (halfDiff zR) q ha hp.positive hp.control
    have h : positive y l.accept = if q ∈ l.accepting then positive y l.carrier else 0 := by
      rw [hcast]
      exact stored_boolean l (K : ℝ) zR s den l.accept _ hgate
    change (yQ (Fin.castAdd p l.accept) : ℝ) =
      (if q ∈ l.accepting then (yQ (Fin.castAdd p l.carrier) : ℝ) else 0) at h
    unfold PEObservation.readout
    by_cases hq : q ∈ l.accepting <;> simp only [hq, if_true, if_false] at h ⊢ <;> exact_mod_cast h

/-- The active target control and RUN are stored as the actual carrier.
Other control slots and cleared work slots are stored as zero. -/
theorem eosWrite_discrete_fields (l : Layout p) (K eps : ℚ) (z : Fin (p+p) → ℚ)
    (a n dmax : ℕ) (C : ℕ → ℚ) (M : ℕ → Fin ℓ → ℚ) (j : Fin ℓ)
    (q : Fin p) (ref : V p) (δ : ℝ) (hr : Reference l q ref)
    (hδ : δ ≤ ref l.carrier / (32 * ((l.controls.card : ℝ) + 1)))
    (he : ∀ i, |(z i : ℝ) - pair ref i| ≤ δ) :
    let y : V (p+p) := fun i => eosWrite l K eps z a n dmax C M j i
    (∀ k, ¬kept l k → k ≠ l.accept → k ∈ l.controls →
      positive y k = if k = q then positive y l.carrier else 0) ∧
    (∀ k, ¬kept l k → k ≠ l.accept → k ∉ l.controls →
      positive y k = if k = l.run then positive y l.carrier else 0) := by
  dsimp only
  let zR : V (p+p) := fun i => z i
  let y : V (p+p) := fun i => eosWrite l K eps z a n dmax C M j i
  let s := rowGrid a 2 n (n+2) dmax C M
  have hp := plateaus_of_physical_error l q zR ref δ hr he hδ
  obtain ⟨den, hcast⟩ := cleanupPERow_stored l K eps z a 2 n (n+2) dmax C M j
  change y = stored l (K : ℝ) zR s den at hcast
  change (∀ k, ¬kept l k → k ≠ l.accept → k ∈ l.controls →
      positive y k = if k = q then positive y l.carrier else 0) ∧
    (∀ k, ¬kept l k → k ≠ l.accept → k ∉ l.controls →
      positive y k = if k = l.run then positive y l.carrier else 0)
  rw [hcast]
  exact ⟨hp.stored_control (K : ℝ) s den, hp.stored_other (K : ℝ) s den⟩

/-- The first feedback consumes the actual numerical EOS output. The B.6
projection is evaluated after the common PE shift. The new key is supplied
by the caller and the old entries, including their birth grids, are reused. -/
theorem eosWrite_first_read {N d : ℕ} (l : Layout p) (K eps : ℚ)
    (z : Fin (p+p) → ℚ) (a n dmax : ℕ) (C : ℕ → ℚ)
    (M : ℕ → Fin ℓ → ℚ) (j : Fin ℓ)
    (q : Fin p) (ref : V p) (δ : ℝ) (hr : Reference l q ref)
    (hlayout : ∀ k, kept l k ∨ k = l.accept ∨ k ∈ l.controls ∨ k = l.run → 5 ≤ k.val)
    (hδ : δ ≤ ref l.carrier / (32 * ((l.controls.card : ℝ) + 1)))
    (he : ∀ i, |(z i : ℝ) - pair ref i| ≤ δ)
    (old : Fin N → Entry d) (hold : ∀ k, PEBirthRange.Good (old k).value)
    (key : Fin d → ℚ) (g s : ℕ)
    (digit bos : Fin p) (hd : digit.val < 5) (hb : bos.val < 5) (shift : ℝ)
    (coeff : Fin (N+1) → ℝ) (hc : ∀ k, 0 ≤ coeff k) (hmax : ∃ k, 0 < coeff k) :
    let y : V (p+p) := fun i => eosWrite l K eps z a n dmax C M j i
    let current : Entry d := ⟨key, PEBirthRange.writeBirth g (projectedValues y digit bos shift), g⟩
    let cache := extend old current
    (∀ k : Fin N, cache k.castSucc = old k) ∧
      PEBirthRange.Good (PEBirthRange.writeBirth s
        (PEBirthRange.mixChannel coeff (fun k => (cache k).value.1),
         PEBirthRange.mixChannel coeff (fun k => (cache k).value.2))) := by
  dsimp only
  let zR : V (p+p) := fun i => z i
  let y : V (p+p) := fun i => eosWrite l K eps z a n dmax C M j i
  let grid := rowGrid a 2 n (n+2) dmax C M
  have hp := plateaus_of_physical_error l q zR ref δ hr he hδ
  obtain ⟨den, hcast⟩ := cleanupPERow_stored l K eps z a 2 n (n+2) dmax C M j
  change y = stored l (K : ℝ) zR grid den at hcast
  have reservedPlateau (k : Fin p) (h : k.val < 5) :
      Reserved l k ∧ |halfDiff zR k| < 2*halfDiff zR l.carrier := by
    obtain ⟨hk, ha, hc', hr'⟩ := leading_reserved l hlayout k h
    have hv := hp.other k hk ha hc'
    simp only [base, if_neg hr', zero_mul, sub_zero] at hv
    exact ⟨⟨hk, ha, hc', hr'⟩, hv⟩
  obtain ⟨hd', hvd⟩ := reservedPlateau digit hd
  obtain ⟨hb', hvb⟩ := reservedPlateau bos hb
  have h := first_feedback_read l old hold key g s (K : ℝ) zR grid den digit bos
    hd' hb' hp.positive hp.total_gt hvd hvb shift coeff hc hmax
  rw [← hcast] at h
  exact h

/-- A single quadratic schedule supplies both EOS margins from the row
recurrence and a common polynomial terminal comparison. The target is
chosen once below the uniform last-FFN entrance margin and 1/4. -/
theorem scheduled_eosWrite_handoff (l : Layout p) (K eps B target : ℚ)
    (z : Fin (p+p) → ℚ) (n dmax A D d : ℕ)
    (C : ℕ → ℚ) (M : ℕ → Fin ℓ → ℚ) (j : Fin ℓ)
    (q : Fin p) (ref : V p) (κ right : ℝ) (E : ℕ → ℝ)
    (hB : 1 ≤ B) (ht : 0 < target) (hA : 1 ≤ A)
    (hr : Reference l q ref)
    (hlayout : ∀ k, kept l k ∨ k = l.accept ∨ k ∈ l.controls ∨ k = l.run → 5 ≤ k.val)
    (ha : ¬ kept l l.accept)
    (hmargin : (target : ℝ) ≤ ref l.carrier / (32 * ((l.controls.card : ℝ) + 1)))
    (htQuarter : (target : ℝ) ≤ 1/4) (hκ : 1/2 ≤ κ) (hS : |right| ≤ 1)
    (h0 : E 0 = 0) :
    let a := PEPrefillBound.handoffCoefficient A D d B target
    let yQ := eosWrite l K eps z a n dmax C M j
    let y : V (p+p) := fun i => yQ i
    let η := (target : ℝ) / (B : ℝ)^(n+4)
    let e := (D : ℝ) * ((n+3 : ℕ) : ℝ)^d *
      (E (n+1) + (rowUnit (rowPrecision a 2 n (n+2)) : ℝ))
    (∀ i < n+2, E (i+1) ≤ (PEPrefillBound.amplifier A (n+2) : ℝ) * E i +
        (rowUnit (rowPrecision a 2 n (i+1)) : ℝ)) →
    (∀ i, |(z i : ℝ) - pair ref i| ≤ e) →
    |positive y l.carrier - κ| ≤ e →
    |positive y l.leftStack| ≤ e →
    |positive y l.rightStack - κ*right| ≤ e →
    (∀ k : Fin p, k.val < 5 → yQ (Fin.castAdd p k) = 0 ∧ yQ (Fin.natAdd p k) = 0) ∧
    (1/4 ≤ positive y l.carrier ∧
      |positive y l.leftStack / positive y l.carrier| ≤ 8*η ∧
      |positive y l.rightStack / positive y l.carrier - right| ≤ 8*η) ∧
    PEObservation.readout l yQ = if q ∈ l.accepting then yQ (Fin.castAdd p l.carrier) else 0 := by
  dsimp only
  intro hstep hin houtH houtL houtR
  let a := PEPrefillBound.handoffCoefficient A D d B target
  let e := (D : ℝ) * ((n+3 : ℕ) : ℝ)^d *
    (E (n+1) + (rowUnit (rowPrecision a 2 n (n+2)) : ℝ))
  let η := (target : ℝ) / (B : ℝ)^(n+4)
  have hb : 0 < B := lt_of_lt_of_le zero_lt_one hB
  have he : e ≤ η := PEPrefillBound.handoff_error E e n A D d (n+1) (n+1)
    B target hb ht hA (by omega) h0 hstep le_rfl
  have hb' : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
  have hη : η ≤ (target : ℝ) := by
    dsimp [η]
    exact div_le_self (by exact_mod_cast ht.le) (one_le_pow₀ hb')
  have hc := eosWrite_handoff l K eps z a n dmax C M j q ref η η κ 0 right
    hr hlayout ha (hη.trans hmargin) (fun i => (hin i).trans he)
    hκ (hη.trans htQuarter) (by norm_num) hS (houtH.trans he)
    (by simpa only [mul_zero, sub_zero] using houtL.trans he) (houtR.trans he)
  simpa only [sub_zero] using hc

private def testLayout : Layout 16 where
  carrier := 5
  leftStack := 6
  rightStack := 7
  accept := 11
  run := 10
  controls := {8}
  accepting := {8}
  accepting_sub := by intro k hk; exact hk

-- A nonpaired numerical last-FFN input. Both reference stacks are empty.
private def testInput : Fin 32 → ℚ :=
  Fin.append (fun i : Fin 16 => if i = 5 ∨ i = 8 ∨ i = 10 ∨ i = 11 then 1
    else if i = 6 ∨ i = 7 then 0 else 1/64)
    (fun i : Fin 16 => if i = 5 ∨ i = 8 ∨ i = 10 ∨ i = 11 then -1 else 0)

private def testOutput : Fin 32 → ℚ :=
  eosWrite testLayout 2 1 testInput
    (PEPrefillBound.handoffCoefficient 2 1 2 8 (handoffTarget 1 1)) 0 32 (fun _ => 1)
    (fun _ (_ : Fin 1) => 1) 0

#guard (List.finRange 5).all (fun j =>
  let pos : Fin 32 := ⟨j.val, by omega⟩
  let neg : Fin 32 := ⟨16+j.val, by omega⟩
  decide (testOutput pos = 0 ∧ testOutput neg = 0))
#guard testOutput 5 ≥ (1/4 : ℚ)
#guard PEObservation.acceptsThrough testLayout
  (fun i => if i = 2 then testOutput else fun _ => 0) 0 0 (1/4)

#print axioms eosWrite_output_error
#print axioms eosWrite_handoff
#print axioms eosWrite_discrete_fields
#print axioms eosWrite_first_read
#print axioms scheduled_eosWrite_handoff
end
end CoconutDecember.PEEOSHandoff
