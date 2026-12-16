import GridWrite

/-! A.7 pp.43-44 / B.4 p.52: the actual final cleaning FFN and its
coordinatewise persistent write. This is a local interface; plateau entry
from numerical prefill is an explicit premise, not a trajectory theorem. -/
namespace CoconutDecember.PECleanup
open scoped BigOperators
open Matrix PldrLlm A7 J1
noncomputable section

structure Layout (p : ℕ) where
  carrier : Fin p
  leftStack : Fin p
  rightStack : Fin p
  accept : Fin p
  run : Fin p
  controls : Finset (Fin p)
  accepting : Finset (Fin p)
  accepting_sub : accepting ⊆ controls

variable {p : ℕ} (l : Layout p)

def kept (j : Fin p) : Prop := j = l.carrier ∨ j = l.leftStack ∨ j = l.rightStack
instance (j : Fin p) : Decidable (kept l j) := inferInstanceAs (Decidable (_ ∨ _ ∨ _))

def base (j : Fin p) : ℝ := if j = l.run then 1 else 0
def total (v : V p) : ℝ := ∑ j, if j ∈ l.controls then v j else 0
def unit (j k : Fin p) : ℝ := if k = j then 1 else 0

def controlGate (h x : ℝ) : ℝ := max (2*x-h/2) 0 - max (2*x-3*h/2) 0
def eraseGate (y T : ℝ) : ℝ := max (y-8*T) 0 - max (-y-8*T) 0

/-- The homogeneous cleaning map on the proposed half-vector, exactly A.7.
The layout selects the three preserved slots, target controls, acceptance,
and geometric RUN flag. -/
def clean (v : V p) (j : Fin p) : ℝ :=
  if kept l j then v j
  else if j = l.accept then
    ∑ k, if k ∈ l.accepting then controlGate (v l.carrier) (v k) else 0
  else if j ∈ l.controls then controlGate (v l.carrier) (v j)
  else base l j * v l.carrier + eraseGate (v j - base l j * v l.carrier) (total l v)

/-- Each feature has a positive and a negative ReLU node. All coefficients
below are rational constants (0, 1, 2, 1/2, 3/2, 8). -/
def lower (j k : Fin p) : ℝ :=
  if j ∈ l.controls then 2 * unit j k - (1/2) * unit l.carrier k
  else unit j k - base l j * unit l.carrier k - 8 * (if k ∈ l.controls then 1 else 0)

def upper (j k : Fin p) : ℝ :=
  if j ∈ l.controls then 2 * unit j k - (3/2) * unit l.carrier k
  else -unit j k + base l j * unit l.carrier k - 8 * (if k ∈ l.controls then 1 else 0)

def cleanA : M p p := fun j k =>
  if kept l j then unit j k
  else if j = l.accept ∨ j ∈ l.controls then 0 else base l j * unit l.carrier k

def cleanC : M (p+p) p := Fin.append (lower l) (upper l)

def coefficient (j k : Fin p) : ℝ :=
  if kept l j then 0
  else if j = l.accept then (if k ∈ l.accepting then 1 else 0)
  else unit j k

def cleanD : M p (p+p) := fun j =>
  Fin.append (coefficient l j) (fun k => -coefficient l j k)

theorem unit_dot (j : Fin p) (v : V p) : ∑ k, unit j k * v k = v j := by
  simp [unit]

theorem lower_dot (v : V p) (j : Fin p) :
    ∑ k, lower l j k * v k =
      if j ∈ l.controls then 2*v j - v l.carrier/2
      else v j - base l j * v l.carrier - 8*total l v := by
  by_cases hj : j ∈ l.controls
  · simp only [lower, hj, if_true, sub_mul, mul_assoc, Finset.sum_sub_distrib,
      ← Finset.mul_sum, unit_dot]
    ring
  · simp only [lower, hj, if_false, sub_mul, mul_assoc, Finset.sum_sub_distrib,
      ← Finset.mul_sum, unit_dot]
    simp [total, ite_mul]

theorem upper_dot (v : V p) (j : Fin p) :
    ∑ k, upper l j k * v k =
      if j ∈ l.controls then 2*v j - 3*v l.carrier/2
      else -v j + base l j * v l.carrier - 8*total l v := by
  by_cases hj : j ∈ l.controls
  · simp only [upper, hj, if_true, sub_mul, mul_assoc, Finset.sum_sub_distrib,
      ← Finset.mul_sum, unit_dot]
    ring
  · simp only [upper, hj, if_false, sub_mul, add_mul, neg_mul, mul_assoc,
      Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_neg_distrib,
      ← Finset.mul_sum, unit_dot]
    simp [total, ite_mul]

theorem cleanA_apply (v : V p) (j : Fin p) :
    (cleanA l *ᵥ v) j =
      if kept l j then v j else if j = l.accept ∨ j ∈ l.controls then 0
      else base l j * v l.carrier := by
  by_cases hk : kept l j
  · simp [Matrix.mulVec, dotProduct, cleanA, hk, unit_dot]
  · by_cases hj : j = l.accept ∨ j ∈ l.controls
    · simp [Matrix.mulVec, dotProduct, cleanA, hk, hj]
    · simp [Matrix.mulVec, dotProduct, cleanA, hk, hj, mul_assoc, ← Finset.mul_sum, unit_dot]

def feature (v : V p) (j : Fin p) : ℝ :=
  if j ∈ l.controls then controlGate (v l.carrier) (v j)
  else eraseGate (v j - base l j * v l.carrier) (total l v)

theorem cleanD_apply (v : V p) (j : Fin p) :
    (cleanD l *ᵥ rho (cleanC l *ᵥ v)) j =
      ∑ k, coefficient l j k * feature l v k := by
  simp only [Matrix.mulVec, dotProduct, cleanD, Fin.sum_univ_add, Fin.append_left,
    Fin.append_right, rho, cleanC, neg_mul]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  rw [lower_dot, upper_dot]
  by_cases hk : k ∈ l.controls
  · simp only [feature, hk, if_true, controlGate]
    ring
  · simp only [hk, if_false, feature, eraseGate]
    rw [show -v k + base l k * v l.carrier - 8 * total l v =
      -(v k - base l k * v l.carrier) - 8 * total l v by ring]
    ring

/-- Matrix-level realization, allowing reuse of the shared A.7 arbitrary-input
residual theorem instead of assuming a paired incoming physical row. -/
theorem clean_realized (v : V p) :
    logical (cleanA l) (cleanC l) (cleanD l) v = clean l v := by
  funext j
  change (cleanA l *ᵥ v) j + (cleanD l *ᵥ rho (cleanC l *ᵥ v)) j = _
  rw [cleanA_apply, cleanD_apply]
  by_cases hk : kept l j
  · simp [clean, coefficient, hk]
  · by_cases ha : j = l.accept
    · subst j
      simp only [clean, hk, if_false, if_true, true_or, zero_add, coefficient]
      apply Finset.sum_congr rfl
      intro k _
      by_cases hx : k ∈ l.accepting
      · simp [hx, feature, l.accepting_sub hx]
      · simp [hx]
    · have hs : (∑ k, coefficient l j k * feature l v k) = feature l v j := by
        simpa only [coefficient, hk, ha, if_false] using unit_dot j (feature l v)
      rw [hs]
      by_cases hc : j ∈ l.controls <;> simp [clean, hk, ha, hc, feature]

theorem clean_preserves (v : V p) (j : Fin p) (hj : kept l j) :
    clean l v j = v j := by simp [clean, hj]

theorem erase_plateau (h y T : ℝ) (hh : 0 < h) (hT : h/2 < T)
    (hy : |y| < 2*h) : eraseGate y T = 0 := by
  obtain ⟨hl, hu⟩ := abs_lt.mp hy
  have h1 : y-8*T ≤ 0 := by linarith
  have h2 : -y-8*T ≤ 0 := by linarith
  simp [eraseGate, max_eq_right h1, max_eq_right h2]

theorem control_plateau_zero (h x : ℝ) (hh : 0 < h) (hx : |x| ≤ h/8) :
    controlGate h x = 0 := by
  have hu := (abs_le.mp hx).2
  have h1 : 2*x-h/2 ≤ 0 := by linarith
  have h2 : 2*x-3*h/2 ≤ 0 := by linarith
  simp [controlGate, max_eq_right h1, max_eq_right h2]

theorem control_plateau_one (h x : ℝ) (hh : 0 < h) (hx : |x-h| ≤ h/8) :
    controlGate h x = h := by
  have hl := (abs_le.mp hx).1
  have h1 : 0 ≤ 2*x-h/2 := by linarith
  have h2 : 0 ≤ 2*x-3*h/2 := by linarith
  rw [controlGate, max_eq_left h1, max_eq_left h2]
  ring

theorem controls_of_plateau (v : V p) (q : Fin p) (hh : 0 < v l.carrier)
    (hv : ∀ j ∈ l.controls, |v j - (if j = q then v l.carrier else 0)| ≤ v l.carrier/8) :
    ∀ j ∈ l.controls, controlGate (v l.carrier) (v j) =
      if j = q then v l.carrier else 0 := by
  intro j hj
  by_cases he : j = q
  · exact (control_plateau_one _ _ hh (by simpa [he] using hv j hj)).trans (by simp [he])
  · exact (control_plateau_zero _ _ hh (by simpa [he] using hv j hj)).trans (by simp [he])

theorem accept_of_plateau (v : V p) (q : Fin p) (ha : ¬ kept l l.accept)
    (hh : 0 < v l.carrier)
    (hv : ∀ j ∈ l.controls, |v j - (if j = q then v l.carrier else 0)| ≤ v l.carrier/8) :
    clean l v l.accept = if q ∈ l.accepting then v l.carrier else 0 := by
  simp only [clean, ha, if_false, if_true]
  have hgate := controls_of_plateau l v q hh hv
  calc
    _ = ∑ j : Fin p, if j = q then (if q ∈ l.accepting then v l.carrier else 0) else 0 := by
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : j ∈ l.accepting
      · rw [if_pos hj, hgate j (l.accepting_sub hj)]
        by_cases he : j = q <;> simp_all
      · by_cases he : j = q <;> simp_all
    _ = _ := by simp

theorem clean_other_plateau (v : V p) (j : Fin p)
    (hk : ¬ kept l j) (ha : j ≠ l.accept) (hc : j ∉ l.controls)
    (hh : 0 < v l.carrier) (hT : v l.carrier/2 < total l v)
    (hv : |v j - base l j * v l.carrier| < 2*v l.carrier) :
    clean l v j = base l j * v l.carrier := by
  simp only [clean, hk, ha, hc, if_false]
  rw [erase_plateau _ _ _ hh hT hv, add_zero]

/-- Reserved raw marker, digit and observation rows have b_j=0. -/
def Reserved (j : Fin p) : Prop :=
  ¬ kept l j ∧ j ≠ l.accept ∧ j ∉ l.controls ∧ j ≠ l.run

theorem clean_reserved_zero (v : V p) (j : Fin p) (hj : Reserved l j)
    (hh : 0 < v l.carrier) (hT : v l.carrier/2 < total l v)
    (hv : |v j| < 2*v l.carrier) : clean l v j = 0 := by
  rcases hj with ⟨hk, ha, hc, hr⟩
  simpa [clean, hk, ha, hc, base, hr] using erase_plateau _ _ _ hh hT hv

/-- B's coordinate table puts all program fields after the first five
half-slots (zero-based indices 0 through 4). -/
theorem leading_reserved
    (hlayout : ∀ k, kept l k ∨ k = l.accept ∨ k ∈ l.controls ∨ k = l.run → 5 ≤ k.val)
    (j : Fin p) (hj : j.val < 5) : Reserved l j := by
  have hn : ¬(kept l j ∨ j = l.accept ∨ j ∈ l.controls ∨ j = l.run) := by
    intro ha
    have := hlayout j ha
    omega
  simpa only [Reserved, not_or] using hn

def residual (K : ℝ) (z : V (p+p)) : V (p+p) :=
  physicalResidual (cleanA l) (cleanC l) (cleanD l) K z

theorem residual_clean (K : ℝ) (z : V (p+p)) :
    residual l K z = K • pair (clean l (halfDiff z)) := by
  rw [residual, residual_exact, clean_realized]

def stored (K : ℝ) (z : V (p+p)) (s : ℕ) (den : {a : ℝ // 0 < a}) : V (p+p) :=
  writeRow s den (residual l K z)

/-- Both halves, not only the positive slot, are exactly zero after the
actual A.7 matrices, shared centering/denominator and J.1 output write. -/
theorem stored_reserved_zero (K : ℝ) (z : V (p+p)) (s : ℕ)
    (den : {a : ℝ // 0 < a}) (j : Fin p) (hj : Reserved l j)
    (hh : 0 < halfDiff z l.carrier) (hT : halfDiff z l.carrier/2 < total l (halfDiff z))
    (hv : |halfDiff z j| < 2*halfDiff z l.carrier) :
    stored l K z s den (Fin.castAdd p j) = 0 ∧
    stored l K z s den (Fin.natAdd p j) = 0 := by
  have hz := clean_reserved_zero l (halfDiff z) j hj hh hT hv
  constructor <;>
    apply residual_write_zero (cleanA l) (cleanC l) (cleanD l) K z s den <;>
    rw [residual_exact, clean_realized] <;>
    simp only [Pi.smul_apply, smul_eq_mul, pair, Fin.append_left, Fin.append_right,
      hz, neg_zero, mul_zero]

theorem stored_leading_zero (K : ℝ) (z : V (p+p)) (s : ℕ)
    (den : {a : ℝ // 0 < a})
    (hlayout : ∀ k, kept l k ∨ k = l.accept ∨ k ∈ l.controls ∨ k = l.run → 5 ≤ k.val)
    (hh : 0 < halfDiff z l.carrier) (hT : halfDiff z l.carrier/2 < total l (halfDiff z))
    (hv : ∀ j, j.val < 5 → |halfDiff z j| < 2*halfDiff z l.carrier) :
    ∀ j : Fin p, j.val < 5 →
      stored l K z s den (Fin.castAdd p j) = 0 ∧
      stored l K z s den (Fin.natAdd p j) = 0 := by
  intro j hj
  exact stored_reserved_zero l K z s den j (leading_reserved l hlayout j hj) hh hT (hv j hj)

theorem stored_positive_half (K : ℝ) (z : V (p+p)) (s : ℕ)
    (den : {a : ℝ // 0 < a}) (j : Fin p) :
    stored l K z s den (Fin.castAdd p j) =
      roundDown s (K * clean l (halfDiff z) j / den.val) := by
  unfold stored writeRow
  rw [show rowMean (residual l K z) = 0 from
    residual_mean_zero (cleanA l) (cleanC l) (cleanD l) K z]
  simp only [sub_zero, residual_clean, Pi.smul_apply, smul_eq_mul, pair, Fin.append_left]

/-- A positive control or RUN slot equal to the cleaned carrier is stored
identically, using the actual common denominator and persistent grid. -/
theorem stored_equal_carrier (K : ℝ) (z : V (p+p)) (s : ℕ)
    (den : {a : ℝ // 0 < a}) (j : Fin p)
    (hj : clean l (halfDiff z) j = halfDiff z l.carrier) :
    stored l K z s den (Fin.castAdd p j) =
      stored l K z s den (Fin.castAdd p l.carrier) := by
  rw [stored_positive_half, stored_positive_half, hj,
    clean_preserves l _ _ (Or.inl rfl)]

/-- A positive real carrier before a downward write need not remain positive.
This explicit grid margin is sufficient; a later precision theorem must supply it. -/
theorem stored_carrier_pos (K : ℝ) (z : V (p+p)) (s : ℕ)
    (den : {a : ℝ // 0 < a})
    (hgrid : (1:ℝ)/2^s ≤ K * halfDiff z l.carrier / den.val) :
    0 < stored l K z s den (Fin.castAdd p l.carrier) := by
  rw [stored_positive_half, clean_preserves l _ _ (Or.inl rfl)]
  have he := (roundDown_error s (K * halfDiff z l.carrier / den.val)).2
  linarith

/-- The comparison keeps every actual positive coordinate. Thus its carrier
and stack ratios are those of the actual stored row, not the ideal EOS row. -/
def comparison (y : V (p+p)) : V (p+p) := pair (fun j => y (Fin.castAdd p j))

@[simp] theorem comparison_positive (y : V (p+p)) (j : Fin p) :
    comparison y (Fin.castAdd p j) = y (Fin.castAdd p j) := by
  simp [comparison, pair]

theorem comparison_ratios (y : V (p+p)) :
    comparison y (Fin.castAdd p l.carrier) = y (Fin.castAdd p l.carrier) ∧
    comparison y (Fin.castAdd p l.leftStack) / comparison y (Fin.castAdd p l.carrier) =
      y (Fin.castAdd p l.leftStack) / y (Fin.castAdd p l.carrier) ∧
    comparison y (Fin.castAdd p l.rightStack) / comparison y (Fin.castAdd p l.carrier) =
      y (Fin.castAdd p l.rightStack) / y (Fin.castAdd p l.carrier) := by simp

theorem comparison_coordinate_error (K : ℝ) (z : V (p+p)) (s : ℕ)
    (den : {a : ℝ // 0 < a}) (i : Fin (p+p)) :
    |comparison (stored l K z s den) i - stored l K z s den i| ≤ (1:ℝ)/2^s := by
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp only [comparison_positive, sub_self, abs_zero]
    positivity
  · have he := residual_write_opposites (cleanA l) (cleanC l) (cleanD l) K z s den j
    change stored l K z s den (Fin.castAdd p j) + stored l K z s den (Fin.natAdd p j) = 0 ∨
      stored l K z s den (Fin.castAdd p j) + stored l K z s den (Fin.natAdd p j) = -((1:ℝ)/2^s) at he
    simp only [comparison, pair, Fin.append_right]
    rw [show -stored l K z s den (Fin.castAdd p j) - stored l K z s den (Fin.natAdd p j) =
      -(stored l K z s den (Fin.castAdd p j) + stored l K z s den (Fin.natAdd p j)) by ring,
      abs_neg]
    rcases he with he | he
    · rw [he, abs_zero]; positivity
    · rw [he, abs_neg, abs_of_pos (by positivity)]


#print axioms clean_realized
#print axioms erase_plateau
#print axioms control_plateau_zero
#print axioms control_plateau_one
#print axioms accept_of_plateau
#print axioms stored_reserved_zero
#print axioms stored_leading_zero
#print axioms stored_equal_carrier
#print axioms stored_carrier_pos
#print axioms comparison_ratios
#print axioms comparison_coordinate_error

end
end CoconutDecember.PECleanup
