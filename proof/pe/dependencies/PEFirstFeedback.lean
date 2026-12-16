import PECleanup
import PEBirthLocal

/-! B.4: a cleaned numerical output is copied as the next full hidden input.
The old cache is retained verbatim, including keys and birth precisions.
Only the new value projection and local read entrance are certified here. -/
namespace CoconutDecember.PEFirstFeedback
open scoped BigOperators
open A7 PECleanup PEBirthRange
noncomputable section

variable {p : ℕ} (l : Layout p)

/-- B.6 value projection applied to the actual two physical halves, after
the one common-mode PE addition. The two head lanes are digit and BOS. -/
def projectedValues (y : V (p+p)) (digit bos : Fin p) (shift : ℝ) : ℝ × ℝ :=
  birthValues (y (Fin.castAdd p digit)) (y (Fin.natAdd p digit))
    (y (Fin.castAdd p bos)) (y (Fin.natAdd p bos)) shift

theorem generated_values_zero (K : ℝ) (z : V (p+p)) (s : ℕ)
    (den : {a : ℝ // 0 < a}) (digit bos : Fin p)
    (hd : Reserved l digit) (hb : Reserved l bos)
    (hh : 0 < halfDiff z l.carrier) (hT : halfDiff z l.carrier/2 < total l (halfDiff z))
    (hvd : |halfDiff z digit| < 2*halfDiff z l.carrier)
    (hvb : |halfDiff z bos| < 2*halfDiff z l.carrier) (shift : ℝ) (birthGrid : ℕ) :
    writeBirth birthGrid (projectedValues (stored l K z s den) digit bos shift) = (0, 0) := by
  obtain ⟨hdp, hdn⟩ := stored_reserved_zero l K z s den digit hd hh hT hvd
  obtain ⟨hbp, hbn⟩ := stored_reserved_zero l K z s den bos hb hh hT hvb
  unfold projectedValues
  rw [hdp, hdn, hbp, hbn]
  simp [birthValues, writeBirth, PEBirthRange.roundDown]

/-- The projection coordinates and key precision are carried as stored data.
`key` can be arbitrarily large and inaccurate: the range proof does not alter it. -/
structure Entry (d : ℕ) where
  key : Fin d → ℚ
  value : ℝ × ℝ
  birthGrid : ℕ

def extend {n d : ℕ} (old : Fin n → Entry d) (current : Entry d) : Fin (n+1) → Entry d :=
  Fin.snoc old current

theorem old_entry_unchanged {n d : ℕ} (old : Fin n → Entry d) (current : Entry d) (j : Fin n) :
    extend old current j.castSucc = old j := by simp [extend]

theorem extended_good {n d : ℕ} (old : Fin n → Entry d) (current : Entry d)
    (hold : ∀ j, Good (old j).value) (hc : Good current.value) :
    ∀ j, Good (extend old current j).value := by
  intro j
  refine Fin.lastCases ?_ (fun k => ?_) j
  · simpa [extend] using hc
  · simpa [extend] using hold k

/-- At the first feedback row, inclusive J.3 reading adds the new zero value
while preserving the complete old entries. All coefficients are the actual
nonnegative exponential approximants, with one positive max-shifted entry. -/
theorem first_feedback_read {n d : ℕ} (old : Fin n → Entry d)
    (hold : ∀ j, Good (old j).value)
    (key : Fin d → ℚ) (birthGrid readGrid : ℕ)
    (K : ℝ) (z : V (p+p)) (s : ℕ) (den : {a : ℝ // 0 < a})
    (digit bos : Fin p) (hd : Reserved l digit) (hb : Reserved l bos)
    (hh : 0 < halfDiff z l.carrier) (hT : halfDiff z l.carrier/2 < total l (halfDiff z))
    (hvd : |halfDiff z digit| < 2*halfDiff z l.carrier)
    (hvb : |halfDiff z bos| < 2*halfDiff z l.carrier) (shift : ℝ)
    (a : Fin (n+1) → ℝ) (ha : ∀ j, 0 ≤ a j) (ha1 : ∃ j, 0 < a j) :
    let current : Entry d := ⟨key,
      writeBirth birthGrid (projectedValues (stored l K z s den) digit bos shift), birthGrid⟩
    let cache := extend old current
    (∀ j : Fin n, cache j.castSucc = old j) ∧
      Good (writeBirth readGrid
        (mixChannel a (fun j => (cache j).value.1),
         mixChannel a (fun j => (cache j).value.2))) := by
  dsimp only
  constructor
  · exact old_entry_unchanged old _
  · apply J3_mixedRounded_good a _ ha ha1
    apply extended_good old _ hold
    change Good (writeBirth birthGrid (projectedValues (stored l K z s den) digit bos shift))
    rw [generated_values_zero l K z s den digit bos hd hb hh hT hvd hvb shift birthGrid]
    norm_num [Good]

/-- The positive half of the comparison is copied from the actual row. -/
def positive (y : V (p+p)) : V p := fun j => y (Fin.castAdd p j)

/-- B.19 after the first normalization on a clean comparison: zero EOS
disables both gates, observations have no support in program coordinates,
and the projection deletes all transient coordinates. -/
theorem clean_B19_entrance (y : V (p+p)) (transient : Fin p → Bool)
    (obs t0 rs : V p) (uN uB scale m : ℝ)
    (hy : ∀ j, transient j = true → positive y j = 0)
    (ho : ∀ j, transient j = false → obs j = 0) :
    initialMap transient (fun j => scale * (positive y j + obs j)) t0 rs uN uB 0 m =
      fun j => scale * positive y j := by
  funext j
  rw [generated_B19]
  cases hj : transient j
  · simp [ho j hj]
  · simp [hy j hj]

/-- Concrete B.19 transient projection on exactly the five leading slots.
Together with `first_feedback_read`, uN/uB may be the readings of the
actual frozen cache, including its newly appended zero value. -/
theorem stored_B19_entrance (K : ℝ) (z : V (p+p)) (s : ℕ)
    (den : {a : ℝ // 0 < a})
    (hlayout : ∀ k, kept l k ∨ k = l.accept ∨ k ∈ l.controls ∨ k = l.run → 5 ≤ k.val)
    (hh : 0 < halfDiff z l.carrier) (hT : halfDiff z l.carrier/2 < total l (halfDiff z))
    (hv : ∀ j, j.val < 5 → |halfDiff z j| < 2*halfDiff z l.carrier)
    (iN iB : Fin p) (hN : iN.val < 5) (hB : iB.val < 5)
    (t0 rs : V p) (uN uB scale m : ℝ) :
    initialMap (fun j => decide (j.val < 5))
      (fun j => scale * (positive (stored l K z s den) j + observations iN iB uN uB j))
      t0 rs (scale*uN) (scale*uB) 0 m =
        fun j => scale * positive (stored l K z s den) j := by
  apply clean_B19_entrance
  · intro j hj
    have hj' : j.val < 5 := by simpa using hj
    exact (stored_leading_zero l K z s den hlayout hh hT hv j hj').1
  · intro j hj
    have hj' : ¬j.val < 5 := by simpa using hj
    apply obs_off
    · intro he; subst j; exact hj' hN
    · intro he; subst j; exact hj' hB

/-- Any two common positive normalizations preserve the two actual input
ratios. This observation is external to the network; no division is inserted. -/
theorem read_ratios (y : V (p+p)) (t : ℝ) (ht : 0 < t)
    (hh : 0 < positive y l.carrier) :
    0 < t * positive y l.carrier ∧
      (t * positive y l.leftStack) / (t * positive y l.carrier) =
        positive y l.leftStack / positive y l.carrier ∧
      (t * positive y l.rightStack) / (t * positive y l.carrier) =
        positive y l.rightStack / positive y l.carrier := by
  exact ⟨mul_pos ht hh, mul_div_mul_left _ _ (ne_of_gt ht),
    mul_div_mul_left _ _ (ne_of_gt ht)⟩

#print axioms generated_values_zero
#print axioms old_entry_unchanged
#print axioms first_feedback_read
#print axioms clean_B19_entrance
#print axioms stored_B19_entrance
#print axioms read_ratios
end
end CoconutDecember.PEFirstFeedback
