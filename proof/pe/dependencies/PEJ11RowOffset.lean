import PEJ11CertifiedReturn
import PEGeometricOnline

/-! Appendix J.6 (J.12), pp. 131–132. Evaluate the common-mode
geometric offset at the precision of its own row. -/
namespace CoconutDecember.PEJ11RowOffset

open J5 PEJ11CertifiedReturn

/-- The row number is one-based and `q` is the precision of this row.
Map the successful executable logarithm to the scalar added to each input
coordinate. -/
def rowOffset (B Cpe : ℚ) (q i : ℕ) : Option ℚ :=
  (certifiedReturn B (peLogBits q i Cpe)).map fun L =>
    -(((i - 1 : ℕ) : ℚ) * L)

private theorem rowBits_sufficient (q i : ℕ) {Cpe : ℚ} (hC : 0 < Cpe) :
    rowUnit (peLogBits q i Cpe) ≤ peLogTolerance q i Cpe :=
  (peLogBits_le_iff q i Cpe _ hC).1 le_rfl

/-- The executable offset succeeds, and the scalar error is the row
distance times the log tolerance of (J.12). -/
theorem rowOffset_spec (B Cpe : ℚ) (q i : ℕ) (hB : 1 < B) (hC : 0 < Cpe) :
    ∃ off, rowOffset B Cpe q i = some off ∧
      |(off : ℝ) - (-(((i - 1 : ℕ) : ℝ) * Real.log (B : ℝ)))| ≤
        ((i - 1 : ℕ) : ℝ) * (peLogTolerance q i Cpe : ℝ) := by
  let bits := peLogBits q i Cpe
  refine ⟨-(((i - 1 : ℕ) : ℚ) * PELogSeries.logApprox B bits), ?_, ?_⟩
  · unfold rowOffset
    rw [certifiedReturn_eq_logApprox B hB]
    rfl
  · have hbits : (rowUnit bits : ℝ) ≤ (peLogTolerance q i Cpe : ℝ) := by
      exact_mod_cast rowBits_sufficient q i hC
    exact (PELogSeries.offset_error B hB bits (i-1)).trans
      (mul_le_mul_of_nonneg_left hbits (Nat.cast_nonneg _))

/-- Applying the sensitivity factor supplied by (J.12) to the actual
returned logarithm error uses at most half the row budget. -/
theorem rowLog_halfBudget (B Cpe : ℚ) (q i : ℕ) (hB : 1 < B) (hC : 0 < Cpe)
    {L : ℚ} (returned : certifiedReturn B (peLogBits q i Cpe) = some L) :
    (Cpe : ℝ) * ((i : ℝ) + 1)^3 * |(L : ℝ) - Real.log (B : ℝ)| ≤
      (rowUnit q : ℝ) / 2 := by
  have hbits : (rowUnit (peLogBits q i Cpe) : ℝ) ≤
      (peLogTolerance q i Cpe : ℝ) := by
    exact_mod_cast rowBits_sufficient q i hC
  have hC_real : (0 : ℝ) < (Cpe : ℝ) := by exact_mod_cast hC
  have hs : 0 < (Cpe : ℝ) * ((i : ℝ) + 1)^3 := by positivity
  have hlog := (certifiedReturn_error B hB _ returned).trans hbits
  calc (Cpe : ℝ) * ((i : ℝ) + 1)^3 * |(L : ℝ) - Real.log (B : ℝ)|
      ≤ (Cpe : ℝ) * ((i : ℝ) + 1)^3 * (peLogTolerance q i Cpe : ℝ) :=
      mul_le_mul_of_nonneg_left hlog hs.le
    _ = (rowUnit q : ℝ) / 2 := by
      simp only [peLogTolerance, Rat.cast_div, Rat.cast_mul, Rat.cast_pow, Rat.cast_add,
        Rat.cast_natCast, Rat.cast_ofNat, Rat.cast_one]
      rw [mul_assoc (2 : ℝ)]
      field_simp [hs.ne']

/-- The existing geometric evaluator uses zero-based positions. At its
scheduled precision the executable call returns exactly its offset. -/
theorem rowOffset_eq_onlineOffset (B Cpe : ℚ) (a n j : ℕ) (hB : 1 < B) :
    rowOffset B Cpe (rowPrecision a 2 n (j+1)) (j+1) =
      some (PEGeometricOnline.onlineOffset B Cpe a n j) := by
  simp [rowOffset, certifiedReturn_eq_logApprox B hB, PEGeometricOnline.onlineOffset]

-- With Cpe = 1 and q = 0, the third row has exact dyadic tolerance 1/128.
#guard peLogBits 0 3 1 == 7
#guard rowOffset (3/2) 1 0 1 == some 0
#guard rowOffset (3/2) 1 0 2 == some (mkRat (-2) 5)
#guard rowOffset (3/2) 1 4 2 == some (mkRat (-152) 375)
#guard rowOffset (3/2) 1 0 3 == some (mkRat (-4) 5)
#guard rowOffset (3/2) 1 4 3 == some (mkRat (-304) 375)

#print axioms rowOffset_spec
#print axioms rowLog_halfBudget
#print axioms rowOffset_eq_onlineOffset

end CoconutDecember.PEJ11RowOffset
