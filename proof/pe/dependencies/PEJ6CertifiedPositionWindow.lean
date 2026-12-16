import PEJ6QuadraticWindowGain
import PEJ11RowOffset

/-! Certified common-mode geometric PE for one fixed observation window.
The window determines the log guard; the actual position determines the offset. -/

namespace CoconutDecember.PEJ6CertifiedPositionWindow

open I4 I10 J5 PEJ5KVOnline PEJ5KVSavedError PEJ6OnlineTrajectoryError
open PEJ6QuadraticWindowGain PEJ11CertifiedReturn PEJ11RowOffset

/-- The first factor bounds the model's quadratic gain coefficient, and the
second bounds the Euclidean norm of the all-ones direction. -/
def positionCoefficient {d L : Nat} (net : Fin L → LayerWeights d) (eps : ℚ)
    (baseline : Fin L → ℚ) : Nat :=
  (max 2 ⌈windowCoefficient net eps baseline⌉₊) * max 1 d

theorem positionCoefficient_pos {d L : Nat} (net : Fin L → LayerWeights d) (eps : ℚ)
    (baseline : Fin L → ℚ) : 0 < positionCoefficient net eps baseline :=
  Nat.mul_pos ((by decide : 0 < 2).trans_le (le_max_left _ _))
    (Nat.zero_lt_one.trans_le (le_max_left _ _))

/-- The returned logarithm uses the window precision; the multiplier on
its rational value is the position being evaluated, with zero at the first row. -/
theorem position_halfBudget_of_return {d L : Nat} (net : Fin L → LayerWeights d) (eps : ℚ)
    (baseline : Fin L → ℚ) (B : ℚ) (q J i : Nat) (hB : 1 < B) (hi : i < J)
    {l : ℚ} (hlog : certifiedReturn B (peLogBits q J (positionCoefficient net eps baseline : ℚ)) =
      some l) :
    (windowGain net eps baseline J : ℝ) *
      (Real.sqrt (d : ℝ) * |((-((i : ℚ)*l) : ℚ) : ℝ) - (-((i : ℝ) * Real.log (B : ℝ)))|) ≤
      (rowUnit q : ℝ) / 2 := by
  let C : Nat := max 2 ⌈windowCoefficient net eps baseline⌉₊
  let D : Nat := max 1 d
  let T : ℝ := (J : ℝ) + 1
  have hK : (windowGain net eps baseline J : ℝ) ≤ (C : ℝ) * T^2 := by
    dsimp only [C, T]
    exact_mod_cast windowGain_le_quadratic net eps baseline J
  have hd : Real.sqrt (d : ℝ) ≤ (D : ℝ) :=
    (Real.sqrt_le_sqrt (by exact_mod_cast le_max_right 1 d : (d : ℝ) ≤ (D : ℝ))).trans
      (Real.sqrt_le_self_iff.2 (Or.inr (by exact_mod_cast le_max_left 1 d : (1 : ℝ) ≤ (D : ℝ))))
  have hiT : (i : ℝ) ≤ T := by
    dsimp only [T]
    exact_mod_cast Nat.le_succ_of_le hi.le
  have hfactor : (windowGain net eps baseline J : ℝ) * (Real.sqrt (d : ℝ) * i) ≤
      ((positionCoefficient net eps baseline : ℚ) : ℝ) * T^3 := by
    calc
      _ ≤ ((C : ℝ) * T^2) * ((D : ℝ) * T) :=
        mul_le_mul hK (mul_le_mul hd hiT (Nat.cast_nonneg _) (Nat.cast_nonneg _))
          (mul_nonneg (Real.sqrt_nonneg _) (Nat.cast_nonneg _))
          (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
      _ = _ := by
        change _ = (((C*D : Nat) : ℚ) : ℝ) * T^3
        push_cast
        ring
  have herr : |((-((i : ℚ)*l) : ℚ) : ℝ) - (-((i : ℝ)*Real.log (B : ℝ)))| =
      (i : ℝ) * |(l : ℝ) - Real.log (B : ℝ)| := by
    simp only [Rat.cast_mul, Rat.cast_neg, Rat.cast_natCast]
    rw [show -((i : ℝ)*(l : ℝ)) - -((i : ℝ)*Real.log (B : ℝ)) =
      -((i : ℝ)*((l : ℝ) - Real.log (B : ℝ))) by ring,
      abs_neg, abs_mul, abs_of_nonneg (Nat.cast_nonneg i)]
  have hC : 0 < (positionCoefficient net eps baseline : ℚ) := by
    exact_mod_cast positionCoefficient_pos net eps baseline
  rw [herr]
  calc
    _ = ((windowGain net eps baseline J : ℝ) * (Real.sqrt (d : ℝ) * i)) *
        |(l : ℝ) - Real.log (B : ℝ)| := by ring
    _ ≤ ((positionCoefficient net eps baseline : ℚ) : ℝ) * T^3 *
        |(l : ℝ) - Real.log (B : ℝ)| := mul_le_mul_of_nonneg_right hfactor (abs_nonneg _)
    _ ≤ _ := rowLog_halfBudget B _ q J hB hC hlog

/-- For fixed positive C, the log precision grows by at most three ceiling
logarithms of the horizon in addition to a constant number of bits. -/
theorem windowLogBits_le (q J C : Nat) (hC : 0 < C) :
    peLogBits q J (C : ℚ) ≤ q + (Nat.clog 2 (2*C) + 3*Nat.clog 2 (J+1)) := by
  apply (peLogBits_le_iff q J (C : ℚ) _ (by exact_mod_cast hC)).2
  have hc : 2*(C : ℚ) ≤ (2 : ℚ)^(Nat.clog 2 (2*C)) := by
    exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) (2*C)
  have hj : (J : ℚ)+1 ≤ (2 : ℚ)^(Nat.clog 2 (J+1)) := by
    exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) (J+1)
  have hp : ((J : ℚ)+1)^3 ≤ ((2 : ℚ)^(Nat.clog 2 (J+1)))^3 :=
    pow_le_pow_left₀ (by positivity) hj 3
  unfold peLogTolerance rowUnit
  rw [div_div, pow_add]
  apply one_div_le_one_div_of_le (by positivity)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [pow_add, Nat.mul_comm 3 (Nat.clog 2 (J+1)), pow_mul]
  exact mul_le_mul hc hp (by positivity) (by positivity)

/-- Model data and one stream of raw rows and feedback events. Each
trajectory obtains a feedback vector from its own preceding state. -/
structure WindowModel {d L : Nat} (net : Fin L → LayerWeights d) where
  bias : (j : Fin L) → LayerBiases (net j)
  eps : ℚ
  baseline : Fin L → ℚ
  a : Nat
  k0 : Nat
  len : Nat
  dmax : Nat
  mode : Nat → Mode d

section Window

variable {d L : Nat} {net : Fin L → LayerWeights d}
  (model : WindowModel net) (B : ℚ) (hB : 1 < B)

def windowRowPrecision (i : Nat) : Nat :=
  rowPrecision model.a model.k0 model.len (i+1)

def certifiedWindow_logBits (J i : Nat) : Nat :=
  peLogBits (windowRowPrecision model i) J (positionCoefficient net model.eps model.baseline : ℚ)

include hB in
private theorem certifiedWindow_return_isSome (J i : Nat) :
    (certifiedReturn B (certifiedWindow_logBits model J i)).isSome := by
  simp [certifiedReturn_eq_logApprox B hB]

/-- Extract the value actually returned by the integer series evaluator.
For an admissible base the executable search succeeds at every bit count. -/
def certifiedWindow_log (J i : Nat) : ℚ :=
  (certifiedReturn B (certifiedWindow_logBits model J i)).get
    (certifiedWindow_return_isSome model B hB J i)

theorem certifiedWindow_log_returns (J i : Nat) :
    certifiedReturn B (certifiedWindow_logBits model J i) =
      some (certifiedWindow_log model B hB J i) :=
  (Option.some_get _).symm

theorem certifiedWindow_logBits_le (J i : Nat) :
    certifiedWindow_logBits model J i ≤ windowRowPrecision model i +
      (Nat.clog 2 (2 * positionCoefficient net model.eps model.baseline) + 3 * Nat.clog 2 (J+1)) :=
  windowLogBits_le _ _ _ (positionCoefficient_pos net model.eps model.baseline)

/-- The zero-based position is the multiplier, independently of the
horizon used to ask for a precise log. -/
def certifiedWindow_offset (J i : Nat) : ℚ :=
  -((i : ℚ) * certifiedWindow_log model B hB J i)

noncomputable def exactWindow_offset (i : Nat) : ℝ :=
  -((i : ℝ) * Real.log (B : ℝ))

theorem certifiedWindow_offset_zero (J : Nat) :
    certifiedWindow_offset model B hB J 0 = 0 := by simp [certifiedWindow_offset]

/-- The reference program uses exact real logarithmic offsets. Its
numerical field uses the returned rational value, including at feedback. -/
noncomputable def certifiedWindowProgram (J : Nat) : Program net where
  radii _ := windowRadius model.baseline J
  bias := model.bias
  eps := model.eps
  pe := true
  a := model.a
  k0 := model.k0
  len := model.len
  dmax := model.dmax
  mode := model.mode
  offset := certifiedWindow_offset model B hB J
  exactOffset := exactWindow_offset B

/-- The executable entry point has only rational offsets. The real log
belongs to the independent reference program. -/
def runCertifiedWindow (J n : Nat) : Option (State net n) :=
  runOnline net (fun _ => windowRadius model.baseline J) model.bias model.eps true
    model.a model.k0 model.len model.dmax
    (fun i => numericInput (model.mode i) (certifiedWindow_offset model B hB J i)) n

theorem numericRun_certifiedWindowProgram (J n : Nat) :
    numericRun (certifiedWindowProgram model B hB J) n = runCertifiedWindow model B hB J n :=
  rfl

/-- Within one selected horizon, later snapshots read the same records
and keep their original birth precision. -/
theorem runCertifiedWindow_cache_persists (J : Nat) {s t : Nat} (hst : s ≤ t)
    {earlier : State net s} {later : State net t}
    (hearly : runCertifiedWindow model B hB J s = some earlier)
    (hlate : runCertifiedWindow model B hB J t = some later)
    (j : Fin L) (h : Fin (net j).headCount) (i : Fin s) :
    later.cache j h (i.castLE hst) = earlier.cache j h i ∧
      later.birth j h (i.castLE hst) = earlier.birth j h i :=
  runOnline_cache_persists net (fun _ => windowRadius model.baseline J) model.bias model.eps true
    model.a model.k0 model.len model.dmax
    (fun k => numericInput (model.mode k) (certifiedWindow_offset model B hB J k))
    hst hearly hlate j h i

theorem certifiedWindow_position_halfBudget (J i : Nat) (hi : i < J) :
    (windowGain net model.eps model.baseline J : ℝ) *
        positionError (certifiedWindowProgram model B hB J) i ≤
      (rowUnit (windowRowPrecision model i) : ℝ) / 2 := by
  rw [positionError_eq]
  exact position_halfBudget_of_return net model.eps model.baseline B (windowRowPrecision model i)
    J i hB hi (certifiedWindow_log_returns model B hB J i)

/-- The whole-window trajectory certificate supplies the PE half-budget
from executable offsets. The caller supplies the prepared layer input and
cache ranges, as in the consumer's `WindowRadii` hypotheses. -/
theorem runOnline_certifiedPositionWindow_error [NeZero d] (J : Nat) {η : ℝ}
    (first : ∃ x, model.mode 0 = .raw x) (hη : 0 ≤ η)
    (heps : 0 < model.eps) (hmax : d ≤ model.dmax)
    (hbase : ∀ j, 0 ≤ model.baseline j)
    (hwidth : ∀ j h, 0 < ((net j).heads h).qkDim)
    (hkmax : ∀ j h, ((net j).heads h).qkDim ≤ model.dmax)
    (hvmax : ∀ j h, ((net j).heads h).valueDim ≤ model.dmax)
    (hradii : WindowRadii (certifiedWindowProgram model B hB J) J)
    (hbudget : ∀ i < J, (rowUnit (windowRowPrecision model i) : ℝ) ≤ η)
    (i : Nat) (hi : i ≤ J) :
    ∃ (num : State net i) (ideal : RealState net i),
      runCertifiedWindow model B hB J i = some num ∧
        idealRun (certifiedWindowProgram model B hB J) i = some ideal ∧
        RecordClose ((J : ℝ) * (windowGain net model.eps model.baseline J : ℝ)^J * η) num ideal := by
  let p := certifiedWindowProgram model B hB J
  have hR (j : Fin L) : 0 ≤ windowRadius model.baseline J j := by
    unfold windowRadius
    split
    · exact mul_nonneg (hbase j) (Nat.cast_nonneg _)
    · exact hbase j
  exact runOnline_trajectory_error_windowGain p model.baseline J first hη heps hmax hbase
    (fun _ _ => hR) (fun _ _ _ => le_rfl) hwidth hkmax hvmax hradii
    (fun k hk => certifiedWindow_position_halfBudget model B hB J k hk) hbudget i hi

end Window

section Checks

private def testBase : ℚ := 3/2
private theorem testBase_gt : 1 < testBase := by norm_num [testBase]

private def noLayers (j : Fin 0) : LayerWeights 2 := Fin.elim0 j

private def feedbackModel : WindowModel noLayers where
  bias j := Fin.elim0 j
  eps := 16
  baseline j := Fin.elim0 j
  a := 1
  k0 := 1
  len := 1
  dmax := 2
  mode
    | 0 => .raw ![1/3, -1/2]
    | _ + 1 => .feedback

-- The same first row has different guards at horizons 1 and 3,
-- while its positional offset is zero.
#guard [certifiedWindow_logBits feedbackModel 1 0, certifiedWindow_logBits feedbackModel 3 0] == [10, 13]
#guard
  (runCertifiedWindow feedbackModel testBase testBase_gt 1 1).map (fun out => out.hidden.map List.ofFn)
    == some (some [1/3, -1/2])

private def feedbackCheck (J : Nat) : Bool :=
  let expected := (certifiedReturn testBase (certifiedWindow_logBits feedbackModel J 1)).map
    fun l => some [1/3 - l, -1/2 - l]
  (runCertifiedWindow feedbackModel testBase testBase_gt J 2).map
      (fun out => out.hidden.map List.ofFn) == expected

#guard feedbackCheck 2 && feedbackCheck 4

private def cacheNet (_ : Fin 1) : LayerWeights 1 where
  headCount := 1
  heads _ := ⟨1, 1, 0, fun _ _ => 1, fun _ _ => -1, 0, 0, 0⟩
  ffnDim := 0
  WO := 0
  W1 := 0
  W2 := 0

private def cacheModel : WindowModel cacheNet where
  bias j := LayerBiases.zero (cacheNet j)
  eps := 16
  baseline _ := 1
  a := 1
  k0 := 1
  len := 1
  dmax := 1
  mode
    | 0 => .raw (fun _ => 1/3)
    | _ + 1 => .feedback

-- The feedback row appends a record while the earlier row keeps
-- both its K/V values and its birth grid.
#guard
  match runCertifiedWindow cacheModel testBase testBase_gt 3 1,
      runCertifiedWindow cacheModel testBase testBase_gt 3 2 with
  | some first, some second =>
    let h : Fin (cacheNet 0).headCount := ⟨0, by decide⟩
    let z : Fin 1 := 0
    let old := first.cache 0 h 0
    let saved := second.cache 0 h 0
    old.key z == saved.key z && old.value z == saved.value z &&
      first.birth 0 h 0 == second.birth 0 h 0 && second.birth 0 h 0 != second.birth 0 h 1
  | _, _ => false

end Checks

#print axioms positionCoefficient_pos
#print axioms position_halfBudget_of_return
#print axioms windowLogBits_le
#print axioms certifiedWindow_log_returns
#print axioms certifiedWindow_logBits_le
#print axioms certifiedWindow_offset_zero
#print axioms numericRun_certifiedWindowProgram
#print axioms runCertifiedWindow_cache_persists
#print axioms certifiedWindow_position_halfBudget
#print axioms runOnline_certifiedPositionWindow_error

end CoconutDecember.PEJ6CertifiedPositionWindow

