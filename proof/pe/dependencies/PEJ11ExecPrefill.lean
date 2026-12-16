import PEJ11RowOffset
import PEGeometricEOSRun
import PEGeometricPrefix

/-! Appendix B.2/B.4 and J.6 (J.12). The geometric prompt and EOS
use the executable log at each row's birth precision. -/
namespace CoconutDecember.PEJ11ExecPrefill

open J5 I4 I10 PEGeometricNumeric PEGeometricPrefix PEGeometricOnline PEJ11RowOffset

variable {p L n : ℕ}

/-- Obtain the offset from the certified search and sum. The theorem
for valid bases supplies the proof that this call returns a value. -/
private def execOffset (B Cpe : ℚ) (a n j : ℕ) (hB : 1 < B) : ℚ :=
  (rowOffset B Cpe (rowPrecision a 2 n (j+1)) (j+1)).get (by
    rw [rowOffset_eq_onlineOffset B Cpe a n j hB]
    rfl)

/-- The unchanged first-head schedule reads this offset at the position
it is about to write. The earlier keys and grids remain in the cache. -/
def execPlan (plan : Plan p L) (B Cpe : ℚ) (n : ℕ) (hB : 1 < B) : Plan p L :=
  { plan with offset := fun j => execOffset B Cpe plan.a n j hB }

private theorem execPlan_eq (plan : Plan p L) (B Cpe : ℚ) (n : ℕ) (hB : 1 < B) :
    execPlan plan B Cpe n hB = withOnlineOffset plan B Cpe n := by
  have hOffset : (fun j => execOffset B Cpe plan.a n j hB) = onlineOffset B Cpe plan.a n := by
    funext j
    unfold execOffset
    rw [Option.get_eq_getD (fallback := (0 : ℚ)), rowOffset_eq_onlineOffset B Cpe plan.a n j hB]
    rfl
  simp only [execPlan, withOnlineOffset, hOffset]

/-- Replay BOS, the prompt digits, and the inclusive EOS read. -/
def execPromptRun (plan : Plan p L) (w : Fin n → Bool) (B Cpe : ℚ) (hB : 1 < B) :=
  promptRun (execPlan plan B Cpe n hB) w

/-- Run the first numerical block at EOS with the same executable offsets. -/
def execEOS (hp : 5 ≤ p) (plan : Plan p L) (w : Fin n → Bool) (B Cpe : ℚ)
    (hB : 1 < B) (l : PECleanup.Layout p) (q0 init : Fin p) (eps K : ℚ) :=
  PEGeometricEOSRun.eosFirstBlock hp (execPlan plan B Cpe n hB) w l q0 init eps K

theorem execPromptRun_eq (plan : Plan p L) (w : Fin n → Bool) (B Cpe : ℚ) (hB : 1 < B) :
    execPromptRun plan w B Cpe hB = promptRun (withOnlineOffset plan B Cpe n) w := by
  rw [execPromptRun, execPlan_eq]

theorem execEOS_eq (hp : 5 ≤ p) (plan : Plan p L) (w : Fin n → Bool) (B Cpe : ℚ)
    (hB : 1 < B) (l : PECleanup.Layout p) (q0 init : Fin p) (eps K : ℚ) :
    execEOS hp plan w B Cpe hB l q0 init eps K = eosOnline hp plan w B Cpe l q0 init eps K := by
  rw [execEOS, execPlan_eq]
  rfl

/-- Every returned entry, including the EOS entry, has the offset and
storage grid of its own birth. The same cache is used by the EOS read. -/
theorem execEOS_cache_birth (hp : 5 ≤ p) (plan : Plan p L) (w : Fin n → Bool)
    (B Cpe : ℚ) (hB : 1 < B) (l : PECleanup.Layout p) (q0 init : Fin p) (eps K : ℚ)
    (j : Fin (n+2)) :
    (execEOS hp plan w B Cpe hB l q0 init eps K).1 j =
      birthKV (execPlan plan B Cpe n hB) n j.val (PEGeometricReference.prompt w j) := by
  rw [execEOS, PEGeometricEOSRun.eosFirstBlock_cache, promptCache_birth]

private theorem offset_error_pos (B Cpe : ℚ) (a n j : ℕ) (hB : 1 < B) (hCpe : 0 < Cpe) :
    |(onlineOffset B Cpe a n j : ℝ) - PEGeometricReference.offset (B : ℝ) j| ≤
      (1 : ℝ) / 2^(a*(n+2)^2) / (2 * (Cpe : ℝ)) := by
  let q := rowPrecision a 2 n (j+1)
  obtain ⟨off, hret, herr⟩ := rowOffset_spec B Cpe q (j+1) hB hCpe
  have hoff : off = onlineOffset B Cpe a n j :=
    Option.some.inj (hret.symm.trans (rowOffset_eq_onlineOffset B Cpe a n j hB))
  simp only [hoff, Nat.add_sub_cancel] at herr
  simp only [PEGeometricReference.offset, neg_mul]
  refine herr.trans ?_
  simp only [peLogTolerance, Rat.cast_div, Rat.cast_mul, Rat.cast_pow, Rat.cast_add,
    Rat.cast_natCast, Rat.cast_ofNat, Rat.cast_one]
  rw [Nat.cast_add, Nat.cast_one, add_assoc, show (1 : ℝ) + 1 = 2 by norm_num]
  let s : ℝ := ((j : ℝ) + 2)^3
  let δ : ℝ := 1 / 2^(a*(n+2)^2)
  have hC : (0 : ℝ) < (Cpe : ℝ) := by exact_mod_cast hCpe
  have hs : 0 < s := by dsimp [s]; positivity
  have h2 : 0 < 2 * (Cpe : ℝ) := by positivity
  have hj : (j : ℝ) ≤ s := by
    dsimp [s]
    have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
    nlinarith [pow_nonneg hj0 3, sq_nonneg (j : ℝ)]
  change (j : ℝ) * ((rowUnit q : ℝ) / ((2 * (Cpe : ℝ)) * s)) ≤ δ / (2 * (Cpe : ℝ))
  rw [← mul_div_assoc]
  apply (div_le_iff₀ (mul_pos h2 hs)).2
  calc (j : ℝ) * (rowUnit q : ℝ) ≤ s * δ :=
      mul_le_mul hj (PEPrefillBound.row_error_unit_le a n j) (by unfold rowUnit; positivity) hs.le
    _ = δ / (2 * (Cpe : ℝ)) * ((2 * (Cpe : ℝ)) * s) := by
      rw [← mul_assoc, div_mul_cancel₀ _ h2.ne', mul_comm]

/-- Transfer the two-lane observation bound to the executable EOS read
for every positive PE budget constant. -/
theorem execPromptRun_observation_error (plan : Plan p L) (w : Fin n → Bool)
    (B Cpe : ℚ) (hB : 1 < B) (hCpe : 0 < Cpe)
    (hr : 0 < plan.r) (hpSq : p = plan.r^2) (hm : 2 ≤ plan.m)
    (hC : 0 < plan.C (n+2)) (hM : 0 < plan.M (n+2) plan.first)
    (hR : 0 ≤ plan.radius (n+2)) :
    let δ : ℝ := 1 / (2:ℝ)^(plan.a*(n+2)^2)
    let τ := (peBudget (rowPrecision plan.a 2 n (n+2)) (plan.C (n+2)) (plan.M (n+2) plan.first) : ℝ)
    let obs := PEGeometricReference.observations (plan.m : ℝ) (B : ℝ) w
    let out := (execPromptRun plan w B Cpe hB).2
    |(out (digitLane plan.hp) : ℝ) - obs.1| ≤ τ + δ + 2*(δ + δ/(2*(Cpe : ℝ))) ∧
    |(out (bosLane plan.hp) : ℝ) - obs.2| ≤ τ + δ + 2*(δ + δ/(2*(Cpe : ℝ))) := by
  dsimp only
  rw [execPromptRun_eq]
  let online := withOnlineOffset plan B Cpe n
  let δ : ℝ := 1 / (2:ℝ)^(plan.a*(n+2)^2)
  have hC_real : (0 : ℝ) < (Cpe : ℝ) := by exact_mod_cast hCpe
  have hkey (j : Fin (n+2)) :
      |(online.offset j.val : ℝ) - PEGeometricReference.offset (B : ℝ) j.val| +
        1 / (2:ℝ)^(birthGrid online n j.val) ≤ δ + δ/(2*(Cpe : ℝ)) := by
    have hpos := offset_error_pos B Cpe plan.a n j.val hB hCpe
    have hgrid := birthGrid_le_prefill_unit online n j.val
    change |(online.offset j.val : ℝ) - PEGeometricReference.offset (B : ℝ) j.val| ≤
      δ / (2*(Cpe : ℝ)) at hpos
    change 1 / (2:ℝ)^(birthGrid online n j.val) ≤ δ at hgrid
    simpa only [add_comm δ] using add_le_add hpos hgrid
  let W := weights plan.hp plan.r
  have hV : (1 : ℝ) ≤ ((W.bounds (plan.radius (n+2))).V : ℝ) := by
    change (1:ℝ) ≤ (affineRadius W.WV W.bV (plan.radius (n+2)) 1 : ℚ)
    exact_mod_cast (show (1:ℚ) ≤ affineRadius W.WV W.bV (plan.radius (n+2)) 1 by
      unfold affineRadius
      linarith only [mul_nonneg (matrixBound_nonneg W.WV) hR, biasBound_nonneg W.bV])
  have hNorm (j : Fin (n+2)) : ‖realVector (promptCache online w j).value‖ ≤
      ((weights plan.hp plan.r).bounds (plan.radius (n+2))).V := by
    rw [promptCache_birth]
    exact (birthKV_value_norm_le_one online n j.val _ hm).trans hV
  exact PEGeometricEOSRun.promptRun_observation_error
    online w (B : ℝ) (δ + δ/(2*(Cpe : ℝ))) δ hr hpSq hm hC hM
    (by dsimp [δ]; positivity) hkey (fun j => birthGrid_le_prefill_unit online n j.val) hNorm

/-- The original uniform bound holds with its original range condition. -/
theorem execPromptRun_observation_error_standard (plan : Plan p L) (w : Fin n → Bool)
    (B Cpe : ℚ) (hB : 1 < B) (hCpe : 1 ≤ Cpe)
    (hr : 0 < plan.r) (hpSq : p = plan.r^2) (hm : 2 ≤ plan.m)
    (hC : 0 < plan.C (n+2)) (hM : 0 < plan.M (n+2) plan.first)
    (hR : 0 ≤ plan.radius (n+2)) :
    let δ : ℝ := 1 / (2:ℝ)^(plan.a*(n+2)^2)
    let τ := (peBudget (rowPrecision plan.a 2 n (n+2)) (plan.C (n+2)) (plan.M (n+2) plan.first) : ℝ)
    let obs := PEGeometricReference.observations (plan.m : ℝ) (B : ℝ) w
    let out := (execPromptRun plan w B Cpe hB).2
    |(out (digitLane plan.hp) : ℝ) - obs.1| ≤ τ + 5*δ ∧
    |(out (bosLane plan.hp) : ℝ) - obs.2| ≤ τ + 5*δ := by
  dsimp only
  rw [execPromptRun_eq]
  exact onlinePrompt_observation_error plan w B Cpe hB hCpe hr hpSq hm hC hM hR

private def testPlan : Plan 9 1 where
  hp := by decide
  r := 3
  m := 3
  a := 0
  dmax := 18
  C := fun _ => 1
  M := fun _ _ => 1
  first := 0
  radius := fun _ => 3
  offset := fun _ => 0

private def testLayout : PECleanup.Layout 9 where
  carrier := 5
  leftStack := 6
  rightStack := 7
  accept := 4
  run := 3
  controls := {8}
  accepting := {8}
  accepting_sub := fun _ h => h

private def emptyRead :=
  execPromptRun testPlan (Fin.elim0 : Fin 0 → Bool) 2 1 (by norm_num)

private def oneRead :=
  execPromptRun { testPlan with a := 1 } (![true] : Fin 1 → Bool) 2 (1/2) (by norm_num)

private def emptyEOS :=
  execEOS (by decide) testPlan (Fin.elim0 : Fin 0 → Bool)
    2 1 (by norm_num) testLayout 8 8 1 2

-- BOS is at offset zero. The empty EOS has its own key and observes BOS.
#guard (emptyRead.1 0).key 0 == 0
#guard (emptyRead.1 1).key 0 < 0
#guard emptyRead.2 0 == 0 && emptyRead.2 1 > 0
-- The one-digit prompt uses different precisions for the digit and EOS.
#guard oneRead.2 0 > 0 && oneRead.2 1 > 0
#guard (oneRead.1 2).key 0 < (oneRead.1 1).key 0
#guard (emptyEOS.1 1).key 0 == (emptyRead.1 1).key 0
#guard emptyEOS.2 8 ==
  (eosOnline (by decide) testPlan (Fin.elim0 : Fin 0 → Bool) 2 1 testLayout 8 8 1 2).2 8

#print axioms execPromptRun_eq
#print axioms execEOS_eq
#print axioms execEOS_cache_birth
#print axioms execPromptRun_observation_error
#print axioms execPromptRun_observation_error_standard

end CoconutDecember.PEJ11ExecPrefill
