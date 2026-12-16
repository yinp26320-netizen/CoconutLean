import PEGeometricPrefix
import PEGeometricHeadError
import PEGeometricLoadQ

/-! The executed EOS cache and two-lane head output feed the numerical
first block. Its reference observations are those of the same prompt. -/
namespace CoconutDecember.PEGeometricEOSRun
open I4 I10 J5 PEGeometricNumeric PEGeometricPrefix
open PEGeometricHeadError PEGeometricLoadQ
open scoped BigOperators
variable {p L n : ℕ}

theorem last_is_eos (w : Fin n → Bool) :
    PEGeometricReference.prompt w (Fin.last (n+1)) = .eos := by
  unfold PEGeometricReference.prompt
  rw [show Fin.last (n+1) = (Fin.last n).succ from Fin.ext rfl,
    Fin.cases_succ, Fin.lastCases_last]

/-- The actual numerical first block at EOS, with the stored inclusive
cache returned to the caller for the next position. -/
def eosFirstBlock (hp : 5 ≤ p) (plan : Plan p L) (w : Fin n → Bool)
    (l : PECleanup.Layout p) (q0 init : Fin p) (eps K : ℚ) :
    (Fin (n+2) → KV p p) × (Fin (p+p) → ℚ) :=
  let head := promptRun plan w
  let x := shifted (rawEmbedding plan.hp plan.m .eos) (plan.offset (n+1))
  (head.1, readBlockFromHeadQ hp plan.a 2 n (n+2) plan.dmax plan.C plan.M plan.first
    eps K plan.m (initTagQ l q0 init) (unitQ l.rightStack)
    x (head.2 (digitLane plan.hp)) (head.2 (bosLane plan.hp)))

theorem eosFirstBlock_cache (hp : 5 ≤ p) (plan : Plan p L) (w : Fin n → Bool)
    (l : PECleanup.Layout p) (q0 init : Fin p) (eps K : ℚ) :
    (eosFirstBlock hp plan w l q0 init eps K).1 = promptCache plan w :=
  promptRun_cache plan w

noncomputable section

/-- Compare the two actual rational reads at EOS with the B.14
observations. The keys compare to geometric logits at each birth;
the two value errors come from their own storage grids. -/
theorem promptRun_observation_error (plan : Plan p L) (w : Fin n → Bool)
    (B Ekey Eval : ℝ) (hr : 0 < plan.r) (hpSq : p = plan.r^2)
    (hm : 2 ≤ plan.m) (hC : 0 < plan.C (n+2)) (hM : 0 < plan.M (n+2) plan.first)
    (hk : 0 ≤ Ekey)
    (hkey : ∀ j : Fin (n+2), |(plan.offset j.val : ℝ) - PEGeometricReference.offset B j.val| +
        (1:ℝ) / (2:ℝ)^(birthGrid plan n j.val) ≤ Ekey)
    (hval : ∀ j : Fin (n+2), (1:ℝ) / (2:ℝ)^(birthGrid plan n j.val) ≤ Eval)
    (hNorm : ∀ j, ‖realVector (promptCache plan w j).value‖ ≤
      ((weights plan.hp plan.r).bounds (plan.radius (n+2))).V) :
    let τ := (peBudget (rowPrecision plan.a 2 n (n+2)) (plan.C (n+2)) (plan.M (n+2) plan.first) : ℝ)
    let obs := PEGeometricReference.observations (plan.m : ℝ) B w
    let out := (promptRun plan w).2
    |(out (digitLane plan.hp) : ℝ) - obs.1| ≤ τ + Eval + 2*Ekey ∧
    |(out (bosLane plan.hp) : ℝ) - obs.2| ≤ τ + Eval + 2*Ekey := by
  let t : Fin (n+2) → ℝ := fun j => PEGeometricReference.offset B j.val
  let ref : Fin (n+2) → ℝ × ℝ := fun j =>
    PEBirthRange.idealValues (plan.m : ℝ) (PEGeometricReference.prompt w j)
  let past := rawCache plan n (n+1) (fun j => PEGeometricReference.prompt w j.castSucc)
  let x := rawEmbedding plan.hp plan.m (PEGeometricReference.prompt w (Fin.last (n+1)))
  let res := firstHead plan.hp plan.r (plan.radius (n+2)) x (plan.offset (n+1)) plan.a
    n plan.dmax plan.C plan.M plan.first past
  let τ : ℝ := (peBudget (rowPrecision plan.a 2 n (n+2)) (plan.C (n+2)) (plan.M (n+2) plan.first) : ℝ)
  have hcache : res.1 = promptCache plan w := promptRun_cache plan w
  have hkeys (j : Fin (n+2)) : |((res.1 j).key (digitLane plan.hp) : ℝ) - t j| ≤ Ekey := by
    rw [hcache, promptCache_birth]
    exact (birthKV_key_lane_error plan n j.val _ B _ le_rfl).le.trans
      (by simpa only [add_comm] using hkey j)
  have hgood (j : Fin (n+2)) : PEBirthRange.Good (ref j) :=
    PEBirthRange.ideal_good (by exact_mod_cast hm) _
  have hnorm : ∀ j, ‖realVector (res.1 j).value‖ ≤
      ((weights plan.hp plan.r).bounds (plan.radius (n+2))).V := by
    simpa only [hcache] using hNorm
  have hvN (j : Fin (n+2)) : |((res.1 j).value (digitLane plan.hp) : ℝ) - (ref j).1| ≤ Eval := by
    rw [hcache, promptCache_birth]
    exact (birthKV_value_error plan n j.val _).1.le.trans (hval j)
  have hvB (j : Fin (n+2)) : |((res.1 j).value (bosLane plan.hp) : ℝ) - (ref j).2| ≤ Eval := by
    rw [hcache, promptCache_birth]
    exact (birthKV_value_error plan n j.val _).2.le.trans (hval j)
  have hrN (j : Fin (n+2)) : |(ref j).1| ≤ 1 := by
    rw [abs_of_nonneg (hgood j).1]
    linarith [(hgood j).2.1, (hgood j).2.2]
  have hrB (j : Fin (n+2)) : |(ref j).2| ≤ 1 := by
    rw [abs_of_nonneg (hgood j).2.1]
    linarith [(hgood j).1, (hgood j).2.2]
  exact ⟨
    firstHead_lane_error plan.hp plan.r hr hpSq (plan.radius (n+2)) x (plan.offset (n+1))
      plan.a n plan.dmax plan.C plan.M plan.first past t (fun j => (ref j).1)
      (digitLane plan.hp) Ekey Eval hC hM hk hrN hnorm hkeys hvN,
    firstHead_lane_error plan.hp plan.r hr hpSq (plan.radius (n+2)) x (plan.offset (n+1))
      plan.a n plan.dmax plan.C plan.M plan.first past t (fun j => (ref j).2)
      (bosLane plan.hp) Ekey Eval hC hM hk hrB hnorm hkeys hvB⟩

#print axioms eosFirstBlock_cache
#print axioms last_is_eos
#print axioms promptRun_observation_error
end
end CoconutDecember.PEGeometricEOSRun
