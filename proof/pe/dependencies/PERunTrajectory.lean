import PERunInductionStep
import PEObservation
import PERunUniformSchedule

/-! Appendix K.2 on the actual geometric PE feedback path. The stored
feedback and every birth record are outputs of the rational evaluator. -/
namespace CoconutDecember.PERunTrajectory

open scoped BigOperators
open A7 PECleanup I10 PEObservation
open PERunStep PERunStack PERunWeighted PERunInductionStep

variable {p L m s : ℕ} {l : Layout p} {init : Fin p}
  {w : PETargetEOS.Wiring l m s}

/-- At time zero the input is the completed handoff and its inclusive
cache. Each successive transition writes one new row and appends only
that row's own birth record. -/
def trajectory (model : RowModel w init L) (n I : ℕ)
    (x : Fin (p+p) → ℚ) (past : Fin I → KV p p) :
    (t : ℕ) → (Fin (p+p) → ℚ) × (Fin (I+t) → KV p p)
  | 0 => (x,past)
  | t+1 =>
    let previous := trajectory model n I x past t
    (model.write n previous.1 previous.2, (model.head n previous.1 previous.2).1)

/-- A bound on the full prefix of weighted numerical charges suffices
to maintain carrier, cleanup, exact control, valid cache and decoding
invariants for every actual feedback row. -/
theorem trajectory_runs (model : RowModel w init L) (hv : model.Valid)
    (hprecision : model.Precise) (tbl : TransitionTable w)
    (q : {q : Fin p // q ∈ l.controls}) (left right : Stack m)
    (n I : ℕ) (x : Fin (p+p) → ℚ) (past : Fin I → KV p p)
    (hs : Stored model n I q.val x) (hcache : PERunCachedWrite.Valid model.plan.hp past)
    (hlength : left.length ≤ n+2) (hrlength : right.length ≤ n+2)
    (initial : ℝ) (charge : ℕ → ℝ)
    (hinit : maxError left right (ratio l x l.leftStack) (ratio l x l.rightStack) ≤ initial)
    (hcharge : ∀ t, (PETargetDetect.stackBase m : ℝ)^(n+2*t+4) *
      (8*model.eta n (I+t+1)) ≤ charge t)
    (hbudget : ∀ t, initial + ∑ j ∈ Finset.range t, charge j ≤ stackRadius m) :
    ∀ t, let config := referenceAt tbl q left right t
      let data := trajectory model n I x past t
      Stored model n (I+t) config.1.val data.1 ∧
        PERunCachedWrite.Valid model.plan.hp data.2 ∧
        maxError config.2.1 config.2.2 (ratio l data.1 l.leftStack) (ratio l data.1 l.rightStack)
          ≤ initial + ∑ j ∈ Finset.range t, charge j := by
  intro t
  induction t with
  | zero => simpa only [referenceAt, trajectory, Finset.sum_range_zero, add_zero] using
      And.intro hs (And.intro hcache hinit)
  | succ t ih =>
    let config := referenceAt tbl q left right t
    let data := trajectory model n I x past t
    have hstate : Stored model n (I+t) config.1.val data.1 := ih.1
    have hvalid : PERunCachedWrite.Valid model.plan.hp data.2 := ih.2.1
    have herr : maxError config.2.1 config.2.2 (ratio l data.1 l.leftStack)
        (ratio l data.1 l.rightStack) ≤ initial + ∑ j ∈ Finset.range t, charge j := ih.2.2
    obtain ⟨hnearL, hnearR⟩ := ratios_le_of_maxError_le config.2.1 config.2.2 _ _
      (stackRadius m) (herr.trans (hbudget t))
    have hstep := run_step model hv hprecision tbl config.1 config.2.1 config.2.2 n
      data.1 data.2 hstate hvalid hnearL hnearR
    refine ⟨hstep.stored, hstep.current.valid, ?_⟩
    let next := tbl.step config.1 config.2.1 config.2.2
    let z := model.write n data.1 data.2
    change maxError next.2.1 next.2.2 (ratio l z l.leftStack) (ratio l z l.rightStack) ≤ _
    have hB : (1 : ℝ) ≤ PETargetDetect.stackBase m := by
      unfold PETargetDetect.stackBase
      have hm : 0 ≤ (m : ℝ) := Nat.cast_nonneg _
      linarith
    have hlengths := reference_lengths_le tbl q left right (n+2) hlength hrlength t
    change config.2.1.length ≤ n+2+2*t ∧ config.2.2.length ≤ n+2+2*t at hlengths
    have hwt : max config.2.1.length config.2.2.length + 2 ≤ n+2*t+4 := by omega
    have hη : 0 ≤ 8*model.eta n (I+t+1) := hstep.etaNonneg
    have hcap := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hB hwt) hη
    rw [Finset.sum_range_succ, ← add_assoc]
    exact hstep.weighted.trans (add_le_add herr (hcap.trans (hcharge t)))

/-- One precision coefficient per valid row model suffices for every
prompt length and every later transition, from a stored EOS invariant
with half the decoding radius available for subsequent charges. -/
theorem uniform_trajectory (model : RowModel w init L) (hv : model.Valid)
    (tbl : TransitionTable w) :
    ∃ a₀ : ℕ, ∀ a : ℕ, a₀ ≤ a →
      ∀ (n : ℕ) (q : {q : Fin p // q ∈ l.controls}) (left right : Stack m)
        (x : Fin (p+p) → ℚ) (past : Fin (n+2) → KV p p),
        let tuned := model.withPrecision a
        Stored tuned n (n+2) q.val x → PERunCachedWrite.Valid tuned.plan.hp past →
        left.length ≤ n+2 → right.length ≤ n+2 →
        maxError left right (ratio l x l.leftStack) (ratio l x l.rightStack) ≤ stackRadius m / 2 →
        ∀ t, let config := referenceAt tbl q left right t
          let data := trajectory tuned n (n+2) x past t
          Stored tuned n (n+2+t) config.1.val data.1 ∧
            PERunCachedWrite.Valid tuned.plan.hp data.2 ∧
            maxError config.2.1 config.2.2 (ratio l data.1 l.leftStack) (ratio l data.1 l.rightStack)
              ≤ stackRadius m := by
  let half := stackRadius m / 2
  obtain ⟨a₀, hfloor⟩ := PERunUniformSchedule.run_uniform_schedule model hv half
    (half_pos (stackRadius_pos m))
  refine ⟨a₀, ?_⟩
  intro a ha n q left right x past tuned hs hcache hl hr hinit t
  obtain ⟨hp, hsum⟩ := hfloor a ha
  let charge := PERunUniformSchedule.weightedCharge tuned n (n+2)
  have hbudget (j : ℕ) : half + ∑ k ∈ Finset.range j, charge k ≤ stackRadius m := by
    have hhalf : (∑ k ∈ Finset.range j, charge k) ≤ half := hsum n (n+2) j le_rfl
    dsimp only [half] at *
    linarith only [hhalf]
  obtain ⟨hstored, hvalid, hweighted⟩ := trajectory_runs tuned
    (RowModel.withPrecision_valid model hv a) hp tbl q left right n (n+2) x past
    hs hcache hl hr half charge hinit (fun _ => le_rfl) hbudget t
  exact ⟨hstored, hvalid, hweighted.trans (hbudget t)⟩

/-- For each step, the trace appends the new zero-value birth while
leaving the entire previous inclusive cache frozen. -/
theorem trajectory_birth (model : RowModel w init L) (n I t : ℕ)
    (x : Fin (p+p) → ℚ) (past : Fin I → KV p p)
    (hzero : PERunCachedWrite.SourceZero (trajectory model n I x past t).1)
    (hvalid : PERunCachedWrite.Valid model.plan.hp (trajectory model n I x past t).2) :
    PERunCachedWrite.HeadBirth model.plan.hp (trajectory model n I x past t).2
      (trajectory model n I x past (t+1)).2 := by
  exact PERunCachedWrite.nextHead_birth model.plan n model.basePE model.positionConstant
    _ _ hzero hvalid

/-- Every prompt record in the handoff cache survives through every
finite prefix, with its entire key and value at the original index. -/
theorem trajectory_keeps_handoff_cached (model : RowModel w init L) (n I : ℕ)
    (x : Fin (p+p) → ℚ) (past : Fin I → KV p p)
    (hzero : ∀ t, PERunCachedWrite.SourceZero (trajectory model n I x past t).1)
    (hvalid : ∀ t, PERunCachedWrite.Valid model.plan.hp (trajectory model n I x past t).2)
    (t : ℕ) (j : Fin I) :
    (trajectory model n I x past t).2 (j.castLE (Nat.le_add_right I t)) = past j := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have hb := trajectory_birth model n I t x past (hzero t) (hvalid t)
    have hi : (j.castLE (Nat.le_add_right I t)).castSucc =
        j.castLE (Nat.le_add_right I (t+1)) := by
      ext
      rfl
    rw [← hi]
    exact (hb.frozen _).trans ih

/-- Read the rational acceptance register directly on the actual trace.
The supplied absolute row function must agree only on the feedback
window, starting at the EOS handoff. The window includes deadline zero. -/
theorem trajectory_deadline (model : RowModel w init L) (tbl : TransitionTable w)
    (q : {q : Fin p // q ∈ l.controls}) (left right : Stack m)
    (n H : ℕ) (x : Fin (p+p) → ℚ) (past : Fin (n+2) → KV p p)
    (rows : ℕ → Fin (p+p) → ℚ) (low high : ℚ) (hlo : 0 ≤ low) (hgap : low < high)
    (hhigh : high ≤ 1/4)
    (hrows : ∀ t ≤ H, rows (n+2+t) = (trajectory model n (n+2) x past t).1)
    (hrun : ∀ t ≤ H, Stored model n (n+2+t) (referenceAt tbl q left right t).1.val
      (trajectory model n (n+2) x past t).1) :
    (acceptsThrough l rows n H high = true ↔
      ∃ t ≤ H, (referenceAt tbl q left right t).1.val ∈ l.accepting) ∧
      ((∀ t ≤ H, (referenceAt tbl q left right t).1.val ∉ l.accepting) →
        ∀ t ≤ H, readout l (rows (n+2+t)) ≤ low) := by
  refine deadline_gap l rows n H low high (fun t => (referenceAt tbl q left right t).1.val)
    hlo hgap ?_ ?_
  · intro t ht
    rw [hrows t ht]
    have hcarrier := (hrun t ht).carrier
    change (1/4 : ℝ) ≤ ((trajectory model n (n+2) x past t).1 (Fin.castAdd p l.carrier) : ℝ)
      at hcarrier
    have hcarrierQ : ((1/4 : ℚ) : ℝ) ≤
        ((trajectory model n (n+2) x past t).1 (Fin.castAdd p l.carrier) : ℝ) := by
      norm_num at hcarrier ⊢
      exact hcarrier
    exact hhigh.trans (Rat.cast_le.mp hcarrierQ)
  · intro t ht
    rw [hrows t ht]
    let data := (trajectory model n (n+2) x past t).1
    have ha := (hrun t ht).fields.accept
    change (data (Fin.castAdd p l.accept) : ℝ) =
      if (referenceAt tbl q left right t).1.val ∈ l.accepting then
        (data (Fin.castAdd p l.carrier) : ℝ) else 0 at ha
    by_cases haccept : (referenceAt tbl q left right t).1.val ∈ l.accepting
    · simp only [haccept, if_true] at ha ⊢
      exact_mod_cast ha
    · simp only [haccept, if_false] at ha ⊢
      exact_mod_cast ha

#print axioms trajectory_runs
#print axioms uniform_trajectory
#print axioms trajectory_birth
#print axioms trajectory_keeps_handoff_cached
#print axioms trajectory_deadline

end CoconutDecember.PERunTrajectory
