import PEB4IteratedFeedback
import PERunFromEOS

/-! Section 2.2 and Appendix K of the 139-page manuscript.
A host can advance the certified recognizer by any number of checks,
keeping the current row and cache between calls. -/
namespace CoconutDecember.PEB4UnboundedDriver

open PECleanup I10 PEObservation PEGeometricNumeric
open PERunInductionStep PERunEOSBase PERunFromEOS PERunTrajectory PERunCachedWrite
open PERunWeighted
open PEB4IteratedFeedback

variable {p L m s n : ℕ} {l : Layout p} {init : Fin p}
  {w : PETargetEOS.Wiring l m s}

/-- The current observation time, full hidden vector and inclusive KV. -/
structure DriverState (p n : ℕ) where
  time : ℕ
  row : Row p (n+2+time)

inductive Progress (p n : ℕ) where
  | running (state : DriverState p n)
  | accepted (state : DriverState p n)

/-- A canonical state for statements about a run started at EOS. -/
def stateAt (model : RowModel w init L) (q : Fin p) (input : Fin n → Bool)
    (compat : EOSCompatible model q) (t : ℕ) : DriverState p n :=
  ⟨t, execFromEOS model q input compat t⟩

/-- Load the actual EOS row once. -/
def start (model : RowModel w init L) (q : Fin p) (input : Fin n → Bool)
    (compat : EOSCompatible model q) : Progress p n :=
  .running (stateAt model q input compat 0)

/-- Check the stored acceptance value before requesting another row. -/
def step (model : RowModel w init L) {q : Fin p} (compat : EOSCompatible model q)
    (high : ℚ) (state : DriverState p n) : Progress p n :=
  if high ≤ readout l state.row.1 then .accepted state
  else .running ⟨state.time+1, execNext model compat n state.row⟩

/-- Give the driver at most `checks` observations. On exhaustion,
the running state contains the next unobserved row. -/
def runFor (model : RowModel w init L) {q : Fin p} (compat : EOSCompatible model q)
    (high : ℚ) : ℕ → Progress p n → Progress p n
  | 0, progress => progress
  | _+1, .accepted state => .accepted state
  | k+1, .running state => runFor model compat high k (step model compat high state)

private theorem runFor_accepted_state (model : RowModel w init L) {q : Fin p}
    (compat : EOSCompatible model q) (high : ℚ) (k : ℕ) (state : DriverState p n) :
    runFor model compat high k (.accepted state) = .accepted state := by
  cases k <;> rfl

/-- Resume with the returned state. The result equals one continuous
run with the sum of the two check budgets. -/
theorem runFor_add (model : RowModel w init L) {q : Fin p} (compat : EOSCompatible model q)
    (high : ℚ) (a b : ℕ) (progress : Progress p n) :
    runFor model compat high (a+b) progress =
      runFor model compat high b (runFor model compat high a progress) := by
  induction a generalizing progress with
  | zero => rw [Nat.zero_add, runFor]
  | succ k ih =>
    cases progress with
    | accepted state => simp only [runFor_accepted_state]
    | running state =>
      rw [Nat.succ_add]
      exact ih (step model compat high state)

private theorem step_hit (model : RowModel w init L) (q : Fin p) (input : Fin n → Bool)
    (compat : EOSCompatible model q) (high : ℚ) (t : ℕ)
    (hit : high ≤ readout l (execFromEOS model q input compat t).1) :
    step model compat high (stateAt model q input compat t) =
      .accepted (stateAt model q input compat t) := by
  exact if_pos hit

private theorem step_miss (model : RowModel w init L) (q : Fin p) (input : Fin n → Bool)
    (compat : EOSCompatible model q) (high : ℚ) (t : ℕ)
    (miss : readout l (execFromEOS model q input compat t).1 < high) :
    step model compat high (stateAt model q input compat t) =
      .running (stateAt model q input compat (t+1)) := by
  have h : ¬ high ≤ readout l (stateAt model q input compat t).row.1 := not_le_of_gt miss
  rw [step, if_neg h]
  simp only [stateAt, execFromEOS_succ]

/-- Every miss advances by one actual write. This preserves old KV,
writes zero V and projects the new entry on the current row grid. -/
theorem step_birth (model : RowModel w init L) (tbl : PERunStep.TransitionTable w)
    (q : {q : Fin p // q ∈ l.controls}) (compat : EOSCompatible model q.val)
    (hm : 2 ≤ m) (input : Fin n → Bool) (cert : Certified model tbl q hm input)
    (high : ℚ) (t : ℕ) (miss : readout l (execFromEOS model q.val input compat t).1 < high) :
    let prev := stateAt model q.val input compat t
    let next := stateAt model q.val input compat (t+1)
    let a := model.plan
    let i := n+2+t
    step model compat high prev = .running next ∧
      HeadBirth a.hp prev.row.2 next.row.2 ∧
      next.row.2 (Fin.last i) =
        roundKV (PEOnlineCleanup.rowGrid a.a 2 n (i+1) a.dmax a.C a.M)
          (projectKV (weights a.hp a.r) (shifted prev.row.1 (nextOffset model compat n i))) :=
  ⟨step_miss model q.val input compat high t miss,
    (execFromEOS_invariants model tbl q compat hm input cert t).2.2.2.1,
    execFromEOS_grid model q.val input compat t⟩

private theorem runFor_no_hit (model : RowModel w init L) (q : Fin p) (input : Fin n → Bool)
    (compat : EOSCompatible model q) (high : ℚ) (k t : ℕ)
    (miss : ∀ j, t ≤ j → j < t+k → readout l (execFromEOS model q input compat j).1 < high) :
    runFor model compat high k (.running (stateAt model q input compat t)) =
      .running (stateAt model q input compat (t+k)) := by
  induction k generalizing t with
  | zero => rfl
  | succ k ih =>
    rw [runFor, step_miss model q input compat high t (miss t le_rfl (by omega))]
    rw [ih (t+1) (fun j hj hmax => miss j (by omega) (by omega))]
    rw [show t+1+k = t+(k+1) by omega]

private theorem runFor_hits (model : RowModel w init L) (q : Fin p) (input : Fin n → Bool)
    (compat : EOSCompatible model q) (high : ℚ) (k t hit : ℕ)
    (lo : t ≤ hit) (hi : hit < t+k)
    (accept : high ≤ readout l (execFromEOS model q input compat hit).1)
    (miss : ∀ j, t ≤ j → j < hit → readout l (execFromEOS model q input compat j).1 < high) :
    runFor model compat high k (.running (stateAt model q input compat t)) =
      .accepted (stateAt model q input compat hit) := by
  induction k generalizing t with
  | zero => omega
  | succ k ih =>
    by_cases ht : t = hit
    · subst hit
      rw [runFor, step_hit model q input compat high t accept, runFor_accepted_state]
    · rw [runFor, step_miss model q input compat high t (miss t le_rfl (by omega))]
      exact ih (t+1) (by omega) (by omega) (fun j hj hj' => miss j (by omega) hj')

/-- The bounded observation result agrees with the earlier deadline
evaluator. On a miss the driver additionally supplies the full
resume state, at the next unobserved time. -/
theorem runPrefix_eq (model : RowModel w init L) (q : Fin p) (input : Fin n → Bool)
    (compat : EOSCompatible model q) (high : ℚ) (H : ℕ) :
    runFor model compat high (H+1) (start model q input compat) =
      match execFirstAccepted model q input compat H high with
      | some t => .accepted (stateAt model q input compat t)
      | none => .running (stateAt model q input compat (H+1)) := by
  split
  · rename_i t h
    obtain ⟨ht, hhit, hmiss⟩ := (execFirstAccepted_some model q input compat H high t).1 h
    exact runFor_hits model q input compat high (H+1) 0 t (Nat.zero_le _)
      (by omega) hhit (fun j _ hj => lt_of_not_ge (hmiss j hj))
  · rename_i h
    have hmiss := (execFirstAccepted_none model q input compat H high).1 h
    simpa only [start, Nat.zero_add] using runFor_no_hit model q input compat high (H+1) 0
      (fun j _ hj => hmiss j (by omega))

/-- The driver stops with the actual row at the first accepting
reference time, including EOS when the initial control accepts. -/
theorem driver_first_accept (model : RowModel w init L)
    (tbl : PERunStep.TransitionTable w) (q : {q : Fin p // q ∈ l.controls})
    (compat : EOSCompatible model q.val) (hm : 2 ≤ m) (input : Fin n → Bool)
    (cert : Certified model tbl q hm input) (H : ℕ) (high : ℚ)
    (hpos : 0 < high) (hmax : high ≤ 1/4) (t : ℕ) :
    let cfg := fun j => referenceAt tbl q [] (PERunStack.inputStack hm input) j
    runFor model compat high (H+1) (start model q.val input compat) =
      .accepted (stateAt model q.val input compat t) ↔
      t ≤ H ∧ (cfg t).1.val ∈ l.accepting ∧ ∀ j < t, (cfg j).1.val ∉ l.accepting := by
  dsimp only
  have hcontrol := execFirstAccepted_control model tbl q compat hm input cert H high hpos hmax t
  dsimp only at hcontrol
  rw [runPrefix_eq, ← hcontrol]
  cases h : execFirstAccepted model q.val input compat H high with
  | none => simp
  | some j =>
    change Progress.accepted (stateAt model q.val input compat j) =
      .accepted (stateAt model q.val input compat t) ↔ some j = some t
    constructor
    · intro hs
      exact congrArg some (congrArg DriverState.time (Progress.accepted.inj hs))
    · intro hs
      cases hs
      rfl

/-- One coefficient works for every input. A finite driver call can
accept exactly the inputs with a reference accepting time. In the
absence of such a time, each prefix can be resumed at its next row and
every observed value stays on the low side. -/
theorem unbounded_recognizes (model : RowModel w init L) (hv : model.Valid)
    (tbl : PERunStep.TransitionTable w) (q : {q : Fin p // q ∈ l.controls})
    (compat : EOSCompatible model q.val) (hm : 2 ≤ m) :
    ∃ a₀, ∀ a, a₀ ≤ a → ∀ n (input : Fin n → Bool) (low high : ℚ),
      0 ≤ low → low < high → high ≤ 1/4 →
      let mdl := model.withPrecision a
      let hc : EOSCompatible mdl q.val :=
        ⟨compat.base, compat.gain, compat.alphabet, compat.position, compat.tag, compat.stack⟩
      let cfg := fun t => referenceAt tbl q [] (PERunStack.inputStack hm input) t
      ((∃ k state, runFor mdl hc high k (start mdl q.val input hc) = .accepted state) ↔
        ∃ t, (cfg t).1.val ∈ l.accepting) ∧
      ((∀ t, (cfg t).1.val ∉ l.accepting) →
        ∀ k, runFor mdl hc high k (start mdl q.val input hc) =
          .running (stateAt mdl q.val input hc k) ∧
          readout l (stateAt mdl q.val input hc k).row.1 ≤ low) := by
  obtain ⟨a₀,hcert⟩ := certified_from_eos model hv tbl q compat hm
  refine ⟨a₀, ?_⟩
  intro a ha n input low high hlo hgap hhi
  let mdl := model.withPrecision a
  let hc : EOSCompatible mdl q.val :=
    ⟨compat.base, compat.gain, compat.alphabet, compat.position, compat.tag, compat.stack⟩
  let cert := hcert a ha n input
  have hp := hlo.trans_lt hgap
  constructor
  · constructor
    · rintro ⟨k,state,hr⟩
      cases k with
      | zero => cases hr
      | succ H =>
        rw [runPrefix_eq] at hr
        split at hr
        · rename_i t h
          exact ⟨t, ((execFirstAccepted_control mdl tbl q hc hm input cert H high hp hhi t).1 h).2.1⟩
        · cases hr
    · intro hex
      let t := Nat.find hex
      have hhit := Nat.find_spec hex
      have hmiss (j : ℕ) (hj : j < t) := Nat.find_min hex hj
      exact ⟨t+1, stateAt mdl q.val input hc t,
        (driver_first_accept mdl tbl q hc hm input cert t high hp hhi t).2
          ⟨le_rfl,hhit,hmiss⟩⟩
  · intro hnever
    have low_at (t : ℕ) : readout l (stateAt mdl q.val input hc t).row.1 ≤ low := by
      have h := (cert.accept t low high hlo hgap hhi).2 (fun j _ => hnever j) t le_rfl
      simpa only [feedbackRows_at, stateAt, execFromEOS_eq] using h
    intro k
    refine ⟨?_, low_at k⟩
    simpa only [start, Nat.zero_add] using runFor_no_hit mdl q.val input hc high k 0
      (fun j _ _ => (low_at j).trans_lt hgap)

-- At zero checks the EOS state is available for resumption.
example (model : RowModel w init L) (q : Fin p) (input : Fin n → Bool)
    (compat : EOSCompatible model q) (high : ℚ) :
    runFor model compat high 0 (start model q input compat) =
      .running (stateAt model q input compat 0) := rfl

-- A single check can accept at the EOS row itself.
example (model : RowModel w init L) (q : Fin p) (input : Fin n → Bool)
    (compat : EOSCompatible model q) (high : ℚ)
    (hit : high ≤ readout l (execFromEOS model q input compat 0).1) :
    runFor model compat high 1 (start model q input compat) =
      .accepted (stateAt model q input compat 0) := by
  rw [start, runFor, step_hit model q input compat high 0 hit]
  rfl

#print axioms runFor_add
#print axioms step_birth
#print axioms runPrefix_eq
#print axioms driver_first_accept
#print axioms unbounded_recognizes

end CoconutDecember.PEB4UnboundedDriver
