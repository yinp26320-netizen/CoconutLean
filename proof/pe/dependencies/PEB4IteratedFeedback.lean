import PEB4FirstFeedback
import PERunFromEOS

/-! B.4 and Appendix K of the 139-page manuscript. Resume from the first
generated hidden vector and cache, evaluating each later position at
its own certified precision. -/
namespace CoconutDecember.PEB4IteratedFeedback

open PECleanup J5 I10 PEGeometricNumeric
open PERunInductionStep PERunEOSBase PERunFromEOS PERunFeedback
open PERunCachedWrite PERunTrajectory PERunTailStability PERunWeighted PEObservation

variable {p L m s n : ℕ} {l : Layout p} {init : Fin p}
  {w : PETargetEOS.Wiring l m s}

abbrev Row (p i : ℕ) := (Fin (p+p) → ℚ) × (Fin i → KV p p)

private theorem base_gt_one (model : RowModel w init L) {q : Fin p}
    (compat : EOSCompatible model q) : 1 < model.basePE := by
  rw [compat.base]
  unfold PETargetDetect.stackBase
  linarith [Nat.cast_nonneg (α := ℚ) m]

/-- The common offset for the row at one-based position `i+1`. -/
def nextOffset (model : RowModel w init L) {q : Fin p} (compat : EOSCompatible model q)
    (n i : ℕ) : ℚ :=
  let a := model.plan.a
  let B := model.basePE
  let C := model.positionConstant
  (PEJ11RowOffset.rowOffset B C (rowPrecision a 2 n (i+1)) (i+1)).get (by
    rw [PEJ11RowOffset.rowOffset_eq_onlineOffset B C a n i (base_gt_one model compat)]
    rfl)

private theorem nextOffset_eq (model : RowModel w init L) {q : Fin p}
    (compat : EOSCompatible model q) (n i : ℕ) :
    nextOffset model compat n i =
      PEGeometricOnline.onlineOffset model.basePE model.positionConstant model.plan.a n i := by
  unfold nextOffset
  dsimp only
  rw [Option.get_eq_getD (fallback := (0 : ℚ)),
    PEJ11RowOffset.rowOffset_eq_onlineOffset _ _ _ _ i (base_gt_one model compat)]
  rfl

/-- Consume the complete previous hidden vector and frozen cache. The
same inclusive head supplies both reads and the appended cache. -/
def execNext (model : RowModel w init L) {q : Fin p} (compat : EOSCompatible model q)
    (n : ℕ) {i : ℕ} (row : Row p i) : Row p (i+1) :=
  let a := model.plan
  let c := nextOffset model compat n i
  let head := firstHead a.hp a.r (a.radius (i+1)) row.1 c a.a n a.dmax a.C a.M a.first row.2
  let residual := PEGeometricLoadQ.attentionResidualQ model.hp (shifted row.1 c)
    (head.2 (digitLane a.hp)) (head.2 (bosLane a.hp))
  let entrance := rationalCleanupInput model.eps a.a n (i+1) a.dmax (a.C (i+1))
    (a.M (i+1)) model.stages model.last residual
  (runWrite l model.gain model.eps entrance a.a n (i+1) a.dmax a.C a.M model.last, head.1)

private theorem execNext_eq (model : RowModel w init L) {q : Fin p}
    (compat : EOSCompatible model q) (n : ℕ) {i : ℕ} (row : Row p i) :
    execNext model compat n row = (model.write n row.1 row.2, (model.head n row.1 row.2).1) := by
  rw [execNext, nextOffset_eq]
  rfl

private def afterFirst (model : RowModel w init L) {q : Fin p}
    (compat : EOSCompatible model q) (first : PEB4FirstFeedback.Result p n) :
    (k : ℕ) → Row p (n+2+(k+1))
  | 0 => (first.hidden, first.cache)
  | k+1 => execNext model compat n (afterFirst model compat first k)

/-- At time zero return EOS. At positive time use the same first-feedback
result as the starting state of all subsequent generated rows. -/
def execFromEOS (model : RowModel w init L) (q : Fin p) (input : Fin n → Bool)
    (compat : EOSCompatible model q) : (t : ℕ) → Row p (n+2+t)
  | 0 =>
    let eos := PEB4EOSCleanEntry.execHandoff model q input
    (eos.2, eos.1)
  | k+1 => afterFirst model compat (PEB4FirstFeedback.execFirstFeedback model q input compat) k

theorem execFromEOS_eq (model : RowModel w init L) (q : Fin p) (input : Fin n → Bool)
    (compat : EOSCompatible model q) (t : ℕ) :
    execFromEOS model q input compat t = fromEOS model q input t := by
  cases t with
  | zero =>
    rw [execFromEOS, PEB4EOSCleanEntry.execHandoff_eq model q input compat]
    rfl
  | succ k =>
    induction k with
    | zero =>
      rw [execFromEOS, PEB4FirstFeedback.execFirstFeedback_eq]
      rfl
    | succ k ih =>
      change execNext model compat n (execFromEOS model q input compat (k+1)) = _
      rw [ih, execNext_eq]
      rfl

/-- Observable state recurrence, including the transition from EOS. -/
theorem execFromEOS_succ (model : RowModel w init L) (q : Fin p) (input : Fin n → Bool)
    (compat : EOSCompatible model q) (t : ℕ) :
    execFromEOS model q input compat (t+1) =
      execNext model compat n (execFromEOS model q input compat t) := by
  rw [execFromEOS_eq, execFromEOS_eq, execNext_eq]
  rfl

/-- The new entry is rounded on its own birth grid. The shifted input is
the actual stored hidden vector from the previous row. -/
theorem execFromEOS_grid (model : RowModel w init L) (q : Fin p) (input : Fin n → Bool)
    (compat : EOSCompatible model q) (t : ℕ) :
    let a := model.plan
    let i := n+2+t
    let prev := execFromEOS model q input compat t
    (execFromEOS model q input compat (t+1)).2 (Fin.last i) =
      roundKV (PEOnlineCleanup.rowGrid a.a 2 n (i+1) a.dmax a.C a.M)
        (projectKV (weights a.hp a.r) (shifted prev.1 (nextOffset model compat n i))) := by
  dsimp only
  rw [execFromEOS_succ]
  let a := model.plan
  let i := n+2+t
  let prev := execFromEOS model q input compat t
  exact firstHead_current a.hp a.r (a.radius (i+1)) prev.1 (nextOffset model compat n i)
    a.a n a.dmax a.C a.M a.first prev.2

/-- State, stack and cache invariants of the actual iterated execution.
HeadBirth includes exact equality of all old cached vectors and a
zero current value vector. -/
theorem execFromEOS_invariants (model : RowModel w init L) (tbl : PERunStep.TransitionTable w)
    (q : {q : Fin p // q ∈ l.controls}) (compat : EOSCompatible model q.val)
    (hm : 2 ≤ m) (input : Fin n → Bool) (cert : Certified model tbl q hm input) (t : ℕ) :
    let cfg := referenceAt tbl q [] (PERunStack.inputStack hm input) t
    let out := execFromEOS model q.val input compat t
    Stored model n (n+2+t) cfg.1.val out.1 ∧ Valid model.plan.hp out.2 ∧
      maxError cfg.2.1 cfg.2.2 (ratio l out.1 l.leftStack) (ratio l out.1 l.rightStack)
        ≤ PERunStep.stackRadius m / 2 ∧
      HeadBirth model.plan.hp out.2 (execFromEOS model q.val input compat (t+1)).2 ∧
      ∀ j : Fin (n+2),
        out.2 (j.castLE (Nat.le_add_right _ _)) = (PEB4EOSCleanEntry.execHandoff model q.val input).1 j := by
  dsimp only
  rw [execFromEOS_eq, execFromEOS_eq, PEB4EOSCleanEntry.execHandoff_eq model q.val input compat]
  exact ⟨(cert.state t).1, (cert.state t).2.1, (cert.state t).2.2, cert.births t, cert.frozen t⟩

/-- A one-pass finite observer checks the current row before spending
another transition. It returns the earliest successful time. -/
private def scan (model : RowModel w init L) {q : Fin p} (compat : EOSCompatible model q)
    (n : ℕ) (high : ℚ) : (fuel t : ℕ) → Row p (n+2+t) → Option ℕ
  | 0, t, row => if high ≤ readout l row.1 then some t else none
  | fuel+1, t, row =>
    if high ≤ readout l row.1 then some t
    else scan model compat n high fuel (t+1) (execNext model compat n row)

/-- With H transitions available, inspect EOS and up to H generated
rows. A successful read stops the scan before another row is computed. -/
def execFirstAccepted (model : RowModel w init L) (q : Fin p) (input : Fin n → Bool)
    (compat : EOSCompatible model q) (H : ℕ) (high : ℚ) : Option ℕ :=
  scan model compat n high H 0 (execFromEOS model q input compat 0)

private theorem scan_some (model : RowModel w init L) (q : Fin p) (input : Fin n → Bool)
    (compat : EOSCompatible model q) (high : ℚ) (fuel t hit : ℕ) :
    let P := fun j => high ≤ readout l (execFromEOS model q input compat j).1
    scan model compat n high fuel t (execFromEOS model q input compat t) = some hit ↔
      t ≤ hit ∧ hit ≤ t+fuel ∧ P hit ∧ ∀ j, t ≤ j → j < hit → ¬ P j := by
  let P := fun j => high ≤ readout l (execFromEOS model q input compat j).1
  change _ ↔ t ≤ hit ∧ hit ≤ t+fuel ∧ P hit ∧ ∀ j, t ≤ j → j < hit → ¬ P j
  induction fuel generalizing t with
  | zero =>
    change (if P t then some t else none) = some hit ↔ _
    by_cases h : P t
    · rw [if_pos h, Option.some.injEq]
      constructor
      · rintro rfl
        exact ⟨le_rfl, by omega, h, fun j hj hj' => by omega⟩
      · rintro ⟨ht, ht', _, _⟩
        omega
    · rw [if_neg h]
      constructor
      · intro hnone
        cases hnone
      · rintro ⟨ht, ht', hhit, _⟩
        have he : hit = t := by omega
        exact (h (he ▸ hhit)).elim
  | succ k ih =>
    change (if P t then some t else scan model compat n high k (t+1)
      (execNext model compat n (execFromEOS model q input compat t))) = some hit ↔ _
    by_cases h : P t
    · rw [if_pos h, Option.some.injEq]
      constructor
      · rintro rfl
        exact ⟨le_rfl, by omega, h, fun j hj hj' => by omega⟩
      · rintro ⟨ht, _, _, earlier⟩
        by_contra hne
        exact (earlier t le_rfl (by omega)) h
    · rw [if_neg h, ← execFromEOS_succ, ih]
      constructor
      · rintro ⟨ht, hHi, hhit, earlier⟩
        refine ⟨by omega, by omega, hhit, fun j hj hj' => ?_⟩
        by_cases hEq : j = t
        · simpa only [hEq] using h
        · exact earlier j (by omega) hj'
      · rintro ⟨hlo, hHi, hhit, earlier⟩
        have hlt : t < hit := by
          by_contra hn
          have he : hit = t := by omega
          exact h (he ▸ hhit)
        exact ⟨by omega, by omega, hhit, fun j hj => earlier j (by omega)⟩

theorem execFirstAccepted_some (model : RowModel w init L) (q : Fin p)
    (input : Fin n → Bool) (compat : EOSCompatible model q) (H : ℕ) (high : ℚ) (t : ℕ) :
    let P := fun j => high ≤ readout l (execFromEOS model q input compat j).1
    execFirstAccepted model q input compat H high = some t ↔
      t ≤ H ∧ P t ∧ ∀ j < t, ¬ P j := by
  simpa [execFirstAccepted] using scan_some model q input compat high H 0 t

private theorem execFirstAccepted_iff (model : RowModel w init L) (q : Fin p)
    (input : Fin n → Bool) (compat : EOSCompatible model q) (H : ℕ) (high : ℚ) :
    (execFirstAccepted model q input compat H high).isSome = true ↔
      acceptsThrough l (feedbackRows model q input) n H high = true := by
  let P := fun t => high ≤ readout l (execFromEOS model q input compat t).1
  rw [acceptsThrough_iff]
  simp only [feedbackRows_at, ← execFromEOS_eq model q input compat]
  change _ ↔ ∃ t, t ≤ H ∧ P t
  constructor
  · intro h
    obtain ⟨t, hret⟩ := Option.isSome_iff_exists.mp h
    have hspec := (execFirstAccepted_some model q input compat H high t).mp hret
    exact ⟨t, hspec.1, hspec.2.1⟩
  · intro hex
    let t := Nat.find hex
    obtain ⟨hH,hPt⟩ := Nat.find_spec hex
    have hmin (j : ℕ) (hj : j < t) : ¬ P j := by
      intro hP
      exact Nat.find_min hex hj ⟨by omega, hP⟩
    exact Option.isSome_iff_exists.mpr
      ⟨t, (execFirstAccepted_some model q input compat H high t).mpr ⟨hH,hPt,hmin⟩⟩

/-- Exhausting a finite deadline means that every read in the inclusive
window fell strictly below the upper threshold. -/
theorem execFirstAccepted_none (model : RowModel w init L) (q : Fin p)
    (input : Fin n → Bool) (compat : EOSCompatible model q) (H : ℕ) (high : ℚ) :
    execFirstAccepted model q input compat H high = none ↔
      ∀ t ≤ H, readout l (execFromEOS model q input compat t).1 < high := by
  constructor
  · intro hnone t ht
    apply lt_of_not_ge
    intro hit
    have href : acceptsThrough l (feedbackRows model q input) n H high = true :=
      (acceptsThrough_iff l _ n H high).2
        ⟨t, ht, by simpa only [feedbackRows_at, ← execFromEOS_eq model q input compat] using hit⟩
    have hsome := (execFirstAccepted_iff model q input compat H high).2 href
    simp [hnone] at hsome
  · intro h
    cases hret : execFirstAccepted model q input compat H high with
    | none => rfl
    | some t =>
      have hhit := (execFirstAccepted_some model q input compat H high t).1 hret
      exact (not_le_of_gt (h t hhit.1) hhit.2.1).elim

/-- The reported time is exactly the first reference accepting control,
including time zero when the initial control accepts. -/
theorem execFirstAccepted_control (model : RowModel w init L)
    (tbl : PERunStep.TransitionTable w) (q : {q : Fin p // q ∈ l.controls})
    (compat : EOSCompatible model q.val) (hm : 2 ≤ m) (input : Fin n → Bool)
    (cert : Certified model tbl q hm input) (H : ℕ) (high : ℚ)
    (hpos : 0 < high) (hmax : high ≤ 1/4) (t : ℕ) :
    let cfg := fun j => referenceAt tbl q [] (PERunStack.inputStack hm input) j
    execFirstAccepted model q.val input compat H high = some t ↔
      t ≤ H ∧ (cfg t).1.val ∈ l.accepting ∧ ∀ j < t, (cfg j).1.val ∉ l.accepting := by
  let cfg := fun j => referenceAt tbl q [] (PERunStack.inputStack hm input) j
  have row_hit (j : ℕ) :
      high ≤ readout l (execFromEOS model q.val input compat j).1 ↔ (cfg j).1.val ∈ l.accepting := by
    let y := (execFromEOS model q.val input compat j).1
    have hs : Stored model n (n+2+j) (cfg j).1.val y :=
      (execFromEOS_invariants model tbl q compat hm input cert j).1
    have hc : (1/4 : ℚ) ≤ y (Fin.castAdd p l.carrier) := by
      apply (Rat.cast_le (K := ℝ)).1
      simp only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
      exact hs.carrier
    apply reachesThreshold_iff l y (cfg j).1.val high hpos (hmax.trans hc)
    have ha := hs.fields.accept
    change (y (Fin.castAdd p l.accept) : ℝ) =
      if (cfg j).1.val ∈ l.accepting then (y (Fin.castAdd p l.carrier) : ℝ) else 0 at ha
    unfold readout
    split_ifs with h <;> simp only [h, if_true, if_false] at ha <;> exact_mod_cast ha
  simpa only [row_hit] using execFirstAccepted_some model q.val input compat H high t

/-- One fixed coefficient works for every input and finite deadline.
The scan accepts on the first high read, while negative instances
retain the original lower-threshold bound on every observed row. -/
theorem execDeadline (model : RowModel w init L) (hv : model.Valid)
    (tbl : PERunStep.TransitionTable w) (q : {q : Fin p // q ∈ l.controls})
    (compat : EOSCompatible model q.val) (hm : 2 ≤ m) :
    ∃ a₀, ∀ a, a₀ ≤ a → ∀ n (input : Fin n → Bool) (H : ℕ) (low high : ℚ),
      0 ≤ low → low < high → high ≤ 1/4 →
      let mdl := model.withPrecision a
      let hc : EOSCompatible mdl q.val :=
        ⟨compat.base, compat.gain, compat.alphabet, compat.position, compat.tag, compat.stack⟩
      ((execFirstAccepted mdl q.val input hc H high).isSome = true ↔
        ∃ t ≤ H, (referenceAt tbl q [] (PERunStack.inputStack hm input) t).1.val ∈ l.accepting) ∧
      ((∀ t ≤ H, (referenceAt tbl q [] (PERunStack.inputStack hm input) t).1.val ∉ l.accepting) →
        ∀ t ≤ H, readout l (execFromEOS mdl q.val input hc t).1 ≤ low) := by
  obtain ⟨a₀,hcert⟩ := certified_from_eos model hv tbl q compat hm
  refine ⟨a₀, ?_⟩
  intro a ha n input H low high hlo hgap hhi
  let mdl := model.withPrecision a
  let hc : EOSCompatible mdl q.val :=
    ⟨compat.base, compat.gain, compat.alphabet, compat.position, compat.tag, compat.stack⟩
  obtain ⟨haccept, hnegative⟩ := (hcert a ha n input).accept H low high hlo hgap hhi
  refine ⟨(execFirstAccepted_iff mdl q.val input hc H high).trans haccept, ?_⟩
  intro hnever t ht
  rw [execFromEOS_eq]
  simpa only [feedbackRows_at] using hnegative hnever t ht

-- The first two positive times use the same first feedback as their seed.
example (model : RowModel w init L) (q : Fin p) (input : Fin n → Bool)
    (compat : EOSCompatible model q) :
    let first := PEB4FirstFeedback.execFirstFeedback model q input compat
    execFromEOS model q input compat 1 = (first.hidden, first.cache) ∧
      execFromEOS model q input compat 2 = execNext model compat n (first.hidden, first.cache) :=
  ⟨rfl, rfl⟩

#print axioms execFromEOS_eq
#print axioms execFromEOS_succ
#print axioms execFromEOS_grid
#print axioms execFromEOS_invariants
#print axioms execFirstAccepted_some
#print axioms execFirstAccepted_none
#print axioms execFirstAccepted_control
#print axioms execDeadline

end CoconutDecember.PEB4IteratedFeedback
