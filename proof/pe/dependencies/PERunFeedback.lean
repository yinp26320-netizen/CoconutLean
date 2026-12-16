import PEEOSFinalWriteError
import PERunCommit

/-! Appendix K's paired comparison and frozen-cache feedback on a generated
geometric row. The input to cleanup is the actual rational last-FFN row. -/
namespace CoconutDecember.PERunFeedback

open A7 PECleanup PEEOSMargins PEFirstFeedback PEOnlineCleanup I4 I10 J5

variable {p L : ℕ}

/-- The fixed J.6 cleanup write at any absolute row, with the geometric
quadratic schedule. EOS is the specialization to row `n+2`. -/
def runWrite (l : Layout p) (K eps : ℚ) (z : Fin (p+p) → ℚ)
    (a n i dmax : ℕ) (C : ℕ → ℚ) (M : ℕ → Fin L → ℚ) (last : Fin L) :
    Fin (p+p) → ℚ :=
  cleanupPERow l K eps z a 2 n i dmax C M last

/-- The stored positive control, ACCEPT, RUN, and cleared slots already have
the desired target values relative to the actual carrier. -/
structure StoredFields (l : Layout p) (q : Fin p) (y : V (p+p)) : Prop where
  control : ∀ k ∈ l.controls, positive y k = if k = q then positive y l.carrier else 0
  accept : positive y l.accept = if q ∈ l.accepting then positive y l.carrier else 0
  other : ∀ k, ¬ kept l k → k ≠ l.accept → k ∉ l.controls →
    positive y k = base l k * positive y l.carrier

theorem runWrite_fields (l : Layout p) (q : Fin p) (K eps : ℚ)
    (z : Fin (p+p) → ℚ) (a n i dmax : ℕ) (C : ℕ → ℚ) (M : ℕ → Fin L → ℚ)
    (last : Fin L) (ref : V p) (δ : ℝ) (href : Reference l q ref)
    (ha : ¬ kept l l.accept)
    (hc : ∀ k ∈ l.controls, ¬ kept l k ∧ k ≠ l.accept)
    (hlayout : ∀ k, kept l k ∨ k = l.accept ∨ k ∈ l.controls ∨ k = l.run → 5 ≤ k.val)
    (hδ : δ ≤ ref l.carrier / (32 * ((l.controls.card : ℝ) + 1)))
    (he : ∀ k, |(z k : ℝ) - pair ref k| ≤ δ) :
    let y := runWrite l K eps z a n i dmax C M last
    StoredFields l q (fun k => (y k : ℝ)) ∧
      ∀ k : Fin p, k.val < 5 → y (Fin.castAdd p k) = 0 ∧ y (Fin.natAdd p k) = 0 := by
  dsimp only
  let zR : V (p+p) := fun k => (z k : ℝ)
  let s := rowGrid a 2 n i dmax C M
  let y := runWrite l K eps z a n i dmax C M last
  have hp := plateaus_of_physical_error l q zR ref δ href he hδ
  obtain ⟨den, hcast⟩ := cleanupPERow_stored l K eps z a 2 n i dmax C M last
  change (fun k => (y k : ℝ)) = stored l (K : ℝ) zR s den at hcast
  refine ⟨?_, ?_⟩
  · change StoredFields l q (fun k => (y k : ℝ))
    rw [hcast]
    refine ⟨fun k hk => hp.stored_control K s den k (hc k hk).1 (hc k hk).2 hk, ?_, ?_⟩
    · exact stored_boolean l K zR s den l.accept _
        (accept_of_plateau l (halfDiff zR) q ha hp.positive hp.control)
    · intro k hk hka hkc
      have ho := hp.stored_other (K : ℝ) s den k hk hka hkc
      by_cases hrun : k = l.run <;> simpa [base, hrun] using ho
  · intro k hk
    obtain ⟨hpos, hneg⟩ := hp.leading_zero (K : ℝ) s den hlayout k hk
    have hpQ : (y (Fin.castAdd p k) : ℝ) = 0 := (congrFun hcast _).trans hpos
    have hnQ : (y (Fin.natAdd p k) : ℝ) = 0 := (congrFun hcast _).trans hneg
    exact ⟨by exact_mod_cast hpQ, by exact_mod_cast hnQ⟩

/-- The comparison half-vector is already a valid target reference with
its own carrier. Its acceptance and all Boolean fields are exact. -/
theorem StoredFields.reference {l : Layout p} {q : Fin p} {y : V (p+p)}
    (hy : StoredFields l q y) (hq : q ∈ l.controls) (hh : 0 < positive y l.carrier) :
    Reference l q (positive y) ∧
      positive y l.accept = (if q ∈ l.accepting then positive y l.carrier else 0) :=
  ⟨⟨hq, hh, hy.control, hy.other⟩, hy.accept⟩

/-- Running K's comparison on the actual row retains the positive carrier
and both decoded stack ratios. These are identities, even on rounded rows. -/
theorem comparison_retains_ratios (l : Layout p) (y : V (p+p)) :
    positive (comparison y) l.carrier = positive y l.carrier ∧
    positive (comparison y) l.leftStack / positive (comparison y) l.carrier =
      positive y l.leftStack / positive y l.carrier ∧
    positive (comparison y) l.rightStack / positive (comparison y) l.carrier =
      positive y l.rightStack / positive y l.carrier :=
  comparison_ratios l y

/-- Once cleanup fixes the discrete fields, the canonical comparison is
the exact RUN state with the actual carrier and both actual stack ratios. -/
theorem StoredFields.comparison_eq_runState {l : Layout p} {init q : Fin p}
    {y : V (p+p)} (hy : StoredFields l q y) (ok : PEEOSPhase.PhaseLayout l init)
    (hq : q ∈ l.controls) (hh : 0 < positive y l.carrier) :
    comparison y = positive y l.carrier • pair (PERunCommit.runState l q
      (positive y l.leftStack / positive y l.carrier)
      (positive y l.rightStack / positive y l.carrier)) := by
  let h := positive y l.carrier
  let left := positive y l.leftStack / h
  let right := positive y l.rightStack / h
  let w := PERunCommit.runState l q left right
  obtain ⟨hwH, hwL, hwR, _, hwA⟩ := PERunCommit.runState_fields ok hq left right
  have hw := PERunCommit.runState_reference ok hq left right
  change w l.carrier = 1 at hwH
  change w l.leftStack = left at hwL
  change w l.rightStack = right at hwR
  change w l.accept = PERunCommit.acceptValue l q at hwA
  change Reference l q w at hw
  have hh0 : h ≠ 0 := hh.ne'
  have hfields (k : Fin p) : positive y k = h * w k := by
    by_cases hk : kept l k
    · rcases hk with hk | hk | hk <;> subst k
      · change h = h * w l.carrier
        rw [hwH, mul_one]
      · rw [hwL]
        simp only [left]
        field_simp [hh0]
      · rw [hwR]
        simp only [right]
        field_simp [hh0]
    · by_cases ha : k = l.accept
      · subst k
        rw [hy.accept, hwA, PERunCommit.acceptValue]
        split_ifs <;> simp [h]
      · by_cases hc : k ∈ l.controls
        · rw [hy.control k hc, hw.control k hc, hwH]
          split_ifs <;> simp [h]
        · rw [hy.other k hk ha hc, hw.other k hk ha hc, hwH, mul_one]
          exact mul_comm _ _
  change pair (positive y) = h • pair w
  funext k
  refine Fin.addCases (fun j => ?_) (fun j => ?_) k
  · simpa only [pair, Fin.append_left, Pi.smul_apply, smul_eq_mul] using hfields j
  · simp only [pair, Fin.append_right, Pi.smul_apply, smul_eq_mul, hfields, mul_neg]

/-- The only defect of the next paired comparison is coordinate rounding.
This estimate is independent of all stack error already accumulated. -/
theorem runWrite_comparison_error (l : Layout p) (K eps : ℚ)
    (z : Fin (p+p) → ℚ) (a n i dmax : ℕ) (C : ℕ → ℚ) (M : ℕ → Fin L → ℚ)
    (last : Fin L) :
    let y := runWrite l K eps z a n i dmax C M last
    dist (WithLp.toLp 2 (comparison (fun k => (y k : ℝ))) : EuclideanSpace ℝ (Fin (p+p)))
      (realVector y) ≤ Real.sqrt (p+p : ℕ) * (rowUnit (rowPrecision a 2 n i) : ℝ) := by
  dsimp only
  refine PEFirstBlockError.euclidean_le_of_coordinate_le _ _ _ ?_ ?_
  · rw [rowUnit, Rat.cast_div, Rat.cast_one, Rat.cast_pow, Rat.cast_ofNat]
    positivity
  · exact cleanupPERow_comparison_error l K eps z a 2 n i dmax C M last

/-- The final-write error depends on the last-FFN entrance error, at this
row's own precision and norm budget. -/
theorem runWrite_error (l : Layout p) (q : Fin p) (K eps : ℚ)
    (z : Fin (p+p) → ℚ) (a n i dmax : ℕ) (C : ℕ → ℚ) (M : ℕ → Fin L → ℚ)
    (last : Fin L) (ref : V p) (δ : ℝ) (hd : 0 < p+p) (hmax : p+p ≤ dmax)
    (heps : 0 < eps) (hC : 0 < C i) (hM : ∀ k, 0 < M i k)
    (href : Reference l q ref) (ha : ¬ kept l l.accept)
    (haRef : ref l.accept = if q ∈ l.accepting then ref l.carrier else 0)
    (hδ : δ ≤ ref l.carrier / (32 * ((l.controls.card : ℝ) + 1)))
    (he : ∀ k, |(z k : ℝ) - pair ref k| ≤ δ) :
    dist (realVector (runWrite l K eps z a n i dmax C M last))
      (exactNormalize eps (WithLp.toLp 2 ((K : ℝ) • pair ref))) ≤
      (peBudget (rowPrecision a 2 n i) (C i) (M i last) : ℝ) +
        Real.sqrt (p+p : ℕ) * (|(K : ℝ)| * δ) / Real.sqrt eps := by
  have : NeZero (p+p) := ⟨hd.ne'⟩
  let x := residual l (K : ℝ) (fun k => (z k : ℝ))
  let target := (K : ℝ) • pair ref
  have hδ0 := (abs_nonneg _).trans (he (⟨0, hd⟩ : Fin (p+p)))
  have hdist := PEFirstBlockError.euclidean_le_of_coordinate_le x target
    (|(K : ℝ)| * δ) (mul_nonneg (abs_nonneg _) hδ0)
    (PEEOSFinalWriteError.cleanupResidual_error l q _ ref δ K href ha haRef hδ he)
  have hexact := exactNormalize_dist_le (eps : ℝ) (by exact_mod_cast heps)
    (WithLp.toLp 2 x) (WithLp.toLp 2 target)
  have hwrite := cleanupPERow_error l K eps z a 2 n i dmax C M last hd hmax heps hC hM
  exact (dist_triangle _ (exactNormalize eps (WithLp.toLp 2 x)) _).trans
    (add_le_add hwrite (hexact.trans (div_le_div_of_nonneg_right hdist (Real.sqrt_nonneg _))))

/-- Under the exact carrier margin, the same last-FFN entrance certificate
bounds the actual new carrier and both stack ratios relative to the branch. -/
theorem runWrite_ratios [NeZero p] (l : Layout p) (q : Fin p) (K eps : ℚ)
    (z : Fin (p+p) → ℚ) (a n i dmax : ℕ) (C : ℕ → ℚ) (M : ℕ → Fin L → ℚ)
    (last : Fin L) (ref : V p) (δ left right : ℝ) (hmax : p+p ≤ dmax)
    (heps : 0 < eps) (hC : 0 < C i) (hM : ∀ k, 0 < M i k)
    (href : Reference l q ref) (ha : ¬ kept l l.accept)
    (haRef : ref l.accept = if q ∈ l.accepting then ref l.carrier else 0)
    (hleft : ref l.leftStack = ref l.carrier * left)
    (hright : ref l.rightStack = ref l.carrier * right)
    (hl : |left| ≤ 1) (hr : |right| ≤ 1)
    (hδ : δ ≤ ref l.carrier / (32 * ((l.controls.card : ℝ) + 1)))
    (he : ∀ k, |(z k : ℝ) - pair ref k| ≤ δ) :
    let κ := scale eps 1 (K : ℝ) (halfMoment ref) * ref l.carrier
    let η := (peBudget (rowPrecision a 2 n i) (C i) (M i last) : ℝ) +
      Real.sqrt (p+p : ℕ) * (|(K : ℝ)| * δ) / Real.sqrt eps
    let y : V (p+p) := fun k => (runWrite l K eps z a n i dmax C M last k : ℝ)
    1/2 ≤ κ → η ≤ 1/4 →
      1/4 ≤ positive y l.carrier ∧
      |positive y l.leftStack / positive y l.carrier - left| ≤ 8*η ∧
      |positive y l.rightStack / positive y l.carrier - right| ≤ 8*η := by
  dsimp only
  intro hκ hη
  have hd : 0 < p+p := by have := Nat.pos_of_ne_zero (NeZero.ne p); omega
  let γ := scale eps 1 (K : ℝ) (halfMoment ref)
  let η := (peBudget (rowPrecision a 2 n i) (C i) (M i last) : ℝ) +
    Real.sqrt (p+p : ℕ) * (|(K : ℝ)| * δ) / Real.sqrt eps
  let y := runWrite l K eps z a n i dmax C M last
  have hout := runWrite_error l q K eps z a n i dmax C M last ref δ hd hmax heps hC hM
    href ha haRef hδ he
  have hscale : exactNormalize eps (WithLp.toLp 2 ((K : ℝ) • pair ref)) =
      (WithLp.toLp 2 (γ • pair ref) : EuclideanSpace ℝ (Fin (p+p))) :=
    congrArg (WithLp.toLp 2) (paired_layerNorm ref eps 1 (K : ℝ))
  rw [hscale] at hout
  have hcoord (k : Fin p) : |positive (fun j => (y j : ℝ)) k - γ * ref k| ≤ η := by
    have h := (PiLp.dist_apply_le (realVector y)
      (WithLp.toLp 2 (γ • pair ref) : EuclideanSpace ℝ (Fin (p+p))) (Fin.castAdd p k)).trans hout
    simpa only [Real.dist_eq, realVector, PiLp.toLp_apply, Pi.smul_apply, smul_eq_mul,
      pair, Fin.append_left, positive] using h
  exact output_handoff l _ (γ * ref l.carrier) left right η hκ hη hl hr
    (hcoord l.carrier)
    (by simpa only [hleft, ← mul_assoc] using hcoord l.leftStack)
    (by simpa only [hright, ← mul_assoc] using hcoord l.rightStack)

/-- Feedback after any completed row `i`, with the correct zero-based
positional argument for row `i+1` and all of the actual past entries. -/
def nextHead (plan : PEGeometricPrefix.Plan p L) (n i : ℕ) (B Cpe : ℚ)
    (y : Fin (p+p) → ℚ) (past : Fin i → KV p p) :=
  PEGeometricNumeric.firstHead plan.hp plan.r (plan.radius (i+1)) y
    (PEGeometricOnline.onlineOffset B Cpe plan.a n i)
    plan.a n plan.dmax plan.C plan.M plan.first past

/-- The existing first feedback from EOS has the same head and stored
write as an ordinary generated row. -/
theorem feedbackOnline_eq_nextHead {n : ℕ} (plan : PEGeometricPrefix.Plan p L)
    (w : Fin n → Bool) (B Cpe : ℚ) (l : Layout p) (K eps : ℚ)
    (z : Fin (p+p) → ℚ) (last : Fin L) :
    PEGeometricOnline.feedbackOnline plan w B Cpe l eps K z last =
      nextHead plan n (n+2) B Cpe
        (runWrite l K eps z plan.a n (n+2) plan.dmax plan.C plan.M last)
        (PEGeometricPrefix.promptCache (PEGeometricOnline.withOnlineOffset plan B Cpe n) w) := rfl

theorem nextHead_clean (plan : PEGeometricPrefix.Plan p L) (n i : ℕ) (B Cpe : ℚ)
    (y : Fin (p+p) → ℚ) (past : Fin i → KV p p)
    (hzero : ∀ k : Fin p, k.val < 5 → y (Fin.castAdd p k) = 0 ∧ y (Fin.natAdd p k) = 0)
    (hpast : ∀ k, PEGeometricNumeric.Good plan.hp (past k).value) :
    let result := nextHead plan n i B Cpe y past
    (∀ k : Fin i, result.1 k.castSucc = past k) ∧
    (∀ j, (result.1 (Fin.last i)).value j = 0) ∧ PEGeometricNumeric.Good plan.hp result.2 := by
  have hd := hzero (PEGeometricNumeric.digitSlot plan.hp) (by norm_num [PEGeometricNumeric.digitSlot])
  have hb := hzero (PEGeometricNumeric.bosSlot plan.hp) (by norm_num [PEGeometricNumeric.bosSlot])
  exact PEGeometricNumeric.firstHead_generated plan.hp plan.r _ y _ plan.a n plan.dmax
    plan.C plan.M plan.first past (hd.1.trans hd.2.symm) (hb.1.trans hb.2.symm) hpast

/-- Frozen earlier values and the fresh zero values satisfy the same
history invariant on the next generated row. -/
theorem nextHead_cache_good (plan : PEGeometricPrefix.Plan p L) (n i : ℕ) (B Cpe : ℚ)
    (y : Fin (p+p) → ℚ) (past : Fin i → KV p p)
    (hzero : ∀ k : Fin p, k.val < 5 → y (Fin.castAdd p k) = 0 ∧ y (Fin.natAdd p k) = 0)
    (hpast : ∀ k, PEGeometricNumeric.Good plan.hp (past k).value) :
    ∀ j, PEGeometricNumeric.Good plan.hp ((nextHead plan n i B Cpe y past).1 j).value := by
  obtain ⟨hold, hnew, _⟩ := nextHead_clean plan n i B Cpe y past hzero hpast
  intro j
  refine Fin.lastCases ?_ (fun k => ?_) j
  · unfold PEGeometricNumeric.Good
    rw [hnew, hnew]
    norm_num [PEBirthRange.Good]
  · rw [hold]
    exact hpast k

/-- The actual final write is fed into the next actual head, using the
cleanup entrance certificate to derive the new zero cache values. -/
theorem runWrite_nextHead (plan : PEGeometricPrefix.Plan p L) (n i : ℕ) (B Cpe : ℚ)
    (l : Layout p) (q : Fin p) (K eps : ℚ) (z : Fin (p+p) → ℚ) (last : Fin L)
    (ref : V p) (δ : ℝ) (href : Reference l q ref) (ha : ¬ kept l l.accept)
    (hc : ∀ k ∈ l.controls, ¬ kept l k ∧ k ≠ l.accept)
    (hlayout : ∀ k, kept l k ∨ k = l.accept ∨ k ∈ l.controls ∨ k = l.run → 5 ≤ k.val)
    (hδ : δ ≤ ref l.carrier / (32 * ((l.controls.card : ℝ) + 1)))
    (he : ∀ k, |(z k : ℝ) - pair ref k| ≤ δ)
    (past : Fin i → KV p p) (hpast : ∀ k, PEGeometricNumeric.Good plan.hp (past k).value) :
    let y := runWrite l K eps z plan.a n i plan.dmax plan.C plan.M last
    let result := nextHead plan n i B Cpe y past
    (∀ k : Fin i, result.1 k.castSucc = past k) ∧
    (∀ j, (result.1 (Fin.last i)).value j = 0) ∧ PEGeometricNumeric.Good plan.hp result.2 :=
  nextHead_clean plan n i B Cpe _ past
    (runWrite_fields l q K eps z plan.a n i plan.dmax plan.C plan.M last ref δ
      href ha hc hlayout hδ he).2 hpast

private def testLayout : Layout 16 where
  carrier := 5
  leftStack := 6
  rightStack := 7
  accept := 11
  run := 10
  controls := {8}
  accepting := {8}
  accepting_sub := fun _ h => h

private def testPlan : PEGeometricPrefix.Plan 16 1 where
  hp := by decide
  r := 4
  m := 3
  a := 0
  dmax := 32
  C := fun _ => 1
  M := fun _ _ => 1
  first := 0
  radius := fun _ => 8
  offset := fun _ => 0

private def testWrite : Fin 32 → ℚ :=
  let v : Fin 16 → ℚ := fun j =>
    if j = 5 ∨ j = 8 ∨ j = 10 ∨ j = 11 then 1
    else if j = 6 then 1/8 else if j = 7 then 1/4 else 0
  let z := Fin.append (fun j => v j + 1/64) (-v)
  runWrite testLayout 2 1 z testPlan.a 0 3 testPlan.dmax testPlan.C testPlan.M 0

private def testPast (j : Fin 3) : KV 16 16 :=
  ⟨fun _ => -1/4, fun k => if j = 0 ∧ k = 1 then 1 else 0⟩

private def testNext := nextHead testPlan 0 3 8 1 testWrite testPast

-- At a later RUN row, exercise cleanup on a nonpaired FFN input and the
-- cache update of the following geometric head on that write.
#guard testWrite 1 = 0 ∧ testWrite 17 = 0 ∧ testWrite 2 = 0 ∧ testWrite 18 = 0 ∧
  testWrite 5 ≥ (1/4 : ℚ) ∧ testWrite 8 = testWrite 5 ∧ testWrite 10 = testWrite 5 ∧
  testWrite 11 = testWrite 5
#guard (testNext.1 0).key 0 = -1/4 ∧ (testNext.1 0).value 1 = 1 ∧
  (testNext.1 3).key 0 < -6 ∧ (testNext.1 3).value 0 = 0 ∧ (testNext.1 3).value 1 = 0

#print axioms runWrite_fields
#print axioms StoredFields.reference
#print axioms comparison_retains_ratios
#print axioms StoredFields.comparison_eq_runState
#print axioms runWrite_comparison_error
#print axioms runWrite_error
#print axioms runWrite_ratios
#print axioms feedbackOnline_eq_nextHead
#print axioms nextHead_clean
#print axioms nextHead_cache_good
#print axioms runWrite_nextHead

end CoconutDecember.PERunFeedback
