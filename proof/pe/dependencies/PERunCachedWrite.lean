import PERunFeedback

/-! The active head's inclusive cache on successive generated rows. Each
record is written once on its own grid. The current head reads the record
born from the incoming stored row; the following head uses the completed
current cleanup as its input and appends a different record. -/
namespace CoconutDecember.PERunCachedWrite

open I10 PEGeometricNumeric

variable {p L N : ℕ}

/-- The two bounds required by the exact clean-read proof and by the
numerical head error proof, on the same actual stored values. -/
def Valid (hp : 3 ≤ p) (cache : Fin N → KV p p) : Prop :=
  ∀ j, Good hp (cache j).value ∧ ‖realVector (cache j).value‖ ≤ 1

/-- Both halves of every leading source-work slot have been cleared. -/
def SourceZero (x : Fin (p+p) → ℚ) : Prop :=
  ∀ k : Fin p, k.val < 5 → x (Fin.castAdd p k) = 0 ∧ x (Fin.natAdd p k) = 0

theorem SourceZero.digit_eq {x : Fin (p+p) → ℚ} (hx : SourceZero x) (hp : 3 ≤ p) :
    x (Fin.castAdd p (digitSlot hp)) = x (Fin.natAdd p (digitSlot hp)) :=
  let h := hx (digitSlot hp) (by norm_num [digitSlot])
  h.1.trans h.2.symm

theorem SourceZero.bos_eq {x : Fin (p+p) → ℚ} (hx : SourceZero x) (hp : 3 ≤ p) :
    x (Fin.castAdd p (bosSlot hp)) = x (Fin.natAdd p (bosSlot hp)) :=
  let h := hx (bosSlot hp) (by norm_num [bosSlot])
  h.1.trans h.2.symm

theorem SourceZero.comparison_halfDiff {x : Fin (p+p) → ℚ} (hx : SourceZero x)
    (k : Fin p) (hk : k.val < 5) :
    A7.halfDiff (PECleanup.comparison (fun j => (x j : ℝ))) k = 0 := by
  have hz := (hx k hk).1
  simp only [A7.halfDiff, PECleanup.comparison, pair, Fin.append_left, Fin.append_right]
  simp [hz]

structure HeadBirth (hp : 3 ≤ p) (past : Fin N → KV p p)
    (now : Fin (N+1) → KV p p) : Prop where
  frozen : ∀ k : Fin N, now k.castSucc = past k
  currentValueZero : ∀ j : Fin p, (now (Fin.last N)).value j = 0
  valid : Valid hp now

/-- The actual first head appends the current record before the read. Its
stored value is identically zero on a cleared generated input. -/
theorem firstHead_birth (hp : 3 ≤ p) (r : ℕ) (R : ℚ)
    (x : Fin (p+p) → ℚ) (c : ℚ) (a n dmax : ℕ)
    (C : ℕ → ℚ) (M : ℕ → Fin L → ℚ) (j : Fin L) (past : Fin N → KV p p)
    (hx : SourceZero x) (hpast : Valid hp past) :
    HeadBirth hp past (firstHead hp r R x c a n dmax C M j past).1 := by
  let now := (firstHead hp r R x c a n dmax C M j past).1
  have hold (k : Fin N) : now k.castSucc = past k := firstHead_old hp r R x c a n dmax C M j past k
  have hnew (i : Fin p) : (now (Fin.last N)).value i = 0 :=
    firstHead_generated_current_zero hp r R x c a n dmax C M j past
      (hx.digit_eq hp) (hx.bos_eq hp) i
  refine ⟨hold, hnew, fun k => ?_⟩
  refine Fin.lastCases ?_ (fun i => ?_) k
  · have hz : (now (Fin.last N)).value = 0 := funext hnew
    have hv : realVector (0 : Fin p → ℚ) = 0 := by
      ext i
      exact Rat.cast_zero
    rw [hz, hv, norm_zero]
    exact ⟨by norm_num [Good, PEBirthRange.Good], zero_le_one⟩
  · rw [firstHead_old]
    exact hpast i

/-- The executable online head uses the one-based storage grid `N+1`
and the zero-based position shift `N` for its newly born record. -/
theorem nextHead_current_grid (plan : PEGeometricPrefix.Plan p L) (n : ℕ)
    (B Cpe : ℚ) (x : Fin (p+p) → ℚ) (past : Fin N → KV p p) :
    (PERunFeedback.nextHead plan n N B Cpe x past).1 (Fin.last N) =
      roundKV (PEOnlineCleanup.rowGrid plan.a 2 n (N+1) plan.dmax plan.C plan.M)
        (projectKV (weights plan.hp plan.r)
          (shifted x (PEGeometricOnline.onlineOffset B Cpe plan.a n N))) :=
  firstHead_current plan.hp plan.r (plan.radius (N+1)) x
    (PEGeometricOnline.onlineOffset B Cpe plan.a n N) plan.a n plan.dmax plan.C plan.M plan.first past

theorem nextHead_birth (plan : PEGeometricPrefix.Plan p L) (n : ℕ)
    (B Cpe : ℚ) (x : Fin (p+p) → ℚ) (past : Fin N → KV p p)
    (hx : SourceZero x) (hpast : Valid plan.hp past) :
    HeadBirth plan.hp past (PERunFeedback.nextHead plan n N B Cpe x past).1 :=
  firstHead_birth plan.hp plan.r (plan.radius (N+1)) x
    (PEGeometricOnline.onlineOffset B Cpe plan.a n N) plan.a n plan.dmax plan.C plan.M plan.first past
    hx hpast

/-- In the second head the previous current record has become a frozen
record. All history from before the two heads is frozen as well. -/
theorem HeadBirth.frozen_twice {hp : 3 ≤ p} {past : Fin N → KV p p}
    {now : Fin (N+1) → KV p p} {next : Fin (N+1+1) → KV p p}
    (hnow : HeadBirth hp past now) (hnext : HeadBirth hp now next) :
    (∀ k : Fin N, next k.castSucc.castSucc = past k) ∧
    next (Fin.last N).castSucc = now (Fin.last N) :=
  ⟨fun k => (hnext.frozen k.castSucc).trans (hnow.frozen k), hnext.frozen (Fin.last N)⟩

/-- The prompt cache, including EOS, already satisfies both bounds. The
actual online prompt just instantiates this result with its offset plan. -/
theorem promptCache_valid (plan : PEGeometricPrefix.Plan p L) {n : ℕ}
    (w : Fin n → Bool) (hm : 2 ≤ plan.m) :
    Valid plan.hp (PEGeometricPrefix.promptCache plan w) := by
  intro j
  refine ⟨PEGeometricPrefix.promptCache_good plan w hm j, ?_⟩
  rw [PEGeometricPrefix.promptCache_birth]
  exact PEGeometricPrefix.birthKV_value_norm_le_one plan n j.val _ hm

private def testPast : Fin 1 → KV 4 4 :=
  fun _ => ⟨![-3/7, 0, 0, 0], ![0, 1, 0, 0]⟩

private def testHead {m : ℕ} (c : ℚ) (past : Fin m → KV 4 4) :=
  firstHead (p := 4) (L := 1) (by decide) 2 1 (fun _ => 0) c
    0 0 8 (fun _ => 1) (fun _ _ => 1) 0 past

private def testCurrent := (testHead (-1/4) testPast).1
private def testNext := (testHead (-3/4) testCurrent).1

-- The old non-dyadic key survives both writes. The two new zero values
-- belong to distinct records carrying the two heads' different shifts.
#guard (testNext 0).key 0 = -3/7 ∧ (testNext 0).value 1 = 1 ∧
  (testCurrent 1).key 0 = -1/4 ∧ (testNext 1).key 0 = -1/4 ∧
  (testNext 1).value = 0 ∧ (testNext 2).key 0 = -3/4 ∧ (testNext 2).value = 0

#print axioms SourceZero.digit_eq
#print axioms SourceZero.bos_eq
#print axioms SourceZero.comparison_halfDiff
#print axioms firstHead_birth
#print axioms nextHead_current_grid
#print axioms nextHead_birth
#print axioms HeadBirth.frozen_twice
#print axioms promptCache_valid

end CoconutDecember.PERunCachedWrite
