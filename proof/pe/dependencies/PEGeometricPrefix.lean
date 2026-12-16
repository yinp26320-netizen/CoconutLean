import PEGeometricNumeric
import PEGeometricReference

/-! B.2–B.12 and J.5. Run the first head on the executable rational
prompt embeddings. Each entry is projected and written exactly once, with
the position approximation and persistent grid of its birth row. -/

namespace CoconutDecember.PEGeometricPrefix
open scoped BigOperators
open I10 J5 PEBirthRange PEGeometricNumeric

variable {p L : ℕ}

def basisQ (j : Fin p) : Fin p → ℚ := fun k => if k = j then 1 else 0

def rawHalfQ (hp : 3 ≤ p) (m : ℚ) (t : Birth) : Fin p → ℚ :=
  match t with
  | .eos => basisQ (PEGeometricReference.slot hp 0)
  | .bos => basisQ (PEGeometricReference.slot hp 1)
  | .zero => fun j => basisQ (PEGeometricReference.slot hp 2) j / m
  | .one => fun j => 2 * basisQ (PEGeometricReference.slot hp 2) j / m
  | .generated => fun _ => 0

def rawEmbedding (hp : 3 ≤ p) (m : ℚ) (t : Birth) : Fin (p+p) → ℚ :=
  Fin.append (rawHalfQ hp m t) (fun j => -rawHalfQ hp m t j)

private theorem basisQ_cast (j k : Fin p) :
    (basisQ j k : ℝ) = PEGeometricReference.basis j k := by
  by_cases h : k = j <;> simp [basisQ, PEGeometricReference.basis, h]

theorem rawHalfQ_cast (hp : 3 ≤ p) (m : ℚ) (t : Birth) (j : Fin p) :
    (rawHalfQ hp m t j : ℝ) = PEGeometricReference.rawHalf hp (m : ℝ) t j := by
  cases t <;> simp [rawHalfQ, PEGeometricReference.rawHalf, basisQ_cast]

theorem rawEmbedding_cast (hp : 3 ≤ p) (m : ℚ) (t : Birth) (i : Fin (p+p)) :
    (rawEmbedding hp m t i : ℝ) = pair (PEGeometricReference.rawHalf hp (m : ℝ) t) i := by
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
    simp only [rawEmbedding, pair, Fin.append_left, Fin.append_right, Rat.cast_neg, rawHalfQ_cast]

structure Plan (p L : ℕ) where
  hp : 3 ≤ p
  r : ℕ
  m : ℚ
  a : ℕ
  dmax : ℕ
  C : ℕ → ℚ
  M : ℕ → Fin L → ℚ
  first : Fin L
  radius : ℕ → ℚ
  /-- Approximation of the common positional coordinate at a zero-based position. -/
  offset : ℕ → ℚ

def rawStep (plan : Plan p L) (n : ℕ) (t : Birth) {N : ℕ} (past : Fin N → KV p p) :
    (Fin (N+1) → KV p p) × (Fin p → ℚ) :=
  firstHead plan.hp plan.r (plan.radius (N+1)) (rawEmbedding plan.hp plan.m t)
    (plan.offset N) plan.a n plan.dmax plan.C plan.M plan.first past

/-- Replay the raw prefix through the same numeric first-head entry used at
feedback. Cache updates never depend on later rows or their grids. -/
def rawCache (plan : Plan p L) (n : ℕ) : (N : ℕ) → (Fin N → Birth) → Fin N → KV p p
  | 0, _ => Fin.elim0
  | N+1, tokens =>
      (rawStep plan n (tokens (Fin.last N))
        (rawCache plan n N (fun j => tokens j.castSucc))).1

def promptCache (plan : Plan p L) {n : ℕ} (w : Fin n → Bool) : Fin (n+2) → KV p p :=
  rawCache plan n (n+2) (PEGeometricReference.prompt w)

/-- The actual EOS head output and cache, including its newly born entry. -/
def promptRun (plan : Plan p L) {n : ℕ} (w : Fin n → Bool) :
    (Fin (n+2) → KV p p) × (Fin p → ℚ) :=
  let tokens := PEGeometricReference.prompt w
  rawStep plan n (tokens (Fin.last (n+1)))
    (rawCache plan n (n+1) (fun j => tokens j.castSucc))

theorem promptRun_cache (plan : Plan p L) {n : ℕ} (w : Fin n → Bool) :
    (promptRun plan w).1 = promptCache plan w := rfl

theorem promptRun_read (plan : Plan p L) {n : ℕ} (w : Fin n → Bool) :
    let W := weights plan.hp plan.r
    let τ := peBudget (rowPrecision plan.a 2 n (n+2)) (plan.C (n+2)) (plan.M (n+2) plan.first)
    (promptRun plan w).2 = J3.certifiedHead τ (W.bounds (plan.radius (n+2))).V
      (projectQuery W (shifted (rawEmbedding plan.hp plan.m .eos) (plan.offset (n+1))))
        (promptCache plan w) := by
  have hEOS : PEGeometricReference.prompt w (Fin.last (n+1)) = .eos := by
    rw [← Fin.succ_last, PEGeometricReference.prompt, Fin.cases_succ, Fin.lastCases_last]
  unfold promptRun rawStep firstHead J3.certifiedProjectedOnline J3.certifiedHeadStep
  dsimp only
  rw [hEOS]
  have hCache := promptRun_cache plan w
  unfold promptRun rawStep firstHead J3.certifiedProjectedOnline J3.certifiedHeadStep at hCache
  dsimp only at hCache
  rw [hEOS] at hCache
  exact congrArg
    (J3.certifiedHead _ _ (projectQuery (weights plan.hp plan.r)
      (shifted (rawEmbedding plan.hp plan.m .eos) (plan.offset (n+1))))) hCache

def birthGrid (plan : Plan p L) (n j : ℕ) : ℕ :=
  PEOnlineCleanup.rowGrid plan.a 2 n (j+1) plan.dmax plan.C plan.M

def birthKV (plan : Plan p L) (n j : ℕ) (t : Birth) : KV p p :=
  roundKV (birthGrid plan n j)
    (projectKV (weights plan.hp plan.r) (shifted (rawEmbedding plan.hp plan.m t) (plan.offset j)))

theorem rawCache_birth (plan : Plan p L) (n : ℕ) (N : ℕ) (tokens : Fin N → Birth) (j : Fin N) :
    rawCache plan n N tokens j = birthKV plan n j.val (tokens j) := by
  induction N with
  | zero => exact Fin.elim0 j
  | succ N ih =>
    refine Fin.lastCases ?_ (fun k => ?_) j
    · rw [rawCache, rawStep, firstHead_current]
      rfl
    · rw [rawCache, rawStep, firstHead_old]
      exact ih (fun k => tokens k.castSucc) k

theorem promptCache_birth (plan : Plan p L) {n : ℕ} (w : Fin n → Bool) (j : Fin (n+2)) :
    promptCache plan w j = birthKV plan n j.val (PEGeometricReference.prompt w j) :=
  rawCache_birth plan n (n+2) _ j

theorem rawKey_offset (hp : 3 ≤ p) (r : ℕ) (m c : ℚ) (t : Birth) (i : Fin p) :
    (projectKV (weights hp r) (shifted (rawEmbedding hp m t) c)).key i =
      if i = digitLane hp then c else 0 := by
  rw [projectKey_mean]
  have hsum : (∑ j, rawEmbedding hp m t j) = 0 := by
    rw [Fin.sum_univ_add]
    simp only [rawEmbedding, Fin.append_left, Fin.append_right, Finset.sum_neg_distrib, add_neg_cancel]
  have hd : (0 : ℚ) < ((p+p : ℕ) : ℚ) := by exact_mod_cast (show 0 < p+p by omega)
  split
  · simp only [shifted, Finset.sum_add_distrib, hsum, zero_add, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_div_cancel_left₀ c hd.ne'
  · rfl

theorem birthKV_key (plan : Plan p L) (n j : ℕ) (t : Birth) (i : Fin p) :
    (birthKV plan n j t).key i =
      if i = digitLane plan.hp then J1.roundDown (birthGrid plan n j) (plan.offset j) else 0 := by
  unfold birthKV roundKV
  simp only [rawKey_offset]
  split <;> simp

theorem birthKV_key_lane_error (plan : Plan p L) (n j : ℕ) (t : Birth) (B e : ℝ)
    (hOffset : |(plan.offset j : ℝ) - PEGeometricReference.offset B j| ≤ e) :
    |((birthKV plan n j t).key (digitLane plan.hp) : ℝ) - PEGeometricReference.offset B j| <
      1 / (2:ℝ)^(birthGrid plan n j) + e := by
  rw [birthKV_key, if_pos rfl, J4.roundDown_cast]
  let c := (plan.offset j : ℝ)
  let bits := birthGrid plan n j
  obtain ⟨hbelow, hgrid⟩ := J1.roundDown_error bits c
  have hlocal : |J1.roundDown bits c - c| < 1 / (2:ℝ)^bits := by
    simpa only [abs_sub_comm (J1.roundDown bits c) c, abs_of_nonneg hbelow] using hgrid
  exact (abs_sub_le (J1.roundDown bits c) c (PEGeometricReference.offset B j)).trans_lt
    (add_lt_add_of_lt_of_le hlocal hOffset)

theorem rawValue_ideal (hp : 3 ≤ p) (r : ℕ) (m c : ℚ) (t : Birth) :
    let v := (projectKV (weights hp r) (shifted (rawEmbedding hp m t) c)).value
    ((v (digitLane hp) : ℝ), (v (bosLane hp) : ℝ)) = idealValues (m : ℝ) t := by
  let v := (projectKV (weights hp r) (shifted (rawEmbedding hp m t) c)).value
  change ((v (digitLane hp) : ℝ), (v (bosLane hp) : ℝ)) = _
  have hd : digitLane hp ≠ bosLane hp := by
    intro h
    have := congrArg Fin.val h
    simp [digitLane, bosLane] at this
  have hhalf (k : Fin p) : (PECleanupQ.halfDiffQ (rawEmbedding hp m t) k : ℝ) =
      A7.halfDiff (PEGeometricReference.physicalInput hp (m : ℝ) 1 0 t) k := by
    simp [PECleanupQ.halfDiffQ, A7.halfDiff, rawEmbedding_cast,
      PEGeometricReference.physicalInput, PEGeometricReference.offset]
  have h1 : v (digitLane hp) = PECleanupQ.halfDiffQ (rawEmbedding hp m t) (digitSlot hp) := by
    exact (projectValue_halfDiff hp r (rawEmbedding hp m t) c (digitLane hp)).trans (if_pos rfl)
  have h2 : v (bosLane hp) = PECleanupQ.halfDiffQ (rawEmbedding hp m t) (bosSlot hp) := by
    exact (projectValue_halfDiff hp r (rawEmbedding hp m t) c (bosLane hp)).trans
      ((if_neg hd.symm).trans (if_pos rfl))
  rw [h1, h2, hhalf, hhalf]
  exact PEGeometricReference.reference_value hp (m : ℝ) 1 0 t

theorem birthKV_good (plan : Plan p L) (n j : ℕ) (t : Birth) (hm : 2 ≤ plan.m) :
    PEGeometricNumeric.Good plan.hp (birthKV plan n j t).value := by
  unfold birthKV
  apply roundKV_good
  unfold PEGeometricNumeric.Good
  exact (rawValue_ideal plan.hp plan.r plan.m (plan.offset j) t).symm ▸
    ideal_good (by exact_mod_cast hm) t

theorem birthKV_value_lanes (plan : Plan p L) (n j : ℕ) (t : Birth) :
    let v := (birthKV plan n j t).value
    ((v (digitLane plan.hp) : ℝ), (v (bosLane plan.hp) : ℝ)) =
      writeBirth (birthGrid plan n j) (idealValues (plan.m : ℝ) t) := by
  unfold birthKV roundKV
  dsimp only
  rw [J4.roundDown_cast, J4.roundDown_cast]
  exact congrArg (writeBirth (birthGrid plan n j))
    (rawValue_ideal plan.hp plan.r plan.m (plan.offset j) t)

theorem birthKV_value_error (plan : Plan p L) (n j : ℕ) (t : Birth) :
    let v := (birthKV plan n j t).value
    let x := idealValues (plan.m : ℝ) t
    |(v (digitLane plan.hp) : ℝ) - x.1| < 1/(2:ℝ)^birthGrid plan n j ∧
      |(v (bosLane plan.hp) : ℝ) - x.2| < 1/(2:ℝ)^birthGrid plan n j := by
  dsimp only
  let bits := birthGrid plan n j
  have he := birthKV_value_lanes plan n j t
  have hscalar (x : ℝ) : |PEBirthRange.roundDown bits x - x| < 1/(2:ℝ)^bits := by
    obtain ⟨hlo, hhi⟩ := J1.roundDown_error bits x
    change |J1.roundDown bits x - x| < _
    rwa [abs_sub_comm, abs_of_nonneg hlo]
  have hd : ((birthKV plan n j t).value (digitLane plan.hp) : ℝ) =
      PEBirthRange.roundDown bits (idealValues (plan.m : ℝ) t).1 := congrArg Prod.fst he
  have hb : ((birthKV plan n j t).value (bosLane plan.hp) : ℝ) =
      PEBirthRange.roundDown bits (idealValues (plan.m : ℝ) t).2 := congrArg Prod.snd he
  rw [hd, hb]
  exact ⟨hscalar _, hscalar _⟩

theorem birthKV_value_off (plan : Plan p L) (n j : ℕ) (t : Birth) (i : Fin p)
    (hd : i ≠ digitLane plan.hp) (hb : i ≠ bosLane plan.hp) :
    (birthKV plan n j t).value i = 0 := by
  unfold birthKV roundKV
  change J1.roundDown _ ((projectKV (weights plan.hp plan.r)
    (shifted (rawEmbedding plan.hp plan.m t) (plan.offset j))).value i) = 0
  rw [projectValue_halfDiff, if_neg hd, if_neg hb, J1.roundDown_zero]

theorem birthKV_value_norm_le_one (plan : Plan p L) (n j : ℕ) (t : Birth) (hm : 2 ≤ plan.m) :
    ‖realVector (birthKV plan n j t).value‖ ≤ 1 := by
  let v := (birthKV plan n j t).value
  let d := digitLane plan.hp
  let b := bosLane plan.hp
  obtain ⟨hd0, hb0, hsum⟩ := birthKV_good plan n j t hm
  change (0:ℝ) ≤ (v d : ℝ) at hd0
  change (0:ℝ) ≤ (v b : ℝ) at hb0
  change (v d : ℝ) + (v b : ℝ) ≤ 1 at hsum
  have hdb : d ≠ b := by
    intro h
    have := congrArg Fin.val h
    simp [d, b, digitLane, bosLane] at this
  have hcoord (i : Fin p) : |(v i : ℝ)| =
      (if i = d then (v d : ℝ) else 0) + (if i = b then (v b : ℝ) else 0) := by
    by_cases hd : i = d
    · subst i
      simp [hdb, abs_of_nonneg hd0]
    · by_cases hb : i = b
      · subst i
        simp [hdb.symm, abs_of_nonneg hb0]
      · have hz : v i = 0 := birthKV_value_off plan n j t i hd hb
        simp [hd, hb, hz]
  apply (I4.norm_cast_le_biasBound v).trans
  rw [I4.biasBound, Rat.cast_sum]
  simp only [Rat.cast_abs, hcoord, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  exact hsum

theorem promptCache_good (plan : Plan p L) {n : ℕ} (w : Fin n → Bool) (hm : 2 ≤ plan.m) :
    ∀ j, PEGeometricNumeric.Good plan.hp (promptCache plan w j).value := by
  intro j
  rw [promptCache_birth]
  exact birthKV_good plan n j.val _ hm

private def examplePlan : Plan 4 1 where
  hp := by decide
  r := 2
  m := 4
  a := 1
  dmax := 8
  C := fun _ => 1
  M := fun _ _ => 1
  first := 0
  radius := fun _ => 3
  offset := fun j => -((j+1 : ℕ) : ℚ) / 3

-- The BOS key retains its birth grid. The EOS read sees both source lanes
-- of a one-digit prompt, while an empty prompt reads only the BOS lane.
#guard (promptCache examplePlan (![true]) 0).key 0 =
  J1.roundDown (birthGrid examplePlan 1 0) (-1/3)
#guard (promptCache examplePlan (![true]) 0).key 0 ≠
  J1.roundDown (birthGrid examplePlan 1 2) (-1/3)
#guard (promptCache examplePlan (![true]) 1).value 0 = 1/2
#guard (promptRun examplePlan (![true])).2 0 > 0 ∧ (promptRun examplePlan (![true])).2 1 > 0
#guard (promptRun examplePlan (![] : Fin 0 → Bool)).2 0 = 0 ∧
  (promptRun examplePlan (![] : Fin 0 → Bool)).2 1 > 0

#print axioms rawEmbedding_cast
#print axioms promptRun_cache
#print axioms promptRun_read
#print axioms rawCache_birth
#print axioms promptCache_birth
#print axioms birthKV_key
#print axioms birthKV_key_lane_error
#print axioms rawValue_ideal
#print axioms birthKV_value_lanes
#print axioms birthKV_value_error
#print axioms birthKV_value_off
#print axioms birthKV_value_norm_le_one
#print axioms promptCache_good

end CoconutDecember.PEGeometricPrefix
