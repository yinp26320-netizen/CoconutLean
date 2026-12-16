import Coconut.C7FixedTrialToRecords
import Coconut.ReferenceLoaderCost
import Coconut.MomentCoefficientMacroCost
import Coconut.ParameterEvaluationPrecision
import Coconut.PositiveQueryCalibration
import Coconut.F4ClippedRatio
import Coconut.F4FixedFeedbackSchedule

/-! Fixed-program accounting for G.5 (145-page manuscript, pp. 120–122).

The cutoff for captures is an absolute position.  The sharper time is the
number of feedback passes through installation, excluding the raw prompt
and the first target transition.  Open ordinary-mode costs below refer to
individual operations of ReferenceLoaderCost, with no hypothesis on the
elapsed time of a complete moment or of the whole schedule. -/

namespace Coconut.G5SharpLoadTime

open ReferenceLoaderCost DecodePrecisionSchedule ParameterEvaluationPrecision
open ConstantParserPrefixCost LoaderPrefixBudget CaptureAnchorPrecision

set_option maxHeartbeats 800000

/-- The constants of G.4 are fixed before the search.  The per-operation
rate in G.5 may depend on the resulting exponent. -/
structure Program where
  init : ℕ
  stage : ℕ
  setup : ℕ
  close : ℕ
  fields : FixedFields
  rate : ℕ

def Program.sigma (P : Program) := fixedExponent P.init P.stage P.setup P.close

def Program.payloads (P : Program) := sixPayloads P.fields P.sigma

def logN (n : ℕ) := Nat.clog 2 (n+2)
def anchor (p σ n : ℕ) := anchorBits p (positionBudget (n+2) σ)
def waitCount (p n : ℕ) := SeedCounter.rounds p (queryBits p n)
def rootTerms (p n : ℕ) :=
  8*p*(PositiveQueryCalibration.localBits p (queryBits p n) + Nat.clog 2 p + 5)
def rootBits (p n : ℕ) :=
  PositiveQueryCalibration.localBits p (queryBits p n) + 3 + 2 * Nat.clog 2 (rootTerms p n + 1)
def ratioRounds (p σ n : ℕ) := F4ClippedRatio.rounds (anchor p σ n) (queryBits p n)
def ratioBits (p σ n : ℕ) := F4ClippedRatio.workBits n (anchor p σ n) (queryBits p n)

private theorem log_pos (n : ℕ) : 0 < logN n :=
  Nat.clog_pos (by decide : 1 < 2) (by omega : 2 ≤ n+2)

private theorem clog_self (x : ℕ) : Nat.clog 2 x ≤ x :=
  (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr (Nat.le_of_lt Nat.lt_two_pow_self)

private theorem scaled_add {a b x : ℕ} (h : a ≤ b*x) (hx : 0 < x) (k : ℕ) :
    a+k ≤ (b+k)*x := by
  rw [Nat.add_mul]
  exact Nat.add_le_add h (Nat.le_mul_of_pos_right _ hx)

/-- The same effective width bounds the three G.3 requests and both
D.3 tolerances.  In particular it retains one factor of log N. -/
def widthFactor (p : ℕ) := 3 * (17 + Nat.clog 2 p) + 3

private theorem request_bound (p n : ℕ) :
    requestWidth p n + 1 ≤ widthFactor p * ((n+2) * logN n) := by
  have hL := log_pos n
  have base : 12 + Nat.clog 2 p + 5 * logN n ≤ (17 + Nat.clog 2 p) * logN n := by
    have h := Nat.le_mul_of_pos_right (12 + Nat.clog 2 p) hL
    rw [Nat.add_mul] at h ⊢
    omega
  have hmain := Nat.mul_le_mul (show n+6 ≤ 3*(n+2) by omega) base
  have ht := Nat.le_mul_of_pos_right (n+2) hL
  change (n+6)*(12 + Nat.clog 2 p + 5 * logN n) + 2*n + 1 ≤ _
  unfold widthFactor
  calc
    _ ≤ 3*(n+2)*((17 + Nat.clog 2 p)*logN n) + 3*((n+2)*logN n) := by omega
    _ = _ := by ring

theorem precision_widths (p n : ℕ) (hn : 0 < n) :
    let W := widthFactor p * ((n+2) * logN n)
    queryBits p n ≤ W ∧ accumulatorBits p n ≤ W ∧ coefficientBits n ≤ W ∧
      nodeBits p n ≤ W ∧ weightBits p n ≤ W := by
  intro W
  obtain ⟨hnode, hweight, hoperands⟩ := requestWidths_le p n hn
  have hwidth : requestWidth p n + 1 ≤ W := request_bound p n
  have hT := Nat.le_pow_clog (by decide : 1 < 2) (coefficientThreshold n)
  have hA : toleranceDenominator n ≤ 2^coefficientBits n :=
    (Nat.le_mul_of_pos_left _ (show 0 < 4*n by omega)).trans hT
  have hB : n ≤ 2^coefficientBits n := by
    have hd : 0 < toleranceDenominator n := by unfold toleranceDenominator; positivity
    exact (show n ≤ 4*n by omega).trans ((Nat.le_mul_of_pos_right _ hd).trans hT)
  have hC : coefficientBound p n + 1 ≤ 4*n*(vandermondeBound p n + 1) := by
    unfold coefficientBound
    nlinarith
  have hquery : queryThreshold p n ≤ weightThreshold p n := by
    unfold queryThreshold weightThreshold
    calc
      _ ≤ 8*(4*n*(vandermondeBound p n + 1))*2^coefficientBits n :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ hC) hA
      _ ≤ _ := by
        apply Nat.mul_le_mul_right
        nlinarith
  have hscale : scaleThreshold p n ≤ weightThreshold p n := by
    unfold scaleThreshold weightThreshold
    calc
      _ ≤ 4*n*(4*n*(vandermondeBound p n+1)) := Nat.mul_le_mul_left _ hC
      _ = 16*n*(vandermondeBound p n+1)*n := by ring
      _ ≤ _ := Nat.mul_le_mul (by nlinarith) hB
  have hcoeff : coefficientBits n ≤ W := by
    apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
    exact (hoperands (coefficientThreshold n) (by simp)).le.trans
      (Nat.pow_le_pow_right (by decide) hwidth)
  have hweight' : weightBits p n ≤ W := by omega
  exact ⟨(Nat.clog_mono_right 2 hquery).trans hweight',
    (Nat.clog_mono_right 2 hscale).trans hweight', hcoeff, by omega, hweight'⟩

def prepFactor (p : ℕ) := widthFactor p + (3 * Nat.clog 2 p + 17)
def termFactor (p : ℕ) := 8*p*prepFactor p
def rootFactor (p : ℕ) := prepFactor p + 4 + 2*(termFactor p + 1)

theorem query_widths (p n : ℕ) (hn : 0 < n) :
    let x := (n+2)*logN n
    waitCount p n + 4 ≤ prepFactor p * x ∧
      rootTerms p n ≤ termFactor p * x ∧ rootBits p n + 1 ≤ rootFactor p * x := by
  intro x
  have hx : 0 < x := Nat.mul_pos (by omega) (log_pos n)
  have ht : queryBits p n ≤ widthFactor p * x := (precision_widths p n hn).1
  have hb : queryBits p n + (3 * Nat.clog 2 p + 17) ≤ prepFactor p * x :=
    scaled_add ht hx _
  have hterm : rootTerms p n ≤ termFactor p * x := by
    unfold rootTerms termFactor PositiveQueryCalibration.localBits
    rw [Nat.mul_assoc (8*p)]
    exact Nat.mul_le_mul_left _ (by omega)
  refine ⟨?_, hterm, ?_⟩
  · unfold waitCount SeedCounter.rounds
    omega
  · have hlog := (clog_self (rootTerms p n + 1)).trans (scaled_add hterm hx 1)
    have hb4 := scaled_add hb hx 4
    unfold rootBits rootFactor PositiveQueryCalibration.localBits
    rw [Nat.add_mul, Nat.mul_assoc 2]
    omega

def ratioFactor (p σ : ℕ) :=
  6 + 3 * Nat.clog 2 p + 2 * (σ + 9) + Nat.clog 2 (widthFactor p + 2) + 3

def workFactor (p σ : ℕ) := widthFactor p + 2 * ratioFactor p σ + 8

theorem ratio_widths (p σ n : ℕ) (hn : 0 < n) :
    ratioRounds p σ n + 1 ≤ ratioFactor p σ * logN n ∧
      ratioBits p σ n + 1 ≤ workFactor p σ * ((n+2)*logN n) := by
  have hL := log_pos n
  have hN : n+2 ≤ 2^logN n := Nat.le_pow_clog (by decide : 1 < 2) _
  have hLog : logN n ≤ n+2 := clog_self _
  have hab : Nat.clog 2 (positionBudget (n+2) σ) ≤ σ + logN n*9 := by
    apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
    rw [pow_add, pow_mul]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hN _)
  have ht := (precision_widths p n hn).1
  have hlogt : Nat.clog 2 (queryBits p n+2) ≤ Nat.clog 2 (widthFactor p+2) + logN n*2 := by
    apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
    rw [pow_add, pow_mul, sq]
    exact (scaled_add ht (Nat.mul_pos (by omega) hL) 2).trans
      (Nat.mul_le_mul (Nat.le_pow_clog (by decide) _) (Nat.mul_le_mul hN (hLog.trans hN)))
  have hrounds : ratioRounds p σ n + 1 ≤ ratioFactor p σ * logN n := by
    have ha := anchorBits_le p (positionBudget (n+2) σ)
    have hc := Nat.le_mul_of_pos_right
      (6 + 3 * Nat.clog 2 p + 2 * σ + Nat.clog 2 (widthFactor p + 2) + 1) hL
    unfold ratioRounds F4ClippedRatio.rounds anchor ratioFactor
    simp only [Nat.add_mul, Nat.mul_assoc] at hc ⊢
    omega
  refine ⟨hrounds, ?_⟩
  have hln : Nat.clog 2 n ≤ logN n := Nat.clog_mono_right 2 (by omega : n ≤ n+2)
  have hlong := Nat.le_mul_of_pos_left (logN n) (by omega : 0 < n+2)
  have hr := hrounds.trans (Nat.mul_le_mul_left _ hlong)
  change queryBits p n + 2 * ratioRounds p σ n + Nat.clog 2 n + 6 + 1 ≤ _
  unfold workFactor
  rw [Nat.add_mul, Nat.add_mul, Nat.mul_assoc 2]
  omega


/-- F.2 and F.3 use the actual round index and the same integer table as
the schedule. No coefficient program is called on the empty branch. -/
def coefficientMacros (s : ℕ) : {n : ℕ} → (Fin n → ℤ) → (Fin n → ℕ) → (Fin n → ℕ) → Fin n → ℕ
  | 0, _, _, _, r => Fin.elim0 r
  | m+1, nodes, num, bits, r =>
    (MomentCoefficientMacroCost.runCounted s (coefficientBits (m+1) + 3) r.val nodes num bits).2.macros

private theorem macros_le {n : ℕ} (s : ℕ) (nodes : Fin n → ℤ) (num bits : Fin n → ℕ)
    (r : Fin n) : coefficientMacros s nodes num bits r ≤ 44*(n+2)*(n+2) := by
  cases n with
  | zero => exact Fin.elim0 r
  | succ m =>
    exact (MomentCoefficientMacroCost.runCounted_macros_le s (coefficientBits (m+1) + 3)
      r.val nodes num bits).2.trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (by omega))

def scan (P : Program) (n : ℕ) := P.rate * (n+2)^4 * logN n
def extra (P : Program) (n : ℕ) := (n+2)^2 * scan P n
def unitCost (n : ℕ) := (n+2)^6 * logN n^2

open F4FixedFeedbackSchedule

private theorem expansion_time (a : ℕ) (bs : List Bool) :
    BinaryInput.ticks a bs + a ≤ (a+3) * 2^bs.length := by
  induction bs generalizing a with
  | nil =>
    simp [BinaryInput.ticks]
    omega
  | cons b bs ih =>
    have h := ih (2*a+b.toNat)
    have hb : b.toNat ≤ 1 := by cases b <;> decide
    have hp := Nat.two_pow_pos bs.length
    have hh := Nat.mul_le_mul_right (2^bs.length) hb
    rw [BinaryInput.ticks, List.length_cons, pow_succ]
    simp only [Nat.add_mul, Nat.mul_assoc, Nat.one_mul] at h hh ⊢
    rw [Nat.mul_comm (2^bs.length) 2, ← Nat.mul_assoc a, Nat.mul_comm a 2, Nat.mul_assoc 2 a]
    omega

private theorem binary_time (k : ℕ) : binaryTicks k ≤ 6*(k+1) := by
  have ht := expansion_time 0 (binary k)
  rw [binary_length, pow_succ] at ht
  have hk : 2^k.log2 ≤ k+1 := by
    by_cases h : k = 0
    · subst k; rw [Nat.log2_zero]; decide
    · exact (Nat.log2_self_le h).trans (Nat.le_succ k)
  unfold binaryTicks
  omega

/-- Actual endpoint clock of Joined.run_binary_exit, including both
binary counters. The input here is the number of F.4 rounds, not n. -/
theorem ratio_core_time (u d : ℕ) : Joined.totalPasses u d ≤ 11*((d+1)*(u+1)) := by
  have hpair : binaryPairTicks u d ≤ 6*((d+1)*(u+1)) := by
    exact max_le ((binary_time u).trans (Nat.mul_le_mul_left _
      (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))))
      ((binary_time d).trans (Nat.mul_le_mul_left _
        (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))))
  have hround : roundSteps u ≤ 5*(u+1) := by
    unfold roundSteps F4SquareProductGates.squarePrecision F4SquareProductGates.productPrecision
    omega
  have h := Nat.mul_le_mul_left d hround
  unfold Joined.totalPasses
  nlinarith

private theorem division_time (P : Program) (u d n t : ℕ)
    (h : ∃ overhead, t = overhead + Joined.totalPasses u d ∧
       overhead ≤ (d+1)*(u+1)*scan P n) :
    t ≤ (d+1)*(u+1)*((P.rate+11)*(n+2)^4*logN n) := by
  obtain ⟨k, rfl, hk⟩ := h
  have hl : 0 < (n+2)^4 * logN n := Nat.mul_pos (Nat.pow_pos (by omega)) (log_pos n)
  have hcore := (ratio_core_time u d).trans (Nat.le_mul_of_pos_right _ hl)
  apply (Nat.add_le_add hk hcore).trans
  unfold scan
  exact le_of_eq (by ring)

/-- Local obligations of the physical implementations. A scan charges the
long tape. The two private PREP loops use a different (log-free) charge.
WAIT is an equality, with the four fixed passes charged by the ledger.
The Joined binary loop is timed separately from the operations that
establish its entry, transport the result and clean up. -/
structure RoundClocks (P : Program) (p s : ℕ) {n : ℕ} (nodes : Fin n → ℤ)
    (num bits : Fin n → ℕ) (r : Fin n) (c : MomentTiming) : Prop where
  coefficient : c.productInit + elapsed (tableWrites s (Array.ofFn nodes) c.tableWrite) +
      c.syntheticAndRound ≤ coefficientMacros s nodes num bits r * (scan P n * logN n)
  evaluations : c.nodeWeight ≤ n * (max (nodeBits p n) (weightBits p n) + 1) * scan P n
  preparation : c.prepareQuery ≤
    ((waitCount p n+1)^2 + rootTerms p n * (rootBits p n+1)) * (P.rate*(n+2)^4) + extra P n
  waiting : c.waitDoublings = waitCount p n
  division : ∃ overhead,
    c.ratio = overhead + Joined.totalPasses (ratioBits p P.sigma n) (ratioRounds p P.sigma n) ∧
    overhead ≤ (ratioRounds p P.sigma n+1) * (ratioBits p P.sigma n+1) * scan P n
  controls : c.accumulatorInput + c.roundCounter + c.roundAdvance ≤ extra P n

def stageFactor (P : Program) (p : ℕ) :=
  44*P.rate + (widthFactor p+1)*P.rate +
  ((prepFactor p^2 + termFactor p*rootFactor p)*P.rate + P.rate) +
  prepFactor p + ratioFactor p P.sigma*workFactor p P.sigma*(P.rate+11) + P.rate + 1

private theorem extra_le (P : Program) (n : ℕ) : extra P n ≤ P.rate * unitCost n := by
  unfold extra scan unitCost
  calc
    _ = P.rate * ((n+2)^6 * logN n) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
      (Nat.le_self_pow (by decide : 2 ≠ 0) _))

private theorem small_le (n : ℕ) : (n+2)*logN n ≤ unitCost n :=
  Nat.mul_le_mul (Nat.le_self_pow (by decide : 6 ≠ 0) _) (Nat.le_self_pow (by decide : 2 ≠ 0) _)

private theorem unit_pos (n : ℕ) : 0 < unitCost n :=
  (Nat.mul_pos (by omega) (log_pos n)).trans_le (small_le n)

private theorem elapsed_append (a b : List Event) :
    elapsed (a ++ b) = elapsed a + elapsed b := by simp [elapsed]
private theorem elapsed_cons (a : Event) (b : List Event) :
    elapsed (a :: b) = a.passes + elapsed b := by simp [elapsed]
private theorem elapsed_nil : elapsed [] = 0 := rfl
private theorem elapsed_replicate (op : Operation) (k : ℕ) :
    elapsed (List.replicate k ⟨op,1⟩) = k := by simp [elapsed]

/-- One moment, including its own product table and final accumulation. -/
theorem stage_time (P : Program) (p s : ℕ) {n : ℕ} (nodes : Fin n → ℤ)
    (num bits : Fin n → ℕ) (r : Fin n) (c : MomentTiming)
    (h : RoundClocks P p s nodes num bits r c) :
    elapsed (momentStage s (Array.ofFn nodes) c) ≤ stageFactor P p * unitCost n := by
  have hn := Nat.zero_lt_of_lt r.isLt
  have hx := Nat.mul_pos (by omega : 0 < n+2) (log_pos n)
  have hc := h.coefficient.trans (Nat.mul_le_mul_right _ (macros_le s nodes num bits r))
  obtain ⟨_, _, _, hnode, hw⟩ := precision_widths p n hn
  have he := h.evaluations.trans (Nat.mul_le_mul_right _
    (Nat.mul_le_mul (show n ≤ n+2 by omega) (scaled_add (max_le hnode hw) hx 1)))
  obtain ⟨hm, ht, hu⟩ := query_widths p n hn
  have hprep := h.preparation.trans (Nat.add_le_add (Nat.mul_le_mul_right _
    (Nat.add_le_add (Nat.pow_le_pow_left ((show waitCount p n+1 ≤ waitCount p n+4 by omega).trans hm) 2)
      (Nat.mul_le_mul ht hu))) (extra_le P n))
  have hwait := hm.trans (Nat.mul_le_mul_left _ (small_le n))
  obtain ⟨hr, hb⟩ := ratio_widths p P.sigma n hn
  have hdiv := (division_time P _ _ n c.ratio h.division).trans (Nat.mul_le_mul_right _
    (Nat.mul_le_mul (hr.trans (Nat.mul_le_mul_left _ (show logN n ≤ n+2 from clog_self _))) hb))
  have hall := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add (Nat.add_le_add hc he) hprep) hwait) hdiv)
    (h.controls.trans (extra_le P n))) (unit_pos n)
  simp only [momentStage, elapsed_append, elapsed_cons, elapsed_nil, afterReady_passes, h.waiting]
  change _ + 1 ≤ _ at hall
  unfold stageFactor unitCost scan at *
  convert hall using 1 <;> ring


/-- No obligations on unused operations: in particular an empty word
needs neither a write of V nor any precision, ratio or decoder clock. -/
structure LocalClocks (P : Program) (p s : ℕ) {n : ℕ} (nodes : Fin n → ℤ)
    (num bits : Fin n → ℕ) (c : Timing n) : Prop where
  budget : 0 < n → c.writeBudget ≤ P.rate * (P.sigma + logN n + 2)^2
  setup : 0 < n → c.setup ≤ extra P n
  stages : ∀ r, RoundClocks P p s nodes num bits r (c.moments r)
  finishing : 0 < n → c.rescaleControl + c.offsetControl + c.releaseDecoder + c.cleanup ≤ extra P n
  decode : ∀ j, c.decodeControl j ≤ (n+2) * scan P n
  empty : n = 0 → c.emptyCleanup ≤ P.rate

private theorem elapsed_flatten (a : List (List Event)) :
    elapsed a.flatten = (a.map elapsed).sum := by
  induction a with
  | nil => rfl
  | cons t ts ih => simp only [List.flatten_cons, elapsed_append, ih, List.map_cons, List.sum_cons]

private theorem loop_time {n : ℕ} (body : Fin n → List Event) (b : ℕ)
    (h : ∀ j, elapsed (body j) ≤ b) : ((List.ofFn body).map elapsed).sum ≤ n * b := by
  have hl := List.sum_le_card_nsmul ((List.ofFn body).map elapsed) b (by
    intro d hd
    obtain ⟨events, hevents, rfl⟩ := List.mem_map.mp hd
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hevents
    exact h i)
  simpa only [List.length_map, List.length_ofFn, smul_eq_mul] using hl

private theorem decoder_time (P : Program) {n : ℕ} (c : Timing n)
    (h : ∀ j, c.decodeControl j ≤ (n+2) * scan P n) :
    elapsed (decoderRounds c).flatten ≤ P.rate * unitCost n + 3*n := by
  rw [elapsed_flatten]
  have hloop : ((decoderRounds c).map elapsed).sum ≤ n*((n+2)*scan P n + 3) := by
    apply loop_time
    intro j
    exact Nat.add_le_add_right (h j) 3
  rw [Nat.mul_add, Nat.mul_comm n 3, ← Nat.mul_assoc] at hloop
  have hstep : n * (n+2) * scan P n ≤ extra P n := by
    unfold extra
    rw [sq]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
  exact hloop.trans (Nat.add_le_add_right (hstep.trans (extra_le P n)) _)

def closingFactor (P : Program) (p : ℕ) := 2*P.rate + widthFactor p + 6

private theorem closing_time (P : Program) (p s : ℕ) {n : ℕ} (nodes : Fin n → ℤ)
    (num bits : Fin n → ℕ) (c : Timing n) (h : LocalClocks P p s nodes num bits c) :
    elapsed (closingEvents p c) ≤ closingFactor P p * unitCost n := by
  have hu := unit_pos n
  have he := Nat.le_mul_of_pos_right P.rate hu
  unfold closingFactor
  rw [Nat.add_mul, Nat.add_mul, Nat.mul_assoc]
  by_cases hn : n = 0
  · have hc := h.empty hn
    simp only [closingEvents, if_pos hn, elapsed_cons, elapsed_nil]
    omega
  · have hn' := Nat.pos_of_ne_zero hn
    have hc := (h.finishing hn').trans (extra_le P n)
    have hd := decoder_time P c h.decode
    have hr := (precision_widths p n hn').2.1.trans (Nat.mul_le_mul_left _ (small_le n))
    have hsmall := (Nat.le_mul_of_pos_right (n+2) (log_pos n)).trans (small_le n)
    simp only [closingEvents, if_neg hn, elapsed_append, elapsed_cons, elapsed_nil, elapsed_replicate]
    omega

def budgetFactor (P : Program) := P.rate * (P.sigma+3)^2

private theorem budget_time (P : Program) (n : ℕ) :
    P.rate * (P.sigma + logN n + 2)^2 ≤ budgetFactor P * unitCost n := by
  have hL : logN n ≤ n+2 := clog_self _
  have hσ := Nat.le_mul_of_pos_right P.sigma (by omega : 0 < n+2)
  have hw : P.sigma + logN n + 2 ≤ (P.sigma+3)*(n+2) := by rw [Nat.add_mul]; omega
  have hs : (n+2)^2 ≤ unitCost n :=
    (Nat.pow_le_pow_right (by omega : 0 < n+2) (by decide : 2 ≤ 6)).trans
      (Nat.le_mul_of_pos_right _ (Nat.pow_pos (log_pos n)))
  apply (Nat.mul_le_mul_left P.rate (Nat.pow_le_pow_left hw 2)).trans
  rw [Nat.mul_pow, ← Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ hs

def lengthFactor (P : Program) := parserTicks P.payloads + 32*C7R7Loader.publicationCoefficient

private theorem length_time (P : Program) (n : ℕ) :
    parserTicks P.payloads + C7R7Loader.publicationCoefficient * C7R5Sizes.L (n+2)^5 ≤
      lengthFactor P * unitCost n := by
  have ht := (F4ReciprocalBitStream.ceilLog2_le_iff (n+2+1) (n+2)).mpr
    (Nat.lt_two_pow_self (n := n+2))
  have hl : C7R5Sizes.L (n+2) ≤ 2*(n+2) := by unfold C7R5Sizes.L; omega
  have hs : (n+2)^5 ≤ unitCost n :=
    (Nat.pow_le_pow_right (by omega : 0 < n+2) (by decide : 5 ≤ 6)).trans
      (Nat.le_mul_of_pos_right _ (Nat.pow_pos (log_pos n)))
  unfold lengthFactor
  rw [Nat.add_mul]
  refine Nat.add_le_add (Nat.le_mul_of_pos_right _ (unit_pos n)) ?_
  apply (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hl 5)).trans
  rw [Nat.mul_pow, ← Nat.mul_assoc, Nat.mul_comm C7R7Loader.publicationCoefficient]
  exact Nat.mul_le_mul_left _ hs


/-- These constants do not depend on the word, the integer nodes or the timings. -/
def Program.D (P : Program) (p : ℕ) :=
  lengthFactor P + budgetFactor P + P.rate + stageFactor P p + closingFactor P p
def Program.C (P : Program) (p : ℕ) := 3 * 2^8 * P.D p

private theorem init_time (P : Program) (p s : ℕ) {n : ℕ} (nodes : Fin n → ℤ)
    (num bits : Fin n → ℕ) (c : Timing n) (h : LocalClocks P p s nodes num bits c)
    (hl : c.parseConstants + c.recoverLength ≤
      parserTicks P.payloads + C7R7Loader.publicationCoefficient * C7R5Sizes.L (n+2)^5) :
    let a := referenceSchedule p s nodes c
    elapsed a.init + elapsed a.setup ≤
      n+2 + (lengthFactor P + budgetFactor P + P.rate) * unitCost n := by
  have hlen := hl.trans (length_time P n)
  rw [Nat.add_mul, Nat.add_mul]
  by_cases he : n = 0
  · simp only [referenceSchedule, if_pos he, elapsed_append, elapsed_cons, elapsed_nil]
    omega
  · have hb := (h.budget (Nat.pos_of_ne_zero he)).trans (budget_time P n)
    have hs := (h.setup (Nat.pos_of_ne_zero he)).trans (extra_le P n)
    simp only [referenceSchedule, if_neg he, elapsed_append, elapsed_cons, elapsed_nil]
    omega

/-- Exact G.5 accounting from the length clock and operation clocks.
In the empty case the two loops are genuinely empty and installation costs one. -/
theorem sharp_load_time (P : Program) (p s : ℕ) {n : ℕ} (nodes : Fin n → ℤ)
    (num bits : Fin n → ℕ) (c : Timing n) (h : LocalClocks P p s nodes num bits c)
    (hl : c.parseConstants + c.recoverLength ≤
      parserTicks P.payloads + C7R7Loader.publicationCoefficient * C7R5Sizes.L (n+2)^5) :
    (referenceSchedule p s nodes c).handoffPosition - (n+2) ≤ P.D p * (n+2)^7 * logN n^2 := by
  let a := referenceSchedule p s nodes c
  have hs : (a.stages.map elapsed).sum ≤ n * (stageFactor P p * unitCost n) :=
    loop_time (fun i => momentStage s (Array.ofFn nodes) (c.moments i)) _
      (fun i => stage_time P p s nodes num bits i _ (h.stages i))
  have hi := init_time P p s nodes num bits c h hl
  have hc := closing_time P p s nodes num bits c h
  have hN : 0 < n+2 := by omega
  have ht := Nat.add_le_add (Nat.add_le_add
    (hi.trans (Nat.add_le_add_left (Nat.le_mul_of_pos_left _ hN) _))
    (hs.trans (Nat.mul_le_mul_right _ (show n ≤ n+2 by omega))))
    (hc.trans (Nat.le_mul_of_pos_left _ hN))
  apply Nat.sub_le_iff_le_add.mpr
  apply ht.trans
  unfold Program.D unitCost
  exact le_of_eq (by ring)

private theorem log_induction (k : ℕ) : (k+1)^2 ≤ 3 * 2^k := by
  induction k with
  | zero => decide
  | succ k ih =>
    by_cases h : k < 2
    · interval_cases k <;> decide
    rw [pow_succ (2 : ℕ) k]
    nlinarith

theorem log_square (n : ℕ) : logN n ^ 2 ≤ 3*(n+2) := by
  have h := log_induction (logN n).pred
  rw [← Nat.succ_eq_add_one, Nat.succ_pred_eq_of_pos (log_pos n)] at h
  exact h.trans (Nat.mul_le_mul_left _
    (Nat.pow_pred_clog_lt_self (by decide : 1 < 2) (by omega : 1 < n+2)).le)

/-- The shorter horizon of Theorems 3 and 4. V is still used in the
precision of each capture, including in the ratio clock above. -/
theorem polynomial_deadline (P : Program) (p n : ℕ) :
    P.D p * (n+2)^7 * logN n^2 ≤ P.C p * (n+1)^8 := by
  calc
    _ ≤ P.D p * (n+2)^7 * (3*(n+2)) := Nat.mul_le_mul_left _ (log_square n)
    _ = 3 * P.D p * (n+2)^8 := by ring
    _ ≤ 3 * P.D p * (2*(n+1))^8 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    _ = _ := by unfold Program.C; ring


/-- Preserve the absolute cutoff separately. The four G.4 obligations are
uniform coarse implementation bounds. No sharp estimate enters this proof.
Even if the prefix would be cut during a stage it cannot fill V. -/
theorem coarse_cutoff (P : Program) (p s : ℕ) {n : ℕ} (hn : 1 ≤ n)
    (nodes : Fin n → ℤ) (c : Timing n) :
    let a := referenceSchedule p s nodes c
    let V := positionBudget (n+2) P.sigma
    let S := P.stage * prefixWidth (n+2) P.sigma ^ 8
    elapsed a.init ≤ P.init * (P.sigma+1)^2 * (n+2)^6 →
    elapsed a.setup ≤ P.setup * S →
    (∀ j, elapsed (momentStage s (Array.ofFn nodes) (c.moments j)) ≤ S) →
    elapsed a.closing ≤ P.close * S →
    19 ≤ P.sigma ∧ (∀ f, 4 * a.prefixPosition f ≤ V) ∧ a.handoffPosition < V := by
  intro a V S hi hs hr hc
  have hcut (f : ℕ) : 4 * a.prefixPosition f ≤ V :=
    schedulePrefix_budget hn p s nodes c P.init P.stage P.setup P.close f hi hs hr hc
  refine ⟨(LoaderBudgetSearch.firstBudgetExponent_spec
    (P.init + (P.setup+P.close+1)*P.stage + 1)).1, hcut, ?_⟩
  have h := hcut V
  rw [schedulePrefix_elapsed] at h
  have hv : 0 < V := Nat.mul_pos (Nat.two_pow_pos _) (Nat.pow_pos (by omega))
  omega

private def withClock {n : ℕ} (c : Timing n) (a b : ℕ) : Timing n :=
  { c with parseConstants := a, recoverLength := b }

/-- Charge exactly the combined parser and length interval through the first
consumption. The split is an accounting convention capped by the observed
interval. Only the sum of the two entries is used. -/
def onPublication (P : Program) {n : ℕ} (c : Timing n) (i : ℕ) : Timing n :=
  withClock c (min (parserTicks P.payloads) (i+1)) (i+1 - parserTicks P.payloads)

theorem publication_elapsed (P : Program) {n : ℕ} (c : Timing n) (i : ℕ) :
    (onPublication P c i).parseConstants + (onPublication P c i).recoverLength = i+1 := by
  simp only [onPublication, withClock]
  omega

open C7R6Recirculate (ports rows)
open C7R7BinaryPublish (nativeBody rawWidth radius)
open C7R6SearchBank (readAt)
open C7SameNetworkBoot (readerWidth)
open C7FixedTrialToRecords.Round2Output (Published)
open C7R6ThresholdProgram (program Q K)
open C7R7ThresholdNative (entry inputPort outputPort)

set_option maxRecDepth 8500
set_option maxHeartbeats 1800000

private theorem add_publication_clock {n i a b d : ℕ}
    (ht : n+2+(i+1) ≤ n+2+a+(48*b+411)*d) : i+1 ≤ a + (48*b+411)*d := by
  rw [Nat.add_assoc (n+2) a] at ht
  exact Nat.le_of_add_le_add_left ht

private theorem empty_clock (p s i a b : ℕ) (nodes : Fin 0 → ℤ) (c : Timing 0)
    (ht : a+b = i+1) :
    (referenceSchedule p s nodes (withClock c a b)).handoffPosition - 2 =
      i+1 + c.emptyCleanup + 1 := by
  rw [(empty_positions p s nodes (withClock c a b)).1]
  simp only [withClock]
  omega

/-- Empty input has no budget write, no decoder and no extra target pass. -/
theorem empty_time (P : Program) (p s i : ℕ) (nodes : Fin 0 → ℤ) (c : Timing 0) :
    (referenceSchedule p s nodes (onPublication P c i)).handoffPosition - 2 =
      i+1 + c.emptyCleanup + 1 := by
  exact empty_clock p s i _ _ nodes c (publication_elapsed P c i)

/-- Keep the publication witness and its history as well as the G.5
inequalities. The tail ledger may be instantiated after seeing the
publication time. The two unused length entries are overwritten. -/
def TimedPublication {q k : ℕ} (machine : C7R6StackTable.Program q 2 k)
    (start : Fin q) (pin pout : Fin k) : Prop :=
  ∀ (P : Program) (p n m : ℕ) (eps gain : ℚ) (heps : 0 < eps) (_ : 0 < gain)
    (seed : Phys (readerWidth (rawWidth q k m) + rawWidth q k m)) (raw : Fin n → Bool),
    let B := nativeBody machine start pin pout
    let get := readAt (ports B) (rows B radius) m eps gain heps P.payloads seed raw
    ∃ i w z, F4ReciprocalBitStream.valueLE w.reverse = n+2 ∧
      F4ReciprocalBitStream.valueLE z.reverse = n ∧
      Published w z [] [] (get i) (get (i+1)) ∧
      C7R4PhysicalRecords.history (C7R4CommonRead.table m (rows B radius) (ports B).archive)
        eps gain heps P.payloads seed raw ∧
      ∀ (s : ℕ) (nodes : Fin n → ℤ) (num bits : Fin n → ℕ) (c : Timing n),
        LocalClocks P p s nodes num bits c →
        (referenceSchedule p s nodes (onPublication P c i)).handoffPosition - (n+2) ≤
          P.D p * (n+2)^7 * logN n^2 ∧
        P.D p * (n+2)^7 * logN n^2 ≤ P.C p * (n+1)^8

private theorem bind_tail (P : Program) (p n a b : ℕ)
    (ht : a+b ≤ parserTicks P.payloads + C7R7Loader.publicationCoefficient*C7R5Sizes.L (n+2)^5)
    (s : ℕ) (nodes : Fin n → ℤ) (num bits : Fin n → ℕ) (c : Timing n)
    (h : LocalClocks P p s nodes num bits c) :
    (referenceSchedule p s nodes (withClock c a b)).handoffPosition - (n+2) ≤
      P.D p * (n+2)^7 * logN n^2 := by
  exact sharp_load_time P p s nodes num bits (withClock c a b)
    ⟨h.budget, h.setup, h.stages, h.finishing, h.decode, h.empty⟩ ht

private theorem tail_time (P : Program) (p n i A : ℕ)
    (hA : 48*A+411 = C7R7Loader.publicationCoefficient)
    (ht : n+2+(i+1) ≤ n+2+parserTicks P.payloads + (48*A+411)*C7R5Sizes.L (n+2)^5) :
    ∀ (s : ℕ) (nodes : Fin n → ℤ) (num bits : Fin n → ℕ) (c : Timing n),
        LocalClocks P p s nodes num bits c →
        (referenceSchedule p s nodes (onPublication P c i)).handoffPosition - (n+2) ≤
          P.D p * (n+2)^7 * logN n^2 ∧
        P.D p * (n+2)^7 * logN n^2 ≤ P.C p * (n+1)^8 := by
  intro s nodes num bits c h
  refine ⟨bind_tail P p n _ _ ?_ s nodes num bits c h, polynomial_deadline P p n⟩
  exact (publication_elapsed P c i).trans_le ((add_publication_clock ht).trans_eq
    (congrArg (fun k => parserTicks P.payloads + k * C7R5Sizes.L (n+2)^5) hA))

private theorem from_publisher {q k : ℕ} (machine : C7R6StackTable.Program q 2 k)
    (start : Fin q) (pin pout : Fin k) (A : ℕ)
    (pubSpec : C7R7BinaryContract.Publishes machine start pin pout A)
    (hA : 48*A+411 = C7R7Loader.publicationCoefficient) :
    TimedPublication machine start pin pout := by
  intro P p n m eps gain heps hg seed raw
  have result := pubSpec n m eps gain heps hg P.payloads rfl seed raw
  refine result.imp fun i hw => hw.imp fun _ hz => hz.imp fun _ info =>
    ⟨info.1, info.2.1, info.2.2.1, info.2.2.2.2, ?_⟩
  exact tail_time P p n i A hA info.2.2.2.1

/-- Instantiate the length cost with the physical C.7 publication, not a
postulated length-search duration. The same index witnesses both words and
sets the schedule's clock. This does not identify the rest of the schedule
with a physical continuation of that network. -/
theorem publication_load_time : TimedPublication program entry inputPort outputPort :=
  from_publisher _ _ _ _ _ C7R7Loader.publication rfl

end Coconut.G5SharpLoadTime
