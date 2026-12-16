import Coconut.G5SharpLoadTime
import Coconut.G2WaitCommit
import Coconut.F6PhysicalDecodeEntry

/- G.3, G.5 and F.4–F.9 of the 145-page version.

The program and its dimensions are fixed before the input. First prove
a scalar inequality for the actual budget search. Use only the prefix of
each moment to justify its CAPTURE position. Only then run the remainder
under the resulting bound. The start and end below use the publication
and decoder clocks, including the separate empty-word branch.

The single-clock induction and the scalar search estimates adapt the
independent derivation supplied by the second mathematical lead. -/
namespace Coconut.G5SingleClock
open G5SharpLoadTime ReferenceLoaderCost ConstantParserPrefixCost
open LoaderBudgetSearch LoaderPrefixBudget

set_option maxHeartbeats 900000

def baseA (f : FixedFields) (p : ℕ) :=
  parserBase f + 32*C7R7Loader.publicationCoefficient + prepFactor p + 1 + widthFactor p + 6

def baseB (p : ℕ) :=
  1 + 44 + (widthFactor p+1) + (prepFactor p^2+termFactor p*rootFactor p+1) + 1 + 2

def major (f : FixedFields) (p R : ℕ) :=
  baseA f p + 3 + baseB p*R + 9*R + ratioFactor p 0 * workFactor p 0 * (R+11)

theorem D_eq (P : Program) (p : ℕ) :
    P.D p = baseA P.fields p + 3*P.sigma.log2 + baseB p*P.rate +
      (P.sigma+3)^2 * P.rate + ratioFactor p P.sigma * workFactor p P.sigma * (P.rate+11) := by
  have parse : parserTicks P.payloads = parserBase P.fields + 3*P.sigma.log2 := by
    obtain ⟨_,_,_,_,_,_,_,_,ticks⟩ := parseSix_spec () P.payloads rfl
    exact ticks.symm.trans (sigma_cost P.fields P.sigma)
  unfold Program.D lengthFactor budgetFactor stageFactor closingFactor baseA baseB
  rw [parse]
  ring

theorem D_le (P : Program) (p R k : ℕ) (rate : P.rate ≤ R*(P.sigma+1)^k) :
    P.D p ≤ major P.fields p R * (P.sigma+1)^(k+2) := by
  let t := P.sigma+1
  have ht : 0<t := Nat.succ_pos _
  have hk : 0<t^k := Nat.pow_pos ht
  have hw : 0<t^(k+2) := Nat.pow_pos ht
  have h1 : P.sigma.log2 ≤ t^(k+2) :=
    (Nat.log2_le_self _).trans ((Nat.le_succ _).trans (Nat.le_self_pow (by omega) t))
  have h2 : P.rate ≤ R*t^(k+2) :=
    rate.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right ht (by omega)))
  have h3 : (P.sigma+3)^2 * P.rate ≤ 9*R*t^(k+2) := by
    apply (Nat.mul_le_mul (Nat.pow_le_pow_left (show P.sigma+3 ≤ 3*t by unfold t; omega) 2) rate).trans
    change (3*t)^2 * (R*t^k) ≤ _
    rw [pow_add]; exact le_of_eq (by ring)
  have ra : ratioFactor p P.sigma ≤ ratioFactor p 0 * t := by
    have h : 2 ≤ ratioFactor p 0 := by unfold ratioFactor; omega
    have hh := Nat.mul_le_mul_right P.sigma h
    unfold t; rw [Nat.mul_succ]
    unfold ratioFactor at *; omega
  have wo : workFactor p P.sigma ≤ workFactor p 0 * t := by
    have h : 4 ≤ workFactor p 0 := by unfold workFactor; omega
    have hh := Nat.mul_le_mul_right P.sigma h
    unfold t; rw [Nat.mul_succ]
    unfold workFactor ratioFactor at *; omega
  have h4 : ratioFactor p P.sigma * workFactor p P.sigma * (P.rate+11) ≤
      ratioFactor p 0 * workFactor p 0 * (R+11) * t^(k+2) := by
    have aux : P.rate+11 ≤ (R+11)*t^k := by
      rw [Nat.add_mul]
      exact Nat.add_le_add rate (Nat.le_mul_of_pos_right _ hk)
    apply (Nat.mul_le_mul (Nat.mul_le_mul ra wo) aux).trans
    rw [pow_add]; exact le_of_eq (by ring)
  rw [D_eq]
  change _ ≤ major P.fields p R * t^(k+2)
  unfold major
  rw [Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.mul_assoc (baseB p)]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.le_mul_of_pos_right _ hw) (Nat.mul_le_mul_left _ h1)) (Nat.mul_le_mul_left _ h2)) h3) h4

/-- For G3SetupTape (degree 3) and F4ReciprocalTape (degree 1)
   the exponent 8 in the existing search already has ample slack. -/
theorem low_degree (P : Program) (p R k : ℕ) (le : k ≤ 6)
    (rate : P.rate ≤ R*(P.sigma+1)^k) (cap : 1+3*major P.fields p R ≤ P.stage) :
    1+3*P.D p ≤ 2^P.sigma := by
  let D := P.init + (P.setup+P.close+1)*P.stage + 1
  have fit : Fits D P.sigma := (firstBudgetExponent_spec _).2.2.1
  have hcost : 1+3*major P.fields p R ≤ 4*D := by
    have big : P.stage ≤ (P.setup+P.close+1)*P.stage := Nat.le_mul_of_pos_left _ (by omega)
    unfold D; omega
  apply le_trans _ fit
  have hpow : (P.sigma+1)^(k+2) ≤ (P.sigma+12)^8 :=
    (Nat.pow_le_pow_left (show P.sigma+1 ≤ P.sigma+12 by omega) _).trans
      (Nat.pow_le_pow_right (by omega) (by omega))
  apply le_trans _ (Nat.mul_le_mul hcost hpow)
  rw [Nat.add_mul, Nat.mul_assoc 3]
  exact Nat.add_le_add (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega)))
    (Nat.mul_le_mul_left _ (D_le P p R k rate))

/-- A fixed pre-search cost. It is quadratic in A for fixed exponent k. -/
def reserve (A k : ℕ) := (1+3*A)^2 * (2*(k+2))^(2*(k+2))

theorem absorb (k σ : ℕ) (hk : 0 < k) : (σ+1)^k ≤ k^k * 2^σ := by
  have less : σ+1 ≤ k * 2^(σ/k) := by
    apply le_trans _ (Nat.mul_le_mul_left k (show σ/k+1 ≤ 2^(σ/k) from Nat.lt_two_pow_self))
    rw [Nat.mul_succ]
    have h := Nat.mod_add_div σ k
    have m := Nat.mod_lt σ hk
    omega
  refine (Nat.pow_le_pow_left less k).trans ?_
  rw [Nat.mul_pow,←pow_mul]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (Nat.div_mul_le_self σ k))

def coefficient (P : Program) := P.init+(P.setup+P.close+1)*P.stage+1

theorem scalar (P : Program) (p R k : ℕ) (rate : P.rate ≤ R*(P.sigma+1)^k)
    (cap : reserve (major P.fields p R) k ≤ coefficient P) :
    1 + 3*P.D p ≤ 2^P.sigma := by
  let A := major P.fields p R
  have fit : Fits (coefficient P) P.sigma := (firstBudgetExponent_spec _).2.2.1
  have paid : reserve A k ≤ 2^P.sigma := by
    refine cap.trans (le_trans ?_ fit)
    exact (Nat.le_mul_of_pos_left _ (by decide : 0<4)).trans
      (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega)))
  have e : 1+3*P.D p ≤ (1+3*A)*(P.sigma+1)^(k+2) := by
    rw [Nat.add_mul, Nat.mul_assoc 3]
    exact Nat.add_le_add (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega)))
      (Nat.mul_le_mul_left _ (D_le P p R k rate))
  have sq : (1+3*P.D p)^2 ≤ (2^P.sigma)^2 := by
    apply (Nat.pow_le_pow_left e 2).trans
    rw [Nat.mul_pow, ← pow_mul, Nat.mul_comm (k+2) 2]
    apply (Nat.mul_le_mul_left _ (absorb (2*(k+2)) P.sigma (by omega))).trans
    rw [← Nat.mul_assoc, pow_two (2^P.sigma)]
    exact Nat.mul_le_mul_right _ paid
  apply Nat.le_of_not_gt
  intro bad
  exact (Nat.not_lt_of_ge sq) (Nat.pow_lt_pow_left bad (by decide : 2 ≠ 0))

theorem fits_word (P : Program) (p n : ℕ) (h : 1 + 3*P.D p ≤ 2^P.sigma) :
    n+2 + P.D p * (n+2)^7 * logN n^2 ≤ positionBudget (n+2) P.sigma := by
  let N := n+2
  have hN : 0<N := by unfold N; omega
  have h8 : N^8 ≤ N^9 := Nat.pow_le_pow_right hN (by decide)
  apply le_trans _ (Nat.mul_le_mul_right (N^9) h)
  rw [Nat.add_mul,one_mul]
  refine Nat.add_le_add (Nat.le_self_pow (by decide) N) ?_
  apply (Nat.mul_le_mul_left _ (log_square n)).trans
  exact le_trans (le_of_eq (show P.D p*N^7*(3*N)=3*P.D p*N^8 by ring)) (Nat.mul_le_mul_left _ h8)

/- Stage costs up to and including the current capture. No accuracy or
   duration of its ratio is used. Positions count elapsed rows, including
   the prompt. See capture_index for the zero-based cache index. -/
open private Coconut.G5SharpLoadTime.length_time Coconut.G5SharpLoadTime.budget_time
  Coconut.G5SharpLoadTime.extra_le from Coconut.G5SharpLoadTime
open F4FixedFeedbackSchedule

variable (P : Program) (p s : ℕ) {n : ℕ} (nodes : Fin n → ℤ) (num bits : Fin n → ℕ)

def throughCapture (s : ℕ) {n : ℕ} (nodes : Fin n → ℤ) (c : MomentTiming) :=
  c.roundCounter + c.nodeWeight + c.productInit +
    elapsed (tableWrites s (Array.ofFn nodes) c.tableWrite) +
    c.syntheticAndRound + c.prepareQuery + c.waitDoublings + 2

/-- These are exactly the G.5 charges incurred before taking the ratio. -/
structure Front (r : Fin n) (c : MomentTiming) : Prop where
  coefficient : c.productInit + elapsed (tableWrites s (Array.ofFn nodes) c.tableWrite) +
    c.syntheticAndRound ≤ coefficientMacros s nodes num bits r * (scan P n * logN n)
  evaluations : c.nodeWeight ≤ n * (max (ParameterEvaluationPrecision.nodeBits p n)
    (ParameterEvaluationPrecision.weightBits p n) + 1) * scan P n
  preparation : c.prepareQuery ≤
    ((waitCount p n+1)^2 + rootTerms p n * (rootBits p n+1)) * (P.rate*(n+2)^4) + extra P n
  waiting : c.waitDoublings = waitCount p n
  opening : c.roundCounter ≤ extra P n

theorem capture_time (r : Fin n) (c : MomentTiming) (f : Front P p s nodes num bits r c) :
    throughCapture s nodes c ≤ stageFactor P p * unitCost n := by
  -- A numerical upper bound only. This value is never used as a real timing.
  let b := { c with
    ratio := Joined.totalPasses (ratioBits p P.sigma n) (ratioRounds p P.sigma n)
    accumulatorInput := 0
    roundAdvance := 0 }
  have hb : RoundClocks P p s nodes num bits r b :=
    ⟨f.coefficient,f.evaluations,f.preparation,f.waiting,
      ⟨0,(Nat.zero_add _).symm,Nat.zero_le _⟩, by simpa [b] using f.opening⟩
  apply le_trans _ (stage_time P p s nodes num bits r b hb)
  have add (a b : List Event) : elapsed (a++b) = elapsed a + elapsed b := by simp [elapsed]
  have cons (a : Event) (b : List Event) : elapsed (a::b) = a.passes + elapsed b := by simp [elapsed]
  simp only [momentStage,add,cons,afterReady_passes,throughCapture,b]
  omega

noncomputable def spent (s : ℕ) {n : ℕ} (nodes : Fin n → ℤ) {k : ℕ} (ts : Fin k → MomentTiming) :=
  ((List.ofFn (fun i => momentStage s (Array.ofFn nodes) (ts i))).map elapsed).sum

noncomputable def earlier (s : ℕ) {n : ℕ} (nodes : Fin n → ℤ) {k : ℕ} (ts : Fin k → MomentTiming) (j : ℕ) :=
  (((List.ofFn (fun i => momentStage s (Array.ofFn nodes) (ts i))).take j).map elapsed).sum

def startCost (P : Program) := lengthFactor P + budgetFactor P + P.rate

theorem launch {i : ℕ} (fit : 1 + 3*P.D p ≤ 2^P.sigma)
    (early : i ≤ n+2 + (parserTicks P.payloads +
      C7R7Loader.publicationCoefficient*C7R5Sizes.L (n+2)^5) +
      P.rate * (P.sigma + logN n + 2)^2 + extra P n) :
    i + n * (stageFactor P p * unitCost n) ≤ positionBudget (n+2) P.sigma := by
  have front : i ≤ n+2 + startCost P * unitCost n := by
    apply early.trans
    have z := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left (Coconut.G5SharpLoadTime.length_time P n) (n+2))
      (Coconut.G5SharpLoadTime.budget_time P n)) (Coconut.G5SharpLoadTime.extra_le P n)
    unfold startCost
    rw [Nat.add_mul,Nat.add_mul]
    simpa only [Nat.add_assoc] using z
  apply le_trans _ (fits_word P p n fit)
  have inj : startCost P + n*stageFactor P p ≤ P.D p * (n+2) := by
    have a : startCost P ≤ P.D p := by unfold startCost Program.D;omega
    have b : stageFactor P p ≤ P.D p := by unfold Program.D;omega
    rw [Nat.mul_add, Nat.mul_comm (P.D p) n]
    have c := Nat.mul_le_mul_left n b
    omega
  apply (Nat.add_le_add_right front _).trans
  apply le_trans _ (le_of_eq (show n+2 + P.D p*(n+2)*unitCost n =
    n+2+P.D p*(n+2)^7*logN n^2 by unfold unitCost;ring))
  rw [Nat.add_assoc,←Nat.mul_assoc,←Nat.add_mul]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ inj) _

/- X r i is the physical invariant after r stages, including the actual
   word, controller, caches, accumulator and previous row bounds. Z stores the concrete event
   record at the corresponding feedback index, including its actual read. -/
variable (X : ℕ → ℕ → Prop) (Z : ℕ → ℕ → MomentTiming → Prop)

/-- First reach the capture in finite time. Only after obtaining the
   cutoff inequality must the local proof finish the stage on that run. -/
def LocalStep : Prop :=
  ∀ (r : Fin n) (i : ℕ), X r.val i →
    ∃ pre, Front P p s nodes num bits r pre ∧
      (i + throughCapture s nodes pre ≤ positionBudget (n+2) P.sigma →
        ∃ c, RoundClocks P p s nodes num bits r c ∧
          throughCapture s nodes c = throughCapture s nodes pre ∧
          Z r.val (i-(n+2)) c ∧
          X (r.val+1) (i + elapsed (momentStage s (Array.ofFn nodes) c)))

theorem rounds (step : LocalStep P p s nodes num bits X Z)
    (k r i : ℕ) (rem : r+k=n) (atStart : X r i)
    (room : i+k*(stageFactor P p * unitCost n) ≤ positionBudget (n+2) P.sigma) :
    ∃ ts : Fin k → MomentTiming,
      (∀ j : Fin k, RoundClocks P p s nodes num bits ⟨r+j.val, by omega⟩ (ts j)) ∧
      (∀ j : Fin k, ∃ u, u = i + earlier s nodes ts j.val ∧ X (r+j.val) u ∧
        u + throughCapture s nodes (ts j) ≤ positionBudget (n+2) P.sigma ∧
        Z (r+j.val) (u-(n+2)) (ts j) ∧
        X (r+j.val+1) (u + elapsed (momentStage s (Array.ofFn nodes) (ts j)))) ∧
      X n (i + spent s nodes ts) := by
  induction k generalizing r i with
  | zero =>
    have e : r=n := by omega
    subst r
    exact ⟨Fin.elim0,fun j => Fin.elim0 j,fun j => Fin.elim0 j,by simpa [spent] using atStart⟩
  | succ k ih =>
    let a : Fin n := ⟨r,by omega⟩
    obtain ⟨pre,front,post⟩ := step a i atStart
    rw [Nat.succ_mul] at room
    have valid : i + throughCapture s nodes pre ≤ positionBudget (n+2) P.sigma := by
      have h := capture_time P p s nodes num bits a pre front
      omega
    obtain ⟨c,clock,same,record,go⟩ := post valid
    have fee := stage_time P p s nodes num bits a c clock
    obtain ⟨tail,clocks,positions,done⟩ := ih (r+1) (i+elapsed (momentStage s (Array.ofFn nodes) c))
      (by omega) go (by omega)
    refine ⟨Fin.cons c tail,?_,?_,?_⟩
    · intro j
      refine Fin.cases ?_ (fun l => ?_) j
      · simpa [a] using clock
      · simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using clocks l
    · intro j
      refine Fin.cases ?_ (fun l => ?_) j
      · refine ⟨i,by simp [earlier],by simpa using atStart,?_,
          by simpa [a] using record,by simpa [a] using go⟩
        simpa [same] using valid
      · simpa [earlier,List.ofFn_succ,Function.comp_def,Nat.add_assoc,Nat.add_comm,
          Nat.add_left_comm] using positions l
    · simpa [spent,List.ofFn_succ,Nat.add_assoc,Function.comp_def] using done

/-- Prefix costs are concrete pass counts, with no later stage timings. -/
structure Start (P : Program) (n : ℕ) where
  parse : ℕ
  recover : ℕ
  writer : ℕ
  setup : ℕ
  parse_time : parse + recover ≤
    parserTicks P.payloads + C7R7Loader.publicationCoefficient * C7R5Sizes.L (n+2)^5
  writer_time : 0<n → writer ≤ P.rate * (P.sigma + logN n + 2)^2
  setup_time : 0<n → setup ≤ extra P n

variable (b : Start P n)

def Start.pos {P : Program} {n : ℕ} (a : Start P n) :=
  n+2 + (a.parse+a.recover) + (if n=0 then 0 else a.writer+a.setup)

theorem initial (fit : 1 + 3*P.D p ≤ 2^P.sigma) :
    b.pos + n * (stageFactor P p * unitCost n) ≤ positionBudget (n+2) P.sigma := by
  apply launch P p fit
  have h := b.parse_time
  unfold Start.pos
  split
  · omega
  · have hn : 0<n := by omega
    have w := b.writer_time hn
    have u := b.setup_time hn
    omega

def Captures (ts : Fin n → MomentTiming) : Prop :=
  ∀ j : Fin n, ∃ u, u = b.pos + earlier s nodes ts j.val ∧ X j.val u ∧
    u + throughCapture s nodes (ts j) ≤ positionBudget (n+2) P.sigma ∧
    Z j.val (u-(n+2)) (ts j) ∧
    X (j.val+1) (u + elapsed (momentStage s (Array.ofFn nodes) (ts j)))

theorem single_clock (fit : 1 + 3*P.D p ≤ 2^P.sigma)
    (ready : X 0 b.pos) (step : LocalStep P p s nodes num bits X Z) :
    ∃ ts : Fin n → MomentTiming,
      (∀ j : Fin n, RoundClocks P p s nodes num bits j (ts j)) ∧
      Captures P s nodes X Z b ts ∧ X n (b.pos+spent s nodes ts) := by
  obtain ⟨ts,clocks,positions,done⟩ := rounds P p s nodes num bits X Z step n 0 b.pos
    (Nat.zero_add n) ready (initial P p b fit)
  refine ⟨ts,?_,?_,done⟩
  · intro j
    have e : (⟨0+j.val,by omega⟩ : Fin n) = j := Fin.ext (by simp)
    simpa only [e] using clocks j
  · simpa only [Captures,Nat.zero_add] using positions

/-- The caller supplies actual closing times after the last real moment.
No bound on the total cost or on any capture position is an input. -/
structure End (P : Program) (n : ℕ) where
  rescale : ℕ
  offset : ℕ
  decode : Fin n → ℕ
  release : ℕ
  clean : ℕ
  empty : ℕ
  finishing : 0<n → rescale + offset + release + clean ≤ extra P n
  decoding : ∀ i, decode i ≤ (n+2) * scan P n
  bypass : n=0 → empty ≤ P.rate

def ledger (ts : Fin n → MomentTiming) (z : End P n) : Timing n :=
  match z with
  | ⟨rs,o,d,r,c,e,_,_,_⟩ => ⟨b.parse,b.recover,b.writer,b.setup,ts,rs,o,d,r,c,e⟩

theorem index (ts : Fin n → MomentTiming) (z : End P n) :
    (referenceSchedule p s nodes (ledger P b ts z)).handoffPosition =
      b.pos + spent s nodes ts + elapsed (closingEvents p (ledger P b ts z)) := by
  unfold Schedule.handoffPosition referenceSchedule Start.pos spent
  cases z
  by_cases hn : n=0
  · simp [hn,elapsed,ledger,Nat.add_assoc]
  · simp [hn,elapsed,ledger,Nat.add_assoc]

variable (Y : ℕ → Prop)

/-- X is indexed by row count. Y is indexed by the zero-based row,
matching LoadClock.index. Y may include all exit and quiet-state conditions. -/
theorem assemble (fit : 1 + 3*P.D p ≤ 2^P.sigma)
    (ready : X 0 b.pos) (step : LocalStep P p s nodes num bits X Z)
    (finish : ∀ ts : Fin n → MomentTiming, X n (b.pos + spent s nodes ts) →
      ∃ (z : End P n) (i : ℕ), i+1 = b.pos + spent s nodes ts +
        elapsed (closingEvents p (ledger P b ts z)) ∧ Y i) :
    ∃ (c : Timing n) (i : ℕ), LocalClocks P p s nodes num bits c ∧
      c.parseConstants + c.recoverLength ≤
        parserTicks P.payloads + C7R7Loader.publicationCoefficient * C7R5Sizes.L (n+2)^5 ∧
      i+1 = (referenceSchedule p s nodes c).handoffPosition ∧
      Captures P s nodes X Z b c.moments ∧ Y i ∧
      i-(n+1) ≤ P.D p * (n+2)^7 * logN n^2 ∧ i+1 ≤ positionBudget (n+2) P.sigma := by
  obtain ⟨ts,clocks,cap,done⟩ := single_clock P p s nodes num bits X Z b fit ready step
  obtain ⟨z,i,eq,exit⟩ := finish ts done
  cases z with
  | mk rs o d r c₀ e hf hd he =>
  let z : End P n := ⟨rs,o,d,r,c₀,e,hf,hd,he⟩
  let c := ledger P b ts z
  have allClocks : LocalClocks P p s nodes num bits c :=
    ⟨b.writer_time,b.setup_time,clocks,z.finishing,z.decoding,z.bypass⟩
  have row : i+1 = (referenceSchedule p s nodes c).handoffPosition :=
    eq.trans (index P p s nodes b ts z).symm
  have bound := sharp_load_time P p s nodes num bits c allClocks b.parse_time
  rw [←row] at bound
  have horizon := fits_word P p n fit
  exact ⟨c,i,allClocks,b.parse_time,row,cap,exit,by omega,by omega⟩


/- The raw word has n+2 prompt rows. If j is a feedback index,
   n+2+j rows have elapsed before evaluating this feedback row. -/

/-- Feedback before the first WAIT update. This includes RESET. -/
def preWait (s : ℕ) {n : ℕ} (nodes : Fin n → ℤ) (c : MomentTiming) :=
  c.roundCounter + c.nodeWeight + c.productInit +
    elapsed (tableWrites s (Array.ofFn nodes) c.tableWrite) +
    c.syntheticAndRound + c.prepareQuery

def capture (p s : ℕ) {n : ℕ} (nodes : Fin n → ℤ) (j : ℕ) (c : MomentTiming) :=
  j + preWait s nodes c + (waitCount p n + 1)

/-- RATIO starts after RETURN and DISPATCH. There is one ACCUMULATE
row in addition to the charged accumulator input rows. -/
def resume (k ratio acc advance : ℕ) := k + 3 + ratio + acc + 1 + advance

theorem capture_index (j : ℕ) (c : MomentTiming) (wait : c.waitDoublings = waitCount p n) :
    n+2+j + throughCapture s nodes c = n+2 + capture p s nodes j c + 1 := by
  unfold capture preWait throughCapture
  omega

theorem resume_index (j : ℕ) (c : MomentTiming) (wait : c.waitDoublings = waitCount p n) :
    n+2+j + elapsed (momentStage s (Array.ofFn nodes) c) =
    n+2 + resume (capture p s nodes j c) c.ratio c.accumulatorInput c.roundAdvance := by
  have add (a b : List Event) : elapsed (a++b) = elapsed a + elapsed b := by simp [elapsed]
  have cons (a : Event) (b : List Event) : elapsed (a::b) = a.passes + elapsed b := by
    simp [elapsed]
  simp only [momentStage,add,cons,afterReady_passes,resume,capture,preWait,
    show elapsed [] = 0 from rfl]
  omega

/-- The front is executed from the run at j. Only the final three
variable costs can be filled after receiving the bound.
X is the physical invariant at a feedback index on this same run. -/
def FeedbackStep : Prop :=
  ∀ (r : Fin n) (j : ℕ), X r.val j →
    ∃ pre, Front P p s nodes num bits r pre ∧
      (let k := capture p s nodes j pre
       n+2+k ≤ positionBudget (n+2) P.sigma →
        ∃ overhead acc adv : ℕ,
          let div := overhead + Joined.totalPasses (ratioBits p P.sigma n) (ratioRounds p P.sigma n)
          overhead ≤ (ratioRounds p P.sigma n+1) * (ratioBits p P.sigma n+1) * scan P n ∧
          acc + pre.roundCounter + adv ≤ extra P n ∧
          Z r.val j {pre with ratio := div, accumulatorInput := acc, roundAdvance := adv} ∧
          X (r.val+1) (resume k div acc adv))

def rowCount (n : ℕ) (X : ℕ → ℕ → Prop) (r i : ℕ) :=
  ∃ j, i = n+2+j ∧ X r j

-- Keep the duration abstract while checking the record projections.
-- The division clock below still accounts for the exact scheduled passes.
private theorem complete_row (r : Fin n) (j div a d : ℕ)
    (pre : MomentTiming) (f : Front P p s nodes num bits r pre)
    (fee : ∃ o, div = o + Joined.totalPasses (ratioBits p P.sigma n) (ratioRounds p P.sigma n) ∧
      o ≤ (ratioRounds p P.sigma n+1) * (ratioBits p P.sigma n+1) * scan P n)
    (hd : a + pre.roundCounter + d ≤ extra P n)
    (record : Z r.val j {pre with ratio := div, accumulatorInput := a, roundAdvance := d})
    (res : X (r.val+1) (resume (capture p s nodes j pre) div a d)) :
    ∃ c, RoundClocks P p s nodes num bits r c ∧
      throughCapture s nodes c = throughCapture s nodes pre ∧
      Z r.val (n+2+j-(n+2)) c ∧
      rowCount n X (r.val+1) (n+2+j + elapsed (momentStage s (Array.ofFn nodes) c)) := by
  let c := {pre with ratio := div, accumulatorInput := a, roundAdvance := d}
  refine ⟨c,⟨f.coefficient,f.evaluations,f.preparation,f.waiting,fee,hd⟩,
    rfl,?_,resume (capture p s nodes j pre) div a d,?_,res⟩
  · rw [Nat.add_sub_cancel_left]
    exact record
  · exact resume_index p s nodes j c f.waiting

theorem to_local (step : FeedbackStep P p s nodes num bits X Z) :
    LocalStep P p s nodes num bits (rowCount n X) Z := by
  rintro r _ ⟨j,rfl,hj⟩
  obtain ⟨pre,f,post⟩ := step r j hj
  refine ⟨pre,f,fun valid => ?_⟩
  have bound := (capture_index p s nodes j pre f.waiting).symm.le.trans valid
  obtain ⟨o,a,d,ho,hd,record,res⟩ := post (Nat.le_of_succ_le bound)
  exact complete_row P p s nodes num bits X Z r j _ a d pre f ⟨o,rfl,ho⟩ hd record res

/-- Actual cache indices of the run produced by the induction. The
strict one-row reserve follows from paying for CAPTURE itself. -/
def Reads (j₀ : ℕ) (ts : Fin n → MomentTiming) : Prop :=
  ∀ r : Fin n,
    let j := j₀ + earlier s nodes ts r.val
    let k := capture p s nodes j (ts r)
    X r.val j ∧ n+2+k+1 ≤ positionBudget (n+2) P.sigma ∧
      Z r.val j (ts r) ∧
      X (r.val+1) (resume k (ts r).ratio (ts r).accumulatorInput (ts r).roundAdvance)

theorem reads_of_captures (j₀ : ℕ) (start : b.pos = n+2+j₀)
    (ts : Fin n → MomentTiming) (clocks : ∀ r, RoundClocks P p s nodes num bits r (ts r))
    (cap : Captures P s nodes (rowCount n X) Z b ts) : Reads P p s nodes X Z j₀ ts := by
  intro r
  let j := j₀ + earlier s nodes ts r.val
  obtain ⟨u,eq,⟨v,hv,before⟩,bound,record,⟨w,hw,after⟩⟩ := cap r
  have hu : u = n+2+j := by
    rw [eq,start]
    exact Nat.add_assoc (n+2) _ _
  have hj : v = j := by omega
  rw [hu,capture_index p s nodes j (ts r) (clocks r).waiting] at bound
  rw [hu,resume_index p s nodes j (ts r) (clocks r).waiting] at hw
  rw [hu,Nat.add_sub_cancel_left] at record
  rw [hj] at before
  rw [← Nat.add_left_cancel hw] at after
  exact ⟨before,bound,record,after⟩

/-- t is the index of the publication row. The first publication
cost includes that row but excludes both release and installation. -/
structure Published (P : Program) (n t : ℕ) : Prop where
  start : parserTicks P.payloads ≤ t
  cost : t+1 ≤ parserTicks P.payloads +
    C7R7Loader.publicationCoefficient * C7R5Sizes.L (n+2)^5

section Publication
open C7DeployedLayout CausalNetwork C7FixedTrialToRecords
open G2WaitCommit

set_option maxRecDepth 10000 in
/-- Apply the parser charge to the reference attached to this same
publication. In particular the weaker t+3 estimate is not used. -/
theorem of_publication {q h U k m D t : ℕ} {L : NoPELayout.Layout p}
    {ts : List (Groups.Group p U)} {room : Room (C7R4CommonRead.w m q + 4) k L}
    {input : C7R6SearchBank.Ports q} {work : List (Groups.Group q h)}
    {next : List (Groups.Group (C7R9Tap.base (C7R4CommonRead.w m q+4)) D)}
    {fit : C7DeployedLayout.Fits (C7R4CommonRead.w m q+4) L}
    {eps K : ℚ} {hp : 0<eps} {seed : Phys p} {raw : Fin n → Bool}
    {hf : P.payloads.length=6} {u v : Bool} {a z : List Bool}
    {orig : Phys (C7R9Network.width (C7R4CommonRead.w m q+4))}
    (pub : Publication ts room input work next fit eps K hp P.payloads orig seed raw hf
      C7R7Loader.publicationCoefficient t u v a z)
    (charge : C7R9Handoff.Result input work m next eps K hp P.payloads orig raw hf
        C7R7Loader.publicationCoefficient t u v a z →
      t+1 ≤ parserTicks P.payloads + C7R7Loader.publicationCoefficient * C7R5Sizes.L (n+2)^5) :
    Published P n t :=
  ⟨pub.start,charge pub.reference⟩

end Publication

/-- The setup entry lies at t+2+(k+3+T). Any work remaining before
the first stage is counted exactly once in the same setup budget. -/
theorem entry {t k T rest : ℕ} (hn : 0<n) (pub : Published P n t)
    (rate : 6001 ≤ P.rate) (budget : k+1 ≤ 6000*(P.sigma+logN n+2)^2)
    (setup : 2+T+rest ≤ extra P n) :
    ∃ a : Start P n, a.pos = n+2+(t+2+(k+3+T)+rest) ∧
      a.parse = parserTicks P.payloads ∧ a.recover = t+1-parserTicks P.payloads ∧
      a.writer = k+2 ∧ a.setup = 2+T+rest := by
  have paid : parserTicks P.payloads + (t+1-parserTicks P.payloads) = t+1 :=
    Nat.add_sub_of_le (pub.start.trans (Nat.le_succ t))
  have hw : k+2 ≤ P.rate * (P.sigma+logN n+2)^2 := by
    have h := Nat.mul_le_mul_right ((P.sigma+logN n+2)^2) rate
    have hp : 0 < (P.sigma+logN n+2)^2 := Nat.pow_pos (by omega)
    omega
  let a : Start P n :=
    ⟨parserTicks P.payloads,t+1-parserTicks P.payloads,k+2,2+T+rest,
      paid.le.trans pub.cost,fun _ => hw,fun _ => setup⟩
  refine ⟨a,?_,rfl,rfl,rfl,rfl⟩
  simp only [Start.pos,a,paid,if_neg hn.ne']
  omega

open DecodePrecisionSchedule (accumulatorBits)
open F6PhysicalDecodeEntry.CounterTape (finishTiming limit closing_exact positions_exact)

/-- The cost of the real decode control, including launch and release.
The rate used here is already required by the reciprocal routine. -/
theorem tail_cost (hn : 0<n) (rate : 3*workFactor p P.sigma + 20 ≤ P.rate)
    {a : ℕ} (ha : a ≤ limit (accumulatorBits p n)) :
    a+2 ≤ extra P n ∧ 1 ≤ (n+2) * scan P n := by
  have hl : 0 < logN n := Nat.clog_pos (by decide : 1 < 2) (by omega : 2 ≤ n+2)
  have hx := Nat.mul_pos (by omega : 0<n+2) hl
  have hr : 4*widthFactor p + 6 ≤ P.rate := by
    unfold workFactor ratioFactor widthFactor at rate
    unfold widthFactor
    omega
  have hw := (precision_widths p n hn).2.1
  have ha' := Nat.log2_le_self (accumulatorBits p n)
  unfold limit at ha
  constructor
  · calc
      a+2 ≤ (4*widthFactor p+6)*((n+2)*logN n) := by rw [Nat.add_mul,Nat.mul_assoc]; omega
      _ ≤ P.rate*((n+2)*logN n) := Nat.mul_le_mul_right _ hr
      _ ≤ P.rate*((n+2)^6*logN n) := Nat.mul_le_mul_left _
        (Nat.mul_le_mul_right _ (Nat.le_self_pow (by decide : 6 ≠ 0) _))
      _ = extra P n := by unfold extra scan; ring
  · have hp : 0<P.rate := by omega
    unfold scan
    exact Nat.mul_pos (by omega) (Nat.mul_pos (Nat.mul_pos hp (Nat.pow_pos (by omega))) hl)

/-- A proof witness for the close of the ledger. The actual run and
the implementable counting formula come from CounterTape.finishTiming. -/
noncomputable def tailEnd (a : ℕ) (h : a+2 ≤ extra P n ∧ 1 ≤ (n+2) * scan P n) : End P n :=
  ⟨a+1,0,fun r => if r.val=0 then 1 else 0,1,0,0,
    fun _ => h.1,fun r => by
      split
      · exact h.2
      · exact Nat.zero_le _,fun _ => Nat.zero_le _⟩

theorem finish_eq (ts : Fin n → MomentTiming) (a : ℕ)
    (h : a+2 ≤ extra P n ∧ 1 ≤ (n+2) * scan P n) :
    finishTiming (ledger P b ts (tailEnd P a h)) a = ledger P b ts (tailEnd P a h) := rfl

/-- The first three projections are the fields consumed by LoadClock
at absolute index n+2+i. Both bounds concern the same i+1 feedback
rows through installation. -/
structure Receipt (c : Timing n) (i : ℕ) : Prop where
  clocks : LocalClocks P p s nodes num bits c
  parse : c.parseConstants + c.recoverLength ≤
    parserTicks P.payloads + C7R7Loader.publicationCoefficient * C7R5Sizes.L (n+2)^5
  index : n+2+i+1 = (referenceSchedule p s nodes c).handoffPosition
  sharp : i+1 ≤ P.D p * (n+2)^7 * logN n^2
  deadline : i+1 ≤ P.C p * (n+1)^8
  horizon : n+2+i+1 ≤ positionBudget (n+2) P.sigma

theorem bill (c : Timing n) (i : ℕ) (fit : 1 + 3*P.D p ≤ 2^P.sigma)
    (clocks : LocalClocks P p s nodes num bits c)
    (parse : c.parseConstants + c.recoverLength ≤
      parserTicks P.payloads + C7R7Loader.publicationCoefficient * C7R5Sizes.L (n+2)^5)
    (eq : n+2+i+1 = (referenceSchedule p s nodes c).handoffPosition) :
    Receipt P p s nodes num bits c i := by
  have paid := sharp_load_time P p s nodes num bits c clocks parse
  rw [←eq] at paid
  have sharp : i+1 ≤ P.D p * (n+2)^7 * logN n^2 := by omega
  have room := fits_word P p n fit
  exact ⟨clocks,parse,eq,sharp,sharp.trans (polynomial_deadline P p n),by omega⟩

/-- The exact witness delivered by wait_delivery, with Y retaining
the physical checkpoint, closed interval, right stack and pulse. -/
def Last (p n : ℕ) (X : ℕ → ℕ → Prop) (Y : ℕ → Prop) : Prop :=
  ∀ j, X n j → ∃ a ≤ limit (accumulatorBits p n),
    Y (j+(a+1+F6PhysicalDecodeEntry.elapsed (accumulatorBits p n) n))

/-- n=1 executes one whole moment, including its WAIT and ratio.
No lower bound on the number of rounds other than positivity is needed. -/
theorem positive (hn : 0<n) (fit : 1 + 3*P.D p ≤ 2^P.sigma)
    (rate : 3*workFactor p P.sigma + 20 ≤ P.rate)
    {j₀ : ℕ} (start : b.pos = n+2+j₀) (ready : X 0 j₀)
    (step : FeedbackStep P p s nodes num bits X Z) (finish : Last p n X Y) :
    ∃ (c : Timing n) (i : ℕ), Receipt P p s nodes num bits c i ∧
      Reads P p s nodes X Z j₀ c.moments ∧ Y i ∧
      c.parseConstants = b.parse ∧ c.recoverLength = b.recover ∧
      c.writeBudget = b.writer ∧ c.setup = b.setup ∧
      let j := j₀ + spent s nodes c.moments
      X n j ∧ j+n ≤ i ∧
        ∃ a ≤ limit (accumulatorBits p n), c = finishTiming c a ∧
          i = j+(a+1+F6PhysicalDecodeEntry.elapsed (accumulatorBits p n) n) ∧
          j + elapsed (closingEvents p c) = i+1 := by
  obtain ⟨ts,clocks,cap,⟨v,hv,hend⟩⟩ :=
    single_clock P p s nodes num bits (rowCount n X) Z b fit ⟨j₀,start,ready⟩
      (to_local P p s nodes num bits X Z step)
  let j := j₀ + spent s nodes ts
  have back : b.pos + spent s nodes ts = n+2+j := by
    rw [start]
    exact Nat.add_assoc (n+2) _ _
  have done : X n j := (Nat.add_left_cancel (hv.symm.trans back)) ▸ hend
  obtain ⟨a,ha,out⟩ := finish j done
  let i := j+(a+1+F6PhysicalDecodeEntry.elapsed (accumulatorBits p n) n)
  have h := tail_cost P p hn rate ha
  let z := tailEnd P a h
  let c := ledger P b ts z
  have clock : LocalClocks P p s nodes num bits c :=
    ⟨b.writer_time,b.setup_time,clocks,z.finishing,z.decoding,z.bypass⟩
  have same : finishTiming c a = c := finish_eq P b ts a h
  have paid := closing_exact hn c a p
  rw [same] at paid
  have eq : j + elapsed (closingEvents p c) = i+1 := by
    rw [paid]; exact (Nat.add_assoc j _ 1).symm
  have all : n+2+i+1 = (referenceSchedule p s nodes c).handoffPosition := by
    refine Eq.trans ?_ (index P p s nodes b ts z).symm
    rw [back]
    change n+2+i+1 = n+2+j+elapsed (closingEvents p c)
    omega
  have dur : j+n ≤ i :=
    (positions_exact (n:=n) j a (accumulatorBits p n)).2.2 j (le_refl _)
  exact ⟨c,i,bill P p s nodes num bits c i fit clock b.parse_time all,
    reads_of_captures P p s nodes num bits X Z b j₀ start ts clocks cap,
    out,rfl,rfl,rfl,rfl,done,dur,a,ha,same.symm,rfl,eq⟩

private theorem bypass_index (p s t : ℕ) (c : Timing 0)
    (eq : c.parseConstants + c.recoverLength + c.emptyCleanup = t+3) :
    0+2+(t+3)+1 = (referenceSchedule p s Fin.elim0 c).handoffPosition := by
  rw [(empty_positions p s Fin.elim0 c).1]
  omega

/-- There is no setup table and no decoder invocation on the bypass.
The two cleanup rows and the install row end precisely at t+3. -/
theorem empty {t : ℕ} (pub : Published P 0 t) (rate : 2 ≤ P.rate)
    (fit : 1 + 3*P.D p ≤ 2^P.sigma) (out : Y (t+3)) :
    ∃ c : Timing 0,
      Receipt P p s Fin.elim0 Fin.elim0 Fin.elim0 c (t+3) ∧ Y (t+3) ∧
      c.writeBudget = 0 ∧ c.setup = 0 ∧ c.emptyCleanup = 2 ∧
      c.parseConstants + c.recoverLength + c.emptyCleanup = t+3 := by
  let c : Timing 0 := ⟨parserTicks P.payloads,t+1-parserTicks P.payloads,0,0,
    Fin.elim0,0,0,Fin.elim0,0,0,2⟩
  have h : c.parseConstants + c.recoverLength = t+1 :=
    Nat.add_sub_of_le (pub.start.trans (Nat.le_succ _))
  have clocks : LocalClocks P p s Fin.elim0 Fin.elim0 Fin.elim0 c :=
    ⟨fun _ => Nat.zero_le _,fun _ => Nat.zero_le _,fun r => Fin.elim0 r,
      fun _ => Nat.zero_le _,fun r => Fin.elim0 r,fun _ => rate⟩
  have rows : c.parseConstants + c.recoverLength + c.emptyCleanup = t+3 :=
    congrArg (·+2) h
  have eq := bypass_index p s t c rows
  exact ⟨c,bill P p s Fin.elim0 Fin.elim0 Fin.elim0 c (t+3) fit clocks
    (h.le.trans pub.cost) eq,out,rfl,rfl,rfl,rows⟩

/-- Convenient entry for the positive branch of the deployed setup.
All costs here come before stage zero or from that stage's local contract.
No hypothesis quantifies over a completed timing. -/
theorem from_entry {t k T rest : ℕ} (hn : 0<n) (pub : Published P n t)
    (fit : 1 + 3*P.D p ≤ 2^P.sigma)
    (rate : 3*workFactor p P.sigma + 20 ≤ P.rate)
    (write : 6001 ≤ P.rate) (budget : k+1 ≤ 6000*(P.sigma+logN n+2)^2)
    (setup : 2+T+rest ≤ extra P n)
    (ready : X 0 (t+2+(k+3+T)+rest))
    (step : FeedbackStep P p s nodes num bits X Z) (finish : Last p n X Y) :
    ∃ (c : Timing n) (i : ℕ), Receipt P p s nodes num bits c i ∧
      Reads P p s nodes X Z (t+2+(k+3+T)+rest) c.moments ∧ Y i ∧
      c.parseConstants = parserTicks P.payloads ∧
      c.recoverLength = t+1-parserTicks P.payloads ∧
      c.writeBudget = k+2 ∧ c.setup = 2+T+rest ∧
      let j := t+2+(k+3+T)+rest + spent s nodes c.moments
      X n j ∧ j+n ≤ i ∧
        ∃ a ≤ limit (accumulatorBits p n), c = finishTiming c a ∧
          i = j+(a+1+F6PhysicalDecodeEntry.elapsed (accumulatorBits p n) n) ∧
          j + elapsed (closingEvents p c) = i+1 := by
  obtain ⟨a,eq,hp,hr,hw,hs⟩ := entry P hn pub write budget setup
  obtain ⟨c,i,hc,reads,exit,c₁,c₂,c₃,c₄,tail⟩ :=
    positive P p s nodes num bits X Z a Y hn fit rate eq ready step finish
  exact ⟨c,i,hc,reads,exit,c₁.trans hp,c₂.trans hr,c₃.trans hw,c₄.trans hs,tail⟩

end Coconut.G5SingleClock
