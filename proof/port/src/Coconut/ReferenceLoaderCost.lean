import Coconut.ReferenceMomentLoader
import Coconut.IntegerProductTable
import Coconut.LoaderStagePrefix
import Coconut.LoaderPrefixBudget

/-! An ordered ledger for G.4.5–G.5. Logical loop lengths come from the
reference loader and polynomial table. The caller supplies the concrete
durations of the digital and query operations that still lack a same-network
implementation. The position includes the prompt. F.9 installation is the
last loader event, and the first target pass follows it. -/
namespace Coconut.ReferenceLoaderCost

open LoaderStagePrefix LoaderPrefixBudget LoaderBudgetSearch

inductive Operation
  | prompt | parseConstants | recoverLength | writeBudget | setup | roundCounter
  | nodeWeight | productInit | tableWrite | coefficient | prepareQuery | roundAdvance
  | waitDouble | terminateWait | capture | restore | dispatch | ratio
  | accumulatorInput | accumulate | rescale | rescaleControl
  | resetOffset | offsetUpdate | offsetControl | decodeControl | read | sample | push
  | releaseDecoder | cleanup | install | firstTarget
  deriving DecidableEq, Repr

structure Event where
  operation : Operation
  passes : Nat
  deriving DecidableEq, Repr

/-- Open costs for one moment round. `tableWrite j` includes access,
integer arithmetic, writeback and reset for the j-th actual update.
`prepareQuery` includes CALL, private computation and READY.
The waiting count is the actual requested number of doubling passes. -/
structure MomentTiming where
  roundCounter : Nat
  nodeWeight : Nat
  productInit : Nat
  tableWrite : Nat → Nat
  syntheticAndRound : Nat
  prepareQuery : Nat
  waitDoublings : Nat
  ratio : Nat
  accumulatorInput : Nat
  roundAdvance : Nat

/-- Durations still supplied by the physical controller. In particular,
the constant parser is the first unimplemented cost after the prompt.
The empty branch uses its own cleanup duration. -/
structure Timing (n : Nat) where
  parseConstants : Nat
  recoverLength : Nat
  writeBudget : Nat
  setup : Nat
  moments : Fin n → MomentTiming
  rescaleControl : Nat
  offsetControl : Nat
  decodeControl : Fin n → Nat
  releaseDecoder : Nat
  cleanup : Nat
  emptyCleanup : Nat

def elapsed (events : List Event) : Nat := (events.map Event.passes).sum

/-- Count updates from the real polynomial table program. There is one
ledger entry per write. Its duration remains a digital implementation input. -/
def tableWrites (s : Nat) (nodes : Array Int) (cost : Nat → Nat) : List Event :=
  (List.range (IntegerProductTable.execute s nodes).2.2).map fun j => ⟨.tableWrite, cost j⟩

/-- The known forward passes after READY, including one capture even
at zero requested magnitude. Private block computations belong to PREP. -/
def waitAndReturn (doublings : Nat) : List Event :=
  List.replicate doublings ⟨.waitDouble, 1⟩ ++
  [⟨.terminateWait, 1⟩, ⟨.capture, 1⟩, ⟨.restore, 1⟩, ⟨.dispatch, 1⟩]

theorem afterReady_passes (doublings : Nat) : elapsed (waitAndReturn doublings) = doublings + 4 := by
  simp [elapsed, waitAndReturn, List.sum_append]

def momentStage (s : Nat) (nodes : Array Int) (c : MomentTiming) : List Event :=
  [⟨.roundCounter, c.roundCounter⟩, ⟨.nodeWeight, c.nodeWeight⟩, ⟨.productInit, c.productInit⟩] ++
  tableWrites s nodes c.tableWrite ++
  [⟨.coefficient, c.syntheticAndRound⟩, ⟨.prepareQuery, c.prepareQuery⟩] ++
  waitAndReturn c.waitDoublings ++
  [⟨.ratio, c.ratio⟩, ⟨.accumulatorInput, c.accumulatorInput⟩, ⟨.accumulate, 1⟩,
    ⟨.roundAdvance, c.roundAdvance⟩]

/-- F.8 has three named passes. Loop control is charged separately. -/
def decoderPasses : List Event := [⟨.read, 1⟩, ⟨.sample, 1⟩, ⟨.push, 1⟩]

def decoderRounds {n : Nat} (c : Timing n) : List (List Event) :=
  List.ofFn fun j => ⟨.decodeControl, c.decodeControl j⟩ :: decoderPasses

def closingEvents {n : Nat} (p : Nat) (c : Timing n) : List Event :=
  if n = 0 then [⟨.cleanup, c.emptyCleanup⟩, ⟨.install, 1⟩]
  else
    [⟨.rescaleControl, c.rescaleControl⟩] ++
    List.replicate (DecodePrecisionSchedule.accumulatorBits p n) ⟨.rescale, 1⟩ ++
    [⟨.resetOffset, 1⟩, ⟨.offsetControl, c.offsetControl⟩] ++
    List.replicate n ⟨.offsetUpdate, 1⟩ ++ (decoderRounds c).flatten ++
    [⟨.releaseDecoder, c.releaseDecoder⟩, ⟨.cleanup, c.cleanup⟩, ⟨.install, 1⟩]

structure Schedule where
  init : List Event
  setup : List Event
  stages : List (List Event)
  closing : List Event

/-- G.4 charges a fresh product table to each moment stage. For an empty
input there is no budget write, setup, moment stage, or decoder loop. -/
def referenceSchedule {n : Nat} (p s : Nat) (nodes : Fin n → Int) (c : Timing n) : Schedule :=
  ⟨[⟨.prompt, n+2⟩, ⟨.parseConstants, c.parseConstants⟩, ⟨.recoverLength, c.recoverLength⟩] ++
      (if n = 0 then [] else [⟨.writeBudget, c.writeBudget⟩]),
    if n = 0 then [] else [⟨.setup, c.setup⟩],
    List.ofFn (fun i => momentStage s (Array.ofFn nodes) (c.moments i)),
    closingEvents p c⟩

def Schedule.handoffPosition (trace : Schedule) : Nat :=
  elapsed trace.init + elapsed trace.setup + (trace.stages.map elapsed).sum + elapsed trace.closing

/-- The first target event is a singleton pass after the loader ends. -/
def Schedule.throughFirst (trace : Schedule) : List Event :=
  trace.init ++ trace.setup ++ trace.stages.flatten ++ trace.closing ++ [⟨.firstTarget, 1⟩]

theorem referenceSchedule_counts {n : Nat} (p s : Nat) (nodes : Fin n → Int) (c : Timing n) :
    (referenceSchedule p s nodes c).stages.length = n ∧
    (∀ i : Fin n, (tableWrites s (Array.ofFn nodes) (c.moments i).tableWrite).length =
      ∑ j ∈ Finset.range n, (j+2)) ∧
    (decoderRounds c).length = n ∧ elapsed decoderPasses = 3 := by
  refine ⟨by simp [referenceSchedule], ?_, by simp [decoderRounds], rfl⟩
  intro i
  simpa [tableWrites] using IntegerProductTable.writeCount_spec s (Array.ofFn nodes)

/-- Counted entry paired with the actual loader result. No target output
is manufactured from the timeline. The table schedule does not feed the
already supplied coefficient and ratio values. -/
noncomputable def runWithSchedule {q m n w t : Nat} (p s : Nat) (nodes : Fin n → Int)
    (c : Timing n) (M : Machine.Program q m) (A : Finset (Fin q)) (q0 : Fin q)
    (data : Fin n → ReferenceMomentLoader.RoundData)
    (work : Fin w → ℝ) (heads : Fin t → Nat) (initFlag : ℝ) :
    ReferenceMomentLoader.Result q w t × Schedule :=
  (ReferenceMomentLoader.referenceLoader p M A q0 data work heads initFlag,
    referenceSchedule p s nodes c)

theorem read_count_matches_schedule {m n : Nat} (hm : 2 ≤ m) (p s : Nat)
    (bits : Fin n → Bool) (x ω : Fin n → ℝ)
    (data : Fin n → ReferenceMomentLoader.RoundData) (nodes : Fin n → Int) (c : Timing n)
    (hb : 0 < n → ReferenceMomentLoader.DataBounds p bits x ω data) :
    (ReferenceMomentLoader.decodeExit p m data).1.length =
      (referenceSchedule p s nodes c).stages.length := by
  rw [ReferenceMomentLoader.read_count hm p bits x ω data hb,
    (referenceSchedule_counts p s nodes c).1]

/-- Completed stages include any zero-cost stage at a boundary. A positive
partial cost is reported only when the cut lies strictly inside a stage. -/
def cutStages (fuel : Nat) : List Nat → List Nat × Option Nat
  | [] => ([], none)
  | c :: cs =>
    if c ≤ fuel then
      let tail := cutStages (fuel-c) cs
      (c :: tail.1, tail.2)
    else ([], if fuel = 0 then none else some fuel)

theorem cutStages_elapsed (fuel : Nat) (costs : List Nat) :
    let bs := cutStages fuel costs
    (StagePrefix.mk 0 bs.1 bs.2 0).elapsed = min fuel costs.sum := by
  induction costs generalizing fuel with
  | nil => simp [cutStages, StagePrefix.elapsed]
  | cons c cs ih =>
    by_cases hc : c ≤ fuel
    · have ht := ih (fuel-c)
      simp only [StagePrefix.elapsed, Nat.zero_add, Nat.add_zero] at ht
      simp only [cutStages, if_pos hc, StagePrefix.elapsed, List.sum_cons, Nat.zero_add, Nat.add_zero]
      omega
    · have hmin : min fuel (c + cs.sum) = fuel := Nat.min_eq_left (by omega)
      simp only [cutStages, if_neg hc]
      by_cases hzero : fuel = 0 <;>
        simp [hzero, StagePrefix.elapsed, List.sum_cons, hmin]

theorem cutStages_within (fuel : Nat) (costs : List Nat) (S : Nat)
    (hcost : ∀ c ∈ costs, c ≤ S) :
    let bs := cutStages fuel costs
    (StagePrefix.mk 0 bs.1 bs.2 0).withinStages costs.length S := by
  induction costs generalizing fuel with
  | nil => simp [cutStages, StagePrefix.withinStages]
  | cons c cs ih =>
    have hhead : c ≤ S := hcost c (by simp)
    by_cases hc : c ≤ fuel
    · have ht := ih (fuel-c) (fun d hd => hcost d (List.mem_cons_of_mem _ hd))
      simp only [cutStages, if_pos hc, List.length_cons, StagePrefix.withinStages]
      obtain ⟨hdone, hslot⟩ := ht
      constructor
      · intro d hd
        rcases List.mem_cons.mp hd with rfl | hd
        · exact hhead
        · exact hdone d hd
      · cases ho : (cutStages (fuel-c) cs).2 with
        | none =>
          simp [ho] at hslot ⊢
          omega
        | some u =>
          simp [ho] at hslot ⊢
          exact ⟨by omega, hslot.2⟩
    · simp only [cutStages, if_neg hc]
      by_cases hzero : fuel = 0
      · simp [hzero, StagePrefix.withinStages]
      · simp [hzero, StagePrefix.withinStages]
        omega

theorem cutStages_spec (fuel : Nat) (costs : List Nat) (S : Nat)
    (hcost : ∀ c ∈ costs, c ≤ S) :
    let bs := cutStages fuel costs
    let p := StagePrefix.mk 0 bs.1 bs.2 0
    p.elapsed = min fuel costs.sum ∧ p.withinStages costs.length S :=
  ⟨cutStages_elapsed fuel costs, cutStages_within fuel costs S hcost⟩

#guard cutStages 3 [3,0,4] = ([3,0], none)
#guard cutStages 5 [3,0,4] = ([3,0], some 2)
#guard cutStages 9 [3,0,4] = ([3,0,4], none)

private theorem elapsed_append (as bs : List Event) :
    elapsed (as ++ bs) = elapsed as + elapsed bs := by
  simp [elapsed, List.sum_append]

private theorem elapsed_flatten (stages : List (List Event)) :
    elapsed stages.flatten = (stages.map elapsed).sum := by
  induction stages with
  | nil => rfl
  | cons events rest ih => simp [List.flatten_cons, elapsed_append, ih]

theorem firstTarget_position (trace : Schedule) :
    elapsed trace.throughFirst = trace.handoffPosition + 1 := by
  have hone : elapsed [⟨.firstTarget, 1⟩] = 1 := rfl
  simp [Schedule.throughFirst, Schedule.handoffPosition, elapsed_append, elapsed_flatten,
    hone, Nat.add_assoc]

/-- Cut real phase lengths in order. Only the parts already traversed
enter the budget, even when the last moment round has not returned. -/
def Schedule.prefix (trace : Schedule) (fuel : Nat) : Nat × StagePrefix :=
  let init := elapsed trace.init
  let afterInit := fuel - init
  let setup := elapsed trace.setup
  let afterSetup := afterInit - setup
  let costs := trace.stages.map elapsed
  let done := cutStages afterSetup costs
  (min fuel init,
    ⟨min afterInit setup, done.1, done.2, min (afterSetup - costs.sum) (elapsed trace.closing)⟩)

def Schedule.prefixPosition (trace : Schedule) (fuel : Nat) : Nat :=
  let used := trace.prefix fuel
  used.1 + used.2.elapsed

theorem schedulePrefix_elapsed (trace : Schedule) (fuel : Nat) :
    trace.prefixPosition fuel = min fuel trace.handoffPosition := by
  let used := fuel - elapsed trace.init - elapsed trace.setup
  let costs := trace.stages.map elapsed
  have hcut := cutStages_elapsed used costs
  simp only [StagePrefix.elapsed, Nat.zero_add, Nat.add_zero] at hcut
  unfold Schedule.prefixPosition Schedule.prefix Schedule.handoffPosition StagePrefix.elapsed
  change min fuel (elapsed trace.init) +
    (min (fuel - elapsed trace.init) (elapsed trace.setup) + (cutStages used costs).1.sum +
      (cutStages used costs).2.getD 0 + min (used - costs.sum) (elapsed trace.closing)) = _
  dsimp only [used, costs] at hcut ⊢
  omega

/-- The exponent is fixed once the four cost constants are fixed. -/
def fixedExponent (cInit cStage aSetup aClose : Nat) : Nat :=
  firstBudgetExponent (cInit + (aSetup+aClose+1)*cStage + 1)

/-- G.4–G.5 for the generated schedule, including a cut during the
last moment stage. The hypotheses are implementation bounds for the
initializer, each moment round, setup and closing individually. -/
theorem schedulePrefix_budget {n : Nat} (hn : 1 ≤ n) (p s : Nat)
    (nodes : Fin n → Int) (c : Timing n) (cInit cStage aSetup aClose fuel : Nat) :
    let σ := fixedExponent cInit cStage aSetup aClose
    let W := prefixWidth (n+2) σ
    let S := cStage * W^8
    let trace := referenceSchedule p s nodes c
    elapsed trace.init ≤ cInit * (σ+1)^2 * (n+2)^6 →
    elapsed trace.setup ≤ aSetup*S →
    (∀ i : Fin n, elapsed (momentStage s (Array.ofFn nodes) (c.moments i)) ≤ S) →
    elapsed trace.closing ≤ aClose*S →
    4 * trace.prefixPosition fuel ≤ positionBudget (n+2) σ := by
  dsimp only
  intro hi hs hr hc
  let σ := fixedExponent cInit cStage aSetup aClose
  let W := prefixWidth (n+2) σ
  let S := cStage * W^8
  let trace := referenceSchedule p s nodes c
  let used := trace.prefix fuel
  have hcost (d : Nat) (hd : d ∈ trace.stages.map elapsed) : d ≤ S := by
    obtain ⟨events, hevents, rfl⟩ := List.mem_map.mp hd
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hevents
    exact hr i
  have hlen : (trace.stages.map elapsed).length = n := by
    rw [List.length_map, (referenceSchedule_counts p s nodes c).1]
  have hstages : used.2.withinStages n S := by
    have h := (cutStages_spec (fuel - elapsed trace.init - elapsed trace.setup)
      (trace.stages.map elapsed) S hcost).2
    rw [hlen] at h
    exact h
  have hinit : used.1 ≤ elapsed trace.init := Nat.min_le_right _ _
  have hsetup : used.2.setup ≤ aSetup*S := (Nat.min_le_right _ _).trans hs
  have hclosing : used.2.closing ≤ aClose*S := (Nat.min_le_right _ _).trans hc
  have hextra : used.2.setup + used.2.closing ≤ (aSetup+aClose)*S := by
    rw [Nat.add_mul]
    exact Nat.add_le_add hsetup hclosing
  have hp := initializedPrefix_le used.2 n (aSetup+aClose) cStage W
    used.1 (elapsed trace.init) hinit hstages hextra
  exact four_mul_prefix_le_budget n cInit (aSetup+aClose+1) cStage
    (elapsed trace.init) (trace.prefixPosition fuel) hn hi hp

/-- If the full generated schedule satisfies the local bounds, the
following target pass is also within V. Its unit cost is not part of the
G.5 loader elapsed time. -/
theorem next_position_budget {n : Nat} (hn : 1 ≤ n) (p s : Nat)
    (nodes : Fin n → Int) (c : Timing n) (cInit cStage aSetup aClose : Nat) :
    let σ := fixedExponent cInit cStage aSetup aClose
    let W := prefixWidth (n+2) σ
    let S := cStage * W^8
    let trace := referenceSchedule p s nodes c
    elapsed trace.init ≤ cInit * (σ+1)^2 * (n+2)^6 →
    elapsed trace.setup ≤ aSetup*S →
    (∀ i : Fin n, elapsed (momentStage s (Array.ofFn nodes) (c.moments i)) ≤ S) →
    elapsed trace.closing ≤ aClose*S →
    elapsed trace.throughFirst ≤ positionBudget (n+2) σ := by
  dsimp only
  intro hi hs hr hc
  let trace := referenceSchedule p s nodes c
  have h := schedulePrefix_budget hn p s nodes c cInit cStage aSetup aClose
    trace.handoffPosition hi hs hr hc
  rw [schedulePrefix_elapsed, Nat.min_self] at h
  rw [firstTarget_position]
  change trace.handoffPosition + 1 ≤ _
  have hV : 0 < positionBudget (n+2) (fixedExponent cInit cStage aSetup aClose) :=
    Nat.mul_pos (Nat.two_pow_pos _) (Nat.pow_pos (by omega))
  omega

/-- The empty branch uses its own fixed feedback allowance. There are no
moment or decoding rounds, and the installation is counted once. -/
theorem empty_positions (p s : Nat) (nodes : Fin 0 → Int) (c : Timing 0) :
    let trace := referenceSchedule p s nodes c
    trace.handoffPosition = 2 + c.parseConstants + c.recoverLength + c.emptyCleanup + 1 ∧
      elapsed trace.throughFirst = trace.handoffPosition + 1 := by
  refine ⟨?_, firstTarget_position _⟩
  simp [Schedule.handoffPosition, referenceSchedule, closingEvents, elapsed]
  omega

/-- Check the counted execution against the underlying logical program,
including the installed stack and the actual first target transition. -/
theorem runWithSchedule_correct {q m n w t : Nat} (hm : 2 ≤ m) (p s : Nat)
    (nodes : Fin n → Int) (c : Timing n) (M : Machine.Program q m)
    (A : Finset (Fin q)) (q0 : Fin q) (bits : Fin n → Bool) (x ω : Fin n → ℝ)
    (data : Fin n → ReferenceMomentLoader.RoundData)
    (hb : 0 < n → ReferenceMomentLoader.DataBounds p bits x ω data)
    (work : Fin w → ℝ) (heads : Fin t → Nat) (initFlag : ℝ) :
    let out := runWithSchedule p s nodes c M A q0 data work heads initFlag
    let start : Machine.Config q m :=
      ⟨q0, [], (List.ofFn bits).map (RobustCodeStackDecode.symbol hm)⟩
    out.1.installed.target = Machine.encodeConfig start ∧
    out.1.firstPass.1 = true ∧ out.1.firstPass.2.target = Machine.encodeConfig (Machine.step M start) ∧
    out.1.readBits.length = out.2.stages.length ∧
    elapsed out.2.throughFirst = out.2.handoffPosition+1 := by
  obtain ⟨hbts, hi, ht⟩ :=
    ReferenceMomentLoader.referenceLoader_spec hm p M A q0 bits x ω data hb work heads initFlag
  dsimp only [runWithSchedule]
  rw [hi, ht, hbts, (referenceSchedule_counts p s nodes c).1]
  simp [firstTarget_position]

private def testTiming (n : Nat) : Timing n where
  parseConstants := 2
  recoverLength := 1
  writeBudget := 4
  setup := 7
  moments _ := ⟨0, 0, 0, fun _ => 1, 0, 0, 3, 0, 0, 0⟩
  rescaleControl := 0
  offsetControl := 0
  decodeControl _ := 0
  releaseDecoder := 2
  cleanup := 3
  emptyCleanup := 6

-- Twenty-five positions reach partway into the only moment stage.
#guard ((referenceSchedule 1 0 (fun _ : Fin 1 => 0) (testTiming 1)).prefix 25).2.current == some 8
#guard ((referenceSchedule 1 0 (fun _ : Fin 1 => 0) (testTiming 1)).prefix 27).2.completed == [10]
#guard (referenceSchedule 1 0 (fun _ : Fin 1 => 0) (testTiming 1)).handoffPosition == 42
#guard elapsed (referenceSchedule 1 0 (fun _ : Fin 1 => 0) (testTiming 1)).throughFirst == 43
#guard (referenceSchedule 1 0 (fun _ : Fin 0 => 0) (testTiming 0)).handoffPosition == 12
#guard elapsed (referenceSchedule 1 0 (fun _ : Fin 0 => 0) (testTiming 0)).throughFirst == 13

#print axioms read_count_matches_schedule
#print axioms cutStages_elapsed
#print axioms cutStages_within
#print axioms afterReady_passes
#print axioms next_position_budget
#print axioms cutStages_spec
#print axioms referenceSchedule_counts
#print axioms firstTarget_position
#print axioms schedulePrefix_elapsed
#print axioms schedulePrefix_budget
#print axioms empty_positions
#print axioms runWithSchedule_correct

end Coconut.ReferenceLoaderCost
