import T5UniformSingleTape

/-!
# A single driver for Theorems 2, 4 and 5 (145 pages, e882d36c)

The open obligation is the installed row program, including its time
bound.  The layout, code and constant must be fixed before either input.
The invariant is proof data and need not be supplied to the machine.
The independent deadline is a binary input in Theorem 5.  For the two
language inclusions, the fixed polynomial is evaluated on the raw word.
-/

namespace CoconutDecember.T5DriverReduction

open Polynomial PET2Polytime PEJ5WindowMachineTime T5UniformSingleTape
open Schedule145 EntryMachine
open PET1LinearRecognition (Decoder)

set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

variable {d l : ℕ} {net : Fin l → I4.LayerWeights d}

/-- The two descriptions evaluate the same stored state, including every
cache entry.  The schedule's length argument does not change the events. -/
theorem same_state (cfg : Recognizer net) (w : List Bool) (i : ℕ) :
    Schedule145.reference cfg w i = numerical cfg w i := rfl

theorem same_answer (cfg : Recognizer net) (valid : cfg.Valid) (w : List Bool) (H : ℕ) :
    Schedule145.answer cfg w H = windowBit cfg w H :=
  Bool.eq_iff_iff.mpr ((Schedule145.answer_iff cfg w valid H).trans
    (windowBit_iff cfg w H).symm)

theorem eos (cfg : Recognizer net) (valid : cfg.Valid) (w : List Bool) :
    Schedule145.answer cfg w 0 = true ↔ Observed cfg w 0 := by
  rw [same_answer cfg valid, eos_only]

theorem at_threshold (cfg : Recognizer net) (valid : cfg.Valid) (w : List Bool) (H : ℕ)
    {z : PEJ5KVOnline.State net (eosRow w + H)} {x : Fin d → ℚ}
    (hr : Schedule145.reference cfg w (eosRow w + H) = some z) (hx : z.hidden = some x)
    (he : x cfg.coordinate = cfg.threshold) : Schedule145.answer cfg w H = true := by
  rw [same_answer cfg valid]
  exact last_equal cfg w H hr hx he

section RowProgram

variable {A X S : Type} [DecidableEq A] [Fintype A] [Fintype X] [Fintype S]
  (cfg : Recognizer net) (r : Driver.Layout A X S)

/-- The scheduler and the continuation code are those of the given layout. -/
def asHost : Host :=
  Replay.host cfg r.slots r.event r.out r.initial r.caches r.order
    (Sum.inl (0 : Fin 6) : Driver.Loop X) r.loop

theorem same_machine : (asHost cfg r).tm = Driver.machine cfg r := rfl

def Rows (c : ℕ) : Prop :=
  ∀ w H, ∃ inv : {i : ℕ} → Prefix net i → Driver.CellStore S → (Ports A → List Symbol) → Prop,
    Driver.computes cfg r w H inv c

/-- Both time bounds use the driver on the raw word and the given H. -/
theorem bit_runs (valid : cfg.Valid) (ha : 1 ≤ cfg.a) (free : r.Free) {c : ℕ}
    (rows : Rows cfg r c) :
    BitRuns cfg (asHost cfg r) (Driver.factor cfg r c) := by
  intro w H
  rw [← same_answer cfg valid]
  exact (Driver.outputs cfg r valid ha free c rows w H).1

theorem eighth_runs_of_rows (valid : cfg.Valid) (ha : 1 ≤ cfg.a) (free : r.Free)
    {c : ℕ} (rows : Rows cfg r c) :
    EighthRuns cfg (asHost cfg r) (Driver.eighthFactor cfg r c) :=
  eighth_runs cfg _ _ (bit_runs cfg r valid ha free rows)

theorem single_of_rows (valid : cfg.Valid) (ha : 1 ≤ cfg.a) (free : r.Free) {c : ℕ}
    (rows : Rows cfg r c) : UniformDecision cfg :=
  single_of_bit_runs cfg _ _ (bit_runs cfg r valid ha free rows)

/-- The pre-existing geometric scheduler interface is a consequence of
the same program. Its phase labels only partition the charged steps. -/
theorem geometric_host (D : Decoder net) (free : r.Free) {c : ℕ}
    (rows : Rows D.windowConfig r c) :
    Installed (asHost D.windowConfig r) D.coefficient ∧
    ∀ w H, RowExecution (asHost D.windowConfig r) D (7*(40+c)) w H := by
  refine ⟨⟨free.1, rfl, rfl, rfl, free.2.2.2⟩, ?_⟩
  intro w H
  obtain ⟨inv, core⟩ := rows w H
  exact Driver.geometric_rows D.windowConfig r w H inv D.base rfl rfl free core
    (fun _ => .inputSchedule)

end RowProgram

/-- No row execution or correctness field is part of this finite data. -/
structure Program where
  A : Type
  X : Type
  S : Type
  [eqA : DecidableEq A]
  [finA : Fintype A]
  [finX : Fintype X]
  [finS : Fintype S]
  layout : Driver.Layout A X S
  cost : ℕ

attribute [local instance] Program.eqA Program.finA Program.finX Program.finS

def Realizes (cfg : Recognizer net) (p : Program) : Prop :=
  p.layout.Free ∧ Rows cfg p.layout p.cost

/-- This is the remaining construction problem. In particular the program
cannot depend on a horizon or on the input word. -/
def Construction (eps : ℚ) : Prop :=
  ∀ {d l : ℕ} {net : Fin l → I4.LayerWeights d} (cfg : Recognizer net),
    Admissible cfg eps → ∃ p : Program, Realizes cfg p

theorem admissible_geom (D : Decoder net) {eps : ℚ} (hd : D.eps = eps) :
    Admissible D.windowConfig eps :=
  ⟨hd, hd ▸ D.eps_pos, D.coefficient_pos, rfl, D.windowConfig_valid,
    D.dimension_le, D.query_le, D.value_le⟩

variable {eps : ℚ}

theorem theorem5_of_construction (make : Construction eps)
    (cfg : Recognizer net) (ok : Admissible cfg eps) : UniformDecision cfg := by
  obtain ⟨p, free, rows⟩ := make cfg ok
  exact single_of_rows cfg p.layout ok.2.2.2.2.1 ok.2.2.1 free rows

theorem nope_hosts (make : Construction eps) : NoPEHosts eps := by
  intro d l net cfg _ ok
  obtain ⟨p, free, rows⟩ := make cfg ok
  exact ⟨_, _, eighth_runs_of_rows cfg p.layout ok.2.2.2.2.1 ok.2.2.1 free rows⟩

theorem geometric_windows (make : Construction eps) : WindowSupply eps := by
  intro d l net D hd
  obtain ⟨p, free, rows⟩ := make D.windowConfig (admissible_geom D hd)
  exact ⟨_, _, geometric_host p.layout D free rows⟩

/-- The same witness works for the independent window and the language.
The polynomial prologue is charged by the single-tape compiler. -/
theorem geom_pair (D : Decoder net) (p : Program) (hp : Realizes D.windowConfig p)
    {H : ℕ[X]} {L : Language} (lang : RecognizesBy D L H) :
    UniformDecision D.windowConfig ∧
    ∃ (q k : ℕ) (M : PEFixedMachine.Machine (Fin q) (Fin k)) (b : ℕ),
      Decides M L (fun n => b * (n+2+H.eval n)^16) := by
  let R := asHost D.windowConfig p.layout
  let B := Driver.eighthFactor D.windowConfig p.layout p.cost
  have runs : EighthRuns D.windowConfig R B :=
    eighth_runs_of_rows D.windowConfig p.layout D.windowConfig_valid D.coefficient_pos hp.1 hp.2
  refine ⟨single_of_eighth _ R B runs, ?_⟩
  obtain ⟨q,k,M,rep,a,sim⟩ := tapeCompilation R H
  refine ⟨q,k,M,_,decide_runs D H lang R B ?_ M rep a sim⟩
  intro w
  have out := runs w (H.eval w.length)
  rw [windowBit_geometric] at out
  simpa only [Schedule145.radius, Schedule145.base, Schedule145.exponent,
    show D.windowConfig.encoding = .geometric D.base from rfl, pow_one, windowLength] using out

theorem nope_pair (cfg : Recognizer net) (ok : Admissible cfg eps)
    (hn : cfg.encoding = .none) (p : Program) (hp : Realizes cfg p)
    {H : ℕ[X]} {L : Language} {low : ℚ} (lang : RecognizesWithin cfg low H L) :
    UniformDecision cfg ∧
    ∃ (q k : ℕ) (M : PEFixedMachine.Machine (Fin q) (Fin k)) (b : ℕ),
      Decides M L (fun n => b * ((n+2)^8+H.eval n)^16) := by
  have runs := eighth_runs_of_rows cfg p.layout ok.2.2.2.2.1 ok.2.2.1 hp.1 hp.2
  exact ⟨single_of_eighth cfg _ _ runs, nope_decider cfg hn _ _ runs lang⟩

theorem theorem2_of_construction (heps : 0 < eps) (make : Construction eps) :
    GeomPoly eps = P :=
  geom_eq_P_of_windows eps heps (geometric_windows make)

theorem geometric_reverse (make : Construction eps) {t : ℕ → ℝ} (ht : PositiveTail t)
    {L : Language} (h : Geom eps t L) : Time1 (singleTime t) L :=
  geom_subset_time1_pow16 (geometric_windows make) ht h

theorem nope_reverse (make : Construction eps) {t : ℕ → ℝ} (ht : PositiveTail t)
    {L : Language} (h : NoPE eps (augmented t) L) :
    Time1 (fun n => (augmented t n)^16) L :=
  nope_subset_time1_pow16 (nope_hosts make) ht h

theorem nope_poly_reverse (make : Construction eps) {L : Language} (h : NoPEPoly eps L) :
    P L :=
  nope_subset_P (nope_hosts make) h

end CoconutDecember.T5DriverReduction
