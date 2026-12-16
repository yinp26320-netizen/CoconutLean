import Coconut.F4PublishedLoader
import Coconut.D3PhysicalControl
import Coconut.F3PhysicalClock

/-!
# Node and weight arrival at the product table

For the 145-page manuscript, D.3, F.2–F.3 and G.4–G.5.
Each round starts with the seven tapes actually wired to the loader. The
length and grid tapes drive the node program. The other three tapes must
survive every instruction, including both internal arithmetic calls.

The clock below ends **before** executing label D. The product writer
consumes that instruction. Its initial coefficient is not an input here.
-/

namespace Coconut.ExecutedPrice.RealClock.NodeArrival
noncomputable section
open F3CoefficientRun
open F3CoefficientRun.FrontSpace (q k Host entry handoff)
open D3MomentRecordTape.Configured (Bank Inputs)
open D3PhysicalControl
open F4UniformMomentRun F4UniformMomentRun.Caller
open PulseSpace
open PulseSpace.Published.Physical (placed other start_spec)
open Successor (C)

set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 800000

variable {D p m r d a₀ : ℕ} {eps K : ℚ} {b : Bank} {ts : List ℕ}
  {U : Host D} {t : ℕ} {trace : ℕ → Scan.Cfg D}

/-- These are the exact words in the product pass of Resident.Result. -/
def port (p : ℕ) (eps K : ℚ) (n : ℕ) (b : Bank) : Inlet.Port :=
  (RecordRun.pins p eps K).output (D3MomentRecordTape.terminal p eps K n b.c0)

/-- The seven occupied positions in the freshly loaded register file. -/
structure Loaded (x : Scan.Cfg D) (b : Bank) (r : ℕ) : Prop where
  pc : x.pc.val = 0
  length : x.stacks 0 = b.c0
  first : x.stacks 1 = b.setup 13
  second : x.stacks 2 = b.setup 14
  third : x.stacks 3 = b.setup 15
  coeff : x.stacks 133 = b.setup 11
  acc : x.stacks 134 = b.setup 12
  round : x.stacks 135 = ReadDepth.tally r
  vacant : ∀ i : Fin k, 4 ≤ i.val → i.val ≠ 133 → i.val ≠ 134 → i.val ≠ 135 →
    x.stacks i = []

theorem loaded (room : C G3SetupTape.a+2+(602+FrontSpace.J D a₀) ≤ C7R9Tap.base d)
    (pc : Fin 16 ↪ Fin (q D)) (P : Plan d G3SetupTape.a)
    (zero : (pc 0).val = 0) (b : Bank) (r : ℕ) :
    Loaded ((placed room (pc 0) P other).start b r) b r := by
  obtain ⟨at₀,length,g₁,g₂,g₃,hc,ha,hr,free⟩ := start_spec room pc P b r
  exact ⟨(congrArg Fin.val at₀).trans zero,length,g₁,g₂,g₃,hc,ha,hr,free⟩

private theorem sources {x : Scan.Cfg D} (init : Loaded x b r) :
    ∀ i, x.stacks (Driver.sources (by decide : 89 ≤ k) i) =
      D3PhysicalControl.Front.sources b i := by
  intro i
  fin_cases i
  · exact init.length
  · exact init.first
  · exact init.second
  · exact init.third

/-- There is only one walk. In particular, the time bound counts the
very instructions whose last state supplies the product table. -/
structure Reached (U : Host D) (x : Scan.Cfg D) (b : Bank) (r : ℕ)
    (u : Inlet.Port) (ts : List ℕ) (t : ℕ) (trace : ℕ → Scan.Cfg D) : Prop where
  start : trace 0 = x
  walk : ParallelStore.Walk U trace t
  internal : ∀ i < t, (trace i).pc.val < D
  saved : ∀ i ≤ t, ∀ j : Fin k, j.val < 4 ∨ 89 ≤ j.val →
    (trace i).stacks j = x.stacks j
  terminal : PackedEntry.terminal (entry D) (trace t) u
  free : Scan.free (trace t).stacks
  clean : ∀ j : Fin k, 4 ≤ j.val → j.val < 89 →
    j.val ≠ 8 → j.val ≠ 9 → j.val ≠ 10 → (trace t).stacks j = []
  length : (trace t).stacks 0 = b.c0
  coeff : (trace t).stacks 133 = b.setup 11
  acc : (trace t).stacks 134 = b.setup 12
  round : (trace t).stacks 135 = ReadDepth.tally r
  spare : ∀ j : Fin k, 89 ≤ j.val → j.val ≠ 133 → j.val ≠ 134 → j.val ≠ 135 →
    (trace t).stacks j = []
  positive : 0 < t
  cost : t ≤ 35*(1+ts.sum)
  charge : 1+t ≤ 36*(1+ts.sum)

namespace Reached
variable {x : Scan.Cfg D} {u : Inlet.Port} (h : Reached U x b r u ts t trace)
include h

theorem early (i : ℕ) (hi : i < t) (sign : Bool) :
    (trace i).pc ≠ (FrontSpace.exit D).tag sign := by
  intro heq
  have low := h.internal i hi
  rw [heq] at low
  cases sign
  · rw [(handoff D).2.2.1] at low
    omega
  · rw [(handoff D).2.2.2.1] at low
    omega

theorem launch :
    PackedEntry.placed (entry D) (trace t) =
      Scan.state (trace t).stacks D (.openRow u.nodes [] (ProductSweep.tape [[true]])) :=
  Scan.launch h.terminal h.free

end Reached

private theorem cleared {v : ParallelStore.Tree.Bits k} {z : D3MomentRecordTape.Output}
    (main : readAt (Receive.mainSlots (by decide : 89 ≤ k)) v = Close.onlyOutput z)
    (work : Driver.Clean v) (i : Fin k) (lo : 4 ≤ i.val) (hi : i.val < 89)
    (s : i.val ≠ 8) (x : i.val ≠ 9) (y : i.val ≠ 10) : v i = [] := by
  by_cases e : 15 ≤ i.val
  · exact work i e hi
  let a : Fin 11 := ⟨i.val-4,by omega⟩
  have addr : Receive.mainSlots (by decide : 89 ≤ k) a = i := by
    apply Fin.ext
    change 4 + (i.val-4) = i.val
    omega
  have eq : v i = Close.onlyOutput z a := by
    rw [← addr]
    exact congrFun main a
  rw [eq]
  have off : a.val ≠ 4 ∧ a.val ≠ 5 ∧ a.val ≠ 6 := by dsimp [a]; omega
  have clearSlot (z₀ : Fin 11) (away : z₀.val ≠ 4 ∧ z₀.val ≠ 5 ∧ z₀.val ≠ 6) :
      Close.onlyOutput z z₀ = [] := by
    fin_cases z₀ <;> first | rfl | simp at away
  exact clearSlot a off

/-- Lock the exact first return from the resident record. The input to
`same_time` and the observation of all three output stacks come from
the same `seg`. No extra timing or output certificate is used. -/
theorem from_loaded {x : Scan.Cfg D}
    (active : Driver.Runs U (by decide) ((entry D).tag false) p eps K)
    (init : Loaded x b r) (inp : Inputs b p (m+1))
    (seg : Resident.Segment p eps K (m+1) b (ReadDepth.tally r) ts) :
    ∃ t trace, Reached U x b r (port p eps K (m+1) b) ts t trace := by
  have emp : Driver.Clean x.stacks := by
    intro i lo hi
    exact init.vacant i (by omega) (by omega) (by omega) (by omega)
  have h := Driver.same_time active init.pc inp (sources init) emp seg.2.2.1
  obtain ⟨d',v,pos,cap,sc,no,we,mainOut,clean,_,tr,_⟩ := h
  let run := fun i => (ParallelStore.next U)^[i] x
  have last : run d' = ⟨(entry D).tag false,v⟩ := tr.last
  have arrive : PackedEntry.terminal (entry D) (run d') (port p eps K (m+1) b) := by
    unfold port
    rw [last, ← seg.2.2.2.1, seg.2.2.1.1]
    exact ⟨rfl,sc,no,we⟩
  have spare (j : Fin k) (hj : 89 ≤ j.val)
      (a : j.val ≠ 133) (b' : j.val ≠ 134) (c : j.val ≠ 135) :
      (run d').stacks j = [] :=
    (tr.save d' le_rfl j (.inr hj)).trans (init.vacant j (by omega) a b' c)
  refine ⟨d',run,rfl,tr.walk,?_,tr.save,arrive,?_,?_,?_,?_,?_,?_,spare,pos,cap,?_⟩
  · intro i hi
    obtain ⟨j,eq⟩ := (tr.mid i hi).1
    change Driver.pcs ((entry D).tag false) j = (run i).pc at eq
    rw [← eq]
    exact j.isLt
  · intro j lo hi
    exact spare j lo (by omega) (by omega) (by omega)
  · rw [last]
    exact cleared mainOut clean
  · exact (tr.save d' le_rfl 0 (.inl (by decide))).trans init.length
  · exact (tr.save d' le_rfl 133 (.inr (by decide))).trans init.coeff
  · exact (tr.save d' le_rfl 134 (.inr (by decide))).trans init.acc
  · exact (tr.save d' le_rfl 135 (.inr (by decide))).trans init.round
  · omega

/-- Direct consumer of the physical loader for the first and all
subsequent rounds. `r` is precisely the counter preserved by the caller. -/
theorem arrive (room : C G3SetupTape.a+2+(602+FrontSpace.J D a₀) ≤ C7R9Tap.base d)
    (pc : Fin 16 ↪ Fin (q D)) (P : Plan d G3SetupTape.a)
    (zero : (pc 0).val = 0)
    (active : Driver.Runs U (by decide) ((entry D).tag false) p eps K)
    (inp : Inputs b p (m+1))
    (seg : Resident.Segment p eps K (m+1) b (ReadDepth.tally r) ts) :
    ∃ t trace, Reached U ((placed room (pc 0) P other).start b r) b r
      (port p eps K (m+1) b) ts t trace :=
  from_loaded active (loaded room pc P zero b r) inp seg

/-- On the published bank the four `Inputs` equations are definitional. -/
theorem published (room : C G3SetupTape.a+2+(602+FrontSpace.J D a₀) ≤ C7R9Tap.base d)
    (pc : Fin 16 ↪ Fin (q D)) (P : Plan d G3SetupTape.a)
    (zero : (pc 0).val = 0) {σ : ℕ}
    (active : Driver.Runs U (by decide) ((entry D).tag false) p eps K)
    (seg : Resident.Segment p eps K (m+1) (Published.bank p (m+1) σ)
      (ReadDepth.tally r) ts) :
    let a := Published.bank p (m+1) σ
    ∃ t trace, Reached U ((placed room (pc 0) P other).start a r) a r
      (port p eps K (m+1) a) ts t trace :=
  arrive room pc P zero active ⟨rfl,rfl,rfl,rfl⟩ seg

end
end Coconut.ExecutedPrice.RealClock.NodeArrival
