import Coconut.D3PhysicalControl
import Coconut.F4PublishedLoader
import Coconut.F4InstalledMoment
import Coconut.G6ArithmeticWeights
import Coconut.G3FirstLaunch

/-!
# The physical coefficient program and the cost of the lower continuation

A fixed assignment of labels, stacks and selection rows determines the width
and depth of the lower continuation. The varying table contributes only its
literal height to the common denominator. The bit bound may use the rate
for those literals, which is fixed for all source machines at a given
epsilon. All conclusions refer to the very list run by the caller.
-/

namespace Coconut.G6FrontWeights

open G6ArithmeticWeights
open G6RationalDecoder
open G6CallerWeights (Arm columns)
open G2CaptureResidual (bits)
open F4UniformMomentRun F4UniformMomentRun.Caller
open C7R9ReadyLayout (fixedSlot)
open C7R9Tap (base)
open Groups (Group)

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000

variable {d n f r m p G D e H L : ℕ}

section Caller
variable {P : Plan d G3SetupTape.a} (Q : PulseSpace P) (i : Idx P)
  (s : List (Group (base d) f)) (l : F3CoefficientRun.Install.Bank (base d))
  (body : List (Group (base d) r)) (x : Arm) (h : ℕ)

local notation "copy₀" => [PulseSpace.transfer (P:=P) l]
local notation "start₀" => firstRows Q i s
local notation "tree₀" => Q.coefficientRows body l
local notation "front₀" => Q.frontRows₀ i s tree₀

def old := Q.ordinary (F4ReciprocalEntry.space Q) reciprocal stopPC startPC front₀ i

def beforeRatio :=
  extendArm (extendArm x h copy₀) (max h 1) start₀

def frontDepth := max (max h 1) (start₀).length

def lo := lowerArm Q i (beforeRatio Q i s l x h) (frontDepth Q i s h)

def depth := depthOf (frontDepth Q i s h)

def denom (D : ℕ) :=
  D * Bank.denom (Bank.pool copy₀) * Bank.denom (Bank.pool start₀) *
    Bank.denom (localPool Q i)

def exponent (e : ℕ) :=
  fee (fee (fee e (Bank.pool copy₀)) (Bank.pool start₀)) (localPool Q i)

/-- The delivery group reads its two signed outputs from this bank. The
setup, countdown, reciprocal and round advance are the caller's own rows. -/
theorem installed (positive : 1 ≤ m) (fit : m ≤ p) (bound : Bound x h m p G D e body) :
    Bound (lo Q i s l x h) (depth Q i s h) m p G (denom Q i s l D)
      (exponent Q i s l e) (old Q i s l body) := by
  have delivered := (selected (fixedSlot d 0) Q.latch body copy₀ x h positive fit bound).1
  have combined := front Q i s tree₀ (extendArm x h copy₀) (max h 1)
    positive fit delivered
  exact G6ArithmeticWeights.installed Q i front₀ (beforeRatio Q i s l x h)
    (frontDepth Q i s h) positive fit combined.1 combined.2.1 combined.2.2

end Caller

/-! A fixed branch contributes the same rows to the finite coefficient
pool for every machine. For the native table only its literal height H and
the bound H ≤ L·bits p G can vary. -/

structure Price where
  arm : Arm
  height : ℕ
  denominator : ℕ → ℕ
  rate : ℕ → ℕ

namespace Price

def add (a : Price) (ys : List (Group n f)) : Price where
  arm := extendArm a.arm a.height ys
  height := max a.height ys.length
  denominator H := a.denominator H * Bank.denom (Bank.pool ys)
  rate L := fee (a.rate L) (Bank.pool ys)

def Paid (a : Price) (m p G H L : ℕ) (xs : List (Group n r)) : Prop :=
  Bound a.arm a.height m p G (a.denominator H) (a.rate L) xs

variable {a : Price} {xs : List (Group n r)}

theorem Paid.left (h : a.Paid m p G H L xs) (positive : 1 ≤ m) (fit : m ≤ p)
    (unit key : Fin n) (ys : List (Group n f)) :
    (a.add ys).Paid m p G H L (Router.combine unit key xs ys) :=
  (selected unit key xs ys a.arm a.height positive fit h).1

theorem Paid.right (h : a.Paid m p G H L xs) (positive : 1 ≤ m) (fit : m ≤ p)
    (unit key : Fin n) (ys : List (Group n f)) :
    (a.add ys).Paid m p G H L (Router.combine unit key ys xs) :=
  (selected unit key xs ys a.arm a.height positive fit h).2

end Price

section Placement
open F3CoefficientRun.FrontSpace
open Successor (C)
variable {b a : ℕ} (room : C G3SetupTape.a + 2 + (602+J b a) ≤ base d)

def stack (b : ℕ) : Price where
  arm := stackArm (q b) 4 k
  height := 3
  denominator H := ParallelStore.common 4 H
  rate L := ParallelStore.bits (q b) 4 k L

def address := (regs b a).trans (F3CoefficientRun.FrontSpace.embed room)

def program (T : Host b) := Bus.Wide.place (address room) (ParallelStore.bundle T)

/-- This is a placement of the entire joint register file. In particular
the native flags test all 185 stack heads, including the inactive ones. -/
theorem program_paid (T : Host b) (positive : 1 ≤ m)
    (short : ParallelStore.Short T H) (literal : H ≤ L * bits p G) :
    (stack b).Paid m p G H L (program room T) :=
  placed (address room) T positive short literal

theorem coordinate (i : Fin (C7R6StackTable.width (q b) 4 k)) :
    (address room i).val = C G3SetupTape.a + 31 + (R a + i.val) := rfl

end Placement

section EndSelection

variable (u : Fin n) (l : F3CoefficientRun.Install.Bank n) (tmp : Fin 4 ↪ Fin n)
  (release scale recode restore commit : List (Group n 6))

/-- The two signed exits have distinct control coordinates and select
the same release operation. Later rows use private phase bits. -/
def finishRows (native : List (Group n r)) :=
  let x₁ := Router.combine u (l 11) native release
  let x₂ := Router.combine u (l 10) x₁ release
  let x₃ := Router.combine u (tmp 0) x₂ scale
  let x₄ := Router.combine u (tmp 1) x₃ recode
  let x₅ := Router.combine u (tmp 2) x₄ restore
  Router.combine u (tmp 3) x₅ commit

def finishPrice (cost : Price) :=
  (((((cost.add release).add release).add scale).add recode).add restore).add commit

theorem finish_paid {cost : Price} {native : List (Group n r)}
    (positive : 1 ≤ m) (fit : m ≤ p) (h : cost.Paid m p G H L native) :
    (finishPrice release scale recode restore commit cost).Paid m p G H L
      (finishRows u l tmp release scale recode restore commit native) := by
  have a := h.left positive fit u (l 11) release
  have b := a.left positive fit u (l 10) release
  have c := b.left positive fit u (tmp 0) scale
  have d := c.left positive fit u (tmp 1) recode
  have e := d.left positive fit u (tmp 2) restore
  exact e.left positive fit u (tmp 3) commit

/-- The one-row loader is the zero branch of the actual carrier
selector. Its denominator is independent of the dynamic table. -/
theorem load_paid {cost : Price} {native : List (Group n r)}
    (unitGate : Fin n) (load : Group n 0)
    (positive : 1 ≤ m) (fit : m ≤ p) (h : cost.Paid m p G H L native) :
    ((finishPrice release scale recode restore commit cost).add [load]).Paid m p G H L
      (Router.combine u unitGate [load]
        (finishRows u l tmp release scale recode restore commit native)) :=
  (finish_paid u l tmp release scale recode restore commit positive fit h).right
    positive fit u unitGate [load]

end EndSelection

section ActualRows

open F3CoefficientRun.FrontSpace
open Successor (C)

local notation "A" => G3SetupTape.a
local notation "Z" => G3SetupTape.Ratio.a

variable {P : Plan d A} (Q : PulseSpace P) (i : Idx P) {b : ℕ}
  (room : C A + 2 + (602+J b Z) ≤ base d)
  (edge : Q.E = F3CoefficientRun.FrontSpace.E (C A) b Z)

def setup := G3RatioInstall.rows (Q.launchLayout (Q.front_gap edge))

def final := PulseSpace.Layout.finalBank room

variable (cost : Price)

/-- All four fields are fixed before choosing the literals. -/
def price : Price where
  arm := lo Q i (setup Q edge) (final room) cost.arm cost.height
  height := depth Q i (setup Q edge) cost.height
  denominator := denom Q i (setup Q edge) (final room) ∘ cost.denominator
  rate := exponent Q i (setup Q edge) (final room) ∘ cost.rate

variable (body : List (Group (base d) r))

def continuation := old Q i (setup Q edge) (final room) body

theorem priced (positive : 1 ≤ m) (fit : m ≤ p) (paid : cost.Paid m p G H L body) :
    (price Q i room edge cost).Paid m p G H L (continuation Q i room edge body) :=
  installed Q i (setup Q edge) (final room) body cost.arm cost.height positive fit paid

end ActualRows

section PhysicalRows
open F3CoefficientRun.FrontSpace
open Successor (C)
open PulseSpace.Published (Loader)

local notation "A" => G3SetupTape.a
local notation "Z" => G3SetupTape.Ratio.a

variable {P : Plan d A} (Q : PulseSpace P) (i : Idx P) {b : ℕ}
  (room : C A + 2 + (602+J b Z) ≤ base d)
  (edge : Q.E = F3CoefficientRun.FrontSpace.E (C A) b Z)
  (out : F3CoefficientRun.EndRoute.S (base d)) (load : Loader P (q b) k)

local notation "arm₀" => out.arm.code (out.tmp 0)
local notation "arm₁" => out.scale.code (out.tmp 1)
local notation "arm₂" => out.recode.code (out.tmp 2)
local notation "arm₃" => out.restore.code (out.tmp 3)
local notation "arm₄" => F3CoefficientRun.Commit.groups out.l out.done

/-- One initialization and all five output operations. The two signs
are two physical selectors, even though the selected list is identical. -/
def coefficientPrice :=
  (finishPrice arm₀ arm₁ arm₂ arm₃ arm₄ (stack b)).add [load.load]

def coefficient (T : Host b) :=
  load.rows (out.rows (program room T))

theorem coefficient_paid (T : Host b) (positive : 1 ≤ m) (fit : m ≤ p)
    (short : ParallelStore.Short T H) (literal : H ≤ L * bits p G) :
    (coefficientPrice out load).Paid m p G H L (coefficient room out load T) := by
  have native := program_paid room T positive short literal
  have endRows := finish_paid out.hu out.l out.tmp arm₀ arm₁ arm₂ arm₃ arm₄ positive fit native
  exact endRows.right positive fit (fixedSlot d 0) load.gate [load.load]

/-- These numbers are fixed even before any assignment of literal words
to the stack table. -/
theorem coefficient_depth : (coefficientPrice out load).height = 5 := rfl

theorem emitted_depth (T : Host b) : (coefficient room out load T).length = 5 := by
  rw [coefficient,PulseSpace.Published.Loader.rows,Router.depth,
    F3CoefficientRun.EndRoute.S.depth]
  rfl

variable (pc : Fin (q b)) (other : Fin 185 → Option (Fin 7))

local notation "inlet" => PulseSpace.Published.Physical.placed room pc P other

/-- The native program and the initial copies share exactly the same
embedding of all registers. -/
theorem inlet_address : (inlet).bus = address room := rfl

theorem inlet_carrier : (inlet).gate = final room 0 := rfl

def mountedPrice := price Q i room edge (coefficientPrice out inlet)

def mounted (T : Host b) := continuation Q i room edge (coefficient room out inlet T)

/-- Both the estimate and the generated list use the same initial PC,
wire assignment, output selection and physical table. -/
theorem mounted_paid (T : Host b) (positive : 1 ≤ m) (fit : m ≤ p)
    (short : ParallelStore.Short T H) (literal : H ≤ L * bits p G) :
    (mountedPrice Q i room edge out pc other).Paid m p G H L
      (mounted Q i room edge out pc other T) :=
  priced Q i room edge (coefficientPrice out inlet) _ positive fit
    (coefficient_paid room out inlet T positive fit short literal)

open ParallelStore.Tree.Physical (literalBound literalRate charged enough)

/-- The only variable literal cost comes from the D.3 side. The
product, shift, and signed transfer rows in this installation require
prefixes of at most two symbols. -/
theorem dual_paid (T : Host b) (aux : Aux b) (positive : 1 ≤ m) (fit : m ≤ p)
    {eps K : ℚ} (short : ParallelStore.Short T (literalBound p eps K)) :
    (mountedPrice Q i room edge out pc other).Paid m p G (literalBound p eps K)
      (literalRate eps K)
      (mounted Q i room edge out pc other (ExecutedPrice.RealClock.Dual.table T aux)) := by
  have upper := ExecutedPrice.RealClock.Dual.short short aux
  rw [max_eq_right (enough p eps K)] at upper
  exact mounted_paid Q i room edge out pc other _ positive fit upper (charged p G eps K)

end PhysicalRows

section CompleteFront

open F3CoefficientRun.FrontSpace
open Successor (C)
open ParallelStore.Tree.Physical (literalBound literalRate charged enough)
open ExecutedPrice.RealClock
open PulseSpace.Published.Physical (other)

local notation "A" => G3SetupTape.a
local notation "Z" => G3SetupTape.Ratio.a

variable {P : Plan d A} (Q : PulseSpace P) (i : Idx P) {b : ℕ}
  (room : C A + 2 + (602+J b Z) ≤ base d)
  (edge : Q.E = F3CoefficientRun.FrontSpace.E (C A) b Z)

/-- Use the actual four new phase bits, the existing bank, and the
remaining last lane, which is the outer caller's commit latch. -/
def output := PulseSpace.Mounted.site room

theorem output_bank : (output room).l = final room := PulseSpace.Mounted.actual_bank room

include edge in

theorem output_flag : (output room).done = Q.latch :=
  PulseSpace.Layout.last_cell Q room edge

def entryZero (n : ℕ) : Fin (q n) :=
  ⟨0, Nat.lt_of_lt_of_le (by decide : 0 < (2:ℕ)^80) (Nat.le_add_left _ n)⟩

/-- Allocation of the initial loader labels. There is no dependence
on the input length or on the source alphabet. -/
def startMap (n : ℕ) : Fin 16 ↪ Fin (q n) where
  toFun j := ⟨j.val, j.isLt.trans_le ((by decide : 16 ≤ (2:ℕ)^80).trans (Nat.le_add_left _ n))⟩
  inj' := fun _ _ h => Fin.ext (congrArg (@Fin.val (q n)) h)

theorem start_zero (n : ℕ) : startMap n 0 = entryZero n := rfl

def locked := mountedPrice Q i room edge (output room) (entryZero b) other

def rows (T : Host b) := mounted Q i room edge (output room) (entryZero b) other T

/-- The same list is used for the physical run and the size estimate,
including the six selectors, the loader and the one transfer row. -/
theorem rows_mounted (T : Host b) (pc : Fin 16 ↪ Fin (q b)) (start : (pc 0).val = 0) :
    rows Q i room edge T =
      Q.ordinary (F4ReciprocalEntry.space Q) reciprocal stopPC startPC
        (PulseSpace.Mounted.front Q room pc other i (setup Q edge) T) i := by
  have eq : entryZero b = pc 0 := Fin.ext start.symm
  unfold rows
  rw [eq]
  rfl

theorem rows_eq (T : Host b) :
    rows Q i room edge T =
      Q.ordinary (F4ReciprocalEntry.space Q) reciprocal stopPC startPC
        (PulseSpace.Mounted.front Q room (startMap b) other i (setup Q edge) T) i :=
  rows_mounted Q i room edge T (startMap b) rfl

/-- The upper price on a complete, installed table. Its only variable
size is the static prefix budget. Every input word uses these same rows. -/
theorem rows_paid {eps K : ℚ} {T : Host b} (positive : 1 ≤ m) (fit : m ≤ p)
    (short : ParallelStore.Short T (literalBound p eps K)) :
    (locked Q i room edge).Paid m p G (literalBound p eps K) (literalRate eps K)
      (rows Q i room edge T) :=
  mounted_paid Q i room edge (output room) (entryZero b) other T positive fit short (charged p G eps K)

/-- The product and signed-pair continuation including all of its
auxiliary code leaves every internal row of the node routine intact. -/
theorem dual_low (T : Host b) (aux : Aux b) (j : Fin (q b)) (inside : j.val < b) :
    (Dual.table T aux).code j = T.code j := by
  have keep : (Dual.tagged T).code j = T.code j := by
    have away : j ≠ (prod b).pc .out := by
      intro eq
      have : j.val = b+23+(mulIndex .out).val := congrArg Fin.val eq
      omega
    simp only [Dual.tagged,away,false_and,if_false]
  have untouched : (Front.stage (Front.back (Load.attach (Dual.tagged T)))).code j =
      (Front.back (Load.attach (Dual.tagged T))).code j := by
    apply F3ShiftRow.untouched
    intro a eq
    have : b+2^24+a.val = j.val := congrArg Fin.val eq
    omega
  exact (outside _ aux j (.inl inside)).trans <| untouched.trans <|
    (Front.back_low _ (by omega)).trans <| (Load.keep _ (by omega)).trans keep

def runs (T : Host b) (p : ℕ) (eps K : ℚ) :=
  D3PhysicalControl.Driver.Runs T (by decide) ((entry b).tag false) p eps K

theorem still_runs {eps K : ℚ} {T U : Host b} (ok : runs T p eps K)
    (same : ∀ j : Fin (q b), j.val < b → U.code j = T.code j) :
    runs U p eps K := by
  intro V h
  exact ok (fun j hj => (h j hj).trans (same j hj))

/-- Node and coefficient code are priced as one program. This keeps
the first return theorem for every subsequent high-address installation. -/
theorem combined {eps K : ℚ} {T : Host b} (aux : Aux b)
    (positive : 1 ≤ m) (fit : m ≤ p) (ok : runs T p eps K)
    (short : ParallelStore.Short T (literalBound p eps K)) :
    let U := Dual.table T aux
    runs U p eps K ∧
    (locked Q i room edge).Paid m p G (literalBound p eps K) (literalRate eps K)
      (rows Q i room edge U) := by
  exact ⟨still_runs ok (dual_low T aux),
    dual_paid Q i room edge (output room) (entryZero b) other T aux positive fit short⟩

open D3MomentRecordTape D3MomentRecordTape.Configured
open D3MomentRecordTape.Configured.Routed D3MomentRecordTape.Configured.Routed.Digital

/-- Install the node driver just once, leaving all high-address code
to the coefficient program. Subsequent installations must retain the
low rows and bound their own literal lengths. The price and the return
property refer to the same completed table, even after such additions. -/
theorem start_program {eps K : ℚ} {T : Host b} (layout : BosRead.Layout p)
    (he : 0 < eps) (gain : BosBounds.GainBudget eps K)
    (space : D3PhysicalControl.SeriesPart.Layout.limit +
      (104*(ParallelStore.Tree.Physical.Q+5)+31) + 2 ≤ b)
    (positive : 1 ≤ m) (fit : m ≤ p)
    (short : ParallelStore.Short T (literalBound p eps K)) :
    ∃ W : Host b, ParallelStore.Short W (literalBound p eps K) ∧
      (∀ j : Fin (q b), b ≤ j.val → W.code j = T.code j) ∧ runs W p eps K ∧
      ∀ V : Host b, (∀ j : Fin (q b), j.val < b → V.code j = W.code j) →
        ParallelStore.Short V (literalBound p eps K) →
        runs V p eps K ∧
          (locked Q i room edge).Paid m p G (literalBound p eps K) (literalRate eps K)
            (rows Q i room edge V) := by
  obtain ⟨W,hW,high,active⟩ := D3PhysicalControl.first_return layout he gain
    (by decide : 89 ≤ k) ((entry b).tag false) space short le_rfl
  exact ⟨W,hW,high,active,fun _ h low =>
    ⟨still_runs active h,rows_paid Q i room edge positive fit low⟩⟩

end CompleteFront

end
end Coconut.G6FrontWeights
