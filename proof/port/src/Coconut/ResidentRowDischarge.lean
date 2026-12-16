import Coconut.G5ResidentFront

/-! A local proof of the concrete RowCode certificate.
All row and close invocations use the same installed table. -/
namespace Coconut.ExecutedPrice.RealClock.ResidentFront
open F3CoefficientRun
open F3CoefficientRun.FrontSpace (Host Aux q k)
open GeneratedLoaderMomentRecords (records)
open F4UniformMomentRun F4UniformMomentRun.Caller
open PulseSpace.Published.Physical (placed other)
open Successor (C)
open ParallelStore (next)
open F4ReciprocalBitStream (frame)
open DecodePrecisionSchedule (coefficientBits)
set_option maxRecDepth 18000
set_option maxHeartbeats 3500000
noncomputable section

variable {D p m A σ : ℕ} {eps K : ℚ} {P : Host D} {aux : Aux D}
  {x : Scan.Cfg D}

theorem rowCode_installed
    (inst : F3ProductProgram.Rows.Installed (F3ProductProgram.Rows.program P aux))
    (arith : F3ProductProgram.Mounted (F3ProductProgram.Rows.program P aux) aux)
    (L : BosRead.Layout p) (he : 0 < eps) (hk : BosBounds.GainBudget eps K)
    (rate : 17 ≤ A) (r : Fin (m+1)) :
    RowCode (F3ProductProgram.Rows.program P aux) x p eps K m σ r A L he hk := by
  intro ts d₀ trace arrival cells count wide corr
  let U := F3ProductProgram.Rows.program P aux
  let c := F3ProductProgram.head D (trace d₀).stacks (ProductSweep.tape cells)
  let s := Supply.spelling L he hk m
  let w := Supply.width p (m+1) ((records p eps K m).nodeBits+1) r
  let site := F3ProductProgram.Rows.site U c.stacks (Supply.accFrame p (m+1))
  have hp : 0 < p := by have := L.room; omega
  have valid := records_valid hp (SourcedReferenceLoader.recordBounds L he hk
      (GeneratedLoaderMomentRecords.generatedEvaluationBounds (n:=m) L he hk))
  refine ⟨site,dividerSpan w,rfl,?_,?_,?_,?_⟩
  · intro b h
    change F3ProductProgram.Rows.safe U c.stacks b at h
    exact ⟨h.1,F3RowChain.call_off h.2.1 h.2.2.1⟩
  · exact F3ProductProgram.Rows.origin
      (u:=FactorLoop.constants (m+1) (ReadDepth.tally r))
      (acc:=Supply.accFrame p (m+1)) arrival.terminal
      (arrival.length.trans rfl) (arrival.coeff.trans rfl) arrival.round
      (arrival.acc.trans rfl) arrival.spare U (ProductSweep.tape cells)
  · exact F3ProductProgram.Rows.one (b:=c.stacks) (p:=p) inst arith s r rfl
      count wide corr valid.1 valid.2 (le_refl (dividerSpan w)) rate
  · apply F3RowChain.close_low (base:=c.stacks) inst.exit rfl
    · intro v; rfl
    intro z bits marks b hn hit
    have jump := F3ProductProgram.Rows.jump inst s (ReadDepth.tally r) cells z bits marks b hn hit
    exact jump

/-- From the released real driver to the first correctly ordered packed
return, without taking a row-loop or exit certificate from the caller. -/
theorem run_deployed {d a₀ H : ℕ} {P₀ : Host D}
    (high : ∀ i : Fin (q D), D ≤ i.val → P.code i = (F3ProductProgram.Rows.attach P₀).code i)
    (short : ParallelStore.Short P H)
    (room : C G3SetupTape.a+2+(602+FrontSpace.J D a₀) ≤ C7R9Tap.base d)
    (pc : Fin 16 ↪ Fin (q D)) (plan : Plan d G3SetupTape.a)
    (zero : (pc 0).val = 0)
    (active : D3PhysicalControl.Driver.Runs P
      (by decide) ((FrontSpace.entry D).tag false) p eps K)
    (L : BosRead.Layout p) (he : 0 < eps) (hk : BosBounds.GainBudget eps K)
    (rate : 17 ≤ A) (r : Fin (m+1)) (j : ℕ) :
    Nonempty (Receipt (F3ProductProgram.Rows.program P aux)
      ((placed room (pc 0) plan other).start (Bank₀ p (m+1) σ) r.val)
      p eps K m σ r A j) := by
  obtain ⟨cell, wire, arith, _, inst, _, preserve⟩ :=
    F3ProductProgram.Rows.deployed high short aux
  have hostRuns : D3PhysicalControl.Driver.Runs (F3ProductProgram.Rows.host P)
      (by decide) ((FrontSpace.entry D).tag false) p eps K := by
    intro W same
    exact active (U:=W) (fun i hi =>
      (same i hi).trans ((Scan.earlier (F3ProductProgram.Rows.host P) aux i hi).symm.trans (preserve i hi)))
  exact run room pc plan zero aux hostRuns cell wire L he hk rate r σ j
    (rowCode_installed inst arith L he hk rate r)


end
end Coconut.ExecutedPrice.RealClock.ResidentFront
