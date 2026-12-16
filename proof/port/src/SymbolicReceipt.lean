import Coconut.NoPEFixedPhysicalWitness

namespace Coconut.NoPEInstalledFamily145
open NoPEFamily145 NoPERecognition145
open F3CoefficientRun
open F3CoefficientRun.FrontSpace (Host)
open G2DeployedParameters (gain)
open F4UniformMomentRun F4UniformMomentRun.Caller
open PulseSpace.Published.Physical (placed other)
open ExecutedPrice.RealClock.ResidentFront

set_option maxRecDepth 45000
set_option quotPrecheck false
set_option maxHeartbeats 2500000

/-- Charge the real D.3/F.3 packed return on the concrete table that
the top-level family selected, not an extension or a table supplied at
a particular input length. -/
theorem symbolic_receipt (count cost search : ℕ) (eps : ℚ) (he : 0 < eps) (S : Source)
    (T : Host (FrontSpace.dCount (count+13)))
    (ins : Node (fixedHost (FrontSpace.dCount (count+13))) ((spec count cost search).design eps he |>.p S.q S.m) eps T)
    (m σ : ℕ) (r : Fin (m+1)) (j : ℕ) :
    let s := spec count cost search
    let p := (s.design eps he).p S.q S.m
    let sourceBank := Bank₀ p (m+1) σ
    let start := (placed (a₀:=G3SetupTape.Ratio.a) (space count) ((G6FrontWeights.startMap (FrontSpace.dCount (count+13))) 0)
      (P s.J) other).start sourceBank r.val
    Nonempty (Receipt (productTable T (inertAux (FrontSpace.dCount (count+13)))) start p eps (gain eps) m σ r 36 j) := by
  intro s p sourceBank start
  change Nonempty (Receipt
    (F3ProductProgram.Rows.program T (inertAux (FrontSpace.dCount (count+13)))) start
    p eps (gain eps) m σ r 36 j)
  let layoutRoom := space count
  have hi : ∀ i : Fin (FrontSpace.q (FrontSpace.dCount (count+13))), (FrontSpace.dCount (count+13)) ≤ i.val →
      T.code i = (F3ProductProgram.Rows.attach (inertHost (FrontSpace.dCount (count+13)))).code i := ins.2.1
  have hs : ParallelStore.Short T (ParallelStore.Tree.Physical.literalBound p eps (gain eps)) := ins.1
  exact run_deployed (D:=(FrontSpace.dCount (count+13))) (p:=p) (m:=m) (A:=36) (σ:=σ)
    (eps:=eps) (K:=gain eps) (P:=T) (aux:=inertAux (FrontSpace.dCount (count+13)))
    (d:=NoPEFamily145.d s.J) (a₀:=G3SetupTape.Ratio.a)
    (P₀:=inertHost (FrontSpace.dCount (count+13))) hi hs layoutRoom
    (G6FrontWeights.startMap (FrontSpace.dCount (count+13))) (P s.J) rfl ins.2.2
    (s.layout eps he S).base.base.base.reader.base he (G2DeployedParameters.gain_bos eps he) (by decide) r j

/-- A fixed choice of the two rate multipliers suffices for the
arithmetic clocks. No input-dependent choice of cost is needed. -/
theorem symbolic_clock_cap (p G cost : ℕ) (hc : 2 ≤ cost) :
    max 36 36 ≤ 2^(cost * G2CaptureResidual.bits p G) := by
  have hb : 4 ≤ G2CaptureResidual.bits p G := by
    unfold G2CaptureResidual.bits
    omega
  calc
    max 36 36 ≤ (2:ℕ)^8 := by decide
    _ ≤ 2^(cost * G2CaptureResidual.bits p G) :=
      Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (Nat.mul_le_mul hc hb)

#print axioms symbolic_receipt
#print axioms symbolic_clock_cap
end Coconut.NoPEInstalledFamily145
