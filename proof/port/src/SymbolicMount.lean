import Coconut.NoPEMountedAccounting

namespace Coconut.NoPEInstalledFamily145
open NoPEFamily145 NoPERecognition145
open F3CoefficientRun
open F3CoefficientRun.FrontSpace (Host)
open F4UniformMomentRun F4UniformMomentRun.Caller
open F4UniformMomentRun.Caller.PulseSpace (fullDepth)
open G2DeployedParameters (gain)
open C7R7BinaryPublish (nativeBody radius)
open C7R9Tap (base)
open Groups (Group)

set_option maxRecDepth 20000
set_option maxHeartbeats 2400000
set_option quotPrecheck false
set_option pp.maxSteps 350

/-- Transport the dependent width together with the selected engine.
Both the loader assembly and Mounted.to_return use this exact list. -/
theorem symbolic_mount (count cost search : ℕ) (eps : ℚ) (he : 0 < eps) (S : Source)
    (V : Host (FrontSpace.dCount (count+13)))
    (short : ParallelStore.Short V (ParallelStore.Tree.Physical.literalBound
      ((spec count cost search).design eps he |>.p S.q S.m) eps (gain eps))) :
    let s := spec count cost search
    let old := ordinary count V
    let net := s.next eps he S old
    let F := (s.design eps he).R.F
    let X := (s.design eps he).table S net
    let src := nativeBody F.program F.entry F.pin F.pout
    let bus := C7R6Recirculate.ports src
    let ops := C7R8Retire.rows src radius
    let Q₀ := Q s.J
    let final := G6DecodeWeights.leaf Q₀ S.m
    let out := Q₀.ordinary (F4ReciprocalEntry.space Q₀) G6ArithmeticWeights.reciprocal
      G6ArithmeticWeights.stopPC G6ArithmeticWeights.startPC
        (F4UniformMomentRun.Caller.PulseSpace.Mounted.front Q₀ (space count)
          (G6FrontWeights.startMap (FrontSpace.dCount (count+13))) F4UniformMomentRun.Caller.PulseSpace.Published.Physical.other
          (saved s.J) (G6FrontWeights.setup Q₀ (allocation count).2.2.1) V) (saved s.J)
    (⟨_,X.next⟩ : Σ i, List (Group (base (d s.J)) i)) =
      ⟨_,Q₀.engine (size s.J) (s.layout eps he S) (s.fit eps he S)
        (fullDepth bus ops X.sz X.ts out) eps (gain eps) out final⟩ := by
  intro s old net F X src bus ops Q₀ final out
  have low := lower count cost search eps he S short
  have len := (s.assembled eps he S old low).1
  have clock := G5FamilyLoad.at_depth (s.design eps he) S net len
  have hG := G5FamilyLoad.same_depth (A:=bus) (work:=ops) (m:=X.sz) (ε:=eps)
    Q₀ (size s.J) (s.layout eps he S) (s.fit eps he S) X.ts final
    old (s.design eps he).G clock
  have rows : old = out := G6FrontWeights.rows_eq Q₀ (saved s.J) (space count)
    (allocation count).2.2.1 V
  apply G5FamilyLoad.pullForm (s.design eps he) S net
  let wrap := fun {r : ℕ} (depth : ℕ) (o : List (Group (base (d s.J)) r)) =>
    (⟨_,Q₀.engine (size s.J) (s.layout eps he S) (s.fit eps he S)
      depth eps (gain eps) o final⟩ : Σ i, List (Group (base (d s.J)) i))
  calc
    ⟨_,net⟩ = wrap (s.design eps he).G old := rfl
    _ = wrap (fullDepth bus ops X.sz X.ts old) old :=
      congrArg (fun depth => wrap depth old) hG.symm
    _ = _ := congrArg (fun o => wrap (fullDepth bus ops X.sz X.ts o) o) rows

#print axioms symbolic_mount

/-- Specialize the return theorem before fixing the concrete front count. -/
noncomputable abbrev symbolic_return (count cost search : ℕ) (eps : ℚ) (he : 0 < eps) (S : Source)
    (V : Host (FrontSpace.dCount (count+13)))
    (short : ParallelStore.Short V (ParallelStore.Tree.Physical.literalBound
      ((spec count cost search).design eps he |>.p S.q S.m) eps (gain eps))) :=
  let s := spec count cost search
  let Q₀ := Q s.J
  let old := ordinary count V
  let A := s.design eps he
  let X := A.table S (s.next eps he S old)
  let F := A.R.F
  let ret := PulseSpace.Mounted.returns_of F.program F.entry F.pin F.pout (Gate.confirmed : F.Confirmed).2.1
  fun {n sigma r tau t : ℕ} => ret X.sz (FrontSpace.dCount (count+13)) G3SetupTape.Ratio.a
    (P s.J) Q₀ (size s.J) (space count) (G6FrontWeights.startMap (FrontSpace.dCount (count+13)))
    (s.layout eps he S) (s.fit eps he S) X.ts X.room eps (gain eps) he X.fs rfl
    (G6DecodeWeights.leaf Q₀ S.m)
    (F4ReciprocalEntry.space Q₀) G6ArithmeticWeights.reciprocal
    G6ArithmeticWeights.stopPC G6ArithmeticWeights.startPC
    (saved s.J) (G6FrontWeights.setup Q₀ (allocation count).2.2.1) V X.next
    (symbolic_mount count cost search eps he S V short)
    X.passive (G2DeployedParameters.gain_bos eps he) le_rfl (allocation count).2.2.1
    le_rfl rfl (assembled_accounting s eps he S old (lower count cost search eps he S short))
    (n:=n) (σ:=sigma) (r:=r) (τ:=tau) (t:=t)

#print axioms symbolic_return
end Coconut.NoPEInstalledFamily145

