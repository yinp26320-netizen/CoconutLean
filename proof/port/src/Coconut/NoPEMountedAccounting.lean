import Coconut.NoPEInstalledFamily145

namespace Coconut.NoPEInstalledFamily145
open G2WaitCommit G2DeployedParameters
open F4UniformMomentRun.Caller
open C7DeployedLayout (Fits)
open Groups (Group)

set_option maxRecDepth 12000
set_option maxHeartbeats 1200000
set_option quotPrecheck false

/-- The F.4 physical-query budget and the terminal-gain budget for
G.6 use the same covered table. Reuse its witness, not a new bound or a
new network. -/
theorem mounted_accounting {p m h u k s q : ℕ}
    (R : ReadySlots.Layout p) (ts : List (Group p u))
    (room : Room (C7R4CommonRead.w m q+4) k R.base.base)
    (P : C7R6SearchBank.Ports q) (work : List (Group q h))
    (next : List (Group (C7R9Tap.base (C7R4CommonRead.w m q+4)) s))
    (fit : Fits (C7R4CommonRead.w m q+4) R.base.base)
    (fs : List (List Bool)) (C d : ℕ)
    (growth : G2CaptureResidual.searchFactor P work m ≤ (2:ℝ)^d)
    (budget :
      let pr := C7R9Handoff.program P work m next
      G2ExitGainBits.Budget (frontRows ts fit pr room ++ [commit u fit pr room])
        5 (ts.length+groups pr) d (ConstantParserPrefixCost.parserTicks fs) C) :
    Accounting (m:=m) R ts room P work next fit fs C := by
  obtain ⟨short,e,z,cover,factor,radius,depth⟩ := budget
  exact ⟨d,e,z,short,growth,cover,factor,radius,depth⟩

open NoPEFamily145 NoPERecognition145
open C7R7BinaryPublish (nativeBody radius)
open C7R7Loader (publicationCoefficient)

theorem accounting_from_bounds (s : Spec) (eps : ℚ) (he : 0 < eps) (S : Source)
    {v : ℕ} (old : List (Group (C7R9Tap.base (NoPEFamily145.d s.J)) v))
    {a e : ℕ}
    (bounds : ((s.design eps he).table S (s.next eps he S old)).Bounds a e) :
    let X := (s.design eps he).table S (s.next eps he S old)
    let F := (s.design eps he).R.F
    let src := nativeBody F.program F.entry F.pin F.pout
    let bus := C7R6Recirculate.ports src
    let ops := C7R8Retire.rows src radius
    Accounting (m:=X.sz) (s.layout eps he S) X.ts X.room bus ops X.next X.fit X.fs
      publicationCoefficient := by
  intro X F src bus ops
  have hbox : X.B = 5 := G5FamilyLoad.bounded s eps he S old
  have b := bounds.budget
  rw [hbox] at b
  exact mounted_accounting (s.layout eps he S) X.ts X.room bus ops X.next X.fit X.fs
    publicationCoefficient a bounds.growth b

/-- No separate numerical hypothesis is imposed on the word: the
same fixed assembly supplies both the growth and cover certificates. -/
theorem assembled_accounting (s : Spec) (eps : ℚ) (he : 0 < eps) (S : Source)
    {v D e : ℕ} (old : List (Group (C7R9Tap.base (NoPEFamily145.d s.J)) v))
    (h : s.Lower eps he S old D e) :
    let X := (s.design eps he).table S (s.next eps he S old)
    let F := (s.design eps he).R.F
    let src := nativeBody F.program F.entry F.pin F.pout
    let bus := C7R6Recirculate.ports src
    let ops := C7R8Retire.rows src radius
    Accounting (m:=X.sz) (s.layout eps he S) X.ts X.room bus ops X.next X.fit X.fs
      publicationCoefficient :=
  accounting_from_bounds s eps he S old (s.priced eps he S old h).weights.bounds

#print axioms mounted_accounting
#print axioms assembled_accounting
#print axioms accounting_from_bounds
end Coconut.NoPEInstalledFamily145
