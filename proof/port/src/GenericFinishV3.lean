import SymbolicMount
import SymbolicReceipt
import Coconut.NoPEMountedAccounting
import Coconut.NoPELiveCapture

namespace Coconut.NoPEInstalledFamily145
open NoPEFamily145 NoPERecognition145
open F3CoefficientRun.FrontSpace (Host)
open F4UniformMomentRun F4UniformMomentRun.Caller
open G2DeployedParameters (gain gain_bos)
open ExecutedPrice.RealClock.ResidentFront
open C7R9Tap (base)
open Groups (Group)

set_option maxRecDepth 22000
set_option maxHeartbeats 3400000
set_option quotPrecheck false
set_option pp.maxSteps 400

section Symbolic
variable (count cost search : ℕ) (eps : ℚ) (he : 0 < eps) (S : Source)
    (T : Host (F3CoefficientRun.FrontSpace.dCount (count+13)))
local notation "s₀" => spec count cost search
local notation "A₀" => (s₀).design eps he
local notation "p₀" => (A₀).p S.q S.m
local notation "U₀" => productTable T (inertAux (F3CoefficientRun.FrontSpace.dCount (count+13)))
local notation "old₀" => ordinary count (U₀)
local notation "net₀" => (s₀).next eps he S (old₀)
local notation "X₀" => (A₀).table S (net₀)
local notation "Q₀" => Q (s₀).J
local notation "P₀" => P (s₀).J
local notation "K₀" => (gain eps : ℚ)
local notation "keep₀" => saved (s₀).J
local notation "R₀" => (s₀).layout eps he S
local notation "shape₀" => (s₀).fit eps he S
local notation "pc₀" => G6FrontWeights.startMap (F3CoefficientRun.FrontSpace.dCount (count+13))
local notation "arm₀" => G6FrontWeights.setup (Q₀) (allocation count).2.2.1

/-- Each actually reached round on the selected decoder obtains its
unconditional charge before using any precision-window hypothesis. -/
theorem symbolic_measured
    (ins : Node (fixedHost (F3CoefficientRun.FrontSpace.dCount (count+13))) (p₀) eps T)
    (a : Bool) (tail : List Bool) (t : ℕ) (b c : Bool) (v z : List Bool)
    (pub : (X₀).Release (a::tail) t b c v z) :
    G5MeasuredReads.Measured (s₀) eps he S (old₀) a tail 36 t := by
  have short := (scan ins (inertAux (F3CoefficientRun.FrontSpace.dCount (count+13)))).1
  intro r j early active
  obtain ⟨x,atRow,pending,before,past⟩ := live_capture (s₀) eps he S (old₀) a tail early active
  obtain ⟨g⟩ := symbolic_receipt count cost search eps he S T ins tail.length (X₀).schedule.sigma r j
  obtain ⟨l,sign,bits,tally,u,ready,positive,fee,follow⟩ :=
    symbolic_return count cost search eps he S (U₀) short
      (n:=tail.length+1) (sigma:=(X₀).schedule.sigma) (r:=r.val) (tau:=t) (t:=j)
      (List.get (a::tail)) pub.pub early.order r.isLt
      (x (Caller.source (P₀) ⟨6,by omega⟩)) [] x
      pending.ready pending.all pending.clear atRow before past g.actual
  obtain ⟨k,h,buf,call,shortK,shortH,orbit,atCall,prev,frames,tapes,ratio,query⟩ :=
    call_cut g ready (fun {len} {trace} h w e z => follow (len:=len) (trace:=trace) h w e z)
  refine ⟨g.len,u,k,h,(measured_cut g ready fee shortK shortH).2,?_⟩
  exact G5MeasuredReads.of_return (s₀) eps he S (old₀) a tail
    prev frames tapes ratio pending.partialSum g.sign query

theorem symbolic_reads (hc : 2 ≤ cost)
    (ins : Node (fixedHost (F3CoefficientRun.FrontSpace.dCount (count+13))) (p₀) eps T) :
    Reads (s₀) eps he S (old₀) := by
  have short := (scan ins (inertAux (F3CoefficientRun.FrontSpace.dCount (count+13)))).1
  have paid := lower count cost search eps he S short
  exact G5MeasuredReads.measured_reads (s₀) eps he S (old₀) (A:=36) paid
    (symbolic_clock_cap (p₀) (A₀).G cost hc)
    (symbolic_measured count cost search eps he S T ins)

end Symbolic

theorem installed_implementation (cost search : ℕ) (hc : 2 ≤ cost) :
    Implemented (spec pair cost search) := by
  apply implemented_of_selected_table
  intro eps he S
  obtain ⟨T,ins,_,_⟩ := fixed_table cost search eps he S
  exact ⟨T,ins,symbolic_reads pair cost search eps he S T hc ins⟩

#print axioms symbolic_measured
#print axioms symbolic_reads
#print axioms installed_implementation
end Coconut.NoPEInstalledFamily145
