import VerifyNoPEFinal
import NoPEPClosed433
import NoPEUnbounded433
import NoPETimed433
import NoPEStoredJoin433
import NoPERawTiming
import PET7FirstEOS
import PET1StandardRun

open Coconut
namespace CoconutDecember.NoPEUnified433

set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
set_option quotPrecheck false

section Installed
open NoPERecognition145 (Source Raw)
open NoPERationalRecognition (Design)

theorem same_installed_table (eps : ℚ) (he : 0 < eps) :
    ∃ A : Design, A.eps = eps ∧ ∃ a₁ : ℕ, ∀ S : Source,
      ∃ (w B : ℕ) (next : List (Groups.Group (C7R9Tap.base A.R.d) w)), Joined A S next B a₁ := by
  obtain ⟨A,eq,a₁,deploy⟩ := NoPEFamily145.results _
    (NoPEInstalledFamily145.installed_implementation 2 0 (by decide)) eps he
  refine ⟨A,eq,a₁,?_⟩
  intro S
  obtain ⟨w,B,next,res⟩ := deploy S
  exact ⟨w,B,next,join_result A S next res⟩

theorem canonical_deployment (eps : ℚ) (he : 0 < eps) : NoPERawTiming.RawDeployment eps :=
  NoPERawTiming.from_joined (same_installed_table eps he)

/-- The original machine has precisely the same accepting times as the
renumbered source at the installed decoder's fixed precision. -/
theorem same_installed_raw_table (eps : ℚ) (he : 0 < eps) :
    ∃ A : Design, A.eps = eps ∧ ∃ a₁ : ℕ, ∀ R : Raw,
      ∃ (S : Source) (w B : ℕ) (next : List (Groups.Group (C7R9Tap.base A.R.d) w)),
        S.q = R.q+1 ∧ S.m = R.m+2 ∧ Joined A S next B a₁ ∧ TapeReplay A S next ∧
        ∃ f : R.Renaming S, ∀ x t, S.tape x t = f.config (R.tape x t) := by
  obtain ⟨A,eq,a₁,deploy⟩ := NoPEFamily145.raw_result _
    (NoPEInstalledFamily145.installed_implementation 2 0 (by decide)) eps he
  refine ⟨A,eq,a₁,?_⟩
  intro R
  obtain ⟨S,w,B,next,hq,hm,_,_,res,f,tape,_,_⟩ := deploy R
  have family := join_result A S next res
  exact ⟨S,w,B,next,hq,hm,family,stored_of_joined family,f,tape⟩

end Installed

#check same_installed_table
#check canonical_deployment
#check same_installed_raw_table
#check concrete_forward_unbounded
#check noDeadlineNoPE_eq_RE
#check theorem4_forward
#check theorem4_inclusions
#check CoconutDecember.NoPEUnified433.nopePoly_eq_P
#check PET1T2PaperSimulation.language_iff
#check PaperWindowClosure.theorem2_inclusions
#check PaperWindowClosure.theorem5_timed
#check PET7FirstEOS.acceptsAt_iff_FIRST
#check T7StandardFirst.theorem7_nope
#print axioms F4SameRunRecordConsumer.NativeReturnGate.Relocated.Settle.binary_delivery
#print axioms F6PhysicalDecodeEntry.Binary.binary_chain_reachable
#print axioms T3RawSource.raw_machine_of_re
#print axioms NoPESourceEquivalence.time1_iff
#print axioms NoPESourceEquivalence.p_iff
#print axioms NoPEInstalledFamily145.installed_implementation
#print axioms NoPEFamily145.raw_result
#print axioms NoPEUnified145.actual_witness
#print axioms G5BudgetQuarter.installed
#print axioms NoPEExactObservation.exact_observations
#print axioms NoPEStoredTape.of_trace
#print axioms stored_of_joined
#print axioms NoPERawTiming.exact_run
#print axioms canonical_deployment
#print axioms join_result
#print axioms same_installed_table
#print axioms same_installed_raw_table
#print axioms concrete_forward_unbounded
#print axioms noDeadlineNoPE_eq_RE
#print axioms theorem4_forward
#print axioms theorem4_inclusions
#print axioms T3T5NoPEStandardBridge.same_run
#print axioms T3T5NoPEStandardBridge.dual_decoder
#print axioms T3T5NoPEStandardBridge.windowBit_eq
#print axioms concrete_forward
#print axioms CoconutDecember.NoPEUnified433.nopePoly_eq_P
#print axioms T6NoPEEffectiveWindow.nope_subset_re
#print axioms PaperWindowClosure.nopePoly_subset_P
#print axioms PET1StandardRun.RationalRun.theorem1_standard_simulation
#print axioms PET1StandardRun.RationalRun.rationalRun_firstAccept_iff
#print axioms PET1T2PaperSimulation.theorem1_standard_simulation
#print axioms PET1T2PaperSimulation.language_iff
#print axioms PaperWindowClosure.theorem2_inclusions
#print axioms PaperWindowClosure.paperGeomPoly_eq_P
#print axioms PaperWindowClosure.theorem5_timed
#print axioms PaperWindowClosure.theorem4_reverse
#print axioms PET7FirstEOS.first_positive_eos
#print axioms PET7FirstEOS.acceptsAt_iff_FIRST
#print axioms T7StandardFirst.theorem7_nope

end CoconutDecember.NoPEUnified433
