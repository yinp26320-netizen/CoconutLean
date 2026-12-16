import PaperWindowClosure
import T3T5NoPEStandardBridge

open Coconut Coconut.T7FirstLower Coconut.T7FirstLower.Reached
open Coconut.NoPEStandardWindowRun
open CoconutDecember CoconutDecember.T3T5NoPEStandardBridge
open Polynomial

namespace CoconutDecember.IntegrationAudit433

theorem same_bounded_run_implies_P
    {ι : Type} [Fintype ι] [Nonempty ι] {d : ℕ}
    (e : ι ≃ Fin d) (T : Alphabet ι) {bs : List (Layer ι)}
    {eps : ℚ} {dmax a : ℕ} (hs : Shape bs eps dmax) (ha : 0 < a)
    (port : ι) (hi lo : ℚ) (lang : List Bool → Prop) (H : ℕ[X])
    (recog : T3T5NoPEStandardBridge.Separated T hs a port hi lo lang (some H)) :
    PET2Polytime.P lang :=
  PaperWindowClosure.nopePoly_subset_P
    (T3T5NoPEStandardBridge.bounded e T hs a port hi lo lang ha recog)

#print axioms same_bounded_run_implies_P
end CoconutDecember.IntegrationAudit433
