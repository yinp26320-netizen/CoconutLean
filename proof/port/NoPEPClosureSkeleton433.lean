import PaperWindowClosure
import T3T5NoPEStandardBridge

open Polynomial
open Coconut Coconut.T7FirstLower Coconut.T7FirstLower.Reached
open Coconut.NoPEStandardWindowRun
open CoconutDecember

namespace CoconutDecember.NoPEUnified433
abbrev Lang := List Bool → Prop

/-- The integration contract of the actual forward deployment. It cannot be
satisfied by a local execution or by a different approximate evaluator. -/
def Forward (eps : ℚ) : Prop :=
  ∀ lang : Lang, PET2Polytime.P lang →
    ∃ (p : ℕ) (inst : Nonempty (Fin p ⊕ Fin p)),
      letI := inst
      ∃ (T : Alphabet (Fin p ⊕ Fin p)) (bs : List (Layer (Fin p ⊕ Fin p)))
        (hs : Shape bs eps (2*p)) (a : ℕ) (j : Fin p) (H : ℕ[X]),
      0 < a ∧
      T3T5NoPEStandardBridge.Separated T hs a (.inl j) (1/8) (1/16) lang (some H)

theorem equality_of_deployment {eps : ℚ} (forward : Forward eps) :
    T5UniformSingleTape.NoPEPoly eps = PET2Polytime.P := by
  funext lang
  apply propext
  refine ⟨PaperWindowClosure.nopePoly_subset_P,?_⟩
  intro hp
  obtain ⟨p,inst,T,bs,hs,a,j,H,ha,sep⟩ := forward lang hp
  let _ := inst
  exact T3T5NoPEStandardBridge.bounded finSumFinEquiv T hs a (.inl j) (1/8) (1/16) lang ha sep

#print axioms equality_of_deployment
end CoconutDecember.NoPEUnified433
