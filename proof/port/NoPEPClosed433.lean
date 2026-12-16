import NoPEForwardPhysical
import NoPEPClosureSkeleton433
import NoPESourceEquivalence

open Coconut CoconutDecember

namespace CoconutDecember.NoPEUnified433

theorem concrete_forward (eps : ℚ) (he : 0 < eps) : Forward eps := by
  intro L hL
  exact Coconut.NoPEUnified145.actual_witness eps he L
    ((NoPESourceEquivalence.p_iff L).mpr hL)

theorem nopePoly_eq_P (eps : ℚ) (he : 0 < eps) :
    T5UniformSingleTape.NoPEPoly eps = PET2Polytime.P :=
  equality_of_deployment (concrete_forward eps he)

#print axioms concrete_forward
#print axioms nopePoly_eq_P
end CoconutDecember.NoPEUnified433
