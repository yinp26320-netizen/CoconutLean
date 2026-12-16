import GenericFinishV3

open Polynomial
open Coconut
open Coconut.T7FirstLower Coconut.T7FirstLower.Reached
open Coconut.NoPEStandardWindowRun

namespace Coconut.NoPEUnified145

/-- A physical witness for the polynomial language class, using exactly the
model and precision of the fixed deployed family. -/
def Witness (eps : ℚ) (L : List Bool → Prop) : Prop :=
  ∃ (p : ℕ) (inst : Nonempty (Fin p ⊕ Fin p)),
    letI := inst
    ∃ (T : Alphabet (Fin p ⊕ Fin p)) (bs : List (Layer (Fin p ⊕ Fin p)))
      (hs : Shape bs eps (2*p)) (a : ℕ) (j : Fin p) (H : ℕ[X]),
      0 < a ∧
      NoPERecognition145.Separated T hs a (.inl j) (1/8) (1/16) L (some H)

set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
set_option quotPrecheck false

theorem witness_of_implementation (s : NoPEFamily145.Spec)
    (implemented : NoPEFamily145.Implemented s) (eps : ℚ) (he : 0 < eps)
    (L : List Bool → Prop) (poly : NoPERecognition145.P L) : Witness eps L := by
  obtain ⟨R,H,hR⟩ := poly
  obtain ⟨A,hA,a₁,results⟩ := NoPEFamily145.raw_result s implemented eps he
  obtain ⟨S,w,B,next,hq,hm,hbranches,bound,result,f,htape,haccept,hdec⟩ := results R
  let X := A.table S next
  let I := X.install
  let μ := X.floorValue A.v
  let inst : Nonempty (Fin X.p ⊕ Fin X.p) := ⟨.inl ⟨0,I.hp⟩⟩
  obtain ⟨a,ha,trace,forever,finite⟩ := result.reads
  have hS := (hdec L H.eval).mpr hR
  have hrec := (finite hS).1 H (fun _ => le_rfl)
  subst eps
  exact ⟨X.p,inst,I.alphabet,I.modelAt μ,I.shapeAt₂ μ,a,I.layout.slot .accept,
    NoPERecognition145.deadline (768*A.D S.q S.m) H,ha,hrec⟩

theorem actual_witness (eps : ℚ) (he : 0 < eps) (L : List Bool → Prop)
    (poly : NoPERecognition145.P L) : Witness eps L :=
  witness_of_implementation _
    (NoPEInstalledFamily145.installed_implementation 2 0 (by decide)) eps he L poly

#print axioms actual_witness
end Coconut.NoPEUnified145
