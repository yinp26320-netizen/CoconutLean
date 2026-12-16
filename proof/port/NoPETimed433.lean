import GenericFinishV3
import NoPESourceEquivalence
import NoPEPClosureSkeleton433

open Coconut Polynomial
open Coconut.T7FirstLower Coconut.T7FirstLower.Reached
namespace CoconutDecember.NoPEUnified433
open PET2Polytime T5UniformSingleTape

set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
set_option quotPrecheck false

-- Keep the supplied polynomial and its cost bound when changing evaluator views.
private theorem bounded_at {p : ℕ} [Nonempty (Fin p ⊕ Fin p)]
    (T : Alphabet (Fin p ⊕ Fin p)) {bs : List (Layer (Fin p ⊕ Fin p))}
    {eps : ℚ} (hs : NoPEStandardWindowRun.Shape bs eps (2*p))
    (a : ℕ) (j : Fin p) (ha : 0 < a) (H : ℕ[X]) (L : Lang) {t : ℕ → ℝ}
    (cost : Within H.eval t)
    (sep : NoPERecognition145.Separated T hs a (.inl j) (1/8) (1/16) L (some H)) :
    NoPE eps t L :=
  ⟨p+p, bs.length, T3T5NoPEStandardBridge.network finSumFinEquiv bs,
    T3T5NoPEStandardBridge.cfg finSumFinEquiv T bs eps a (2*p) (.inl j) (1/8),
    1/16, H, rfl, T3T5NoPEStandardBridge.admissible finSumFinEquiv T hs ha _ _,
    (T3T5NoPEStandardBridge.recognizesWithin_iff finSumFinEquiv T hs a (.inl j)
      (1/8) (1/16) L H).mpr sep, cost⟩

/-- The timed form of Theorem 4. The deadline is produced by the loader
certificate for the installed table and the source machine's actual bound. -/
theorem theorem4_forward (eps : ℚ) (he : 0 < eps) (t : ℝ[X])
    (ht : PositiveTail (realTime t)) (L : Lang) (time : Time1 (realTime t) L) :
    NoPE eps (augmented (realTime t)) L := by
  obtain ⟨R,u,dec,cost⟩ := (NoPESourceEquivalence.time1_iff (realTime t) L).mpr time
  obtain ⟨A,hA,_,deploy⟩ := NoPEFamily145.raw_result _
    (NoPEInstalledFamily145.installed_implementation 2 0 (by decide)) eps he
  obtain ⟨S,_,_,next,_,_,_,_,result,_,_,_,same⟩ := deploy R
  let X := A.table S next
  let I := X.install
  let μ := X.floorValue A.v
  let : Nonempty (Fin X.p ⊕ Fin X.p) := ⟨.inl ⟨0,I.hp⟩⟩
  obtain ⟨a,ha,_,_,finite⟩ := result.reads
  obtain ⟨H,_,clock,sep⟩ := (finite ((same L u).mpr dec)).2 t ht cost
  subst eps
  exact bounded_at I.alphabet (I.shapeAt₂ μ) a (I.layout.slot .accept) ha
    (NoPERecognition145.deadline (768*A.D S.q S.m) H) L clock sep

theorem theorem4_inclusions (eps : ℚ) (he : 0 < eps) (t : ℝ[X])
    (ht : PositiveTail (realTime t)) (L : Lang) :
    (Time1 (realTime t) L → NoPE eps (augmented (realTime t)) L) ∧
    (NoPE eps (augmented (realTime t)) L →
      Time1 (fun n => (augmented (realTime t) n)^16) L) :=
  ⟨theorem4_forward eps he t ht L, PaperWindowClosure.theorem4_reverse ht⟩

#check theorem4_forward
#check theorem4_inclusions
#print axioms theorem4_forward
#print axioms PaperWindowClosure.theorem4_reverse
#print axioms theorem4_inclusions
end CoconutDecember.NoPEUnified433
