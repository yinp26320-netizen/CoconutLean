import GenericFinishV3
import T3T5NoPEStandardBridge

open Coconut
namespace CoconutDecember.NoPEUnified433

set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
set_option quotPrecheck false

private theorem unbounded_at {eps : ℚ} {S : NoPERecognition145.Source}
    {p s : ℕ} [Nonempty (Fin p ⊕ Fin p)] (I : NoPERecognition145.Installation eps S p s)
    (μ : ℝ) {D a : ℕ} (ha : 0 < a) (trace : I.TraceAt μ D a) :
    T6NoPEEffectiveWindow.NoDeadlineNoPE eps (fun w => ∃ t, (S.config w t).state ∈ S.A) :=
  T3T5NoPEStandardBridge.unbounded finSumFinEquiv I.alphabet (I.shapeAt₂ μ)
    a (.inl (I.layout.slot .accept)) (1/8) (1/16) _ ha (I.separated_at μ ha trace).1

/-- Use the no-deadline readout of the deployed table for the RE machine.
The machine, installed layers, precision and port are fixed before the input. -/
theorem concrete_forward_unbounded (eps : ℚ) (he : 0 < eps)
    (L : List Bool → Prop) (re : REPred L) : T6NoPEEffectiveWindow.NoDeadlineNoPE eps L := by
  obtain ⟨q,m,hq,hm,M,q₀,F,blank,halt,lang⟩ := T3RawSource.raw_machine_of_re re
  let S : NoPERecognition145.Source := ⟨q,m,hq,hm,M,q₀,F,blank,halt⟩
  have hL : L = (fun w => ∃ t, (S.config w t).state ∈ S.A) :=
    funext fun w => propext (lang w)
  obtain ⟨A,hA,_,deploy⟩ := NoPEFamily145.results _
    (NoPEInstalledFamily145.installed_implementation 2 0 (by decide)) eps he
  obtain ⟨_,_,next,result⟩ := deploy S
  let X := A.table S next
  let I := X.install
  let μ := X.floorValue A.v
  let : Nonempty (Fin X.p ⊕ Fin X.p) := ⟨.inl ⟨0,I.hp⟩⟩
  obtain ⟨a,ha,trace,_⟩ := result.reads
  subst eps
  rw [hL]
  exact unbounded_at I μ ha trace

theorem noDeadlineNoPE_eq_RE (eps : ℚ) (he : 0 < eps) :
    T6NoPEEffectiveWindow.NoDeadlineNoPE eps = (fun L : List Bool → Prop => REPred L) := by
  funext L
  exact propext ⟨T6NoPEEffectiveWindow.nope_subset_re, concrete_forward_unbounded eps he L⟩

#check concrete_forward_unbounded
#check noDeadlineNoPE_eq_RE
#print axioms concrete_forward_unbounded
#print axioms T6NoPEEffectiveWindow.nope_subset_re
#print axioms noDeadlineNoPE_eq_RE
end CoconutDecember.NoPEUnified433
