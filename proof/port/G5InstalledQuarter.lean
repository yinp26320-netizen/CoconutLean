import G5BudgetQuarter
import Coconut.NoPERationalRecognition

namespace Coconut.G5BudgetQuarter

open NoPERecognition145 NoPERationalRecognition
open NoPEPostload145 (read)
open T7FirstLower.Reached (liftVec)
open LoaderPrefixBudget (positionBudget)

set_option maxRecDepth 24000
set_option maxHeartbeats 2400000
set_option quotPrecheck false

/-- At the actual handoff the position budget is still at least four times
the length of every completed prefix. The readout uses that very index. -/
def WithinQuarter {eps : ℚ} {S : Source} {p s : ℕ} [Nonempty (Fin p ⊕ Fin p)]
    (I : Installation eps S p s) (μ : ℝ) (D a : ℕ) : Prop :=
  ∀ w : Word,
    let n := w.length
    let r := NoPEStandardWindowRun.run I.alphabet (I.modelAt μ) a (p+p) (I.shapeAt μ) w
    ∃ k,
      let i := n+2+k
      Nonempty (LoadClock I.schedule I.d n i) ∧
      k+1 ≤ loadingLimit D n ∧ k+1 ≤ polynomialLimit D n ∧
      (∀ j ≤ i+1, 4*j ≤ positionBudget (n+2) I.schedule.sigma) ∧
      (∀ j < i, |read (liftVec (r.output j)) (I.layout.slot .accept)| ≤ 1/16) ∧
      ∀ t, 1/8 ≤ read (liftVec (r.output (i+t))) (I.layout.slot .accept) ↔
        (S.tape w t).state ∈ S.A

private theorem at_trace {eps : ℚ} {S : Source} {p s : ℕ} [Nonempty (Fin p ⊕ Fin p)]
    (I : Installation eps S p s) (μ : ℝ) (D a : ℕ)
    (paid : ∀ n, 4*(n+2 + loadingLimit D n) ≤ positionBudget (n+2) I.schedule.sigma)
    (trace : I.TraceAt μ D a) : WithinQuarter I μ D a := by
  intro w n r
  obtain ⟨k,clock,sharp,poly,low,rows⟩ := (trace w).2
  refine ⟨k,clock,sharp,poly,?_,low,fun t => (rows t).2.2.2⟩
  intro j hj
  have e : n+2+k+1 ≤ n+2 + loadingLimit D n := by
    rw [Nat.add_assoc (n+2)]
    exact Nat.add_le_add_left sharp _
  exact (Nat.mul_le_mul_left 4 (hj.trans e)).trans (paid n)

theorem installed (A : Design) (S : Source) {w B a₁ : ℕ}
    (next : List (Groups.Group (C7R9Tap.base A.R.d) w))
    (result : A.Result S next B a₁) :
    let X := A.table S next
    let I := X.install
    let μ := X.floorValue A.v
    letI : Nonempty (Fin X.p ⊕ Fin X.p) := ⟨.inl ⟨0,I.hp⟩⟩
    ∀ a, I.TraceAt μ (A.D S.q S.m) a → WithinQuarter I μ (A.D S.q S.m) a := by
  intro X I μ
  let : Nonempty (Fin X.p ⊕ Fin X.p) := ⟨.inl ⟨0,I.hp⟩⟩
  intro a trace
  refine at_trace I μ (A.D S.q S.m) a ?_ trace
  change ∀ n, 4*(n+2 + loadingLimit (A.D S.q S.m) n) ≤
    positionBudget (n+2) (A.table S next).schedule.sigma
  rw [result.static.program, ← A.amount S.q S.m]
  exact profile_bound A.eps A.z.rate (A.z.shortWidth A.R.d A.R.r A.R.bank A.eps)
    A.z.count A.z.search A.R.extra A.z.after S.q S.m

#print axioms installed
end Coconut.G5BudgetQuarter
