import G5InstalledQuarter
import NoPEExactObservation
import NoPEPClosureSkeleton433

open Coconut Polynomial
namespace CoconutDecember.NoPEUnified433
open NoPERecognition145 (Source Raw Installation Word LoadClock loadingLimit polynomialLimit)
open NoPERationalRecognition (Design)
open T3T5NoPEStandardBridge (cfg Linked Matches)
open T5UniformSingleTape (Observed windowBit)
open PET1NoDeadlineRE.Search (runUntilAcceptance)
open LoaderPrefixBudget (positionBudget)

set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
set_option quotPrecheck false

/-- The offset belongs to the word, not to the requested horizon. -/
def Hits {d l : ℕ} {net : Fin l → I4.LayerWeights d}
    (dec : PEJ5WindowMachineTime.Recognizer net) (w : Word) (τ : ℕ) (hit : ℕ → Prop) : Prop :=
  (∀ j, Observed dec w j ↔ ∃ t, j = τ+t ∧ hit t) ∧
  (∀ H, windowBit dec w H = true ↔ ∃ t, τ+t ≤ H ∧ hit t) ∧
  ∀ j, j ∈ runUntilAcceptance (PEJ5WindowMachineTime.Schedule145.answer dec) w ↔
    ∃ t, j = τ+t ∧ hit t ∧ ∀ u < t, ¬hit u

def ClockAgreement {eps : ℚ} {S : Source} {p s : ℕ}
    (I : Installation eps S p s) (μ : ℝ) (D a : ℕ) : Prop :=
  let dec := cfg finSumFinEquiv I.alphabet (I.modelAt μ) eps a (2*p)
    (.inl (I.layout.slot .accept)) (1/8)
  ∀ w : Word, ∃ k,
    Nonempty (LoadClock I.schedule I.d w.length (w.length+2+k)) ∧
    k+1 ≤ loadingLimit D w.length ∧ k+1 ≤ polynomialLimit D w.length ∧
    (∀ j ≤ w.length+2+k+1, 4*j ≤ positionBudget (w.length+2) I.schedule.sigma) ∧
    Hits dec w (k+1) (fun t => (S.tape w t).state ∈ S.A) ∧
    ∀ R : Raw, R.Renaming S → Hits dec w (k+1) (fun t => (R.tape w t).state ∈ R.A)

private theorem agree {eps : ℚ} {S : Source} {p s : ℕ} [Nonempty (Fin p ⊕ Fin p)]
    (I : Installation eps S p s) (μ : ℝ) {D a : ℕ}
    (trace : I.TraceAt μ D a)
    (paid : ∀ n, 4*(n+2+loadingLimit D n) ≤ positionBudget (n+2) I.schedule.sigma) :
    ClockAgreement I μ D a := by
  unfold ClockAgreement
  intro dec w
  obtain ⟨k,clock,sharp,poly,hit,window,first⟩ :=
    NoPEExactObservation.exact_observations I μ trace w
  have h : Hits dec w (k+1) (fun t => (S.tape w t).state ∈ S.A) := ⟨hit,window,first⟩
  refine ⟨k,clock,sharp,poly,?_,h,?_⟩
  · intro j hj
    rw [Nat.add_assoc (w.length+2)] at hj
    exact (Nat.mul_le_mul_left 4 (hj.trans (Nat.add_le_add_left sharp _))).trans (paid w.length)
  · intro R f
    have same : (fun t => (S.tape w t).state ∈ S.A) = (fun t => (R.tape w t).state ∈ R.A) :=
      funext fun t => propext (f.accept_iff w t)
    exact (congrArg (Hits dec w (k+1)) same).mp h

def Readouts {eps : ℚ} {S : Source} {p s : ℕ} [Nonempty (Fin p ⊕ Fin p)]
    (I : Installation eps S p s) (μ : ℝ) (D a : ℕ) : Prop :=
  let bs := I.modelAt μ
  let dec := cfg finSumFinEquiv I.alphabet bs eps a (2*p) (.inl (I.layout.slot .accept)) (1/8)
  dec.encoding = .none ∧ T5UniformSingleTape.Admissible dec eps ∧
  T6NoPEEffectiveWindow.Recognizes dec (1/16) (fun x => ∃ t, (S.config x t).state ∈ S.A) ∧
  (∀ (L : Lang) (u : ℕ → ℕ), S.Decides L u → ∀ H : ℕ[X], (∀ n, u n ≤ H.eval n) →
    T5UniformSingleTape.RecognizesWithin dec (1/16) (NoPERecognition145.deadline (768*D) H) L) ∧
  ∀ x : List Bool,
    let r := NoPEStandardWindowRun.run I.alphabet bs a (2*p) (I.shapeAt₂ μ) x
    ∃ Y, Y 0 = r.input ∧ Y bs.length = r.output ∧
      Linked I.alphabet (bs := bs) a (2*p) x Y ∧
      ∀ n, ∃ st, T5UniformSingleTape.numerical dec x n = some st ∧
        Matches finSumFinEquiv I.alphabet (dmax := 2*p) a x Y n st

private theorem readouts_of_trace {eps : ℚ} {S : Source} {p s : ℕ} [Nonempty (Fin p ⊕ Fin p)]
    (I : Installation eps S p s) (μ : ℝ) {D a : ℕ} (ha : 0 < a)
    (trace : I.TraceAt μ D a) (zero : ∀ b ∈ I.modelAt μ, b.bO = 0) :
    Readouts I μ D a := by
  obtain ⟨forever,finite⟩ := I.separated_at μ ha trace
  obtain ⟨none,adm,_,_,_,both⟩ := T3T5NoPEStandardBridge.dual_decoder
    I.alphabet (I.shapeAt₂ μ) a (I.layout.slot .accept) ha zero
  refine ⟨none,adm,(both _).1.mpr forever,?_,?_⟩
  · intro L u dec H cover
    exact ((both L).2 _).mpr (finite dec H cover)
  · exact T3T5NoPEStandardBridge.same_run finSumFinEquiv I.alphabet (I.shapeAt₂ μ) a
      (.inl (I.layout.slot .accept)) (1/8)

/-- One table and one precision for loading, all online prefixes and both
acceptance conventions. The T5 host does not get to choose a second model. -/
def Joined (A : Design) (S : Source) {w : ℕ}
    (next : List (Groups.Group (C7R9Tap.base A.R.d) w)) (B a₁ : ℕ) : Prop :=
  let X := A.table S next
  let I := X.install
  let μ := X.floorValue A.v
  let D := A.D S.q S.m
  letI : Nonempty (Fin X.p ⊕ Fin X.p) := ⟨.inl ⟨0,I.hp⟩⟩
  A.Result S next B a₁ ∧ I.loadsAt μ ∧
    ∃ a : ℕ, 0 < a ∧ I.TraceAt μ D a ∧ G5BudgetQuarter.WithinQuarter I μ D a ∧
      ClockAgreement I μ D a ∧ Readouts I μ D a

theorem join_result (A : Design) (S : Source) {w B a₁ : ℕ}
    (next : List (Groups.Group (C7R9Tap.base A.R.d) w)) (res : A.Result S next B a₁) :
    Joined A S next B a₁ := by
  let X := A.table S next
  let I := X.install
  let μ := X.floorValue A.v
  let : Nonempty (Fin X.p ⊕ Fin X.p) := ⟨.inl ⟨0,I.hp⟩⟩
  have budget : ∀ n, 4*(n+2+loadingLimit (A.D S.q S.m) n) ≤
      positionBudget (n+2) (A.table S next).schedule.sigma := by
    rw [res.static.program, ← A.amount S.q S.m]
    exact G5BudgetQuarter.profile_bound A.eps A.z.rate (A.z.shortWidth A.R.d A.R.r A.R.bank A.eps)
      A.z.count A.z.search A.R.extra A.z.after S.q S.m
  obtain ⟨a,ha,trace,_⟩ := res.reads
  exact ⟨res,res.loads,a,ha,trace,G5BudgetQuarter.installed A S next res a trace,
    agree I μ trace budget,readouts_of_trace I μ ha trace res.zero⟩

#print axioms join_result
end CoconutDecember.NoPEUnified433
