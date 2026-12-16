import Coconut.NoPERecognition145
import T3T5NoPEStandardBridge

/-! §§2.2 and 5: Acceptance times on the installed decoder. The word fixes a
single load duration. After that, every window and the unbounded search see
the same sequence of target configurations, starting at target time zero. -/
namespace CoconutDecember.NoPEExactObservation

open Coconut Coconut.NoPERecognition145
open Coconut.NoPEPostload145 (read)
open Coconut.T7FirstLower.Reached (liftVec)
open T3T5NoPEStandardBridge (cfg)
open T5UniformSingleTape (Observed windowBit)
open PET1NoDeadlineRE.Search (runUntilAcceptance)

set_option maxRecDepth 12000
set_option maxHeartbeats 1000000

private theorem shifts {delay : ℕ} {hit accept : ℕ → Prop}
    (exactRow : ∀ s, hit s ↔ ∃ t, s = delay+t ∧ accept t) :
    (∀ H, (∃ s ≤ H, hit s) ↔ ∃ t, delay+t ≤ H ∧ accept t) ∧
    ∀ s, (hit s ∧ ∀ j < s, ¬hit j) ↔
      ∃ t, s = delay+t ∧ accept t ∧ ∀ u < t, ¬accept u := by
  constructor
  · intro H
    constructor
    · rintro ⟨s,le,hs⟩
      obtain ⟨t,rfl,ok⟩ := (exactRow s).mp hs
      exact ⟨t,le,ok⟩
    · rintro ⟨t,le,ok⟩
      exact ⟨_,le,(exactRow _).mpr ⟨t,rfl,ok⟩⟩
  intro s
  constructor
  · rintro ⟨yes,none⟩
    obtain ⟨t,rfl,ok⟩ := (exactRow s).mp yes
    exact ⟨t,rfl,ok,fun u hu early =>
      none (delay+u) (Nat.add_lt_add_left hu delay) ((exactRow _).mpr ⟨u,rfl,early⟩)⟩
  · rintro ⟨t,rfl,ok,none⟩
    refine ⟨(exactRow _).mpr ⟨t,rfl,ok⟩,?_⟩
    intro j hj early
    obtain ⟨u,rfl,h⟩ := (exactRow j).mp early
    exact none u (Nat.lt_of_add_lt_add_left hj) h

variable {eps : ℚ} {S : Source} {p s : ℕ} [Nonempty (Fin p ⊕ Fin p)]
    (I : Installation eps S p s) (μ : ℝ)

private theorem observed {d : ℕ} (shape : NoPEStandardWindowRun.Shape (I.modelAt μ) eps d)
    (dim : d = p+p) (a : ℕ) (w : Word) (j : ℕ) :
    Observed (cfg finSumFinEquiv I.alphabet (I.modelAt μ) eps a d
      (.inl (I.layout.slot .accept)) (1/8)) w j ↔
    let r := NoPEStandardWindowRun.run I.alphabet (I.modelAt μ) a (p+p) (I.shapeAt μ) w
    (1:ℝ)/8 ≤ read (liftVec (r.output (w.length+1+j))) (I.layout.slot .accept) := by
  subst d
  refine (T3T5NoPEStandardBridge.observed_iff finSumFinEquiv I.alphabet shape a
    (.inl (I.layout.slot .accept)) (1/8) w j).trans ?_
  let r := NoPEStandardWindowRun.run I.alphabet (I.modelAt μ) a (p+p) (I.shapeAt μ) w
  let v := r.output (w.length+1+j) (.inl (I.layout.slot .accept))
  change (1/8:ℚ) ≤ v ↔ (1:ℝ)/8 ≤ (v:ℝ)
  rw [← show ((1/8:ℚ):ℝ) = 1/8 by norm_num, Rat.cast_le]

/-- The load takes `k+1` passes after EOS, including the handoff. This covers
empty words, immediate acceptance and deadlines ending before the handoff. -/
theorem exact_observations {D a : ℕ} (trace : I.TraceAt μ D a) :
    let dec := cfg finSumFinEquiv I.alphabet (I.modelAt μ) eps a (2*p)
      (.inl (I.layout.slot .accept)) (1/8)
    ∀ w : Word, ∃ k,
      Nonempty (LoadClock I.schedule I.d w.length (w.length+2+k)) ∧
      k+1 ≤ loadingLimit D w.length ∧ k+1 ≤ polynomialLimit D w.length ∧
      (∀ j, Observed dec w j ↔ ∃ t, j=k+1+t ∧ (S.tape w t).state ∈ S.A) ∧
      (∀ H, windowBit dec w H = true ↔ ∃ t, k+1+t ≤ H ∧ (S.tape w t).state ∈ S.A) ∧
      ∀ j, j ∈ runUntilAcceptance (PEJ5WindowMachineTime.Schedule145.answer dec) w ↔
        ∃ t, j=k+1+t ∧ (S.tape w t).state ∈ S.A ∧
          ∀ u < t, (S.tape w u).state ∉ S.A := by
  intro dec w
  obtain ⟨k,clock,sharp,poly,low,rows⟩ := (trace w).2
  have hit (j : ℕ) : Observed dec w j ↔ ∃ t, j=k+1+t ∧ (S.tape w t).state ∈ S.A := by
    refine (observed I μ (I.shapeAt₂ μ) (two_mul p) a w j).trans ?_
    constructor
    · intro yes
      by_cases early : j ≤ k
      · have h := low (w.length+1+j) (by omega)
        exact ((by norm_num : ¬ (1:ℝ)/8 ≤ 1/16) (yes.trans ((le_abs_self _).trans h))).elim
      obtain ⟨t,eq⟩ := Nat.exists_eq_add_of_le (show k+1 ≤ j by omega)
      refine ⟨t,eq,((rows t).2.2.2).mp ?_⟩
      rw [show w.length+2+k+t = w.length+1+j by omega]
      exact yes
    · rintro ⟨t,rfl,ok⟩
      rw [show w.length+1+(k+1+t) = w.length+2+k+t by omega]
      exact ((rows t).2.2.2).mpr ok
  obtain ⟨window,first⟩ := shifts (delay:=k+1) (accept:=fun t => (S.tape w t).state ∈ S.A) hit
  exact ⟨k,clock,sharp,poly,hit,
    fun H => (T5UniformSingleTape.windowBit_iff dec w H).trans (window H),
    fun j => (T6NoPEEffectiveWindow.first_hit dec rfl w j).trans (first j)⟩

#print axioms exact_observations
end CoconutDecember.NoPEExactObservation
