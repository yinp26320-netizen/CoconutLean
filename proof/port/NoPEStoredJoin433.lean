import NoPEObservedClocks433
import NoPEStoredTape

open Coconut
namespace CoconutDecember.NoPEUnified433
open NoPERecognition145 (Source)
open NoPERationalRecognition (Design)

set_option maxRecDepth 30000
set_option maxHeartbeats 800000
set_option quotPrecheck false

/-- One precision token witnesses decoding of the stored two-sided tape,
the clock shift, and all online prefixes of the same deployed run. -/
def TapeReplay (A : Design) (S : Source) {w : ℕ}
    (next : List (Groups.Group (C7R9Tap.base A.R.d) w)) : Prop :=
  let X := A.table S next
  let I := X.install
  let μ := X.floorValue A.v
  let D := A.D S.q S.m
  letI : Nonempty (Fin X.p ⊕ Fin X.p) := ⟨.inl ⟨0,I.hp⟩⟩
  ∃ a : ℕ, 0 < a ∧ I.TraceAt μ D a ∧ NoPEStoredTape.Stores I μ D a ∧
    G5BudgetQuarter.WithinQuarter I μ D a ∧ ClockAgreement I μ D a ∧ Readouts I μ D a

theorem stored_of_joined {A : Design} {S : Source} {w B a₁ : ℕ}
    {next : List (Groups.Group (C7R9Tap.base A.R.d) w)}
    (h : Joined A S next B a₁) : TapeReplay A S next := by
  let X := A.table S next
  let I := X.install
  let : Nonempty (Fin X.p ⊕ Fin X.p) := ⟨.inl ⟨0,I.hp⟩⟩
  obtain ⟨a,ha,trace,others⟩ := h.2.2
  exact ⟨a,ha,trace,NoPEStoredTape.of_trace I (X.floorValue A.v) trace,others⟩

#print axioms stored_of_joined
end CoconutDecember.NoPEUnified433
