import NoPESourceEquivalence
import NoPEObservedClocks433

/-! The original single-tape alphabet, its exact step number, and the
actual two acceptance conventions, all on one installed decoder. -/
namespace CoconutDecember.NoPERawTiming

open Coconut
open Coconut.NoPERecognition145 (Raw Source)
open Coconut.NoPERationalRecognition (Design)
open NoPESourceEquivalence (sizedRaw numberSymbols numberStates number_symbols_sized)
open NoPEUnified433 (Joined)

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

/-- Use the two reserved bits and the extra state even for a one-state
machine. This is the explicit translated program, without a choice of inverse. -/
def source (R : Raw) : Source where
  q := R.q+1
  m := R.m+2
  hq := by have := R.q₀.isLt; omega
  hm := Nat.le_add_left _ _
  M := (sizedRaw R).M
  q₀ := (sizedRaw R).q₀
  A := (sizedRaw R).A
  blank b := by
    rw [← number_symbols_sized R b]
    exact (sizedRaw R).blank b
  absorbing := (sizedRaw R).absorbing

def numbering (R : Raw) : R.Renaming (source R) where
  u := numberStates R
  v := numberSymbols R
  fresh := ⟨Fin.last R.q,fun i e => i.isLt.ne (congrArg Fin.val e)⟩
  start := rfl
  blank := rfl
  bits := number_symbols_sized R
  accepts _ := Finset.mem_map' (numberStates R)
  delta := NoPESourceEquivalence.sized_delta R

/-- Recover the original state and all cells, including explicit blanks. -/
def original (R : Raw) (c : TapeMachine.Config (source R).q (source R).m) :
    TapeMachine.Config R.q R.m where
  state := if h : c.state.val < R.q then ⟨c.state.val,h⟩ else R.q₀
  head := c.head
  tape z := NoPESourceEquivalence.readSymbol R (c.tape z)

theorem inverse (R : Raw) (c : TapeMachine.Config R.q R.m) :
    original R ((numbering R).config c) = c := by
  apply TapeMachine.Config.ext
  · change (if h : c.state.val < R.q then (⟨c.state.val,h⟩ : Fin R.q) else R.q₀) = c.state
    rw [dif_pos c.state.isLt]
  · rfl
  · funext z
    exact NoPESourceEquivalence.read_number R (c.tape z)

theorem exact_run (R : Raw) (x : List Bool) (t : ℕ) :
    original R ((source R).tape x t) = R.tape x t := by
  rw [(numbering R).tape_eq, inverse]

def RawDeployment (eps : ℚ) : Prop :=
  ∃ A : Design, A.eps = eps ∧ ∃ a₁ : ℕ, ∀ R : Raw,
    MachineCircuit.branches (source R).q (source R).m ≤ 8 * MachineCircuit.branches R.q R.m ∧
    (∀ x t, original R ((source R).tape x t) = R.tape x t) ∧
    (∀ L u, (source R).Decides L u ↔ R.Decides L u) ∧
    ∃ (w B : ℕ) (next : List (Groups.Group (C7R9Tap.base A.R.d) w)),
      Joined A (source R) next B a₁

theorem from_joined {eps : ℚ}
    (family : ∃ A : Design, A.eps = eps ∧ ∃ a₁ : ℕ, ∀ S : Source,
       ∃ (w B : ℕ) (next : List (Groups.Group (C7R9Tap.base A.R.d) w)), Joined A S next B a₁) :
    RawDeployment eps := by
  obtain ⟨A,eq,a₁,deploy⟩ := family
  refine ⟨A,eq,a₁,?_⟩
  intro R
  exact ⟨NoPESourceEquivalence.sized_branches R,exact_run R,(numbering R).decides_iff,deploy (source R)⟩

#print axioms exact_run
#print axioms from_joined
end CoconutDecember.NoPERawTiming
