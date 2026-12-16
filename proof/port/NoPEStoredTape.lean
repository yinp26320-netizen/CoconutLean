import Coconut.NoPERecognition145
import T3T5NoPEStandardBridge

/-! §§2.2, 3, 5. Decode the original machine's state and every cell on its
two-sided tape from an actual stored T5 vector. Displacement zero is the
scanned symbol and displacement -1 is the nearest symbol on the left. -/
namespace CoconutDecember.NoPEStoredTape

open Coconut Coconut.NoPERecognition145
open Coconut.NoPEPostload145 (read)
open Coconut.T7FirstLower.Reached (liftVec)
open Coconut.RobustCodeStackDecode (symbol)
open T3T5NoPEStandardBridge (cfg vec vec_apply eos_output)
open T5UniformSingleTape (numerical)
open PEJ5WindowMachineTime (eosRow)

set_option maxHeartbeats 1200000
set_option maxRecDepth 16000

variable {S : Source} {R : Raw}

private theorem state_and_cells (f : R.Renaming S) (w : Word) (t : ℕ) :
    let C := S.config w t
    let c := R.tape w t
    C.state = f.u c.state ∧
      ∀ z : ℤ, TapeMachine.contents S.M.blank C.left C.right z = f.v (c.tape (c.head+z)) := by
  intro C c
  let start : Coconut.Machine.Config S.q S.m := ⟨S.q₀,[],w.map (symbol S.hm)⟩
  let h := TapeMachine.heads S.M 0 start t
  have equal : TapeMachine.decode S.M.blank h C = f.config c := by
    refine (TapeMachine.run_decode S.M 0 start t).symm.trans ?_
    rw [← f.tape_eq w t]
    exact congrArg (fun x => TapeMachine.run S.M x t)
      (TapeMachine.initial_decode S.M.blank S.q₀ (w.map (symbol S.hm))).symm
  have head : h = c.head := congrArg TapeMachine.Config.head equal
  refine ⟨congrArg TapeMachine.Config.state equal,?_⟩
  intro z
  have cell := congrArg (fun a => a.tape (c.head+z)) equal
  change TapeMachine.contents S.M.blank C.left C.right (c.head+z-h) =
    f.v (c.tape (c.head+z)) at cell
  rwa [head,add_sub_cancel_left] at cell

variable {eps : ℚ} {p s : ℕ} (I : Installation eps S p s)

/-- The predicate takes only a fixed layout, a change of alphabet, the
stored coordinates and the proposed state and tape. It has no clock,
initial word, absolute head position or target trace as an input. -/
def ReadsTape (f : R.Renaming S) (y : (Fin p ⊕ Fin p) → ℝ)
    (q : Fin R.q) (cells : ℤ → Fin R.m) : Prop :=
  ∃ C : Coconut.Machine.Config S.q S.m, Decodes I.layout y C ∧ C.state = f.u q ∧
    ∀ z, TapeMachine.contents S.M.blank C.left C.right z = f.v (cells z)

private theorem reads_iff (f : R.Renaming S) (w : Word) (t : ℕ)
    (y : (Fin p ⊕ Fin p) → ℝ)
    (unique : ∀ C, Decodes I.layout y C ↔ C = S.config w t) :
    ∀ q cells, ReadsTape I f y q cells ↔
      q = (R.tape w t).state ∧ cells = fun z => (R.tape w t).tape ((R.tape w t).head+z) := by
  obtain ⟨state,tape⟩ := state_and_cells f w t
  intro q cells
  constructor
  · rintro ⟨C,decoded,eq,atCell⟩
    obtain rfl := (unique C).mp decoded
    exact ⟨f.u.injective (eq.symm.trans state),
      funext fun z => f.v.injective ((atCell z).symm.trans (tape z))⟩
  · rintro ⟨rfl,rfl⟩
    exact ⟨S.config w t,(unique _).mpr rfl,state,tape⟩

def view (v : Fin (p+p) → ℚ) (j : Fin p ⊕ Fin p) : ℝ :=
  (v (finSumFinEquiv j) : ℝ)

private theorem view_vec (v : (Fin p ⊕ Fin p) → ℚ) :
    view (vec finSumFinEquiv v) = liftVec v := by
  funext j
  exact congrArg (fun x : ℚ => (x : ℝ)) (vec_apply finSumFinEquiv v j)

/-- A single offset per word works for all times, states and tape cells.
The state at target time zero comes from the handoff row itself. -/
def Stores (μ : ℝ) (D a : ℕ) : Prop :=
  let dec := cfg finSumFinEquiv I.alphabet (I.modelAt μ) eps a (2*p)
    (.inl (I.layout.slot .accept)) (1/8)
  ∀ w : Word, ∃ k,
    Nonempty (LoadClock I.schedule I.d w.length (w.length+2+k)) ∧
    k+1 ≤ loadingLimit D w.length ∧ k+1 ≤ polynomialLimit D w.length ∧
    ∀ t : ℕ, ∃ st, numerical dec w (eosRow w + (k+1+t)) = some st ∧
      ∃ v, st.hidden = some v ∧ ∀ (R : Raw) (f : R.Renaming S),
        let c := R.tape w t
        (∀ q cells, ReadsTape I f (view v) q cells ↔
          q = c.state ∧ cells = fun z => c.tape (c.head+z)) ∧
        (1/8 ≤ read (view v) (I.layout.slot .accept) ↔ c.state ∈ R.A)

theorem of_trace [Nonempty (Fin p ⊕ Fin p)] (μ : ℝ) {D a : ℕ}
    (trace : I.TraceAt μ D a) : Stores I μ D a := by
  unfold Stores
  rw [two_mul p]
  intro dec w
  obtain ⟨k,clock,sharp,poly,_,rows⟩ := (trace w).2
  refine ⟨k,clock,sharp,poly,?_⟩
  intro t
  obtain ⟨st,num,stored⟩ := eos_output finSumFinEquiv I.alphabet (I.shapeAt μ) a
    (.inl (I.layout.slot .accept)) (1/8) w (k+1+t)
  rw [show w.length+1+(k+1+t) = w.length+2+k+t by omega] at stored
  refine ⟨st,num,_,stored,?_⟩
  intro R f
  rw [view_vec]
  exact ⟨reads_iff I f w t _ (rows t).2.2.1,((rows t).2.2.2).trans (f.accept_iff w t)⟩

#print axioms of_trace
end CoconutDecember.NoPEStoredTape
