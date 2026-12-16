import Coconut.DispatchSource
import Coconut.PrepareData

/-! A finite calling convention for the existing literal repeat-zero caller.
Its continuation is the already implemented ISSUE instruction, phase 0.
The convention concerns this flat repeated request only; it is not a
general caller map or a LENGTH / moment-recovery program. No correctness
property is stored as a field, and no network or matrix is changed here. -/
namespace Coconut.RepeatCaller

inductive Continuation where
  | repeatZero
  deriving DecidableEq

def resumePC : Continuation → Fin 15
  | .repeatZero => PrepareSlots.phase 0

def tag : Continuation → Fin 4
  | .repeatZero => 3

def word (r : Continuation) : List (Fin 4) := [tag r]
def code (r : Continuation) : ℚ := BootstrapConstant.encode (word r)

noncomputable def nextInstruction {p : ℕ} (L : PrepareSlots.Layout p)
    (r : Continuation) (v : Vec p) : Vec p :=
  match r with
  | .repeatZero => PrepareSource.target L 0 v

theorem resumePC_eq_phase (r : Continuation) : resumePC r = PrepareSlots.phase 0 := by
  cases r
  rfl

theorem resumePC_eq_nine (r : Continuation) : resumePC r = 9 := by
  cases r
  rfl

theorem tag_eq_three (r : Continuation) : tag r = 3 := by
  cases r
  rfl

theorem word_eq_returnWord (r : Continuation) : word r = PrepareSlots.returnWord := by
  cases r
  rfl

theorem code_eq_returnCode (r : Continuation) : code r = PrepareSlots.returnCode := by
  cases r
  rfl

theorem nextInstruction_eq {p : ℕ} (L : PrepareSlots.Layout p) (r : Continuation) (v : Vec p) :
    nextInstruction L r v = PrepareSource.target L 0 v := by
  cases r
  rfl

theorem successor_eq_five : PrepareSlots.successor 0 = 5 := rfl

/-- ISSUE really rewrites both legal words, rather than merely installing a
control label. This fixed flat caller does not implement an arbitrary push. -/
theorem issued_data {p : ℕ} (L : PrepareSlots.Layout p) (r : Continuation) (v : Vec p)
    (hh : v (SampleSlots.reg (PrepareSlots.sl L) 0) = 1) :
    nextInstruction L r v (NoPELayout.dreq (PrepareSlots.nl L)) = Stack.encode PrepareSlots.requestWord ∧
      nextInstruction L r v (NoPELayout.dret (PrepareSlots.nl L)) = Stack.encode (word r) := by
  simp only [nextInstruction_eq]
  constructor
  · change PrepareSource.target L 0 v (NoPELayout.digital (PrepareSlots.nl L)
      ⟨2,by have := (PrepareSlots.nl L).digital_ge; omega⟩) = _
    rw [PrepareData.target_digital]
    simpa [hh] using PrepareSlots.requestCode_cast
  · change PrepareSource.target L 0 v (NoPELayout.digital (PrepareSlots.nl L)
      ⟨1,by have := (PrepareSlots.nl L).digital_ge; omega⟩) = _
    rw [PrepareData.target_digital]
    simpa [hh,word_eq_returnWord r] using PrepareSlots.returnCode_cast

theorem issued_control {p : ℕ} (L : PrepareSlots.Layout p) (r : Continuation) (v : Vec p)
    (hh : v (SampleSlots.reg (PrepareSlots.sl L) 0) = 1) :
    PrepareData.Control L (nextInstruction L r v) 5 := by
  rw [nextInstruction_eq]
  simpa only [successor_eq_five] using PrepareData.target_control L 0 v hh

/-- The real ISSUE row retains all of the low 24 data coordinates. In
particular the returned public A/B observations survive this instruction. -/
theorem instruction_reg {p : ℕ} (L : PrepareSlots.Layout p) (r : Continuation)
    (v : Vec p) (j : Fin 24) :
    nextInstruction L r v (ReturnSource.reg L j) = v (ReturnSource.reg L j) := by
  have hd := Initialization.constant_large (PrepareSlots.nl L).base
  change 32 ≤ NoPELayout.digitalStart (PrepareSlots.nl L) at hd
  have hreq : ReturnSource.reg L j ≠ NoPELayout.dreq (PrepareSlots.nl L) := by
    intro h
    have hv := congrArg Fin.val h
    change j.val = NoPELayout.digitalStart (PrepareSlots.nl L)+2 at hv
    have hj := j.isLt
    omega
  have hret : ReturnSource.reg L j ≠ NoPELayout.dret (PrepareSlots.nl L) := by
    intro h
    have hv := congrArg Fin.val h
    change j.val = NoPELayout.digitalStart (PrepareSlots.nl L)+1 at hv
    have hj := j.isLt
    omega
  rw [nextInstruction_eq,← PrepareSource.persistent_index L _ (ReturnSource.reg_before L j),
    PrepareSource.target_persistent]
  simp [PrepareSource.row,PrepareSource.persistent_index,ReturnSource.reg_not_control,hreq,hret]

theorem public_outputs {p : ℕ} (L : PrepareSlots.Layout p) (r : Continuation) (v : Vec p) :
    nextInstruction L r v (ReturnSource.reg L 19) = v (ReturnSource.reg L 19) ∧
      nextInstruction L r v (ReturnSource.reg L 20) = v (ReturnSource.reg L 20) :=
  ⟨instruction_reg L r v 19,instruction_reg L r v 20⟩

end Coconut.RepeatCaller
