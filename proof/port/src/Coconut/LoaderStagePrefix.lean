import Std

/-! Appendix G.4.5 counts the steps already spent in a valid loader prefix.
A partial stage occupies one of the input's stage slots. Setup and closing
work share a separate allowance. -/
namespace Coconut.LoaderStagePrefix

/-- Measured step counts after initialization, in execution order. -/
structure StagePrefix where
  setup : Nat
  completed : List Nat
  current : Option Nat
  closing : Nat

def StagePrefix.elapsed (p : StagePrefix) : Nat :=
  p.setup + p.completed.sum + p.current.getD 0 + p.closing

/-- The caller supplies per-stage bounds and the number of available slots. -/
def StagePrefix.withinStages (p : StagePrefix) (n S : Nat) : Prop :=
  (∀ steps ∈ p.completed, steps ≤ S) ∧
  match p.current with
  | none => p.completed.length ≤ n
  | some used => p.completed.length < n ∧ used ≤ S

private theorem completedSum_le (steps : List Nat) (S : Nat)
    (h : ∀ used ∈ steps, used ≤ S) : steps.sum ≤ steps.length * S := by
  induction steps with
  | nil => simp
  | cons used rest ih =>
    have hhead := h used (by simp)
    have htail := ih (fun s hs => h s (List.mem_cons_of_mem _ hs))
    simpa [List.sum_cons, Nat.succ_mul, Nat.add_comm] using Nat.add_le_add hhead htail

/-- All completed stages and the current stage together cost at most n
allowances, even when a prefix stops during its last available stage. -/
theorem stagePrefix_le (p : StagePrefix) (n a S : Nat)
    (hstages : p.withinStages n S) (hextra : p.setup + p.closing ≤ a * S) :
    p.elapsed ≤ (n + a) * S := by
  obtain ⟨hdone, hslot⟩ := hstages
  have hsum := completedSum_le p.completed S hdone
  have hwork : p.completed.sum + p.current.getD 0 ≤ n * S := by
    cases hc : p.current with
    | none =>
      rw [hc] at hslot
      simpa using Nat.le_trans hsum (Nat.mul_le_mul_right S hslot)
    | some used =>
      rw [hc] at hslot
      obtain ⟨hcount, hused⟩ := hslot
      calc
        p.completed.sum + used ≤ p.completed.length * S + S := Nat.add_le_add hsum hused
        _ = (p.completed.length + 1) * S := (Nat.succ_mul _ _).symm
        _ ≤ n * S := Nat.mul_le_mul_right S hcount
  unfold StagePrefix.elapsed
  rw [Nat.add_mul]
  omega

/-- With stage allowance Cst·W⁸ and κ₀ = a+1, add just the initialization
steps already spent. I bounds these even for a prefix ending in initialization. -/
theorem initializedPrefix_le (p : StagePrefix) (n a Cst W initUsed I : Nat)
    (hinit : initUsed ≤ I) (hstages : p.withinStages n (Cst * W^8))
    (hextra : p.setup + p.closing ≤ a * (Cst * W^8)) :
    initUsed + p.elapsed ≤ I + (a+1) * (n+2) * Cst * W^8 := by
  have hcount : n+a ≤ (a+1)*(n+2) := by
    simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_two]
    omega
  have h := Nat.le_trans (stagePrefix_le p n a _ hstages hextra)
    (Nat.mul_le_mul_right (Cst * W^8) hcount)
  simpa only [Nat.mul_assoc] using Nat.add_le_add hinit h

-- An empty post-initialization prefix can also represent a cut in initialization.
example (i I : Nat) (hi : i ≤ I) :
    i + (StagePrefix.mk 0 [] none 0).elapsed ≤ I + (0+1)*(0+2)*0*0^8 :=
  initializedPrefix_le _ 0 0 0 0 i I hi (by simp [StagePrefix.withinStages]) (by decide)

-- The last occupied slot may still be in progress, including zero work so far.
example : (StagePrefix.mk 5 [] (some 5) 0).elapsed = (1+1)*5 := by decide
example : (StagePrefix.mk 0 [5] (some 0) 0).withinStages 2 5 := by simp [StagePrefix.withinStages]
example : ¬ (StagePrefix.mk 0 [5] (some 0) 0).withinStages 1 5 := by simp [StagePrefix.withinStages]

-- All stages are complete; the closing work uses the remaining allowance.
example : (StagePrefix.mk 1 [5, 5, 5] none 4).elapsed ≤ (3+1)*5 :=
  stagePrefix_le _ 3 1 5 (by simp [StagePrefix.withinStages]) (by decide)

#print axioms stagePrefix_le
#print axioms initializedPrefix_le

end Coconut.LoaderStagePrefix
