import Coconut.NoPEInstalledFamily145
import Coconut.ResidentMeasuredCut

/-! Fix the literal high controller and unused fallback before choosing
a source word. Only the measured live-round proof is left to the caller. -/
namespace Coconut.NoPEInstalledFamily145
open NoPEFamily145 NoPERecognition145
open F3CoefficientRun.FrontSpace (Host Aux)
open G2DeployedParameters (gain)
open ParallelStore.Tree.Physical (literalBound)
set_option maxRecDepth 18000
set_option maxHeartbeats 1500000
noncomputable section

def inertHost (D : ℕ) : Host D := ⟨fun _ _ => none⟩
def inertAux (D : ℕ) : Aux D := ⟨fun _ _ => none⟩
def fixedHost (D : ℕ) : Host D := F3ProductProgram.Rows.attach (inertHost D)

theorem fixedHost_short (D p : ℕ) (eps K : ℚ) :
    ParallelStore.Short (fixedHost D) (literalBound p eps K) := by
  have h : ParallelStore.Short (inertHost D) 0 := by
    intro b i
    rfl
  have two := F3ProductProgram.Rows.short h
  intro b i
  exact (two b i).trans (ParallelStore.Tree.Physical.enough p eps K)

theorem fixed_table (cost search : ℕ) (eps : ℚ) (he : 0 < eps) (S : Source) :
    let spec' := spec pair cost search
    let p := (spec'.design eps he).p S.q S.m
    ∃ T : Host boundary, Node (fixedHost boundary) p eps T ∧
      G6FrontWeights.runs (productTable T (inertAux boundary)) p eps (gain eps) ∧
      F3ProductProgram.Rows.Installed (productTable T (inertAux boundary)) := by
  intro spec' p
  obtain ⟨T, nt⟩ := node spec' eps he S (le_refl _) (fixedHost boundary)
    (fixedHost_short boundary p eps (gain eps))
  have scan' := scan nt (inertAux boundary)
  have deployed := F3ProductProgram.Rows.deployed (P₀:=inertHost boundary)
    nt.2.1 nt.1 (inertAux boundary)
  exact ⟨T,nt,scan'.2.1,deployed.2.2.2.2.1⟩

theorem inputs_with_fixed_host (cost search : ℕ) (eps : ℚ) (he : 0 < eps)
    (S : Source)
    (reads :
      let spec' := spec pair cost search
      let p := (spec'.design eps he).p S.q S.m
      ∀ T : Host boundary, Node (fixedHost boundary) p eps T →
        G6FrontWeights.runs (productTable T (inertAux boundary)) p eps (gain eps) →
        Reads spec' eps he S (ordinary pair (productTable T (inertAux boundary)))) :
    Inputs cost search eps he S :=
  ⟨fixedHost boundary,inertAux boundary,fixedHost_short _ _ _ _,reads⟩


/-- Recognition needs a measured run for one actual deployed table per
source, not a proof for every equivalent high-row table. The existential
here is outside the quantification over words within Reads. -/
theorem implemented_of_selected_table (cost search : ℕ)
    (calls : ∀ (eps : ℚ) (he : 0 < eps) (S : Source),
      let s := spec pair cost search
      let p := (s.design eps he).p S.q S.m
      ∃ T : Host boundary, Node (fixedHost boundary) p eps T ∧
        Reads s eps he S (ordinary pair (productTable T (inertAux boundary)))) :
    Implemented (spec pair cost search) := by
  intro eps he
  let s := spec pair cost search
  choose T tables using calls eps he
  let ys := fun S => ordinary pair (productTable (T S) (inertAux boundary))
  let e := (locked pair).rate (ParallelStore.Tree.Physical.literalRate eps (gain eps))
  refine ⟨e,familyRows s ys,build_rows s eps he e ys ?_ ?_⟩
  · intro S
    exact ⟨_,lower pair cost search eps he S (scan (tables S).1 (inertAux boundary)).1⟩
  · intro S
    exact complete pair cost search eps he S (scan (tables S).1 (inertAux boundary)).1 (tables S).2

#print axioms implemented_of_selected_table
#print axioms fixed_table
#print axioms inputs_with_fixed_host
end
end Coconut.NoPEInstalledFamily145
