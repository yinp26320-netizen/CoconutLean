import PEB4CompactRuleWiring
import PEB4UnboundedDriver
import PEFixedBudgets

/-! The compact fixed PE model from its actual EOS handoff to source-machine acceptance. -/
namespace CoconutDecember.PEB4CompactEOSDriver

open PEFixedMachine PEFixedRuleKeys PEB4CompactRuleWiring
open PERunStack PERunInductionStep PERunEOSBase PERunFromEOS PERunWeighted PEObservation

variable {q m k n : ℕ} {Q Γ : Type*}

abbrev initSlot (q m : ℕ) : Fin (width q m) :=
  PEB4FiniteLayout.initSlot q m (ruleCount q m)

abbrev initialControl (program : Program q m) := physicalControl program program.initial

/-- Use the existing five layers and their matrix-derived budgets at the compact width. -/
def model (program : Program q m) : RowModel (wiring program) (initSlot q m) 5 :=
  PEFixedBudgets.model (PEB4FiniteLayout.width_five q m (ruleCount q m))
    (PEB4FiniteLayout.root q m (ruleCount q m)) (wiring program) (initSlot q m)
    (initialControl program).val

theorem model_valid (program : Program q m) : (model program).Valid :=
  PEFixedBudgets.model_valid _ _ _ _ _ (Nat.succ_pos _) rfl
    (PEB4FiniteLayout.phaseLayout (Equiv.refl (Fin q)) program.accepting)
    (PEB4FiniteLayout.reserved (Equiv.refl (Fin q)) program.accepting)

theorem model_compatible (program : Program q m) :
    EOSCompatible (model program) (initialControl program).val :=
  PEFixedBudgets.model_compatible _ _ _ _ _

abbrev modelAt (program : Program q m) (a : ℕ) := (model program).withPrecision a

theorem modelAt_compatible (program : Program q m) (a : ℕ) :
    EOSCompatible (modelAt program a) (initialControl program).val := by
  obtain ⟨base, gain, alphabet, position, tag, stack⟩ := model_compatible program
  exact ⟨base, gain, alphabet, position, tag, stack⟩

def stateAt (program : Program q m) (a : ℕ) (input : Fin n → Bool) (t : ℕ) :
    PEB4UnboundedDriver.DriverState (width q m) n :=
  PEB4UnboundedDriver.stateAt (modelAt program a) (initialControl program).val input
    (modelAt_compatible program a) t

def run (program : Program q m) (a : ℕ) (input : Fin n → Bool) (high : ℚ) (checks : ℕ) :
    PEB4UnboundedDriver.Progress (width q m) n :=
  PEB4UnboundedDriver.runFor (modelAt program a) (modelAt_compatible program a) high checks
    (PEB4UnboundedDriver.start (modelAt program a) (initialControl program).val input
      (modelAt_compatible program a))

theorem start_eq_handoff (program : Program q m) (a : ℕ) (input : Fin n → Bool) :
    let mdl := modelAt program a
    let q₀ := (initialControl program).val
    let eos := PEB4EOSCleanEntry.execHandoff mdl q₀ input
    PEB4UnboundedDriver.start mdl q₀ input (modelAt_compatible program a) =
      .running ⟨0, (eos.2, eos.1)⟩ :=
  rfl

theorem referenceAt_eq (program : Program q m) (c : Configuration q m) (t : ℕ) :
    referenceAt (table program) (physicalControl program c.1) c.2.1 c.2.2 t =
      physicalConfig program (program.run c t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [referenceAt, ih]
    exact table_step program (program.run c t)

theorem reference_accepting_iff [DecidableEq Γ] (machine : Machine Q Γ)
    (eQ : Q ≃ Fin q) (eΓ : Γ ≃ Fin k) (input : Fin n → Bool) (t : ℕ) :
    let program := machine.compileWith eQ eΓ
    (referenceAt (table program) (initialControl program) []
        (inputStack (by omega) input) t).1.val ∈ (layout program).accepting ↔
      (machine.run (machine.start input) t).state ∈ machine.accepting := by
  let program := machine.compileWith eQ eΓ
  have hm : 2 ≤ k+2 := by omega
  let c := program.start hm input
  change (referenceAt (table program) (physicalControl program c.1) c.2.1 c.2.2 t).1.val ∈
    (layout program).accepting ↔ _
  rw [referenceAt_eq]
  change (physicalControl program (program.run c t).1).val ∈ (layout program).accepting ↔ _
  rw [physicalControl_accepting_iff]
  exact machine.run_acceptWith_iff eQ eΓ input t

/-- The returned EOS hidden state is already a RUN row with the initial
control. Its readout tests that control at observation time zero. -/
theorem eos_entry (program : Program q m) (a : ℕ) (hm : 2 ≤ m)
    (input : Fin n → Bool)
    (cert : Certified (modelAt program a) (table program) (initialControl program) hm input)
    (high : ℚ) (hpos : 0 < high) (hhi : high ≤ 1/4) :
    let mdl := modelAt program a
    let q₀ := (initialControl program).val
    let eos := PEB4EOSCleanEntry.execHandoff mdl q₀ input
    Stored mdl n (n+2) q₀ eos.2 ∧ PERunCachedWrite.Valid mdl.plan.hp eos.1 ∧
      maxError [] (inputStack hm input) (ratio (layout program) eos.2 (layout program).leftStack)
        (ratio (layout program) eos.2 (layout program).rightStack) ≤ PERunStep.stackRadius m / 2 ∧
      (high ≤ readout (layout program) eos.2 ↔ q₀ ∈ (layout program).accepting) := by
  let mdl := modelAt program a
  let q₀ := (initialControl program).val
  let eos := PEB4EOSCleanEntry.execHandoff mdl q₀ input
  have hrow : (fromEOS mdl q₀ input 0).1 = eos.2 ∧
      (fromEOS mdl q₀ input 0).2 = eos.1 := by
    have h := PEB4EOSCleanEntry.execHandoff_eq mdl q₀ input (modelAt_compatible program a)
    exact ⟨(congrArg Prod.snd h).symm, (congrArg Prod.fst h).symm⟩
  have hstate := cert.state 0
  change Stored mdl n (n+2) q₀ (fromEOS mdl q₀ input 0).1 ∧
    PERunCachedWrite.Valid mdl.plan.hp (fromEOS mdl q₀ input 0).2 ∧ _ at hstate
  have haccept := cert.accept_at_eos high hpos hhi
  rw [acceptsThrough_zero, decide_eq_true_eq,
    show n+2 = n+2+0 from rfl, feedbackRows_at, hrow.1] at haccept
  exact ⟨hrow.1 ▸ hstate.1, hrow.2 ▸ hstate.2.1, hrow.1 ▸ hstate.2.2, haccept⟩

/-- A single precision floor, chosen before the input, works for all
observations. Checks are host calls to the existing resumable driver. -/
theorem machine_driver [DecidableEq Γ] (machine : Machine Q Γ)
    (eQ : Q ≃ Fin q) (eΓ : Γ ≃ Fin k) :
    let program := machine.compileWith eQ eΓ
    ∃ a₀, ∀ a, a₀ ≤ a → ∀ n (input : Fin n → Bool),
      (∀ high : ℚ, 0 < high → high ≤ 1/4 →
        (high ≤ readout (layout program) (stateAt program a input 0).row.1 ↔
          machine.initial ∈ machine.accepting)) ∧
      (∀ (H : ℕ) (high : ℚ), 0 < high → high ≤ 1/4 → ∀ t,
        (run program a input high (H+1) = .accepted (stateAt program a input t) ↔
          t ≤ H ∧ (machine.run (machine.start input) t).state ∈ machine.accepting ∧
            ∀ j < t, (machine.run (machine.start input) j).state ∉ machine.accepting)) ∧
      (∀ low high : ℚ, 0 ≤ low → low < high → high ≤ 1/4 →
        ((∃ checks state, run program a input high checks = .accepted state) ↔
          ∃ t, (machine.run (machine.start input) t).state ∈ machine.accepting) ∧
        ((∀ t, (machine.run (machine.start input) t).state ∉ machine.accepting) →
          ∀ checks, run program a input high checks = .running (stateAt program a input checks) ∧
            readout (layout program) (stateAt program a input checks).row.1 ≤ low)) := by
  let program := machine.compileWith eQ eΓ
  have hm : 2 ≤ k+2 := by omega
  obtain ⟨aCert, hcert⟩ := certified_from_eos (model program) (model_valid program)
    (table program) (initialControl program) (model_compatible program) hm
  obtain ⟨aRun, hrun⟩ := PEB4UnboundedDriver.unbounded_recognizes (model program)
    (model_valid program) (table program) (initialControl program) (model_compatible program) hm
  refine ⟨max aCert aRun, ?_⟩
  intro a ha n input
  have cert := hcert a ((le_max_left _ _).trans ha) n input
  have href (t : ℕ) := reference_accepting_iff machine eQ eΓ input t
  refine ⟨?_, ?_, ?_⟩
  · intro high hpos hhi
    exact (eos_entry program a hm input cert high hpos hhi).2.2.2.trans
      (machine_initial_accepting_iff machine eQ eΓ)
  · intro H high hpos hhi t
    have h := PEB4UnboundedDriver.driver_first_accept (modelAt program a)
      (table program) (initialControl program) (modelAt_compatible program a)
      hm input cert H high hpos hhi t
    exact h.trans ⟨fun ⟨ht, hhit, hmiss⟩ =>
      ⟨ht, (href t).mp hhit, fun j hj hacc => hmiss j hj ((href j).mpr hacc)⟩,
      fun ⟨ht, hhit, hmiss⟩ =>
      ⟨ht, (href t).mpr hhit, fun j hj hacc => hmiss j hj ((href j).mp hacc)⟩⟩
  · intro low high hlo hgap hhi
    have h := hrun a ((le_max_right _ _).trans ha) n input low high hlo hgap hhi
    refine ⟨h.1.trans ?_, ?_⟩
    · exact ⟨fun ⟨t, ht⟩ => ⟨t, (href t).mp ht⟩, fun ⟨t, ht⟩ => ⟨t, (href t).mpr ht⟩⟩
    · intro hnever
      exact h.2 (fun t ht => hnever t ((href t).mp ht))

end CoconutDecember.PEB4CompactEOSDriver
