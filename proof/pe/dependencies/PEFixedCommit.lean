import PEFixedMachine
import PEFixedRuleKeys
import PEFixedSlots

/-! Fill the existing A.7 commit matrices with the fixed products of
state and symbol indices. Positive digits deliberately leave zero to
the empty-stack marker, including when the stored symbol is blank. -/
namespace CoconutDecember.PEFixedCommit

open PEFixedMachine PEFixedRuleKeys PEFixedSlots

variable {q m : ℕ}

def blankDigit (program : Program q m) : ℕ := program.blank.val + 1

def rules (program : Program q m) :
    Fin (ruleCount q m) → PETargetCommit.Rule (width q m (ruleCount q m)) := fun row =>
  let input := key q m row
  let output := program.branch input.1 input.2.1 input.2.2
  { selector := selectorSlot q m (ruleCount q m) row
    oldControl := controlSlot q m (ruleCount q m) input.1
    nextControl := controlSlot q m (ruleCount q m) output.next
    leftTop := input.2.1.val
    rightTop := input.2.2.val
    write := output.write.val + 1
    motion := output.motion }

@[simp] theorem blankDigit_pos (program : Program q m) : 0 < blankDigit program :=
  Nat.succ_pos _

theorem blankDigit_le (program : Program q m) : blankDigit program ≤ m :=
  Nat.succ_le_of_lt program.blank.isLt

@[simp] theorem rule_write_pos (program : Program q m) (i : Fin (ruleCount q m)) :
    0 < (rules program i).write :=
  Nat.succ_pos _

theorem rule_write_le (program : Program q m) (i : Fin (ruleCount q m)) :
    (rules program i).write ≤ m :=
  Nat.succ_le_of_lt (program.branch (key q m i).1 (key q m i).2.1 (key q m i).2.2).write.isLt

theorem symbolOfDigit_succ (s : Fin m) (hpos : 0 < s.val+1) (hbound : s.val+1 ≤ m) :
    PERunStep.symbolOfDigit (s.val+1) hpos hbound = s := by
  apply Fin.ext
  simp [PERunStep.symbolOfDigit]

#print axioms blankDigit_le
#print axioms rule_write_le
#print axioms symbolOfDigit_succ

end CoconutDecember.PEFixedCommit
