import PERunStep

/-! Finite deterministic dispatch. Every control and both top markers
(including the empty marker) occur in exactly one row of the fixed table. -/
namespace CoconutDecember.PEFixedRuleKeys

def ruleCount (q m : ℕ) : ℕ := q * ((m+1) * (m+1))

def key (q m : ℕ) : Fin (ruleCount q m) ≃ Fin q × Fin (m+1) × Fin (m+1) :=
  finProdFinEquiv.symm.trans (Equiv.prodCongr (Equiv.refl _) finProdFinEquiv.symm)

theorem key_eq_iff (q m : ℕ) (i : Fin (ruleCount q m))
    (state : Fin q) (leftTop rightTop : Fin (m+1)) :
    key q m i = (state, leftTop, rightTop) ↔
      i = (key q m).symm (state, leftTop, rightTop) :=
  Equiv.apply_eq_iff_eq_symm_apply _

#print axioms key_eq_iff

end CoconutDecember.PEFixedRuleKeys
