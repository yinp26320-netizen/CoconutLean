import Coconut.ReturnSource

/-! Row-by-row semantics of the fixed caller's CAPTURE and RETURN matrices.
In particular old public A/B never replace the newly captured observations. -/
namespace Coconut.ReturnRows

open PrepareSlots ReturnSource

theorem caller_index {p : ℕ} (L : PrepareSlots.Layout p) (j : Fin 6) :
    (caller L j).val = ![NoPELayout.digitalStart (nl L), NoPELayout.digitalStart (nl L)+1,
      NoPELayout.digitalStart (nl L)+2, 7, NoPELayout.analogStart (nl L), NoPELayout.analogStart (nl L)+24] j := by
  fin_cases j <;> simp [caller, NoPELayout.dconst, NoPELayout.dret, NoPELayout.dreq, NoPELayout.digital,
    SampleSlots.reg, Initialization.slot, EosRead.slot, SampleSlots.value, NoPELayout.vlen, SampleSlots.bit,
    LengthCompare.resultSlot, NoPELayout.analog, Fin.coe_ofNat_eq_mod]

theorem caller_inj {p : ℕ} (L : PrepareSlots.Layout p) (i j : Fin 6) : caller L i = caller L j ↔ i = j := by
  have hd : 32 ≤ NoPELayout.digitalStart (nl L) := Initialization.constant_large _
  have ha : NoPELayout.digitalStart (nl L)+3 ≤ NoPELayout.analogStart (nl L) := by
    have := (nl L).digital_ge; unfold NoPELayout.analogStart NoPELayout.shadowStart; omega
  fin_cases i <;> fin_cases j <;> simp [Fin.ext_iff, caller_index, Fin.coe_ofNat_eq_mod] <;> omega

theorem reg_caller {p : ℕ} (L : PrepareSlots.Layout p) (j : Fin 24) (k : Fin 6) :
    reg L j = caller L k ↔ j = 7 ∧ k = 3 := by
  have hd : 32 ≤ NoPELayout.digitalStart (nl L) := Initialization.constant_large _
  have ha : NoPELayout.digitalStart (nl L) ≤ NoPELayout.analogStart (nl L) := by
    unfold NoPELayout.analogStart NoPELayout.shadowStart; omega
  have hj := j.isLt
  fin_cases k <;> simp [Fin.ext_iff, reg, caller_index, Fin.coe_ofNat_eq_mod] <;> omega

theorem caller_not_control {p : ℕ} (L : PrepareSlots.Layout p) (j : Fin 6) :
    ¬ PrepareSource.InControl L (caller L j) := by
  fin_cases j <;> simp only [caller]
  · exact PrepareData.digital_not_control L _
  · exact PrepareData.digital_not_control L _
  · exact PrepareData.digital_not_control L _
  · exact PrepareSource.reg_not_control L _
  · exact PrepareData.analog_not_control L _
  · exact PrepareData.analog_not_control L _

theorem caller_not_low {p : ℕ} (L : PrepareSlots.Layout p) (j : Fin 6) :
    ¬ ((caller L j).val = 0 ∨ (caller L j).val = 6) := by
  have hd : 32 ≤ NoPELayout.digitalStart (nl L) := Initialization.constant_large _
  have ha : NoPELayout.digitalStart (nl L) ≤ NoPELayout.analogStart (nl L) := by
    unfold NoPELayout.analogStart NoPELayout.shadowStart; omega
  fin_cases j <;> simp [caller_index] <;> omega

theorem restore_caller {p : ℕ} (L : PrepareSlots.Layout p) (v : Vec p) (j : Fin 6) :
    target L 1 v (caller L j) = v (shadow L j) := by
  have hp := caller_before L j
  have he : persistent L ⟨(caller L j).val, hp⟩ = caller L j := Fin.ext rfl
  simp only [target, hp, dif_pos, route, he, if_neg (caller_not_low L j), if_neg (caller_not_control L j),
    Fin.reduceEq, if_false, caller_inj]
  fin_cases j <;> norm_num [si, persistent, ReadySlots.persistent, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> rfl

theorem restore_reg {p : ℕ} (L : PrepareSlots.Layout p) (v : Vec p) (j : Fin 24) :
    target L 1 v (reg L j) =
      if j = 0 ∨ j = 6 then v (reg L 0)
      else if j = 7 then v (shadow L 3)
      else if j = 19 then v (reg L 17) else if j = 20 then v (reg L 18) else 0 := by
  have hp := reg_before L j
  have he : persistent L ⟨(reg L j).val, hp⟩ = reg L j := Fin.ext rfl
  simp only [target, hp, dif_pos, route, he, if_neg (reg_not_control L j), Fin.reduceEq, if_false, reg_caller]
  fin_cases j <;> norm_num [reg, ri, si, persistent, ReadySlots.persistent, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem target_carrier {p : ℕ} (L : PrepareSlots.Layout p) (k : Fin 2) (v : Vec p) :
    target L k v (reg L 0) = v (reg L 0) := by
  fin_cases k <;> simp [capture_reg, restore_reg]

theorem target_ready {p : ℕ} (L : PrepareSlots.Layout p) (k : Fin 2) (v : Vec p) :
    Initialization.Ready (nl L).base (target L k v) := by
  refine ⟨?_,?_⟩
  · intro i hi
    let j : Fin 24 := ⟨i.val,by omega⟩
    change target L k v (reg L j) = 0
    have hj : 1 ≤ j.val ∧ j.val ≤ 5 := hi
    by_cases hk : k = 0
    · rw [hk,capture_reg L v j]
      simp [Fin.ext_iff,Fin.coe_ofNat_eq_mod,show j.val ≠ 0 from by omega,
        show j.val ≠ 6 from by omega,show j.val ≠ 17 from by omega,show j.val ≠ 18 from by omega]
    · have hk1 : k = 1 := by fin_cases k <;> simp_all
      rw [hk1,restore_reg L v j]

      simp [Fin.ext_iff,Fin.coe_ofNat_eq_mod,
        show j.val ≠ 0 from by omega,show j.val ≠ 6 from by omega,
        show j.val ≠ 7 from by omega,
        show j.val ≠ 19 from by omega,show j.val ≠ 20 from by omega]
  · change target L k v (reg L 6) = target L k v (reg L 0)
    fin_cases k <;> simp [capture_reg,restore_reg]

theorem restored_saved {p : ℕ} (L : PrepareSlots.Layout p) (v : Vec p) (j : Fin 6) :
    target L 1 (target L 0 v) (caller L j) = v (shadow L j) := by
  rw [restore_caller,capture_shadow]

theorem fresh_outputs {p : ℕ} (L : PrepareSlots.Layout p) (v : Vec p) :
    target L 1 (target L 0 v) (reg L 19) = v (reg L 15) ∧
    target L 1 (target L 0 v) (reg L 20) = v (reg L 16) := by
  simp [restore_reg,capture_reg]

theorem restore_shadow {p : ℕ} (L : PrepareSlots.Layout p) (v : Vec p) (j : Fin 6) :
    target L 1 v (shadow L j) = 0 := by
  have hp := shadow_before L j
  have hr : NoPELayout.shadowStart (nl L) ≤ (shadow L j).val ∧
      (shadow L j).val < NoPELayout.analogStart (nl L) := NoPELayout.shadow_range (nl L) _
  have hd : 32 ≤ NoPELayout.digitalStart (nl L) := Initialization.constant_large _
  have hg : 3 ≤ (nl L).digitalCount := (nl L).digital_ge
  have hds : NoPELayout.digitalStart (nl L)+3 ≤ NoPELayout.shadowStart (nl L) := by
    unfold NoPELayout.shadowStart; omega
  have hn (k : Fin 6) : shadow L j ≠ caller L k := by
    intro he
    have hval := congrArg Fin.val he
    rw [caller_index] at hval
    fin_cases k <;> norm_num at hval <;> omega
  have he : persistent L ⟨(shadow L j).val,hp⟩ = shadow L j := Fin.ext rfl
  simp only [target,hp,dif_pos,route,he,if_neg (by omega : ¬ ((shadow L j).val = 0 ∨ (shadow L j).val = 6)),
    if_neg (PrepareData.shadow_not_control L j),Fin.reduceEq,if_false,hn,
    if_neg (by change (shadow L j).val ≠ 19; omega),if_neg (by change (shadow L j).val ≠ 20; omega)]

theorem protected_cleared {p : ℕ} (L : PrepareSlots.Layout p) (v : Vec p) :
    target L 1 v (reg L 17) = 0 ∧ target L 1 v (reg L 18) = 0 := by simp [restore_reg]

end Coconut.ReturnRows
