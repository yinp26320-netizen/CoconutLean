import Coconut.ReaderPadding
import Coconut.NoPELayout

/-! A concrete BOOT handoff fragment in the section 7.3 order: two clock
groups, one ordinary correction group, and one simultaneous final commit.
The LENGTH instruction itself is outside this fragment. -/
namespace Coconut.BootTransition

open FiniteCircuit Initialization

/-- Uses the paper's complete persistent region before allocating a compiler line.
The old local Dconst+1 layout is preserved in round11 history only. -/
abbrev Layout (p : ℕ) := NoPELayout.Layout p

def reg {p : ℕ} (L : Layout p) (i : Fin 17) : Fin p := slot L.base i
def pcBoot {p : ℕ} (L : Layout p) : Fin p := boot L.base
def pcLength {p : ℕ} (L : Layout p) : Fin p :=
  ⟨(boot L.base).val + 1, by have := L.base.room; have := L.base.controls_ge; simp only [boot]; omega⟩
def work {p : ℕ} (L : Layout p) : Fin p := NoPELayout.firstWork L

theorem reg_low {p : ℕ} (L : Layout p) (i : Fin 17) : (reg L i).val < 17 := i.isLt
theorem boot_high {p : ℕ} (L : Layout p) : 24 ≤ (pcBoot L).val := boot_large L.base
theorem length_high {p : ℕ} (L : Layout p) : 25 ≤ (pcLength L).val := by
  have := boot_high L
  change 25 ≤ (pcBoot L).val + 1
  omega
theorem work_high {p : ℕ} (L : Layout p) : 33 ≤ (work L).val := by
  have := NoPELayout.firstWork_high L
  change 33 ≤ (NoPELayout.firstWork L).val
  omega
theorem controls_distinct {p : ℕ} (L : Layout p) :
    pcBoot L ≠ pcLength L ∧ pcBoot L ≠ work L ∧ pcLength L ≠ work L := by
  have hc := L.base.controls_ge
  have hw := NoPELayout.firstWork_after_data L
  simp only [constant] at hw
  simp only [pcBoot, pcLength, work, boot, ne_eq, Fin.ext_iff]
  omega

def clock12Group {p : ℕ} (L : Layout p) : Groups.Group p 2 where
  A i := if i = reg L 12 ∨ i = reg L 13 then 0 else basis i
  C j := if j = 0 then (8 : ℚ) • basis (reg L 11) - basis (reg L 10)
    else (8 : ℚ) • basis (reg L 11) - (2 : ℚ) • basis (reg L 10)
  D i := if i = reg L 12 then basis 0 else if i = reg L 13 then basis 1 else 0

def clockVGroup {p : ℕ} (L : Layout p) : Groups.Group p 2 where
  A i := if i = reg L 14 then 0 else basis i
  C j := if j = 0 then (2 : ℚ) • basis (reg L 11) - basis (reg L 12) + basis (reg L 13) else 0
  D i := if i = reg L 14 then basis 0 else 0

/-- The only ordinary gate uses old BOOT and old I. Its result is a private
correction; no persistent PC coordinate is changed by this group. -/
def ordinaryGroup {p : ℕ} (L : Layout p) : Groups.Group p 2 where
  A i := if i = work L then 0 else basis i
  C j := if j = 0 then basis (pcBoot L) - basis (reg L 10) else 0
  D i := if i = work L then basis 0 else 0

def commitMatrix {p : ℕ} (L : Layout p) : Matrix (Fin p) (Fin p) ℚ := fun i =>
  if i = pcBoot L then basis i - basis (work L)
  else if i = pcLength L then basis i + basis (work L)
  else if i = reg L 10 then basis i - basis (reg L 12) + basis (reg L 13)
  else if i = reg L 9 then basis i + basis (reg L 12) - basis (reg L 13)
  else if i = reg L 11 then basis (reg L 14)
  else if i = reg L 12 ∨ i = reg L 13 ∨ i = reg L 14 ∨ i = work L then 0
  else basis i

def commitGroup {p : ℕ} (L : Layout p) : Groups.Group p 2 := ⟨commitMatrix L, 0, 0⟩
def groups {p : ℕ} (L : Layout p) : List (Groups.Group p 2) :=
  [clock12Group L, clockVGroup L, ordinaryGroup L, commitGroup L]

noncomputable def clock12 {p : ℕ} (L : Layout p) (v : Vec p) : Vec p := fun i =>
  if i = reg L 12 then relu (8 * v (reg L 11) - v (reg L 10))
  else if i = reg L 13 then relu (8 * v (reg L 11) - 2 * v (reg L 10)) else v i

noncomputable def clockV {p : ℕ} (L : Layout p) (v : Vec p) : Vec p := fun i =>
  if i = reg L 14 then relu (2 * v (reg L 11) - v (reg L 12) + v (reg L 13)) else v i

noncomputable def ordinary {p : ℕ} (L : Layout p) (v : Vec p) : Vec p := fun i =>
  if i = work L then relu (v (pcBoot L) - v (reg L 10)) else v i

def commit {p : ℕ} (L : Layout p) (v : Vec p) : Vec p := fun i =>
  if i = pcBoot L then v i - v (work L)
  else if i = pcLength L then v i + v (work L)
  else if i = reg L 10 then v i - v (reg L 12) + v (reg L 13)
  else if i = reg L 9 then v i + v (reg L 12) - v (reg L 13)
  else if i = reg L 11 then v (reg L 14)
  else if i = reg L 12 ∨ i = reg L 13 ∨ i = reg L 14 ∨ i = work L then 0
  else v i

theorem clock12_eval {p : ℕ} (L : Layout p) (v : Vec p) : Groups.eval (clock12Group L) v = clock12 L v := by
  funext i
  change dot ((clock12Group L).A i) v + dot ((clock12Group L).D i)
    (fun j => relu (dot ((clock12Group L).C j) v)) = _
  have hne : reg L 12 ≠ reg L 13 := by norm_num [reg, slot, EosRead.slot, Fin.coe_ofNat_eq_mod]
  by_cases h12 : i = reg L 12 <;> by_cases h13 : i = reg L 13 <;>
    simp_all [clock12Group, clock12]

theorem clockV_eval {p : ℕ} (L : Layout p) (v : Vec p) : Groups.eval (clockVGroup L) v = clockV L v := by
  funext i
  change dot ((clockVGroup L).A i) v + dot ((clockVGroup L).D i)
    (fun j => relu (dot ((clockVGroup L).C j) v)) = _
  by_cases hi : i = reg L 14 <;> simp [clockVGroup, clockV, hi]

theorem ordinary_eval {p : ℕ} (L : Layout p) (v : Vec p) : Groups.eval (ordinaryGroup L) v = ordinary L v := by
  funext i
  change dot ((ordinaryGroup L).A i) v + dot ((ordinaryGroup L).D i)
    (fun j => relu (dot ((ordinaryGroup L).C j) v)) = _
  by_cases hi : i = work L <;> simp [ordinaryGroup, ordinary, hi]

theorem commit_eval {p : ℕ} (L : Layout p) (v : Vec p) : Groups.eval (commitGroup L) v = commit L v := by
  have hz : qmul (0 : Matrix (Fin p) (Fin 2) ℚ) (fun j => relu (qmul (0 : Matrix (Fin 2) (Fin p) ℚ) v j)) = 0 := by
    funext i
    simp [qmul]
  change qmul (commitMatrix L) v + qmul (0 : Matrix (Fin p) (Fin 2) ℚ)
    (fun j => relu (qmul (0 : Matrix (Fin 2) (Fin p) ℚ) v j)) = _
  rw [hz, add_zero]
  funext i
  change dot (commitMatrix L i) v = _
  unfold commitMatrix commit
  split_ifs <;> simp

theorem run_eval {p : ℕ} (L : Layout p) (v : Vec p) :
    Groups.run (groups L) v = commit L (ordinary L (clockV L (clock12 L v))) := by
  simp only [groups, Groups.run, clock12_eval, clockV_eval, ordinary_eval, commit_eval]

theorem ordinary_keeps {p : ℕ} (L : Layout p) (v : Vec p) (i : Fin p) (hi : i ≠ work L) :
    ordinary L v i = v i := by simp [ordinary, hi]

theorem wait_suppresses {p : ℕ} (L : Layout p) (v : Vec p)
    (hv : v (pcBoot L) ≤ v (reg L 10)) : ordinary L v (work L) = 0 := by
  simp [ordinary, relu_of_nonpos (sub_nonpos.mpr hv)]

def writes {p : ℕ} (L : Layout p) : Finset (Fin p) :=
  {pcBoot L, pcLength L, reg L 9, reg L 10, reg L 11, reg L 12, reg L 13, reg L 14, work L}

theorem run_keeps {p : ℕ} (L : Layout p) (v : Vec p) (i : Fin p) (hi : i ∉ writes L) :
    Groups.run (groups L) v i = v i := by
  rw [run_eval]
  simp only [writes, Finset.mem_insert, Finset.mem_singleton, not_or] at hi
  simp_all [commit, ordinary, clockV, clock12]

theorem front_unwritten {p : ℕ} (L : Layout p) (i : Fin p) (hi : i.val ≤ 7) : i ∉ writes L := by
  have hb := boot_high L
  have hl := length_high L
  have hw := work_high L
  simp only [writes, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff,
    reg, slot, EosRead.slot, Fin.coe_ofNat_eq_mod]
  norm_num
  omega

theorem run_ready {p : ℕ} (L : Layout p) (v : Vec p) (hv : Ready L.base v) :
    Ready L.base (Groups.run (groups L) v) := by
  refine ⟨?_, ?_⟩
  · intro i hi
    rw [run_keeps L v i (front_unwritten L i (by omega))]
    exact hv.1 i hi
  · rw [run_keeps L v (slot L.base 6) (front_unwritten L _ (by norm_num [slot, EosRead.slot, Fin.coe_ofNat_eq_mod])),
        run_keeps L v (slot L.base 0) (front_unwritten L _ (by norm_num [slot, EosRead.slot]))]
    exact hv.2

theorem high_ne_reg {p : ℕ} (L : Layout p) (i : Fin p) (hi : 17 ≤ i.val) (j : Fin 17) : i ≠ reg L j := by
  have hj := reg_low L j
  intro he
  have hv := congrArg Fin.val he
  omega

def profile {p : ℕ} (L : Layout p) (c : ℚ) (f : ℝ) (started : Bool) : Vec p :=
  BosRead.unit (reg L 0) + BosRead.unit (reg L 6) + f • BosRead.unit (reg L 7) +
    BosRead.unit (if started then pcLength L else pcBoot L) + (c : ℝ) • BosRead.unit (constant L.base)

theorem profile_boot_state {p : ℕ} (L : Layout p) (c : ℚ) (f : ℝ) :
    profile L c f false = InitProtocol.bootState L.base c f := rfl

theorem profile_front {p : ℕ} (L : Layout p) (c : ℚ) (f : ℝ) (b : Bool) (j : Fin 17) :
    profile L c f b (reg L j) = if j = 0 then 1 else if j = 6 then 1 else if j = 7 then f else 0 := by
  have hb : reg L j ≠ pcBoot L := (high_ne_reg L _ (by have := boot_high L; omega) j).symm
  have hl : reg L j ≠ pcLength L := (high_ne_reg L _ (by have := length_high L; omega) j).symm
  have hd : reg L j ≠ constant L.base := (high_ne_reg L _ (by have := constant_large L.base; omega) j).symm
  cases b <;> simp only [profile, Bool.false_eq_true, ite_false, ite_true, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, BosRead.unit, if_neg hb, if_neg hl, if_neg hd, mul_zero, add_zero] <;>
    simp only [reg, slot, EosRead.slot, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;>
    norm_num <;> split_ifs <;> simp_all

theorem profile_work {p : ℕ} (L : Layout p) (c : ℚ) (f : ℝ) (b : Bool) : profile L c f b (work L) = 0 := by
  have hw : 17 ≤ (work L).val := by have := work_high L; omega
  have hb := (controls_distinct L).2.1.symm
  have hl := (controls_distinct L).2.2.symm
  have hd : work L ≠ constant L.base := by
    have hh := NoPELayout.firstWork_after_data L
    intro h
    have he := congrArg Fin.val h
    change (NoPELayout.firstWork L).val = _ at he
    omega
  cases b <;> simp [profile, BosRead.unit, high_ne_reg L _ hw, hb, hl, hd]

theorem profile_boot {p : ℕ} (L : Layout p) (c : ℚ) (f : ℝ) (b : Bool) :
    profile L c f b (pcBoot L) = if b then 0 else 1 := by
  have hb : 17 ≤ (pcBoot L).val := by have := boot_high L; omega
  have hd : pcBoot L ≠ constant L.base := boot_ne_constant L.base
  cases b <;> simp [profile, BosRead.unit, high_ne_reg L _ hb, (controls_distinct L).1, hd]

theorem clock12_profile {p : ℕ} (L : Layout p) (c : ℚ) (f : ℝ) (b : Bool) :
    clock12 L (profile L c f b) = profile L c f b := by
  funext i
  by_cases h12 : i = reg L 12 <;> by_cases h13 : i = reg L 13 <;>
    simp [clock12, h12, h13, profile_front, relu]

theorem clockV_profile {p : ℕ} (L : Layout p) (c : ℚ) (f : ℝ) (b : Bool) :
    clockV L (profile L c f b) = profile L c f b := by
  funext i
  by_cases hi : i = reg L 14 <;> simp [clockV, hi, profile_front, relu]

theorem ordinary_profile {p : ℕ} (L : Layout p) (c : ℚ) (f : ℝ) (b : Bool) :
    ordinary L (profile L c f b) = profile L c f b + (if b then (0 : ℝ) else 1) • BosRead.unit (work L) := by
  funext i
  by_cases hi : i = work L <;> cases b <;>
    simp [ordinary, hi, profile_boot, profile_front, profile_work, BosRead.unit, relu]

theorem commit_linear {p : ℕ} (L : Layout p) (v : Vec p) : qmul (commitMatrix L) v = commit L v := by
  have h : Groups.eval (commitGroup L) v = qmul (commitMatrix L) v := by
    funext i
    simp [Groups.eval, source, commitGroup, qmul]
  exact h.symm.trans (commit_eval L v)

theorem commit_add {p : ℕ} (L : Layout p) (v w : Vec p) : commit L (v + w) = commit L v + commit L w := by
  rw [← commit_linear, qmul_add, commit_linear, commit_linear]

theorem commit_smul {p : ℕ} (L : Layout p) (a : ℝ) (v : Vec p) : commit L (a • v) = a • commit L v := by
  rw [← commit_linear, qmul_smul, commit_linear]

theorem commit_profile {p : ℕ} (L : Layout p) (c : ℚ) (f : ℝ) (b : Bool) :
    commit L (profile L c f b) = profile L c f b := by
  funext i
  simp only [commit, profile_work, sub_zero, add_zero]
  split_ifs with hb hl hI hC ht hz
  · rfl
  · rfl
  · simp [profile_front]
  · simp [profile_front]
  · simp [ht, profile_front]
  · rcases hz with h | h | h | h <;> subst i <;> simp [profile_front, profile_work]
  · rfl

theorem commit_work {p : ℕ} (L : Layout p) :
    commit L (BosRead.unit (work L)) = -BosRead.unit (pcBoot L) + BosRead.unit (pcLength L) := by
  have hd := controls_distinct L
  have hw : 17 ≤ (work L).val := by have := work_high L; omega
  have hlow (j : Fin 17) : reg L j ≠ work L := (high_ne_reg L _ hw j).symm
  funext i
  by_cases hi : i = work L
  · subst i
    simp [commit, BosRead.unit, high_ne_reg L _ hw, hd.2.1.symm, hd.2.2.symm]
  · by_cases hb : i = pcBoot L <;> by_cases hl : i = pcLength L <;>
      simp_all [commit, BosRead.unit]

/-- BOOT is consumed at the final commit. LENGTH remains an interface stop:
this fragment does not implement or assume the length algorithm. -/
theorem run_profile {p : ℕ} (L : Layout p) (c : ℚ) (f : ℝ) (b : Bool) :
    Groups.run (groups L) (profile L c f b) = profile L c f true := by
  rw [run_eval, clock12_profile, clockV_profile, ordinary_profile, commit_add, commit_smul, commit_profile, commit_work]
  cases b with
  | false => funext i; simp [profile]; ring
  | true => simp

end Coconut.BootTransition
