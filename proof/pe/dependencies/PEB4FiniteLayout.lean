import PEFixedSlots
import PERunInductionStep
import Mathlib.Data.Nat.Sqrt

/-! B.5: retain the established PE slot numbers in the least square half-width. -/
namespace CoconutDecember.PEB4FiniteLayout

open PECleanup PEEOSPhase PETargetCommit PERunInductionStep

abbrev slotCount (q m s : ℕ) : ℕ := PEFixedSlots.radical q m s

def root (q m s : ℕ) : ℕ := (slotCount q m s - 1).sqrt + 1
def width (q m s : ℕ) : ℕ := root q m s ^ 2

theorem slots_le_width (q m s : ℕ) : slotCount q m s ≤ width q m s := by
  have hp : 0 < slotCount q m s := PEFixedSlots.radical_pos q m s
  have h := Nat.lt_succ_sqrt' (slotCount q m s - 1)
  change slotCount q m s - 1 < width q m s at h
  omega

theorem width_minimal (q m s k : ℕ) (h : slotCount q m s ≤ k^2) :
    width q m s ≤ k^2 := by
  have hp : 0 < slotCount q m s := PEFixedSlots.radical_pos q m s
  have hk : slotCount q m s - 1 < k^2 := by omega
  exact Nat.pow_le_pow_left (by
    simpa [root, Nat.succ_le_iff] using Nat.sqrt_lt'.mpr hk) 2

theorem width_le_four_slots (q m s : ℕ) : width q m s ≤ 4 * slotCount q m s := by
  let a := (slotCount q m s - 1).sqrt
  have h : a^2 ≤ slotCount q m s - 1 := Nat.sqrt_le' _
  have hp : 0 < slotCount q m s := PEFixedSlots.radical_pos q m s
  have ha : a^2 + 1 ≤ slotCount q m s := by omega
  have hmul : a ≤ a^2 := by simp [pow_two, Nat.le_mul_self]
  change (a+1)^2 ≤ 4 * slotCount q m s
  nlinarith only [ha, hmul, Nat.zero_le a]

/-- For the complete branch table in B.5, the half-width is linear in its row count. -/
theorem width_le_branchCount (q m : ℕ) (hq : 0 < q) :
    width q m (q * (m+1)^2) ≤ 60 * (q * (m+1)^2) := by
  have hd : 0 < m+1 := by omega
  have hsq : m+1 ≤ (m+1)^2 := by
    simp [pow_two]
  have hmq : m+1 ≤ q * (m+1)^2 :=
    hsq.trans (Nat.le_mul_of_pos_left _ hq)
  have hqq : q ≤ q * (m+1)^2 := Nat.le_mul_of_pos_right _ (pow_pos hd _)
  have hs := width_le_four_slots q m (q * (m+1)^2)
  simp only [slotCount, PEFixedSlots.radical] at hs
  omega

theorem width_five (q m s : ℕ) : 5 ≤ width q m s := by
  have h := slots_le_width q m s
  simp only [slotCount, PEFixedSlots.radical] at h
  omega

private def resize {α : Type*} {old p : ℕ} (f : α ↪ Fin old)
    (fits : ∀ x, (f x).val < p) : α ↪ Fin p where
  toFun x := ⟨(f x).val, fits x⟩
  inj' x y h := by
    apply f.injective
    exact Fin.ext (congrArg (fun j : Fin p => j.val) h)

private theorem resize_val {α : Type*} {old p : ℕ} (f : α ↪ Fin old)
    (fits : ∀ x, (f x).val < p) (x : α) :
    (resize f fits x).val = (f x).val := rfl

def phaseSlot (q m s : ℕ) : Fin 6 ↪ Fin (width q m s) :=
  resize (PEFixedSlots.phaseSlot q m s) (fun i => by
    rw [PEFixedSlots.phaseSlot_val]
    have h := slots_le_width q m s
    have hi := i.isLt
    simp only [slotCount, PEFixedSlots.radical] at h
    omega)

private def controlIndex (q m s : ℕ) : Fin q ↪ Fin (width q m s) :=
  resize (PEFixedSlots.controlSlot q m s) (fun i => by
    rw [PEFixedSlots.controlSlot_val]
    have h := slots_le_width q m s
    have hi := i.isLt
    simp only [slotCount, PEFixedSlots.radical] at h
    omega)

def detectorSlot (q m s : ℕ) : (Fin 2 × Fin (m+1)) ↪ Fin (width q m s) :=
  resize (PEFixedSlots.detectorSlot q m s) (fun i => by
    rw [PEFixedSlots.detectorSlot_val]
    have h := slots_le_width q m s
    have hi := (finProdFinEquiv i).isLt
    simp only [slotCount, PEFixedSlots.radical] at h
    omega)

def selectorSlot (q m s : ℕ) : Fin s ↪ Fin (width q m s) :=
  resize (PEFixedSlots.selectorSlot q m s) (fun i => by
    rw [PEFixedSlots.selectorSlot_val]
    have h := slots_le_width q m s
    have hi := i.isLt
    simp only [slotCount, PEFixedSlots.radical] at h
    omega)

variable {Q : Type*} {q m s : ℕ}

def control (e : Q ≃ Fin q) (m s : ℕ) : Q ↪ Fin (width q m s) :=
  e.toEmbedding.trans (controlIndex q m s)

theorem control_val (e : Q ≃ Fin q) (m s : ℕ) (x : Q) :
    (control e m s x).val = 11 + (e x).val := by
  simp [control, controlIndex, resize_val]

theorem phase_val (i : Fin 6) :
    (phaseSlot q m s i).val = 5+i.val := by simp [phaseSlot, resize_val]

theorem detector_val (i : Fin 2 × Fin (m+1)) :
    (detectorSlot q m s i).val = 11+q+(finProdFinEquiv i).val := by
  simp [detectorSlot, resize_val]

theorem selector_val (i : Fin s) :
    (selectorSlot q m s i).val = 11+q+2*(m+1)+i.val := by
  simp [selectorSlot, resize_val]

def layout (e : Q ≃ Fin q) (m s : ℕ) (accepting : Finset Q) : Layout (width q m s) where
  carrier := phaseSlot q m s 0
  leftStack := phaseSlot q m s 1
  rightStack := phaseSlot q m s 2
  accept := phaseSlot q m s 3
  run := phaseSlot q m s 5
  controls := Finset.univ.map (controlIndex q m s)
  accepting := accepting.map (control e m s)
  accepting_sub := by
    intro j hj
    obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp hj
    exact Finset.mem_map.mpr ⟨e x, Finset.mem_univ _, rfl⟩

def initSlot (q m s : ℕ) : Fin (width q m s) := phaseSlot q m s 4

theorem control_mem_iff (e : Q ≃ Fin q) (accepting : Finset Q) (j : Fin (width q m s)) :
    j ∈ (layout e m s accepting).controls ↔ ∃ x, control e m s x = j := by
  constructor
  · intro h
    obtain ⟨i, _, hi⟩ := Finset.mem_map.mp h
    exact ⟨e.symm i, by simpa [control] using hi⟩
  · rintro ⟨x, rfl⟩
    exact Finset.mem_map.mpr ⟨e x, Finset.mem_univ _, rfl⟩

@[simp] theorem control_accepting_iff (e : Q ≃ Fin q) (accepting : Finset Q) (x : Q) :
    control e m s x ∈ (layout e m s accepting).accepting ↔ x ∈ accepting := by
  change control e m s x ∈ accepting.map (control e m s) ↔ x ∈ accepting
  simp

private theorem fixedSlots_eq (e : Q ≃ Fin q) (accepting : Finset Q) :
    fixedSlots (layout e m s accepting) (initSlot q m s) = phaseSlot q m s := by
  funext i
  fin_cases i <;> rfl

theorem phaseLayout (e : Q ≃ Fin q) (accepting : Finset Q) :
    PhaseLayout (layout e m s accepting) (initSlot q m s) := by
  constructor
  · rw [fixedSlots_eq]
    exact (phaseSlot q m s).injective
  · intro j hj i he
    obtain ⟨x, rfl⟩ := (control_mem_iff e accepting j).mp hj
    rw [fixedSlots_eq] at he
    have h := congrArg Fin.val he
    simp only [control_val, phase_val] at h
    have hi := i.isLt
    omega

theorem initialControl (e : Q ≃ Fin q) (accepting : Finset Q) (start : Q) :
    control e m s start ∈ (layout e m s accepting).controls ∧
    control e m s start ≠ initSlot q m s ∧
    (control e m s start ∈ (layout e m s accepting).accepting ↔ start ∈ accepting) := by
  have hc := (control_mem_iff e accepting (control e m s start)).mpr ⟨start, rfl⟩
  exact ⟨hc, (phaseLayout e accepting).controlSeparate _ hc 4,
    control_accepting_iff e accepting start⟩

theorem initSlot_reserved : 5 ≤ (initSlot q m s).val := by
  simp [initSlot, phase_val]

private theorem targetSlot_bounds (e : Q ≃ Fin q) (accepting : Finset Q)
    (j : Fin (width q m s))
    (h : persistent (layout e m s accepting) j ∨ j = (layout e m s accepting).run) :
    5 ≤ j.val ∧ j.val < 11+q := by
  rcases h with (hk | ha | hc) | hr
  · rcases hk with hH | hL | hR <;> subst j <;> simp [layout, phase_val] <;> omega
  · subst j
    simp [layout, phase_val]
    omega
  · obtain ⟨x, rfl⟩ := (control_mem_iff e accepting j).mp hc
    have hx := (e x).isLt
    rw [control_val]
    omega
  · subst j
    simp [layout, phase_val]
    omega

theorem reserved (e : Q ≃ Fin q) (accepting : Finset Q) (j : Fin (width q m s))
    (h : kept (layout e m s accepting) j ∨ j = (layout e m s accepting).accept ∨
      j ∈ (layout e m s accepting).controls ∨ j = (layout e m s accepting).run) :
    5 ≤ j.val := by
  exact (targetSlot_bounds e accepting j (by
    simpa only [persistent, or_assoc] using h)).1

theorem detector_ne_selector (i : Fin 2 × Fin (m+1)) (j : Fin s) :
    detectorSlot q m s i ≠ selectorSlot q m s j := by
  intro he
  have h := congrArg Fin.val he
  simp only [detector_val, selector_val] at h
  have hi := (finProdFinEquiv i).isLt
  omega

/-- Logical rule data. The compact layout supplies every physical coordinate. -/
structure Rule (Q : Type*) (m : ℕ) where
  oldControl : Q
  nextControl : Q
  leftTop : Fin (m+1)
  rightTop : Fin (m+1)
  write : Fin (m+1)
  motion : Motion

def wiring (e : Q ≃ Fin q) (accepting : Finset Q) (blank : ℕ)
    (rules : Fin s → Rule Q m) : PETargetEOS.Wiring (layout e m s accepting) m s where
  detector := {
    carrier := (layout e m s accepting).carrier
    stack := ![(layout e m s accepting).leftStack, (layout e m s accepting).rightStack]
    out := detectorSlot q m s
    injective := (detectorSlot q m s).injective }
  selector := {
    out := selectorSlot q m s
    control := fun i => control e m s (rules i).oldControl
    leftTop := fun i => detectorSlot q m s (0, (rules i).leftTop)
    rightTop := fun i => detectorSlot q m s (1, (rules i).rightTop) }
  rules i := ⟨selectorSlot q m s i, control e m s (rules i).oldControl,
    control e m s (rules i).nextControl, (rules i).leftTop.val, (rules i).rightTop.val,
    (rules i).write.val, (rules i).motion⟩
  blank := blank
  leftDigit i := (rules i).leftTop
  rightDigit i := (rules i).rightTop
  carrier_eq := rfl
  left_eq := rfl
  right_eq := rfl
  control_mem i := (control_mem_iff e accepting _).mpr ⟨(rules i).oldControl, rfl⟩
  control_eq _ := rfl
  selected_eq _ := rfl
  leftTop_eq _ := rfl
  rightTop_eq _ := rfl
  ruleLeft_eq _ := rfl
  ruleRight_eq _ := rfl
  detFrame j hj := by
    intro addressed
    obtain ⟨i, _, hij⟩ := Finset.mem_image.mp addressed
    have hn := (targetSlot_bounds e accepting j hj).2
    have h := congrArg Fin.val hij
    change (detectorSlot q m s i).val = j.val at h
    rw [detector_val] at h
    omega
  selFrame j hj i := by
    intro hij
    have hn := (targetSlot_bounds e accepting j (Or.inl hj)).2
    have h := congrArg Fin.val hij
    change j.val = (selectorSlot q m s i).val at h
    rw [selector_val] at h
    omega

/-- Row constants and layer assignments supplied by the numerical construction. -/
structure RowParameters (p L : ℕ) where
  tokenScale : ℚ
  precision : ℕ
  C : ℕ → ℚ
  M : ℕ → Fin L → ℚ
  first : Fin L
  radius : ℕ → ℚ
  offset : ℕ → ℚ
  basePE : ℚ
  positionConstant : ℚ
  eps : ℚ
  gain : ℚ
  t0 : Fin p → ℚ
  rs : Fin p → ℚ
  detect : Fin L
  select : Fin L
  commit : Fin L
  last : Fin L

variable {L : ℕ} {e : Q ≃ Fin q} {accepting : Finset Q}

def rowModel (w : PETargetEOS.Wiring (layout e m s accepting) m s)
    (parameters : RowParameters (width q m s) L) : RowModel w (initSlot q m s) L where
  hp := width_five q m s
  plan := {
    hp := by have h := width_five q m s; omega
    r := root q m s
    m := parameters.tokenScale
    a := parameters.precision
    dmax := width q m s + width q m s
    C := parameters.C
    M := parameters.M
    first := parameters.first
    radius := parameters.radius
    offset := parameters.offset }
  basePE := parameters.basePE
  positionConstant := parameters.positionConstant
  eps := parameters.eps
  gain := parameters.gain
  t0 := parameters.t0
  rs := parameters.rs
  detect := parameters.detect
  select := parameters.select
  commit := parameters.commit
  last := parameters.last

theorem rowModel_valid (w : PETargetEOS.Wiring (layout e m s accepting) m s)
    (parameters : RowParameters (width q m s) L)
    (heps : 0 < parameters.eps) (hgain : 0 < parameters.gain)
    (hgainBound : (parameters.eps : ℝ)*(2+16*(1+(parameters.eps : ℝ))) ≤
      (parameters.gain : ℝ)^2)
    (hbudget : ∀ i, 1 ≤ parameters.C i)
    (hlayer : ∀ i j, 1 ≤ parameters.M i j)
    (hradius : ∀ i, 0 ≤ parameters.radius i) :
    (rowModel w parameters).Valid where
  phase := phaseLayout e accepting
  reserved := reserved e accepting
  radical := Nat.succ_pos _
  square := rfl
  dim := le_rfl
  epsilon := heps
  gain := hgain
  gainBound := hgainBound
  budget := hbudget
  layerBudget := hlayer
  radius := hradius

#guard slotCount 1 0 2 == 16 && width 1 0 2 == 16
#guard slotCount 1 0 3 == 17 && width 1 0 3 == 25
#guard (phaseSlot 1 0 0 0).val == 5 && (initSlot 1 0 0).val == 9
#guard (control (Equiv.refl (Fin 1)) 0 0 0).val == 11

example : control (Equiv.refl (Fin 1)) 0 0 0 ∈
    (layout (Equiv.refl (Fin 1)) 0 0 {0}).accepting := by
  simp

end CoconutDecember.PEB4FiniteLayout
