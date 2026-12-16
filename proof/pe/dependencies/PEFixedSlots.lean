import PETargetEOS

/-! A.7 and B.1: an input-independent allocation of the PE model's half
coordinates. Each region is bounded by the chosen square half-width. -/
namespace CoconutDecember.PEFixedSlots

open PECleanup PEEOSPhase PETargetCommit

/-- Five head/read slots, six fixed target slots, followed by the
control, detector and selector regions. Commit features are internal
FFN coordinates and require no extra stored slots. -/
def radical (q m s : ℕ) : ℕ := 11+q+2*(m+1)+s

def width (q m s : ℕ) : ℕ := radical q m s ^ 2

theorem radical_pos (q m s : ℕ) : 0 < radical q m s := by
  unfold radical
  omega

theorem radical_le_width (q m s : ℕ) : radical q m s ≤ width q m s := by
  simpa [width, pow_two] using Nat.le_mul_self (radical q m s)

theorem width_five (q m s : ℕ) : 5 ≤ width q m s := by
  have h := radical_le_width q m s
  unfold radical at h
  omega

/-- Translate a finite interval while keeping its bounded index and
injectivity evidence. -/
private def slotInterval (base count cap : ℕ) (h : base+count ≤ cap) :
    Fin count ↪ Fin cap where
  toFun j := ⟨base + j.val, by have := j.isLt; omega⟩
  inj' := by
    intro i j e
    apply Fin.ext
    have hVal : base + i.val = base + j.val := congrArg Fin.val e
    omega

def phaseSlot (q m s : ℕ) : Fin 6 ↪ Fin (width q m s) :=
  slotInterval 5 6 _ (by have := radical_le_width q m s; unfold radical at this; omega)

def controlSlot (q m s : ℕ) : Fin q ↪ Fin (width q m s) :=
  slotInterval 11 q _ (by have := radical_le_width q m s; unfold radical at this; omega)

def detectorSlot (q m s : ℕ) : (Fin 2 × Fin (m+1)) ↪ Fin (width q m s) :=
  finProdFinEquiv.toEmbedding.trans <| slotInterval (11+q) (2*(m+1)) _
    (by have := radical_le_width q m s; unfold radical at this; omega)

def selectorSlot (q m s : ℕ) : Fin s ↪ Fin (width q m s) :=
  slotInterval (11+q+2*(m+1)) s _ (radical_le_width q m s)

@[simp] theorem phaseSlot_val (q m s : ℕ) (j : Fin 6) :
    (phaseSlot q m s j).val = 5+j.val := rfl

@[simp] theorem controlSlot_val (q m s : ℕ) (j : Fin q) :
    (controlSlot q m s j).val = 11+j.val := rfl

@[simp] theorem detectorSlot_val (q m s : ℕ) (j : Fin 2 × Fin (m+1)) :
    (detectorSlot q m s j).val = 11+q+(finProdFinEquiv j).val := rfl

@[simp] theorem selectorSlot_val (q m s : ℕ) (j : Fin s) :
    (selectorSlot q m s j).val = 11+q+2*(m+1)+j.val := rfl

def layout (q m s : ℕ) (accepting : Finset (Fin q)) : Layout (width q m s) where
  carrier := phaseSlot q m s 0
  leftStack := phaseSlot q m s 1
  rightStack := phaseSlot q m s 2
  accept := phaseSlot q m s 3
  run := phaseSlot q m s 5
  controls := Finset.univ.map (controlSlot q m s)
  accepting := accepting.map (controlSlot q m s)
  accepting_sub := Finset.map_subset_map.mpr (Finset.subset_univ _)

def initSlot (q m s : ℕ) : Fin (width q m s) := phaseSlot q m s 4

theorem control_mem_iff (q m s : ℕ) (accepting : Finset (Fin q)) (i : Fin (width q m s)) :
    i ∈ (layout q m s accepting).controls ↔ ∃ j, controlSlot q m s j = i := by
  change i ∈ Finset.univ.map (controlSlot q m s) ↔ _
  rw [Finset.mem_map]
  simp

theorem controlSlot_mem (q m s : ℕ) (accepting : Finset (Fin q)) (i : Fin q) :
    controlSlot q m s i ∈ (layout q m s accepting).controls :=
  Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩

@[simp] theorem controlSlot_accepting_iff (q m s : ℕ) (accepting : Finset (Fin q)) (i : Fin q) :
    controlSlot q m s i ∈ (layout q m s accepting).accepting ↔ i ∈ accepting := by
  constructor
  · intro hi
    obtain ⟨j, hj, hji⟩ := Finset.mem_map.mp hi
    exact (controlSlot q m s).injective hji ▸ hj
  · exact fun hi => Finset.mem_map.mpr ⟨i, hi, rfl⟩

/-- Decode the control number. Only active control slots admit this conversion. -/
def controlIndex {q m s : ℕ} {accepting : Finset (Fin q)}
    (i : {i // i ∈ (layout q m s accepting).controls}) : Fin q where
  val := i.val.val-11
  isLt := by
    obtain ⟨j, _, hj⟩ := Finset.mem_map.mp i.property
    rw [← hj, controlSlot_val]
    simpa only [Nat.add_sub_cancel_left] using j.isLt

@[simp] theorem controlSlot_controlIndex {q m s : ℕ} {accepting : Finset (Fin q)}
    (i : {i // i ∈ (layout q m s accepting).controls}) :
    controlSlot q m s (controlIndex i) = i.val := by
  obtain ⟨j, _, hj⟩ := Finset.mem_map.mp i.property
  apply Fin.ext
  have h := congrArg Fin.val hj
  simp only [controlSlot_val] at h ⊢
  change 11 + (i.val.val-11) = i.val.val
  omega

@[simp] theorem controlIndex_controlSlot (q m s : ℕ) (accepting : Finset (Fin q)) (i : Fin q) :
    controlIndex ⟨controlSlot q m s i, controlSlot_mem q m s accepting i⟩ = i :=
  (controlSlot q m s).injective (controlSlot_controlIndex _)

theorem fixedSlots_eq (q m s : ℕ) (accepting : Finset (Fin q)) :
    fixedSlots (layout q m s accepting) (initSlot q m s) = phaseSlot q m s := by
  funext i
  fin_cases i <;> rfl

theorem phaseLayout (q m s : ℕ) (accepting : Finset (Fin q)) :
    PhaseLayout (layout q m s accepting) (initSlot q m s) := by
  constructor
  · rw [fixedSlots_eq]
    exact (phaseSlot q m s).injective
  · intro j hj i he
    obtain ⟨k, _, hk⟩ := Finset.mem_map.mp hj
    rw [fixedSlots_eq, ← hk] at he
    have h := congrArg Fin.val he
    simp only [controlSlot_val, phaseSlot_val] at h
    have := i.isLt
    omega

/-- All target fields lie after the head read registers. -/
theorem reserved (q m s : ℕ) (accepting : Finset (Fin q)) (j : Fin (width q m s))
    (h : kept (layout q m s accepting) j ∨ j = (layout q m s accepting).accept ∨
      j ∈ (layout q m s accepting).controls ∨ j = (layout q m s accepting).run) :
    5 ≤ j.val := by
  rcases h with hk | ha | hc | hr
  · rcases hk with hH | hL | hR <;> subst j <;> norm_num [layout, phaseSlot_val]
  · subst j
    norm_num [layout, phaseSlot_val]
  · obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hc
    simp only [controlSlot_val]
    omega
  · subst j
    norm_num [layout, phaseSlot_val]

theorem initSlot_reserved (q m s : ℕ) : 5 ≤ (initSlot q m s).val := by
  norm_num [initSlot, phaseSlot_val]

def detectorSlots (q m s : ℕ) (accepting : Finset (Fin q)) :
    PETargetDetect.DetectorSlots (width q m s) m where
  carrier := (layout q m s accepting).carrier
  stack := ![(layout q m s accepting).leftStack, (layout q m s accepting).rightStack]
  out := detectorSlot q m s
  injective := (detectorSlot q m s).injective

private theorem persistent_before_detector (q m s : ℕ) (accepting : Finset (Fin q))
    (j : Fin (width q m s))
    (h : persistent (layout q m s accepting) j ∨ j = (layout q m s accepting).run) :
    j.val < 11+q := by
  rcases h with (hk | ha | hc) | hr
  · rcases hk with hH | hL | hR <;> subst j <;> simp [layout, phaseSlot_val] <;> omega
  · subst j
    simp [layout, phaseSlot_val]
    omega
  · obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hc
    simpa only [controlSlot_val, Nat.add_lt_add_iff_left] using i.isLt
  · subst j
    simp [layout, phaseSlot_val]
    omega

theorem detFrame (q m s : ℕ) (accepting : Finset (Fin q)) (j : Fin (width q m s))
    (h : persistent (layout q m s accepting) j ∨ j = (layout q m s accepting).run) :
    j ∉ PETargetDetect.outputSlots (detectorSlots q m s accepting) := by
  intro hj
  have hb := persistent_before_detector q m s accepting j h
  obtain ⟨k, _, he⟩ := Finset.mem_image.mp hj
  have he' : (detectorSlot q m s k).val = j.val := congrArg Fin.val he
  simp only [detectorSlot_val] at he'
  omega

theorem selFrame (q m s : ℕ) (accepting : Finset (Fin q)) (j : Fin (width q m s))
    (h : persistent (layout q m s accepting) j) (i : Fin s) :
    j ≠ selectorSlot q m s i := by
  intro he
  have hb := persistent_before_detector q m s accepting j (Or.inl h)
  have he' := congrArg Fin.val he
  simp only [selectorSlot_val] at he'
  omega

theorem detector_ne_selector (q m s : ℕ) (i : Fin 2 × Fin (m+1)) (j : Fin s) :
    detectorSlot q m s i ≠ selectorSlot q m s j := by
  intro h
  have hv := congrArg Fin.val h
  simp only [detectorSlot_val, selectorSlot_val] at hv
  have hb := (finProdFinEquiv i).isLt
  omega

#print axioms radical_pos
#print axioms radical_le_width
#print axioms width_five
#print axioms control_mem_iff
#print axioms controlSlot_mem
#print axioms controlSlot_accepting_iff
#print axioms controlSlot_controlIndex
#print axioms controlIndex_controlSlot
#print axioms fixedSlots_eq
#print axioms phaseLayout
#print axioms reserved
#print axioms initSlot_reserved
#print axioms detFrame
#print axioms selFrame
#print axioms detector_ne_selector

end CoconutDecember.PEFixedSlots
