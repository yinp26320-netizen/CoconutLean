import Coconut.C7FixedTrialToRecords

/-!
# Deploying the C.7 length loader in a larger fixed NoPE layout

All indices in this file are zero based. Choose the regions and rational caller
rows before prefill. `from_empty_kv` runs on every layout satisfying `Fits`.
`from_empty_kv_square` chooses the layout after the regions and wiring have
been specified. `from_empty_kv_machine` also numbers the initial state first
and reserves disjoint work addresses for the target circuit.

The two runs share the input word, logical trajectory and tick indices.
Their widths, hidden scales and cache histories are tracked separately.
`Receipt` gives the actual observations up to and including the first write.
`write_as` and `project_at` transport subsequent caller proofs, up to their
stated input conditions. The caller acts on the embedded reference registers.
Additional target and control coordinates are allocated and initially clear.
Target execution, parameter calibration and rounding are outside this file.
-/

/-! ## Capacity and physical addresses -/

namespace Coconut.C7DeployedLayout
noncomputable section
open C7R9Network (width)

/-- Capacity for the reference circuit inside the final program. Extra
machine states and additional persistent coordinates are separate blocks. -/
structure Fits (d : ℕ) {p : ℕ} (L : NoPELayout.Layout p) : Prop where
  states : 1 ≤ L.base.states
  controls : 9 ≤ L.base.controls
  digital : 35 ≤ L.digitalCount
  shadow : 96 ≤ L.shadowCount
  scratch : width d ≤ 205 + NoPELayout.workCount L

/-- Zero-based addresses. The initial 24 slots and the first target state
are fixed. The loader, tapes, shadows, arithmetic and compiler coordinates
are moved by their offsets within their respective regions. -/
def address {p : ℕ} (L : NoPELayout.Layout p) (i : ℕ) : ℕ :=
  if i < 25 then i
  else if i < 34 then 24+L.base.states+(i-25)
  else if i < 69 then NoPELayout.digitalStart L+(i-34)
  else if i < 165 then NoPELayout.shadowStart L+(i-69)
  else if i < 205 then NoPELayout.analogStart L+(i-165)
  else NoPELayout.workStart L+(i-205)

variable {a b : ℕ}
open Classical in
def push (e : Fin a ↪ Fin b) (x : Vec a) : Vec b := fun j =>
  if h : ∃ i, e i=j then x (Classical.choose h) else 0

theorem push_image (e : Fin a ↪ Fin b) (x : Vec a) (i : Fin a) : push e x (e i) = x i := by
  have h : ∃ j, e j=e i := ⟨i,rfl⟩
  rw [push,dif_pos h,e.injective (Classical.choose_spec h)]

theorem push_off (e : Fin a ↪ Fin b) (x : Vec a) (j : Fin b) (h : ¬∃ i, e i=j) :
    push e x j=0 := dif_neg h

end
end Coconut.C7DeployedLayout

/-! ## Choosing a square half-width -/

namespace Coconut.C7DeployedLayout

/-- Dimensions chosen by the target and its fixed program before choosing the square width.
The optional reserve requests additional capacity in the compiler region. -/
structure Shape where
  states : ℕ
  controls : ℕ
  digital : ℕ
  shadow : ℕ
  analog : ℕ
  states_ge : 1 ≤ states
  controls_ge : 9 ≤ controls
  digital_ge : 35 ≤ digital
  shadow_ge : 96 ≤ shadow
  analog_ge : 40 ≤ analog
  reserve : ℕ := 0

/-- The first compiler coordinate is immediately after the five specified regions. -/
def Shape.workStart (s : Shape) : ℕ :=
  24 + s.states + s.controls + s.digital + s.shadow + s.analog

/-- The work bank must contain the relocated reference program and the requested
workspace. The layout also requires at least one actual work coordinate. -/
def requiredWidth (d : ℕ) (s : Shape) : ℕ :=
  s.workStart + max 1 (s.reserve + (C7R9Network.width d - 205))

def rootBound (d : ℕ) (s : Shape) : ℕ := Nat.sqrt (requiredWidth d s - 1) + 1

theorem rootBound_le_iff (d : ℕ) (s : Shape) (root : ℕ) :
    rootBound d s ≤ root ↔ requiredWidth d s ≤ root * root := by
  have pos : 0 < requiredWidth d s := by unfold requiredWidth; omega
  unfold rootBound
  rw [Nat.succ_le_iff,Nat.sqrt_lt]
  omega

private theorem workStart_lt (d : ℕ) (s : Shape) (root : ℕ) (hr : rootBound d s ≤ root) :
    s.workStart < root * root := by
  have h := (rootBound_le_iff d s root).mp hr
  unfold requiredWidth at h
  omega

/-- A concrete square reader with the prescribed regions and the supplied root. -/
def squareLayout (d : ℕ) (s : Shape) (root : ℕ) (hr : rootBound d s ≤ root) :
    NoPELayout.Layout (root * root) := by
  have h := workStart_lt d s root hr
  unfold Shape.workStart at h
  exact {
    base := {
      reader := {base := {room := by omega, root := root, square := rfl}, room := by omega}
      states := s.states
      controls := s.controls
      controls_ge := (by decide : 8 ≤ 9).trans s.controls_ge
      room := by omega
    }
    digitalCount := s.digital
    digital_ge := (by decide : 3 ≤ 35).trans s.digital_ge
    shadowCount := s.shadow
    analogCount := s.analog
    analog_ge := s.analog_ge
    room := h
  }

theorem square_shape (d : ℕ) (s : Shape) (root : ℕ) (hr : rootBound d s ≤ root) :
    let L := squareLayout d s root hr
    L.base.states = s.states ∧ L.base.controls = s.controls ∧ L.digitalCount = s.digital ∧
      L.shadowCount = s.shadow ∧ L.analogCount = s.analog ∧ L.base.reader.base.root = root ∧
      NoPELayout.workStart L = s.workStart := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem square_work (d : ℕ) (s : Shape) (root : ℕ) (hr : rootBound d s ≤ root) :
    let L := squareLayout d s root hr
    s.reserve + (C7R9Network.width d - 205) ≤ NoPELayout.workCount L ∧
      C7R9Network.width d ≤ 205 + NoPELayout.workCount L := by
  change s.reserve + (C7R9Network.width d - 205) ≤ root * root - s.workStart ∧
    C7R9Network.width d ≤ 205 + (root * root - s.workStart)
  have h := (rootBound_le_iff d s root).mp hr
  unfold requiredWidth at h
  omega

theorem square_fits (d : ℕ) (s : Shape) (root : ℕ) (hr : rootBound d s ≤ root) :
    Fits d (squareLayout d s root hr) :=
  ⟨s.states_ge,s.controls_ge,s.digital_ge,s.shadow_ge,(square_work d s root hr).2⟩

/-- Instantiate the shape with any positive number of target states. -/
def Shape.forStates (states : ℕ) (h : 1 ≤ states) : Shape where
  states := states
  controls := 9
  digital := 35
  shadow := 96
  analog := 40
  states_ge := h
  controls_ge := le_rfl
  digital_ge := le_rfl
  shadow_ge := le_rfl
  analog_ge := le_rfl

def Shape.forTarget (Q : Type*) [Fintype Q] [Nonempty Q] : Shape :=
  Shape.forStates (Fintype.card Q) Fintype.card_pos

theorem finite_target (Q : Type*) [Fintype Q] [Nonempty Q] (d root : ℕ)
    (hr : rootBound d (Shape.forTarget Q) ≤ root) :
    ∃ L : NoPELayout.Layout (root * root), Fits d L ∧
      L.base.states = Fintype.card Q ∧ Nonempty (Q ≃ Fin L.base.states) := by
  refine ⟨squareLayout d (Shape.forTarget Q) root hr,square_fits ..,rfl,?_⟩
  exact ⟨Fintype.equivFin Q⟩

end Coconut.C7DeployedLayout

/-! ## The coordinate embedding -/

namespace Coconut.C7DeployedLayout
open C7R9Network (width)
set_option maxRecDepth 4500

variable {d p : ℕ} {L : NoPELayout.Layout p}

private theorem address_mono (fit : Fits d L) : StrictMono (address L) := by
  intro x y h
  obtain ⟨hs,hc,hd,hw,_⟩ := fit
  have ha := L.analog_ge
  unfold address NoPELayout.workStart NoPELayout.analogStart NoPELayout.shadowStart
    NoPELayout.digitalStart Initialization.constant
  simp only
  split_ifs <;> omega

theorem address_lt (fit : Fits d L) (i : Fin (width d)) : address L i.val < p := by
  obtain ⟨hs,hc,hd,hw,space⟩ := fit
  have ha := L.analog_ge
  have room := L.room
  have hi := i.isLt
  unfold NoPELayout.workCount NoPELayout.workStart NoPELayout.analogStart NoPELayout.shadowStart
    NoPELayout.digitalStart at space
  unfold address NoPELayout.workStart NoPELayout.analogStart NoPELayout.shadowStart
    NoPELayout.digitalStart
  unfold Initialization.constant at *
  simp only at *
  split_ifs <;> omega

def move (fit : Fits d L) : Fin (width d) ↪ Fin p where
  toFun i := ⟨address L i.val,address_lt fit i⟩
  inj' _ _ h := Fin.ext ((address_mono fit).injective (congrArg Fin.val h))

theorem move_val (fit : Fits d L) (i : Fin (width d)) : (move fit i).val=address L i.val := rfl

theorem move_front (fit : Fits d L) (i : Fin (width d)) (h : i.val<25) :
    (move fit i).val=i.val := by rw [move_val,address,if_pos h]

theorem move_fixed (fit : Fits d L) (i : Fin 25) :
    (move fit (C7R9FullLayout.fixedSlot d i)).val=i.val := move_front fit _ i.isLt

theorem move_control (fit : Fits d L) (i : Fin 9) :
    (move fit (C7R9FullLayout.control d i)).val=24+L.base.states+i.val := by
  rw [move_val]
  change address L (25+i.val)=_
  unfold address
  have := i.isLt
  split_ifs <;> omega

theorem move_digital (fit : Fits d L) (j : Fin 35) :
    move fit (NoPELayout.digital (C7R9FullLayout.layout d) j) =
      NoPELayout.digital L (j.castLE fit.digital) := by
  apply Fin.ext
  rw [move_val]
  change address L (34+j.val)=NoPELayout.digitalStart L + j.val
  unfold address
  have := j.isLt
  split_ifs <;> omega

theorem move_shadow (fit : Fits d L) (j : Fin 96) :
    move fit (NoPELayout.shadow (C7R9FullLayout.layout d) j) =
      NoPELayout.shadow L (j.castLE fit.shadow) := by
  apply Fin.ext
  rw [move_val]
  change address L (69+j.val)=NoPELayout.shadowStart L + j.val
  unfold address
  have := j.isLt
  split_ifs <;> omega

theorem move_analog (fit : Fits d L) (j : Fin 40) :
    move fit (NoPELayout.analog (C7R9FullLayout.layout d) j) =
      NoPELayout.analog L (j.castLE L.analog_ge) := by
  apply Fin.ext
  rw [move_val]
  change address L (165+j.val)=NoPELayout.analogStart L + j.val
  unfold address
  have := j.isLt
  split_ifs <;> omega

theorem work_room (fit : Fits d L) :
    NoPELayout.workCount (C7R9FullLayout.layout d) ≤ NoPELayout.workCount L := by
  change width d - 205 ≤ NoPELayout.workCount L
  have := fit.scratch
  omega

theorem move_compiled (fit : Fits d L) (j : Fin (NoPELayout.workCount (C7R9FullLayout.layout d))) :
    move fit (NoPELayout.compiled (C7R9FullLayout.layout d) j) =
      NoPELayout.compiled L (j.castLE (work_room fit)) := by
  apply Fin.ext
  rw [move_val]
  change address L (205+j.val)=NoPELayout.workStart L + j.val
  unfold address
  split_ifs <;> omega

end Coconut.C7DeployedLayout

/-! ## Rational circuit compilation -/

namespace Coconut.C7DeployedLayout
noncomputable section

open FiniteCircuit
open Groups (Group)
open scoped BigOperators

variable {a b r : ℕ}

/-- Reindex a rational linear form by moving each coefficient to its
assigned physical input coordinate. -/
private def reindex (e : Fin a ↪ Fin b) (f : Fin a → ℚ) : Fin b → ℚ :=
  ∑ i, f i • basis (e i)

private theorem reindex_dot (e : Fin a ↪ Fin b) (f : Fin a → ℚ) (v : Vec b) :
    dot (reindex e f) v = dot f (v ∘ e) := by
  simp only [reindex,dot_sum,dot_smul,dot_basis]
  rfl

open Classical in
/-- Only the input/output coordinates are relocated; each ReLU retains
its original index. Unassigned physical coordinates have identity rows. -/
def compileGroup (e : Fin a ↪ Fin b) (g : Group a r) : Group b r where
  A j := if h : ∃ i,e i=j then reindex e (g.A h.choose) else basis j
  C j := reindex e (g.C j)
  D j := if h : ∃ i,e i=j then g.D h.choose else 0

/-- The embedded computation reads exclusively from its own input coordinates. -/
theorem compile_on (e : Fin a ↪ Fin b) (g : Group a r) (v : Vec b) (i : Fin a) :
    Groups.eval (compileGroup e g) v (e i) = Groups.eval g (v ∘ e) i := by
  have h : ∃ j,e j=e i := ⟨i,rfl⟩
  change dot ((compileGroup e g).A (e i)) v + dot ((compileGroup e g).D (e i))
    (fun j => relu (dot ((compileGroup e g).C j) v)) = dot (g.A i) (v ∘ e) +
      dot (g.D i) (fun j => relu (dot (g.C j) (v ∘ e)))
  simp only [compileGroup,dif_pos h,e.injective h.choose_spec,reindex_dot]

theorem compile_off (e : Fin a ↪ Fin b) (g : Group a r) (v : Vec b) (j : Fin b)
    (h : ¬∃ i,e i=j) : Groups.eval (compileGroup e g) v j = v j := by
  change dot ((compileGroup e g).A j) v + dot ((compileGroup e g).D j) _ = _
  simp [compileGroup,h]

theorem compile_eval (e : Fin a ↪ Fin b) (g : Group a r) (x : Vec a) :
    Groups.eval (compileGroup e g) (push e x) = push e (Groups.eval g x) := by
  have back : (push e x) ∘ e = x := funext (push_image e x)
  funext j
  by_cases h : ∃ i,e i=j
  · obtain ⟨i,rfl⟩ := h
    rw [compile_on,back,push_image]
  · rw [compile_off e g _ j h,push_off e x j h,push_off e _ j h]

def compile (e : Fin a ↪ Fin b) (gs : List (Group a r)) : List (Group b r) :=
  gs.map (compileGroup e)

theorem compile_run (e : Fin a ↪ Fin b) (gs : List (Group a r)) (x : Vec a) :
    Groups.run (compile e gs) (push e x) = push e (Groups.run gs x) := by
  induction gs generalizing x with
  | nil => rfl
  | cons g gs ih =>
    change Groups.run (compile e gs) (Groups.eval (compileGroup e g) (push e x)) = _
    rw [compile_eval,ih]
    rfl

theorem compile_length (e : Fin a ↪ Fin b) (gs : List (Group a r)) :
    (compile e gs).length = gs.length := by simp [compile]

end
end Coconut.C7DeployedLayout

/-! ## Boot and idle inputs -/

namespace Coconut.C7DeployedLayout
noncomputable section

variable {d p : ℕ} {L : NoPELayout.Layout p} (fit : Fits d L)
local notation "R" => C7R9Network.reader d

private theorem init_slot (i : Fin 17) :
    move fit (Initialization.slot (C7R9Network.reader d).base i) = Initialization.slot L.base i := by
  apply Fin.ext
  rw [move_val]
  change address L i.val = i.val
  exact if_pos (by have := i.isLt; omega)

private theorem init_boot : move fit (BootTransition.pcBoot R) = BootTransition.pcBoot L := by
  apply Fin.ext
  rw [move_val]
  change address L 25 = 24+L.base.states
  simp [address]

private theorem init_constant : move fit (Initialization.constant (C7R9Network.reader d).base) = Initialization.constant L.base := by
  apply Fin.ext
  rw [move_val]
  change address L 34 = NoPELayout.digitalStart L
  simp [address]

private theorem profile_image (i : Fin (C7R9Network.width d)) (c : ℚ) (z : ℝ) :
    BootTransition.profile L c z false (move fit i)=BootTransition.profile R c z false i := by
  simp only [BootTransition.profile,BootTransition.reg,Bool.false_eq_true,if_false,
    Pi.add_apply,Pi.smul_apply,smul_eq_mul,BosRead.unit]
  rw [←init_slot fit 0,←init_slot fit 6,←init_slot fit 7,←init_boot fit,←init_constant fit]
  simp only [EmbeddingLike.apply_eq_iff_eq]

theorem boot (c : ℚ) (z : ℝ) :
    BootTransition.profile L c z false = push (move fit) (BootTransition.profile R c z false) := by
  funext j
  by_cases present : ∃ i, move fit i=j
  · obtain ⟨i,rfl⟩ := present
    rw [push_image,profile_image fit i c z]
  · have away (i : Fin (C7R9Network.width d)) : j ≠ move fit i := fun h => present ⟨i,h.symm⟩
    rw [push_off _ _ j present]
    simp only [BootTransition.profile,BootTransition.reg,Bool.false_eq_true,if_false,
      Pi.add_apply,Pi.smul_apply,smul_eq_mul,BosRead.unit]
    rw [←init_slot fit 0,←init_slot fit 6,←init_slot fit 7,←init_boot fit,←init_constant fit]
    simp [away]

theorem idle (x : Vec (C7R9Network.width d)) (hr : Initialization.Ready (C7R9Network.reader d).base x)
    (hq : x (Initialization.slot (C7R9Network.reader d).base 9)=0) :
    Initialization.Ready L.base (push (move fit) x) ∧ push (move fit) x (Initialization.slot L.base 9)=0 := by
  have slot (i : Fin 17) : push (move fit) x (Initialization.slot L.base i) =
      x (Initialization.slot (C7R9Network.reader d).base i) := by
    rw [←init_slot fit i,push_image]
  refine ⟨⟨?_,(slot 6).trans (hr.2.trans (slot 0).symm)⟩,(slot 9).trans hq⟩
  intro j hj
  let i : Fin 17 := ⟨j.val, by omega⟩
  have hi : Initialization.slot L.base i=j := Fin.ext rfl
  rw [←hi,slot]
  exact hr.1 _ hj

end
end Coconut.C7DeployedLayout

/-! ## Positive scales and readback -/

namespace Coconut.C7DeployedLayout
noncomputable section

variable {a b : ℕ}

/-- Each implementation can normalize the same logical state at its own positive scale. -/
def SameFrame (e : Fin a ↪ Fin b) (x : Vec a) (old : Phys a) (actual : Phys b) : Prop :=
  (∃ α : ℝ, 0 < α ∧ old = α • pair x) ∧
  ∃ β : ℝ, 0 < β ∧ actual = β • pair (push e x)

private theorem push_smul (e : Fin a ↪ Fin b) (c : ℝ) (x : Vec a) :
    push e (c • x) = c • push e x := by
  funext j
  by_cases h : ∃ i, e i = j
  · obtain ⟨i,rfl⟩ := h
    simp only [Pi.smul_apply,push_image]
  · simp only [push_off e _ j h, Pi.smul_apply, smul_zero]

theorem SameFrame.rebase {e : Fin a ↪ Fin b} {x : Vec a} {old : Phys a} {actual : Phys b}
    (h : SameFrame e x old actual) (y : Vec a) (hy : ∃ z : ℝ, 0 < z ∧ old = z • pair y) :
    SameFrame e y old actual := by
  refine ⟨hy,?_⟩
  obtain ⟨⟨α,ha,oldx⟩,β,hb,newx⟩ := h
  obtain ⟨z,hz,oldy⟩ := hy
  have scaled : x = (z/α) • y := by
    funext i
    have eq := congrFun (oldx.symm.trans oldy) (.inl i)
    simp only [Pi.smul_apply, smul_eq_mul, pair_inl] at eq ⊢
    field_simp [ha.ne']
    linarith
  exact ⟨β*(z/α), mul_pos hb (div_pos hz ha), by rw [newx,scaled,push_smul,pair_smul,smul_smul]⟩

theorem SameFrame.read {e : Fin a ↪ Fin b} {x : Vec a} {old : Phys a} {actual : Phys b}
    (h : SameFrame e x old actual) (u : Fin a) (hu : x u = 1) :
    0 < old (.inl u) ∧ 0 < actual (.inl (e u)) ∧ ∀ i : Fin a,
      old (.inl i) / old (.inl u) = x i ∧
      old (.inr i) / old (.inl u) = -x i ∧
      actual (.inl (e i)) / actual (.inl (e u)) = x i ∧
      actual (.inr (e i)) / actual (.inl (e u)) = -x i := by
  obtain ⟨⟨α,ha,rfl⟩,β,hb,rfl⟩ := h
  simp only [Pi.smul_apply,smul_eq_mul,pair_inl,pair_inr,push_image,hu,mul_one]
  exact ⟨ha,hb,fun _ => ⟨mul_div_cancel_left₀ _ ha.ne',mul_div_cancel_left₀ _ ha.ne',
    mul_div_cancel_left₀ _ hb.ne',mul_div_cancel_left₀ _ hb.ne'⟩⟩

theorem SameFrame.off_image {e : Fin a ↪ Fin b} {x : Vec a} {old : Phys a} {actual : Phys b}
    (h : SameFrame e x old actual) (j : Fin b) (hj : ¬ ∃ i, e i = j) :
    actual (.inl j) = 0 ∧ actual (.inr j) = 0 := by
  obtain ⟨_,β,_,rfl⟩ := h
  simp only [Pi.smul_apply,smul_eq_mul,pair_inl,pair_inr,push_off e x j hj,neg_zero,mul_zero,and_self]

theorem unique_scale (x y : Vec a) (u : Fin a) (hx : x u = 1) (hy : y u = 1) (old : Phys a)
    (a1 : ∃ α : ℝ, 0 < α ∧ old = α • pair x) (a2 : ∃ β : ℝ, 0 < β ∧ old = β • pair y) : x=y := by
  obtain ⟨α,ha,eqx⟩ := a1
  obtain ⟨β,_,eqy⟩ := a2
  have same := eqx.symm.trans eqy
  have eq := congrFun same (.inl u)
  simp only [Pi.smul_apply,smul_eq_mul,pair_inl,hx,hy,mul_one] at eq
  subst β
  funext i
  exact mul_left_cancel₀ ha.ne' (congrFun same (.inl i))

end
end Coconut.C7DeployedLayout

/-! ## Ordinary entry in the full layout -/

namespace Coconut.C7DeployedLayout
noncomputable section

open C7R9ReadyLayout (ValidStack)
open C7R9FullLayout (frame)
set_option maxHeartbeats 700000

variable {d p : ℕ} {L : NoPELayout.Layout p}

def targetAt (L : NoPELayout.Layout p) (i : Fin L.base.states) : Fin p :=
  ⟨24+i.val, by have := L.base.room; omega⟩

def controlAt (L : NoPELayout.Layout p) (i : Fin L.base.controls) : Fin p :=
  ⟨24+L.base.states+i.val, by have := L.base.room; omega⟩

def entrySlot (L : NoPELayout.Layout p) (i : Fin 24) : Fin p :=
  ⟨i.val, by have := L.base.room; omega⟩

structure DeployedP (L : NoPELayout.Layout p) (x : Vec p) : Prop where
  ready : Initialization.Ready L.base x
  carrier : x (Initialization.slot L.base 0)=1
  target : ∀ i, x (targetAt L i)=0
  control : ∀ i, x (controlAt L i)=if i.val=8 then 1 else 0
  channels : ∀ i : Fin 16, x (entrySlot L ⟨8+i.val,by omega⟩)=0
  digitalStack : ∀ i, ValidStack (x (NoPELayout.digital L i))
  bounded : ∀ i, x i ∈ Set.Icc (0:ℝ) 1
  backup : ∀ i, x (NoPELayout.shadow L i)=0
  analog : ∀ i, x (NoPELayout.analog L i)=0
  work : ∀ i, x (NoPELayout.compiled L i)=0

private theorem frame_support (v : Vec 13) (k : Fin (C7R9Network.width d)) (nz : frame d v k≠0) :
    k.val ∈ C7R9ReadyLayout.liveAddresses := by
  have small : k.val ≤ 56 := le_of_not_gt (fun h => nz (C7R9FullLayout.above_clear d v k h))
  let j : Fin (C7R9FullLayout.narrow d) := ⟨k.val, by
    have := C7R9ReadyLayout.reader_room d
    unfold C7R9FullLayout.narrow; omega⟩
  have same : k = C7R9FullLayout.lift d j := Fin.ext rfl
  by_contra h
  apply nz
  rw [same,C7R9FullLayout.read]
  exact C7R9ReadyLayout.off d v j h

/-- A nonzero deployed coordinate can occur only at h,a,U, at the
selected control offset, or in the populated prefix of the digital bank. -/
theorem packet_support (fit : Fits d L) (v : Vec 13) (j : Fin p)
    (nz : push (move fit) (frame d v) j≠0) :
    j.val=0 ∨ j.val=6 ∨ j.val=7 ∨ j.val=24+L.base.states+8 ∨
      (NoPELayout.digitalStart L ≤ j.val ∧ j.val ≤ NoPELayout.digitalStart L+22) := by
  by_cases image : ∃ k, move fit k=j
  · obtain ⟨k,rfl⟩ := image
    rw [push_image] at nz
    have mem := frame_support v k nz
    simp only [C7R9ReadyLayout.liveAddresses,Finset.mem_insert,Finset.mem_singleton] at mem
    by_cases first : k.val<25
    · rw [move_front fit k first]; omega
    by_cases pc : k.val<34
    · have at33 : k.val=33 := by omega
      rw [move_val,address,if_neg first,if_pos pc,at33]
      exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · have inD : k.val<69 := by omega
      rw [move_val,address,if_neg first,if_neg pc,if_pos inD]
      exact Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega,by omega⟩)))
  · exact (nz (push_off _ _ _ image)).elim

theorem after_digital (fit : Fits d L) (v : Vec 13) (j : Fin p)
    (hj : NoPELayout.digitalStart L+22<j.val) : push (move fit) (frame d v) j=0 := by
  by_contra nz
  have S := packet_support fit v j nz
  change 24+L.base.states+L.base.controls+22<j.val at hj
  have := fit.controls
  rw [show NoPELayout.digitalStart L = 24+L.base.states+L.base.controls from rfl] at S
  omega

private theorem front (fit : Fits d L) (v : Vec 13) (i : Fin 17) :
    push (move fit) (frame d v) (Initialization.slot L.base i)=
      frame d v (Initialization.slot (C7R9FullLayout.layout d).base i) := by
  let k := Initialization.slot (C7R9FullLayout.layout d).base i
  have h : move fit k = Initialization.slot L.base i :=
    Fin.ext (move_front fit k (show i.val<25 by omega))
  exact h ▸ push_image (move fit) (frame d v) k

theorem ordinary (fit : Fits d L) (v : Vec 13)
    (h : C7R9FullLayout.Ordinary d (frame d v)) : DeployedP L (push (move fit) (frame d v)) := by
  have dig : NoPELayout.digitalStart L = 24+L.base.states+L.base.controls := rfl
  have ctr := fit.controls
  have sts := fit.states
  have fixed_off (i : Fin p) (lo : 1≤ i.val) (hi : i.val<24) (off : i.val≠6 ∧ i.val≠7) :
      push (move fit) (frame d v) i=0 := by
    by_contra nz
    have S := packet_support fit v i nz
    rw [dig] at S
    omega
  constructor
  · refine ⟨fun i hi => fixed_off i hi.1 (by omega) (by omega),?_⟩
    exact (front fit v 6).trans (h.ready.2.trans (front fit v 0).symm)
  · exact (front fit v 0).trans h.carrier
  · intro i
    apply Classical.byContradiction
    intro nz
    have S := packet_support fit v (targetAt L i) nz
    simp only [targetAt,Fin.val_mk,dig] at S
    omega
  · intro i
    by_cases on : i.val=8
    · have e : move fit (C7R9FullLayout.control d 8)=controlAt L i := by
        apply Fin.ext
        rw [move_control]
        change 24+L.base.states+8 = 24+L.base.states+i.val
        rw [on]
      rw [← e,push_image,h.control,if_pos on]
      rfl
    · rw [if_neg on]
      apply Classical.byContradiction
      intro nz
      have S := packet_support fit v (controlAt L i) nz
      simp only [controlAt,Fin.val_mk,dig] at S
      omega
  · intro i
    exact fixed_off _ (show 1≤8+i.val by omega) (show 8+i.val<24 by omega) (by change 8+i.val≠6 ∧ 8+i.val≠7; omega)
  · intro i
    by_cases ht : i.val<35
    · let k : Fin 35 := ⟨i.val,ht⟩
      have e : move fit (NoPELayout.digital (C7R9FullLayout.layout d) k)=NoPELayout.digital L i :=
        move_digital fit k
      rw [← e,push_image]; exact h.digitalStack k
    · rw [after_digital fit v _ (by change NoPELayout.digitalStart L+22 < NoPELayout.digitalStart L+i.val; omega)]
      exact ⟨[],rfl⟩
  · intro i
    by_cases image : ∃ j, move fit j=i
    · obtain ⟨j,rfl⟩ := image
      rw [push_image]; exact h.bounded j
    · rw [push_off _ _ _ image]; exact ⟨le_rfl,zero_le_one⟩
  · intro i
    exact after_digital fit v _ (by
      have := (NoPELayout.shadow_range L i).1
      have := fit.digital
      unfold NoPELayout.shadowStart at *; omega)
  · intro i
    exact after_digital fit v _ (by
      have := (NoPELayout.analog_range L i).1
      have := fit.digital
      unfold NoPELayout.analogStart NoPELayout.shadowStart at *; omega)
  · intro i
    exact after_digital fit v _ (by
      have := NoPELayout.compiled_range L i
      have := fit.digital
      unfold NoPELayout.workStart NoPELayout.analogStart NoPELayout.shadowStart at *; omega)

end
end Coconut.C7DeployedLayout

/-! ## Physical observation ports -/

namespace Coconut.C7DeployedLayout
noncomputable section

variable {a b : ℕ}

def pull (e : Fin a ↪ Fin b) (y : Phys b) : Phys a :=
  Sum.elim (fun i => y (.inl (e i))) (fun i => y (.inr (e i)))

@[simp] theorem pull_inl (e : Fin a ↪ Fin b) (y : Phys b) (i : Fin a) :
    pull e y (.inl i) = y (.inl (e i)) := rfl

@[simp] theorem pull_inr (e : Fin a ↪ Fin b) (y : Phys b) (i : Fin a) :
    pull e y (.inr i) = y (.inr (e i)) := rfl

private theorem pull_pair (e : Fin a ↪ Fin b) (x : Vec a) (κ : ℝ) :
    pull e (κ • pair (push e x)) = κ • pair x := by
  funext i
  cases i <;> simp [Pi.smul_apply,push_image]

private theorem scale_ports (m q : ℕ) (κ : ℝ) (hne : κ≠0)
    (v : Phys (C7R9Network.width (C7R4CommonRead.w m q+4))) :
    C7R9Ports.bank m q (κ • v)=C7R9Ports.bank m q v ∧
      C7R9Ports.read m q (κ • v)=C7R9Ports.read m q v := by
  constructor
  · funext i
    change (κ * v _) / (κ * v _) = v _ / v _
    exact mul_div_mul_left _ _ hne
  · funext i
    change (κ*v _ + κ*v _) / (κ*v _) = (v _ + v _) / v _
    rw [←mul_add,mul_div_mul_left _ _ hne]

/-- The public record observations and the complete bank use degree-zero
rationals. Positive frame scales cancel even when the reference unit is zero. -/
theorem ports {p : ℕ} {L : NoPELayout.Layout p} (m q : ℕ)
    (fit : Fits (C7R4CommonRead.w m q+4) L) {x old actual}
    (h : SameFrame (move fit) x old actual) :
    C7R9Ports.bank m q (pull (move fit) actual) = C7R9Ports.bank m q old ∧
      C7R9Ports.read m q (pull (move fit) actual) = C7R9Ports.read m q old := by
  obtain ⟨⟨α,ha,rfl⟩,β,hb,rfl⟩ := h
  rw [pull_pair]
  obtain ⟨b1,r1⟩ := scale_ports m q α ha.ne' (pair x)
  obtain ⟨b2,r2⟩ := scale_ports m q β hb.ne' (pair x)
  exact ⟨b2.trans b1.symm,r2.trans r1.symm⟩

end
end Coconut.C7DeployedLayout

/-! ## Digital record reads -/

namespace Coconut.C7DeployedLayout
noncomputable section

variable {d p : ℕ} {L : NoPELayout.Layout p}

/-- Both physical rails use the carrier actually present at deployed slot 0. -/
def reads (L : NoPELayout.Layout p) (actual : Phys p) (j : Fin p) (a : ℝ) : Prop :=
  let c := actual (.inl (Initialization.slot L.base 0))
  actual (.inl j)/c=a ∧ actual (.inr j)/c= -a

def digitalValue (v : Vec 13) (k : Fin 35) : ℝ :=
  match C7R9ReadyLayout.source (34+k.val) with
  | some i => v i
  | none => 0

/-- Deployed relative addresses and physical readback for the completed C.7 record bank. -/
structure RecordView (fit : Fits d L) (v : Vec 13) (actual : Phys p) : Prop where
  positive : 0<actual (.inl (Initialization.slot L.base 0))
  digital : ∀ k : Fin 35, reads L actual (NoPELayout.digital L (k.castLE fit.digital)) (digitalValue v k)
  fingerprint : reads L actual (Initialization.slot L.base 7) (v 0)
  constant : reads L actual (NoPELayout.dconst L) (v 1)
  right : ∀ j : Fin 8, reads L actual
    (NoPELayout.digital L ((⟨4+2*j.val,by omega⟩ : Fin 35).castLE fit.digital))
    (v ⟨2+j.val,by omega⟩)
  cursor : ∀ j : Fin 2, reads L actual
    (NoPELayout.digital L ((⟨20+2*j.val,by omega⟩ : Fin 35).castLE fit.digital))
    (v ⟨11+j.val,by omega⟩)

theorem record_view (fit : Fits d L) (v : Vec 13) (hu : v 10=1)
    {old : Phys (C7R9Network.width d)} {actual : Phys p}
    (h : SameFrame (move fit) (C7R9FullLayout.frame d v) old actual) : RecordView fit v actual := by
  let F := C7R9FullLayout.layout d
  let u := Initialization.slot F.base 0
  have front (j : Fin 17) : move fit (Initialization.slot F.base j)=Initialization.slot L.base j :=
    Fin.ext (move_front fit _ (show j.val<25 by omega))
  have one : C7R9FullLayout.frame d v u=1 :=
    (C7R9FullLayout.reader d v 0).trans ((C7R9ReadyLayout.flags d v).1.trans hu)
  obtain ⟨_,pos,both⟩ := h.read u one
  have mapped : move fit u = Initialization.slot L.base 0 := front 0
  rw [mapped] at pos both
  have atSource (j : Fin (C7R9Network.width d)) :
      reads L actual (move fit j) (C7R9FullLayout.frame d v j) := (both j).2.2
  have allDigital (k : Fin 35) : reads L actual
      (NoPELayout.digital L (k.castLE fit.digital)) (digitalValue v k) := by
    have obs := atSource (NoPELayout.digital F k)
    rw [move_digital fit k,C7R9FullLayout.digital d v k] at obs
    exact obs
  refine ⟨pos,allDigital,?_,allDigital 0,?_,?_⟩
  · have obs := atSource (Initialization.slot F.base 7)
    rw [front 7,(C7R9FullLayout.saved d v).1] at obs
    exact obs
  · intro j
    have obs := allDigital (⟨4+2*j.val,by omega⟩ : Fin 35)
    fin_cases j <;> exact obs
  · intro j
    have obs := allDigital (⟨20+2*j.val,by omega⟩ : Fin 35)
    fin_cases j <;> exact obs

end
end Coconut.C7DeployedLayout

/-! ## The deployed network and its KV history -/

namespace Coconut.C7DeployedLayout
noncomputable section
open CausalNetwork C7SameNetworkBoot
open C7R9Network (width reader stored)
open C7R9Tap (base)
open Groups (Group)
set_option maxRecDepth 5000
set_option maxHeartbeats 600000

section Physical
variable {p r n : ℕ} (L : NoPELayout.Layout p) (gs : List (Group p r)) (eps K : ℚ)
    (hp : 0<eps) (fs : List (List Bool))

def network := C7R3ReaderPrefix.net L eps K (constant fs) hp gs

def word (raw : Fin n → Bool) : Fin (n+2) → Phys p :=
  fun i => BosProtocol.embed L.base.reader.base (BootSampleInput.prompt raw i)

variable (seed : Phys p) (raw : Fin n → Bool)
def run (j : ℕ) :=
  let bs := network L gs eps K hp fs
  Prefill.continueRun bs (Prefill.prefill bs seed (word L raw)) j

local notation "go" => run L gs eps K hp fs seed raw

/-- Each KV entry belongs to its own network. Prompt positions are read
at their layer input, generated positions at the complete preceding step. -/
def History : Prop :=
  let bs := network L gs eps K hp fs
  ∀ t (i : Fin bs.length) (h : Fin 2),
    (∀ j : Fin (n+2), cacheAt bs (go t).caches i h (j.castAdd t) =
      bornKV (layerHead bs i h) (layerInput bs (AttentionPrefix.extend (word L raw)) i j.val)) ∧
    (∀ j (hj : j<t), cacheAt bs (go t).caches i h ⟨n+2+j,by omega⟩ =
      bornKV (layerHead bs i h) (passInput bs (go j).caches (go j).hidden i))

theorem history : History L gs eps K hp fs seed raw :=
  fun t => C7R3Cache.raw_entries (network L gs eps K hp fs) seed (word L raw) t

theorem start (hK : 0<K) :
    ∃ a : ℝ, 0<a ∧ (go 0).hidden=a • pair (Groups.run gs
      (BootTransition.profile L (constant fs) (BosRead.fingerprint (n+1)) false)) :=
  C7R3ReaderPrefix.raw_prefill L eps K (constant fs) hp hK gs seed
    (BootSampleInput.prompt raw) (BootSampleInput.prompt_bos raw)

private theorem advance_hidden {a b c e k : ℕ} (bs : CausalNetwork.Network a b c e)
    (initial : FeedbackPrefix.State bs k) (j : ℕ) :
    (Prefill.continueRun bs initial (j+1)).hidden =
    (pass bs (Prefill.continueRun bs initial j).caches (Prefill.continueRun bs initial j).hidden).1 := rfl

theorem feedback (j : ℕ) :
    (go (j+1)).hidden=(pass (network L gs eps K hp fs) (go j).caches (go j).hidden).1 :=
  advance_hidden (network L gs eps K hp fs) (Prefill.prefill (network L gs eps K hp fs) seed (word L raw)) j

theorem physical_step (hK : 0<K) (j : ℕ) (x : Vec p)
    (hx : ∃ a : ℝ, 0<a ∧ (go j).hidden=a • pair x)
    (hr : Initialization.Ready L.base x) (hq : x (Initialization.slot L.base 9)=0) :
    ∃ b : ℝ, 0<b ∧ (go (j+1)).hidden=b • pair (Groups.run gs x) := by
  obtain ⟨a,pos,eq⟩ := hx
  have heads := C7R3ReaderPrefix.real_heads L eps K (constant fs) hp gs seed (word L raw) j
  obtain ⟨b,hb,out⟩ := C7R3ReaderPrefix.idle_tail L eps K (constant fs) hp hK gs (go j).caches
    heads x hr hq pos
  refine ⟨b,hb,(feedback L gs eps K hp fs seed raw j).trans ?_⟩
  exact (congrArg (fun y => (pass (network L gs eps K hp fs) (go j).caches y).1) eq).trans out

end Physical

section Program
variable {p d r s n : ℕ} {L : NoPELayout.Layout p} (fit : Fits d L)
    (pr : C7R9Network.Program d r s)

def deployedRows := compile (move fit) (C7R9Network.rows pr)

theorem depth (eps K : ℚ) (hp : 0<eps) (fs : List (List Bool)) :
    (network L (deployedRows fit pr) eps K hp fs).length =
    (C7R9Network.network pr eps K hp fs).length := by
  simp only [network,C7R9Network.network,C7R3ReaderPrefix.net,List.length_cons,
    List.length_map,deployedRows]
  erw [compile_length,List.length_map]

def Quiet (d : ℕ) (x : Vec (width d)) :=
  Initialization.Ready (reader d).base x ∧ x (Initialization.slot (reader d).base 9)=0

theorem quiet_stored (d : ℕ) (x : Vec (base d)) (z : ℝ)
    (hr : Initialization.Ready (C7SameNetworkBoot.layout d).base x)
    (hq : x (Initialization.slot (C7SameNetworkBoot.layout d).base 9)=0) :
    Quiet d (stored d x z) :=
  ⟨C7R9Outer.ready_old d x _ hr,C7R9Outer.slot9_old d x _ hq⟩

theorem quiet_encoded (u : Fin d) (v : Vec d) (z : ℝ) :
    Quiet d (stored d (C7R8RestoredReader.encoded u v) z) := by
  apply quiet_stored
  · refine ⟨fun j hj => ?_,?_⟩
    · let i : Fin (readerWidth d) := ⟨j.val,by have := readerWidth_room d; omega⟩
      exact (C7R8RestoredReader.encoded_low u v i).trans (if_neg (by dsimp [i];omega))
    · let i : Fin (readerWidth d) := ⟨6,by have := readerWidth_room d; omega⟩
      let k : Fin (readerWidth d) := ⟨0,by have := readerWidth_room d; omega⟩
      exact ((C7R8RestoredReader.encoded_low u v i).trans (if_pos (Or.inr rfl))).trans
        ((C7R8RestoredReader.encoded_low u v k).trans (if_pos (Or.inl rfl))).symm
  · let i : Fin (readerWidth d) := ⟨9,by have := readerWidth_room d;omega⟩
    exact (C7R8RestoredReader.encoded_low u v i).trans (if_neg (by dsimp [i];omega))

end Program
end
end Coconut.C7DeployedLayout

/-! ## Synchronous execution -/

namespace Coconut.C7DeployedLayout
noncomputable section
open C7SameNetworkBoot
open C7R9Network (width reader rows stored Program Live)
set_option quotPrecheck false
set_option maxRecDepth 6000
set_option maxHeartbeats 600000

variable {p d r s n : ℕ} {L : NoPELayout.Layout p}
    (fit : Fits d L) (pr : Program d r s)
    (eps K : ℚ) (hp : 0<eps) (fs : List (List Bool))
    (initial : Phys (width d)) (seed : Phys p) (raw : Fin n→Bool)
local notation "ref" => C7R9Network.run pr eps K hp fs initial raw
local notation "go" => run L (deployedRows fit pr) eps K hp fs seed raw
local notation "same" => (fun j x => SameFrame (move fit) x (ref j).hidden (go j).hidden)

/-- Equality after choosing the individual scale of each physical run.
Neither the unnormalized hidden vector nor a cache is copied across runs. -/
def Related (j : ℕ) : Prop := ∃ x, same j x

local notation "paired" => Related fit pr eps K hp fs initial seed raw

theorem raw_related (hK : 0<K) : paired 0 := by
  have orig := start (reader d) (rows pr) eps K hp fs initial raw hK
  have out := start L (deployedRows fit pr) eps K hp fs seed raw hK
  erw [boot fit, deployedRows,compile_run] at out
  exact ⟨_,orig,out⟩

theorem related_at (j : ℕ) (x : Vec (width d)) (link : paired j)
    (hx : ∃ a : ℝ, 0<a ∧ (ref j).hidden=a • pair x) : same j x := by
  obtain ⟨_,h⟩ := link
  exact h.rebase x hx

theorem advance (hK : 0<K) (j : ℕ) (x : Vec (width d)) (hj : same j x)
    (idleX : Quiet d x) : same (j+1) (Groups.run (rows pr) x) := by
  have old := physical_step (reader d) (rows pr) eps K hp fs initial raw hK j x hj.1 idleX.1 idleX.2
  obtain ⟨rdy,zero⟩ := idle fit x idleX.1 idleX.2
  have out := physical_step L (deployedRows fit pr) eps K hp fs seed raw hK j
    (push (move fit) x) hj.2 rdy zero
  erw [deployedRows,compile_run] at out
  exact ⟨old,out⟩

theorem through (hK : 0<K) (endTime : ℕ)
    (valid : ∀ i<endTime, ∃ x : Vec (width d), Quiet d x ∧
      ∃ a : ℝ, 0<a ∧ (ref i).hidden=a • pair x) :
    ∀ j≤endTime, paired j := by
  intro j hj
  induction j with
  | zero => exact raw_related fit pr eps K hp fs initial seed raw hK
  | succ j ih =>
    obtain ⟨x,ready,reached⟩ := valid j hj
    have sameX := related_at fit pr eps K hp fs initial seed raw j x (ih (by omega)) reached
    exact ⟨_,advance fit pr eps K hp fs initial seed raw hK j x sameX ready⟩

/-- Caller steps on the deployed circuit use the same caller rows and the
same clock as the reference. The hypotheses mention just the reference
input domain, with no assumption on a resulting physical state. -/
theorem caller_step (hK : 0<K) (high : C7R9Network.HighRow pr)
    (j : ℕ) (x : Vec (C7R9Tap.base d)) (h : same j (stored d x 0)) (live : Live d x) :
    same (j+1) (stored d (Groups.run pr.next x) 0) := by
  have nextFrame := advance fit pr eps K hp fs initial seed raw hK j _ h
    (quiet_stored _ _ _ live.ready live.idle)
  exact nextFrame.rebase _ (C7R9Network.active pr eps K hp fs initial raw hK high j x h.1 live)

end
end Coconut.C7DeployedLayout

/-! ## Carrier and register projections -/

namespace Coconut.C7DeployedLayout
noncomputable section
open C7SameNetworkBoot
open C7R9Tap (base)
open C7R9Network (stored width)
open C7R8RestoredReader (encoded)
set_option maxRecDepth 6000
set_option maxHeartbeats 500000

variable {p d : ℕ} {L : NoPELayout.Layout p} (fit : Fits d L)
    {old : Phys (width d)} {actual : Phys p}

/-- Coordinate of a caller register within the final half-width. -/
def callerAt (j : Fin (base d)) := move fit (C7R9FullLayout.lift d j)

theorem callerAt_val (j : Fin (base d)) : (callerAt fit j).val=address L j.val := rfl

/-- The entire wide half (including newly allocated slots) is read at the
actual deployed carrier. This also applies after writing a new caller state. -/
theorem normalized (x : Vec p) (y : Phys p) (hu : x (Initialization.slot L.base 0)=1)
    (reached : ∃ a : ℝ, 0<a ∧ y=a • pair x) :
    0<y (.inl (Initialization.slot L.base 0)) ∧ ∀ i, reads L y i (x i) := by
  obtain ⟨a,ha,rfl⟩ := reached
  simp only [reads,Pi.smul_apply,smul_eq_mul,pair_inl,pair_inr,hu,mul_one]
  exact ⟨ha,fun _ => ⟨mul_div_cancel_left₀ _ ha.ne',mul_div_cancel_left₀ _ ha.ne'⟩⟩

theorem caller_read (x : Vec (base d)) (z : ℝ)
    (h : SameFrame (move fit) (stored d x z) old actual)
    (hu : x (Initialization.slot (C7SameNetworkBoot.layout d).base 0)=1) :
    0<actual (.inl (Initialization.slot L.base 0)) ∧
      ∀ i, reads L actual (callerAt fit i) (x i) := by
  let u := Initialization.slot (C7SameNetworkBoot.layout d).base 0
  have lower (j) : stored d x z (C7R9FullLayout.lift d j)=x j := C7R9Network.lower x z j
  have front : move fit (C7R9FullLayout.lift d u) = Initialization.slot L.base 0 :=
    Fin.ext (move_front fit _ (by change 0<25; decide))
  obtain ⟨_,pos,all⟩ := h.read _ ((lower u).trans hu)
  rw [front] at pos all
  refine ⟨pos,fun i => ?_⟩
  have obs := (all (C7R9FullLayout.lift d i)).2.2
  rw [lower] at obs
  exact obs

/-- The source unit is a genuine positive denominator throughout the
search and at the pulse. Both rails recover the full embedded program. -/
def BankView (u : Fin d) (x : Vec d) (actual : Phys p) : Prop :=
  let a := fun j => callerAt fit (Fin.natAdd (readerWidth d) j)
  let c := actual (.inl (a u))
  0<c ∧ ∀ j, actual (.inl (a j))/c=x j ∧ actual (.inr (a j))/c= -(x j)

theorem bank_view (u : Fin d) (x : Vec d) (z : ℝ) (hu : x u=1)
    (h : SameFrame (move fit) (stored d (encoded u x) z) old actual) :
    BankView fit u x actual := by
  let a := fun j => C7R9FullLayout.lift d (Fin.natAdd (readerWidth d) j)
  have lower (j) : stored d (encoded u x) z (a j) = x j :=
    (C7R9Network.lower _ _ _).trans (C7R8RestoredReader.encoded_high u x j)
  obtain ⟨_,pos,all⟩ := h.read _ ((lower u).trans hu)
  refine ⟨pos,fun j => ?_⟩
  have obs := (all (a j)).2.2
  rw [lower] at obs
  exact obs

end
end Coconut.C7DeployedLayout

/-! ## Transfer through release -/

namespace Coconut.C7DeployedLayout
noncomputable section
open C7FixedTrialToRecords C7SameNetworkBoot
open C7R9Network (width stored Live)
open C7R9Tap (base data)
open C7R9Handoff (program)
open C7R9FullLayout (frame)
open C7R9ReadyLayout (packet)
open C7R8RestoredReader (encoded)
open C7R8DualPayload (common portsOut)
open F4ReciprocalBitStream (recordBit)
open Round2Output
set_option maxRecDepth 7000
set_option maxHeartbeats 750000
set_option quotPrecheck false

variable {p q h s n : ℕ} {L : NoPELayout.Layout p}
    (P : C7R6SearchBank.Ports q) (work : List (Groups.Group q h)) (m : ℕ)
local notation "w" => C7R4CommonRead.w m q
local notation "d" => (w+4)
local notation "u" => (common m q).unit.castAdd 4
local notation "gs" => C7R4CommonRead.table m work P.archive
variable (next : List (Groups.Group (base (C7R4CommonRead.w m q+4)) s))
    (fit : Fits (C7R4CommonRead.w m q+4) L)
    (eps K : ℚ) (hp : 0<eps) (fs : List (List Bool))
    (initial : Phys (width (C7R4CommonRead.w m q+4))) (seed : Phys p) (raw : Fin n→Bool)
local notation "net" => program P work m next
local notation "ref" => C7R9Network.run net eps K hp fs initial raw
local notation "go" => run L (deployedRows fit net) eps K hp fs seed raw
local notation "same" => (fun j x => SameFrame (move fit) x (ref j).hidden (go j).hidden)
local notation "paired" => Related fit net eps K hp fs initial seed raw
local notation "v₀" => C7R4ArchiveWriter.base (C7R4CycleEntry.base m n q fs)
local notation "read" => (fun j => C7R9Ports.read m q (pull (move fit) (go j).hidden))
local notation "bank" => (fun j => C7R9Ports.bank m q (pull (move fit) (go j).hidden))
local notation "oldRead" => (fun j => C7R9Ports.read m q (ref j).hidden)
local notation "oldBank" => (fun j => C7R9Ports.bank m q (ref j).hidden)
local notation "stage" => C7R9Bridge.stage P work m n fs

variable (hf : fs.length=6) (C t : ℕ) (b c : Bool) (v z : List Bool)
local notation "vals" => data n fs hf b v (c::z)
local notation "out" => portsOut b c (v.map recordBit ++ [3]) (z.map recordBit ++ [3])
local notation "fetched" => stored d (encoded u (Fin.append (Coupled.logical gs v₀ (t+1)) out)) 1
local notation "source" => C7R9Handoff.Result P work m next eps K hp fs initial raw hf C t b c v z

/-- The transfer premise below is discharged for all n by from_empty_kv.
Only the checked source trajectory is used to establish the input domain
of each deployed pass, including the extra pulse on the payload frame. -/
theorem replay (hK : 0<K) (src : source) :
    ∀ j≤t+2, paired j := by
  apply through fit net eps K hp fs initial seed raw hK
  intro i hi
  by_cases h : i≤t
  · exact ⟨stored d (encoded u (stage i)) 0,quiet_encoded _ _ _,src.prior i h⟩
  have eq : i=t+1 := by omega
  subst i
  exact ⟨fetched,quiet_encoded _ _ _,src.fetched⟩

theorem projected (j : ℕ) (link : paired j) :
    bank j=oldBank j ∧ read j=oldRead j := by
  obtain ⟨_,both⟩ := link
  exact ports m q fit both

/-- The exact caller state is physically reached in both runs. The old
and new positive factors need not coincide, even on the very first row. -/
theorem enter (hK : 0<K) (src : source) :
    same (t+2) (frame d vals) :=
  related_at fit net eps K hp fs initial seed raw (t+2) (frame d vals)
    (replay P work m next fit eps K hp fs initial seed raw hf C t b c v z hK src _ le_rfl)
    src.released

theorem first_write (hK : 0<K) (src : source) :
    same (t+3) (stored d (Groups.run next (packet d vals)) 0) := by
  have entry := enter P work m next fit eps K hp fs initial seed raw hf C t b c v z hK src
  exact caller_step fit net eps K hp fs initial seed raw hK (C7R9Handoff.high P work m next)
    (t+2) (packet d vals) entry
    (C7R9Handoff.live_entry _ _ rfl (C7R9Tap.entry d n fs hf b v (c::z)))

/-- Reuse a proved reference computation for any number of caller rows.
The time index counts complete passes from the same release. -/
theorem continue_rows (hK : 0<K) (src : source) (k : ℕ)
    (domain : ∀ i<k, Live d (Coupled.logical next (packet d vals) i)) :
    same (t+2+k) (stored d (Coupled.logical next (packet d vals) k) 0) := by
  induction k with
  | zero => exact enter P work m next fit eps K hp fs initial seed raw hf C t b c v z hK src
  | succ k ih =>
    have now := ih (fun i hi => domain i (by omega))
    have active := domain k (by omega)
    have st := advance fit net eps K hp fs initial seed raw hK (t+2+k) _ now
      (quiet_stored _ _ _ active.ready active.idle)
    exact st.rebase _ (C7R9Handoff.continue_rows P work m next eps K hp fs initial raw hK hf
      C t b c v z src (k+1) domain)

end
end Coconut.C7DeployedLayout

/-! ## The caller interface -/

namespace Coconut.C7DeployedLayout
noncomputable section
open C7FixedTrialToRecords C7SameNetworkBoot
open C7R9Network (width stored Live)
open C7R9Tap (base data)
open C7R9Handoff (program)
open C7R9FullLayout (frame)
open C7R9ReadyLayout (packet)
open C7R8RestoredReader (encoded)
open C7R8DualPayload (common portsOut)
open F4ReciprocalBitStream
open Round2Output ConstantParserPrefixCost
set_option maxRecDepth 7000
set_option maxHeartbeats 750000
set_option quotPrecheck false

variable {p q h s n : ℕ} {L : NoPELayout.Layout p}
    (P : C7R6SearchBank.Ports q) (work : List (Groups.Group q h)) (m : ℕ)
local notation "w" => C7R4CommonRead.w m q
local notation "d" => (w+4)
local notation "u" => (common m q).unit.castAdd 4
local notation "gs" => C7R4CommonRead.table m work P.archive
variable (next : List (Groups.Group (base (C7R4CommonRead.w m q+4)) s))
    (fit : Fits (C7R4CommonRead.w m q+4) L)
    (eps K : ℚ) (hp : 0<eps) (fs : List (List Bool))
    (initial : Phys (width (C7R4CommonRead.w m q+4))) (seed : Phys p) (raw : Fin n→Bool)
local notation "net" => program P work m next
local notation "ref" => C7R9Network.run net eps K hp fs initial raw
local notation "go" => run L (deployedRows fit net) eps K hp fs seed raw
local notation "same" => (fun j x => SameFrame (move fit) x (ref j).hidden (go j).hidden)
local notation "paired" => Related fit net eps K hp fs initial seed raw
local notation "v₀" => C7R4ArchiveWriter.base (C7R4CycleEntry.base m n q fs)
local notation "read" => (fun j => C7R9Ports.read m q (pull (move fit) (go j).hidden))
local notation "bank" => (fun j => C7R9Ports.bank m q (pull (move fit) (go j).hidden))
local notation "oldRead" => (fun j => C7R9Ports.read m q (ref j).hidden)
local notation "oldBank" => (fun j => C7R9Ports.bank m q (ref j).hidden)
local notation "stage" => C7R9Bridge.stage P work m n fs

variable (hf : fs.length=6) (C t : ℕ) (b c : Bool) (v z : List Bool)
local notation "vals" => data n fs hf b v (c::z)
local notation "out" => portsOut b c (v.map recordBit ++ [3]) (z.map recordBit ++ [3])
local notation "sample" => stored d (encoded u (Fin.append (Coupled.logical gs v₀ (t+1)) out)) 1
local notation "source" => C7R9Handoff.Result P work m next eps K hp fs initial raw hf C t b c v z

/-- A run on the chosen layout, together with its reference implementation.
The two network histories are traced independently from the same raw word.
All the deployed measurements below are on one fixed network and clock. -/
structure Receipt : Prop where
  reference : source
  history : History L (deployedRows fit net) eps K hp fs seed raw
  depth_eq : (network L (deployedRows fit net) eps K hp fs).length =
    (C7R9Network.network net eps K hp fs).length
  start : parserTicks fs ≤ t
  cost : t+3 ≤ parserTicks fs+(C+2)*(C7R5Sizes.L (n+2))^5
  total : b::v=C7RecoveredLengthRecords.payload (n+2)
  length : valueLE (c::z).reverse=n
  prior : ∀ j≤t, same j (stored d (encoded u (stage j)) 0)
  priorRead : ∀ j≤t, BankView fit u (stage j) (go j).hidden
  bank_eq : ∀ j≤t, bank j=oldBank j
  quiet : ∀ j<t, read j (pub .ordinary)=0
  published : Published (b::v) (c::z) [] [] (read t) (read (t+1))
  readFrame : same (t+1) sample
  pulseRead : BankView fit u (Fin.append (Coupled.logical gs v₀ (t+1)) out) (go (t+1)).hidden
  released : same (t+2) (frame d vals)
  ordinary : DeployedP L (push (move fit) (frame d vals))
  full : ∀ i, reads L (go (t+2)).hidden i (push (move fit) (frame d vals) i)
  records : RecordView fit vals (go (t+2)).hidden
  first : same (t+3) (stored d (Groups.run next (packet d vals)) 0)
  following : ∀ k, (∀ i<k, Live d (Coupled.logical next (packet d vals) i)) →
    same (t+2+k) (stored d (Coupled.logical next (packet d vals) k) 0)

local notation "receipt" => Receipt P work m next fit eps K hp fs initial seed raw hf C t b c v z

theorem deliver (hK : 0<K) (src : source) : receipt := by
  have r := replay P work m next fit eps K hp fs initial seed raw hf C t b c v z hK src
  have proj (j : ℕ) (hj : j≤t+2) :=
    projected P work m next fit eps K hp fs initial seed raw j (r j hj)
  have h := enter P work m next fit eps K hp fs initial seed raw hf C t b c v z hK src
  have pre (j : ℕ) (hj : j≤t) : same j (stored d (encoded u (stage j)) 0) :=
    related_at fit net eps K hp fs initial seed raw j _ (r j (by omega)) (src.prior j hj)
  have latch : same (t+1) sample :=
    related_at fit net eps K hp fs initial seed raw (t+1) sample (r _ (by omega)) src.fetched
  have regular := ordinary fit vals src.ordinary
  refine ⟨src,history L (deployedRows fit net) eps K hp fs seed raw,depth fit net eps K hp fs,
    src.start,src.cost,src.total,src.length,pre,?_,?_,?_,?_,latch,?_,h,regular,
    (normalized _ _ regular.carrier h.2).2,
    record_view fit vals rfl h,
    first_write P work m next fit eps K hp fs initial seed raw hf C t b c v z hK src,
    continue_rows P work m next fit eps K hp fs initial seed raw hf C t b c v z hK src⟩
  · intro j hj
    exact bank_view fit u (stage j) 0 (C7R9Bridge.carrier P work m fs hf j) (pre j hj)
  · intro j hj
    exact (proj j (by omega)).1
  · intro j hj
    exact (congrFun (proj j (by omega)).2 _).trans (src.quiet j hj)
  · rw [(proj t (by omega)).2,(proj (t+1) (by omega)).2]
    exact src.published
  · apply bank_view fit _ _ 1 _ latch
    exact (Fin.append_left ..).trans (C7R8ShortPhysical.source_unit_one P work m fs hf _)

/-- Reuse a caller proof on the narrow packet, without a second prefill. -/
theorem write_as (src : receipt) (k : ℕ) (y : Vec (base d))
    (domain : ∀ i<k, Live d (Coupled.logical next (packet d vals) i))
    (result : Coupled.logical next (packet d vals) k=y) :
    same (t+2+k) (stored d y 0) := by
  rw [← result]
  exact src.following k domain

/-- Alternative interface for a caller who has already proved a physical
reference trace. Only the reference inputs need be initialized and idle
until the requested observation. No hypothesis is about the wider run. -/
theorem project_at (hK : 0<K) (src : receipt) (k : ℕ)
    (valid : ∀ i<k, ∃ x, Quiet d x ∧
      ∃ a : ℝ, 0<a ∧ (ref (t+2+i)).hidden=a • pair x)
    (y : Vec (width d)) (reached : ∃ a : ℝ, 0<a ∧ (ref (t+2+k)).hidden=a • pair y) :
    same (t+2+k) y := by
  have sync (j : ℕ) (hj : j≤k) : paired (t+2+j) := by
    induction j with
    | zero => exact ⟨_,src.released⟩
    | succ j ih =>
      obtain ⟨x,idleX,old⟩ := valid j hj
      have now := related_at fit net eps K hp fs initial seed raw (t+2+j) x (ih (by omega)) old
      exact ⟨_,advance fit net eps K hp fs initial seed raw hK (t+2+j) x now idleX⟩
  exact related_at fit net eps K hp fs initial seed raw _ y (sync k le_rfl) reached

end
end Coconut.C7DeployedLayout

/-! ## All word lengths -/

namespace Coconut.C7DeployedLayout
noncomputable section
open C7FixedTrialToRecords C7RecoveredLengthRecords C7SameNetworkBoot
open C7R9Tap (base)
open C7R9Network (width)
open ConstantParserPrefixCost Round2Output
open C7R8CleanReplay (Steps)
open C7R6Recirculate (Body)
open C7R5WriterTiming (writerDelay)
set_option quotPrecheck false
set_option maxRecDepth 8200
set_option maxHeartbeats 1300000

section Physical
variable {p a h s n : ℕ} {L : NoPELayout.Layout p} (B : Body a h) (M m : ℕ)
local notation "q" => C7CycleReset.width a 7
local notation "d" => (C7R4CommonRead.w m q+4)
local notation "P" => C7R6Recirculate.ports B
local notation "work" => C7R8Retire.rows B M
variable (next : List (Groups.Group (base (C7R4CommonRead.w m (C7CycleReset.width a 7)+4)) s))
    (fit : Fits (C7R4CommonRead.w m (C7CycleReset.width a 7)+4) L)
    (eps K : ℚ) (hp : 0<eps) (fs : List (List Bool))
    (oldSeed : Phys (width (C7R4CommonRead.w m (C7CycleReset.width a 7)+4))) (seed : Phys p)
    (raw : Fin n→Bool)
local notation "τ" => parserTicks fs
local notation "net" => C7R9Handoff.program P work m next
local notation "go" => run L (deployedRows fit net) eps K hp fs seed raw
local notation "result" => Receipt P work m next fit eps K hp fs oldSeed seed raw
local notation "bank" => (fun j => C7R9Ports.bank m q (pull (move fit) (go j).hidden))

/-- Every comparison and reset in the transcript is sampled on the deployed network. -/
def Long (hf : fs.length=6) (C : ℕ) (tr : Transcript) (e : ℕ) : Prop :=
  Steps B bank n τ initial tr (n+2) (τ+e) ∧ tr.length≤2*(n+2).log2+3 ∧
  ∃ b c v z, result hf C (τ+e+writerDelay n) b c v z

theorem long (hK : 0<K) (hf : fs.length=6) (tr : Transcript) (e C : ℕ)
    (path : C7R9Loader.Long B M m next eps K hp fs oldSeed raw hf C tr e) :
    Long B M m next fit eps K hp fs oldSeed seed raw hf C tr e := by
  obtain ⟨steps,count,b,c,v,z,src⟩ := path
  have out := deliver P work m next fit eps K hp fs oldSeed seed raw hf C _ b c v z hK src
  refine ⟨steps.congr_on ?_,count,b,c,v,z,out⟩
  intro j _ hj
  exact out.bank_eq j (hj.trans (Nat.le_add_right _ _))

end Physical

open C7R6StackTable (Program)
open C7R7BinaryPublish (nativeBody rawWidth radius)
open C7R6ThresholdProgram (program)
open C7R7ThresholdNative (entry inputPort outputPort)
open C7R7Loader (publicationCoefficient)

variable {q k : ℕ} (prog : Program q 2 k) (st : Fin q) (src dst : Fin k)
local notation "B" => nativeBody prog st src dst
local notation "work" => C7R8Retire.rows B radius

/-- After choosing the layout and the caller's rows, one choice of parameters
gives a single deployed network for all words. The reference seed and deployed
seed are arbitrary and can have different dimensions. -/
def Runs (C m s : ℕ) (next : List (Groups.Group (base (rawWidth q k m+4)) s))
    {p : ℕ} (L : NoPELayout.Layout p) (fit : Fits (rawWidth q k m+4) L) : Prop :=
  ∀ (eps gain : ℚ) (hp : 0<eps) (_ : 0<gain) (fs : List (List Bool)) (hf : fs.length=6)
      (oldSeed : Phys (width (rawWidth q k m+4))) (seed : Phys p) (n : ℕ) (raw : Fin n → Bool),
    if n≤1 then
      Receipt (C7R6Recirculate.ports B) work m next fit eps gain hp fs oldSeed seed raw hf C
        (parserTicks fs) true (decide (n=1)) [decide (n=1)] []
    else ∃ tr e, Long B radius m next fit eps gain hp fs oldSeed seed raw hf C tr e

def Dispatch (C : ℕ) : Prop :=
  ∀ (m s : ℕ) (next : List (Groups.Group (base (rawWidth q k m+4)) s))
      {p : ℕ} (L : NoPELayout.Layout p) (fit : Fits (rawWidth q k m+4) L),
    Runs prog st src dst C m s next L fit

theorem lift (C : ℕ) (checked : C7R9Loader.Dispatch prog st src dst C) :
    Dispatch prog st src dst C := by
  intro m s next p L fit eps gain hp hK fs hf oldSeed seed n raw
  have path := checked m s next eps gain hp hK fs hf oldSeed n raw
  split
  next hn =>
    rw [if_pos hn] at path
    exact deliver (C7R6Recirculate.ports B) work m next fit eps gain hp fs oldSeed seed raw hf
      C _ _ _ _ _ hK path
  next hn =>
    rw [if_neg hn] at path
    obtain ⟨tr,e,live⟩ := path
    exact ⟨tr,e,long B radius m next fit eps gain hp fs oldSeed seed raw hK hf tr e C live⟩

/-- Any nonempty finite target with the chosen numbering and loader shape.
The shape and caller program precede the choice of square width. The
numbering addresses the target block, initially cleared on entry to P. -/
def TargetDispatch (C : ℕ) : Prop :=
  ∀ (Q : Type) [Fintype Q] [Nonempty Q] (shape : Shape) (_ : Q ≃ Fin shape.states)
      (m s : ℕ) (next : List (Groups.Group (base (rawWidth q k m+4)) s))
      (root : ℕ) (hr : rootBound (rawWidth q k m+4) shape ≤ root),
    let L := squareLayout (rawWidth q k m+4) shape root hr
    L.base.states = Fintype.card Q ∧
      shape.reserve + (width (rawWidth q k m+4) - 205) ≤ NoPELayout.workCount L ∧
      Runs prog st src dst C m s next L (square_fits _ _ _ hr)

theorem for_targets (C : ℕ) (checked : Dispatch prog st src dst C) :
    TargetDispatch prog st src dst C := by
  intro Q _ _ shape numbering m s next root hr L
  have size : shape.states = Fintype.card Q := by
    simpa only [Fintype.card_fin] using (Fintype.card_congr numbering).symm
  exact ⟨size,(square_work _ _ _ hr).1,checked m s next L (square_fits _ _ _ hr)⟩

/-- Fixed deployed weights, empty KV, every length, exact record publication,
ordinary entry and the first unconditional application of the caller program. -/
theorem from_empty_kv : Dispatch program entry inputPort outputPort publicationCoefficient :=
  lift program entry inputPort outputPort publicationCoefficient C7R9Loader.from_empty_kv

theorem from_empty_kv_square : TargetDispatch program entry inputPort outputPort publicationCoefficient :=
  for_targets program entry inputPort outputPort publicationCoefficient from_empty_kv

end
end Coconut.C7DeployedLayout

/-! ## Layout for a finite machine -/

namespace Coconut.C7DeployedLayout
noncomputable section
open C7R9Network (width)
open C7R9Tap (base)
open C7R6StackTable (Program)
open C7R7BinaryPublish (rawWidth)
open C7R6ThresholdProgram (program)
open C7R7ThresholdNative (entry inputPort outputPort)
open C7R7Loader (publicationCoefficient)
set_option maxRecDepth 6500
set_option maxHeartbeats 700000

section Extra
variable {d p r : ℕ} {L : NoPELayout.Layout p} (fit : Fits d L)
    (room : r + (width d - 205) ≤ NoPELayout.workCount L)

/-- Additional compiler registers start after the last relocated register. -/
def extraAt (i : Fin r) : Fin p :=
  NoPELayout.compiled L ⟨width d - 205 + i.val,by omega⟩

theorem extra_injective : Function.Injective (extraAt (d:=d) (L:=L) room) := by
  intro i j h
  apply Fin.ext
  have e := congrArg Fin.val h
  change NoPELayout.workStart L + (width d - 205 + i.val) =
    NoPELayout.workStart L + (width d - 205 + j.val) at e
  omega

theorem extra_disjoint (i : Fin r) (j : Fin (width d)) : extraAt room i ≠ move fit j := by
  intro h
  have e := congrArg Fin.val h
  rw [move_val] at e
  change NoPELayout.workStart L + (width d - 205 + i.val) = address L j.val at e
  have := fit.states
  have := fit.controls
  have := fit.digital
  have := fit.shadow
  have := L.analog_ge
  unfold address NoPELayout.workStart NoPELayout.analogStart NoPELayout.shadowStart
    NoPELayout.digitalStart Initialization.constant at e
  simp only at e
  split_ifs at e <;> omega

theorem extra_clear {x old actual} (h : SameFrame (move fit) x old actual) (i : Fin r) :
    actual (.inl (extraAt room i))=0 ∧ actual (.inr (extraAt room i))=0 :=
  h.off_image _ (fun ⟨j,e⟩ => extra_disjoint fit room i j e.symm)

end Extra

/-- A state numbering that places the given initial state at the first
target coordinate, for any positive finite state count. -/
def numbering {mq : ℕ} (q₀ : Fin mq) (shape : Shape) (size : mq=shape.states) :
    Fin mq ≃ Fin shape.states :=
  (finCongr size).trans (Equiv.swap (Fin.cast size q₀) ⟨0,shape.states_ge⟩)

theorem numbering_first {mq : ℕ} (q₀ : Fin mq) (shape : Shape) (size : mq=shape.states) :
    (numbering q₀ shape size q₀).val = 0 := by
  change (Equiv.swap (Fin.cast size q₀) _ (Fin.cast size q₀)).val = 0
  rw [Equiv.swap_apply_left]

/-- Give each target compiler register private space in addition to the
reserve requested by the caller. These are addresses, not a target step. -/
def Shape.withMachine (shape : Shape) (mq alphabet : ℕ) : Shape :=
  { shape with reserve := shape.reserve + MachineCircuit.width mq alphabet }

variable {q k : ℕ} (prog : Program q 2 k) (st : Fin q) (src dst : Fin k)

/-- Layout specialization to a machine and a caller wired for that machine.
Every register of the target circuit has a distinct work address outside
the C.7 program. No target transition is executed by this allocation. -/
def MachineDispatch (C : ℕ) : Prop :=
  ∀ {mq alphabet : ℕ} (M : Machine.Program mq alphabet) (q₀ : Fin mq)
      (shape : Shape) (size : mq=shape.states) (m s : ℕ)
      (wire : Machine.Program mq alphabet → List (Groups.Group (base (rawWidth q k m+4)) s))
      (root : ℕ) (hr : rootBound (rawWidth q k m+4) (shape.withMachine mq alphabet) ≤ root),
    let d := rawWidth q k m+4
    let L := squareLayout d (shape.withMachine mq alphabet) root hr
    let fit := square_fits d (shape.withMachine mq alphabet) root hr
    (targetAt L (numbering q₀ shape size q₀)).val=24 ∧
      (∃ a : MachineCircuit.Reg mq alphabet ↪ Fin (root*root),
        ∀ i, NoPELayout.workStart L ≤ (a i).val ∧ ∀ j, a i≠move fit j) ∧
      Runs prog st src dst C m s (wire M) L fit

theorem for_machines (C : ℕ) (checked : Dispatch prog st src dst C) :
    MachineDispatch prog st src dst C := by
  intro mq alphabet M q₀ shape size m s wire root hr d L fit
  have capacity := (square_work d (shape.withMachine mq alphabet) root hr).1
  have room : MachineCircuit.width mq alphabet + (width d - 205) ≤ NoPELayout.workCount L :=
    le_trans (Nat.add_le_add_right (Nat.le_add_left _ shape.reserve) _) capacity
  refine ⟨?_,?_,checked m s (wire M) L fit⟩
  · change 24+(numbering q₀ shape size q₀).val=24
    rw [numbering_first]
  · let e : Fin (MachineCircuit.width mq alphabet) ↪ Fin (root*root) :=
      ⟨extraAt room,extra_injective room⟩
    refine ⟨(MachineCircuit.regIndex mq alphabet).toEmbedding.trans e,fun i => ⟨?_,?_⟩⟩
    · exact NoPELayout.compiled_range L _
    · exact extra_disjoint fit room _

theorem from_empty_kv_machine :
    MachineDispatch program entry inputPort outputPort publicationCoefficient :=
  for_machines program entry inputPort outputPort publicationCoefficient from_empty_kv

end
end Coconut.C7DeployedLayout

/-! ## A persistent physical write -/

namespace Coconut.C7DeployedLayout
noncomputable section
open C7FixedTrialToRecords
open C7R9Network (width stored Live)
open C7R9Tap (base data)
open C7R9Handoff (program)
open C7R9ReadyLayout (packet)
set_option maxRecDepth 7200
set_option maxHeartbeats 700000
set_option quotPrecheck false

variable {p q h n : ℕ} {L : NoPELayout.Layout p}
    (P : C7R6SearchBank.Ports q) (work : List (Groups.Group q h)) (m : ℕ)
local notation "d" => (C7R4CommonRead.w m q+4)
local notation "step" => C7R9Write.advance d
variable (fit : Fits (C7R4CommonRead.w m q+4) L)
    (eps K : ℚ) (hp : 0<eps) (fs : List (List Bool))
    (initial : Phys (width (C7R4CommonRead.w m q+4))) (seed : Phys p) (raw : Fin n→Bool)
    (hf : fs.length=6) (C t : ℕ) (b c : Bool) (v z : List Bool)
local notation "net" => program P work m step
local notation "ref" => C7R9Network.run net eps K hp fs initial raw
local notation "go" => run L (deployedRows fit net) eps K hp fs seed raw
local notation "same" => (fun j x => SameFrame (move fit) x (ref j).hidden (go j).hidden)
local notation "vals" => data n fs hf b v (c::z)
local notation "written" => C7R9Write.next d (packet d vals)
local notation "receipt" => Receipt P work m step fit eps K hp fs initial seed raw hf C t b c v z

/-- A concrete caller writes on the first pass and keeps the updated
packet on every subsequent pass through those very same rows. -/
theorem written_forever (hK : 0<K) (src : receipt) (k : ℕ) :
    same (t+3+k) (stored d written 0) := by
  have regular := C7R9Tap.entry d n fs hf b v (c::z)
  obtain ⟨hr,h9,pc,box,clear⟩ := C7R9Write.conditions d vals rfl regular
  have live : Live d written := ⟨hr,h9,pc,box,clear⟩
  induction k with
  | zero =>
    have first := src.first
    rw [C7R9Write.run_advance] at first
    exact first
  | succ k ih =>
    have nextFrame := caller_step fit net eps K hp fs initial seed raw hK
      (C7R9Handoff.high P work m step) (t+3+k) written ih live
    have eq : Groups.run (net).next written=written := C7R9Write.run_fixed d (packet d vals)
    rw [eq] at nextFrame
    exact nextFrame

/-- This is a write test, not an implementation of query preparation.
The old control is gone, and both sides of the N cursor hold its original right stack. -/
theorem written_read (hK : 0<K) (src : receipt) (k : ℕ) :
    let y := (go (t+3+k)).hidden
    let pc := fun i => controlAt L ((i : Fin 9).castLE fit.controls)
    let D := fun i => NoPELayout.digital L ((i : Fin 35).castLE fit.digital)
    0<y (.inl (Initialization.slot L.base 0)) ∧
      reads L y (pc 7) 1 ∧ reads L y (pc 8) 0 ∧
      reads L y (D 19) (vals 11) ∧ reads L y (D 20) (vals 11) ∧
      ∀ i, reads L y (callerAt fit i) (written i) := by
  have now := written_forever P work m fit eps K hp fs initial seed raw hf C t b c v z hK src k
  obtain ⟨pos,all⟩ := caller_read fit written 0 now rfl
  have pc (i : Fin 9) : callerAt fit (C7R9ReadyLayout.control d i) =
      controlAt L (i.castLE fit.controls) := Fin.ext (move_control fit i)
  have digit (j : Fin 35) : callerAt fit (NoPELayout.digital (C7R9ReadyLayout.layout d) j) =
      NoPELayout.digital L (j.castLE fit.digital) := move_digital fit j
  refine ⟨pos,?_,?_,?_,?_,all⟩
  · have obs := all (C7R9ReadyLayout.control d 7)
    rw [pc,C7R9Write.control_packet d vals rfl,if_pos rfl] at obs
    exact obs
  · have obs := all (C7R9ReadyLayout.control d 8)
    rw [pc,C7R9Write.cleared] at obs
    exact obs
  · have obs := all (NoPELayout.digital (C7R9ReadyLayout.layout d) (19 : Fin 35))
    rw [digit] at obs
    exact obs
  · have obs := all (NoPELayout.digital (C7R9ReadyLayout.layout d) (20 : Fin 35))
    rw [digit] at obs
    exact obs

end
end Coconut.C7DeployedLayout
