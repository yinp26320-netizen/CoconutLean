import Coconut.RepeatCallerHandoff

/-! v17 D.5 local consumer instructions. These fixed rational groups implement
x := h - B, y := 0 and one runtime-bit Horner step y := (y + bit*A)/2.
The scratch ports are distinct slots in the existing analogue bank. Neither
group is yet in DispatchMergeNetwork.network: the theorems below are local
block contracts, not a reached arithmetic caller on the original network.
No reciprocal, variable-weight matrix, or normalized-coordinate decoding is
used as a runtime instruction. The division in the port theorem is a proof
identity for the physical common scale. -/
namespace Coconut.DivisionConsumer

open ReturnSlots FiniteCircuit
set_option maxHeartbeats 1000000

abbrev h {p : ℕ} (L : Layout p) := ReturnSource.reg (pl L) 0
abbrev obsA {p : ℕ} (L : Layout p) := ReturnSource.reg (pl L) 19
abbrev obsB {p : ℕ} (L : Layout p) := ReturnSource.reg (pl L) 20

/-- x, y, v, X, Y, and a runtime digit, in this order. -/
def slot {p : ℕ} (L : Layout p) (j : Fin 6) : Fin p :=
  NoPELayout.analog (nl L) ⟨10+j.val, by have := (nl L).analog_ge; have := j.isLt; omega⟩
abbrev x {p : ℕ} (L : Layout p) := slot L 0
abbrev y {p : ℕ} (L : Layout p) := slot L 1
abbrev digit {p : ℕ} (L : Layout p) := slot L 5

@[simp] theorem slot_inj {p : ℕ} (L : Layout p) (i j : Fin 6) : slot L i = slot L j ↔ i = j := by
  constructor
  · intro he
    have he' := congrArg Fin.val (NoPELayout.analog_injective (nl L) he)
    apply Fin.ext
    change 10+i.val = 10+j.val at he'
    omega
  · exact congrArg (slot L)

theorem public_ne_slot {p : ℕ} (L : Layout p) (i : Fin 24) (j : Fin 6) :
    ReturnSource.reg (pl L) i ≠ slot L j := by
  have hl := Initialization.constant_large (nl L).base
  have hi := i.isLt
  intro he
  have he' := congrArg Fin.val he
  change i.val = NoPELayout.analogStart (nl L) + (10+j.val) at he'
  change 32 ≤ NoPELayout.digitalStart (nl L) at hl
  unfold NoPELayout.analogStart NoPELayout.shadowStart at he'
  omega

def initMatrix {p : ℕ} (L : Layout p) (i : Fin p) : Fin p → ℚ :=
  if i = x L then basis (h L) - basis (obsB L)
  else if i = y L then 0 else basis i
noncomputable def initTarget {p : ℕ} (L : Layout p) (v : Vec p) : Vec p := fun i =>
  if i = x L then v (h L) - v (obsB L)
  else if i = y L then 0 else v i

def initGroup {p : ℕ} (L : Layout p) : Groups.Group p 1 := ⟨initMatrix L, 0, 0⟩

theorem init_eval {p : ℕ} (L : Layout p) (v : Vec p) :
    Groups.eval (initGroup L) v = initTarget L v := by
  funext i
  change dot (initMatrix L i) v + dot (0 : Fin 1 → ℚ) _ = _
  simp only [dot_zero, add_zero, initMatrix, initTarget]
  split_ifs <;> simp

theorem init_ports {p : ℕ} (L : Layout p) (v : Vec p) :
    initTarget L v (x L) = v (h L) - v (obsB L) ∧
    initTarget L v (y L) = 0 ∧
    (∀ i : Fin 24, initTarget L v (ReturnSource.reg (pl L) i) = v (ReturnSource.reg (pl L) i)) := by
  refine ⟨by simp [initTarget], ?_, ?_⟩
  · simp [initTarget, y, x]
  · intro i
    simp [initTarget, public_ne_slot]

theorem init_box {p : ℕ} (L : Layout p) (v : Vec p)
    (hv : WaitClock.Box v) (hh : v (h L) = 1)
    (hB : 0 ≤ v (obsB L) ∧ v (obsB L) ≤ 1) :
    WaitClock.Box (initTarget L v) := by
  intro i
  simp only [initTarget]
  split_ifs
  · rw [hh]; constructor <;> linarith only [hB.1,hB.2]
  · norm_num
  · exact hv i

/-- The digit is read from a fixed data port; it is not a compiler parameter. -/
def hornerMatrix {p : ℕ} (L : Layout p) (i : Fin p) : Fin p → ℚ :=
  if i = y L then (1/2 : ℚ) • basis (y L) else basis i
def hornerInput {p : ℕ} (L : Layout p) (_ : Fin 1) : Fin p → ℚ :=
  basis (obsA L) + basis (digit L) - basis (h L)
def hornerOutput {p : ℕ} (L : Layout p) (i : Fin p) : Fin 1 → ℚ :=
  if i = y L then (1/2 : ℚ) • basis 0 else 0
def hornerGroup {p : ℕ} (L : Layout p) : Groups.Group p 1 :=
  ⟨hornerMatrix L, hornerInput L, hornerOutput L⟩
noncomputable def hornerTarget {p : ℕ} (L : Layout p) (v : Vec p) : Vec p := fun i =>
  if i = y L then (v (y L) + relu (v (obsA L) + v (digit L) - v (h L)))/2 else v i

theorem horner_eval {p : ℕ} (L : Layout p) (v : Vec p) :
    Groups.eval (hornerGroup L) v = hornerTarget L v := by
  funext i
  change dot (hornerMatrix L i) v +
    dot (hornerOutput L i) (fun j => relu (dot (hornerInput L j) v)) = _
  simp only [hornerMatrix, hornerOutput, hornerInput, hornerTarget]
  split_ifs
  · simp; ring
  · simp

theorem bit_gate {A b : ℝ} (hA : 0 ≤ A ∧ A ≤ 1) (hb : b = 0 ∨ b = 1) :
    relu (A+b-1) = b*A := by
  rcases hb with rfl | rfl
  · rw [relu_of_nonpos (by linarith only [hA.2])]; ring
  · rw [show A+1-1 = A by ring, relu_of_nonneg hA.1]; ring

theorem horner_value {p : ℕ} (L : Layout p) (v : Vec p)
    (hh : v (h L) = 1) (hA : 0 ≤ v (obsA L) ∧ v (obsA L) ≤ 1)
    (hb : v (digit L) = 0 ∨ v (digit L) = 1) :
    hornerTarget L v (y L) = (v (y L) + v (digit L)*v (obsA L))/2 := by
  simp [hornerTarget, hh, bit_gate hA hb]

theorem horner_keeps {p : ℕ} (L : Layout p) (v : Vec p) (i : Fin p) (hi : i ≠ y L) :
    hornerTarget L v i = v i := by simp [hornerTarget,hi]

theorem horner_public {p : ℕ} (L : Layout p) (v : Vec p) (i : Fin 24) :
    hornerTarget L v (ReturnSource.reg (pl L) i) = v (ReturnSource.reg (pl L) i) :=
  horner_keeps L v _ (public_ne_slot L i 1)

theorem horner_range {p : ℕ} (L : Layout p) (v : Vec p)
    (hh : v (h L) = 1) (hA : 0 ≤ v (obsA L) ∧ v (obsA L) ≤ 1)
    (hy : 0 ≤ v (y L) ∧ v (y L) ≤ 1)
    (hb : v (digit L) = 0 ∨ v (digit L) = 1) :
    0 ≤ hornerTarget L v (y L) ∧ hornerTarget L v (y L) ≤ 1 := by
  rw [horner_value L v hh hA hb]
  rcases hb with hb | hb
  all_goals rw [hb]; constructor <;> linarith only [hA.1,hA.2,hy.1,hy.2]

/-- Standard POST-LN block, including the inclusive cache birth. This is a
local block invocation on the supplied physical vector and supplied cache. -/
noncomputable def step {p t d : ℕ} (eps K : ℚ) (head : Head p d)
    (g : Groups.Group p 1) (past : Cache t d) (u : Phys p) :=
  standardBlock eps K head 0 g.A g.C g.D past u

theorem init_physical {p t d : ℕ} (L : Layout p) (eps K : ℚ)
    (heps : 0 < eps) (hK : 0 < K) (head : Head p d) (past : Cache t d)
    (v : Vec p) {a : ℝ} (ha : 0 < a) :
    ∃ b : ℝ, 0 < b ∧ step eps K head (initGroup L) past (a • pair v) =
      (b • pair (initTarget L v), appendKV past (bornKV head (a • pair v))) := by
  refine ⟨nextScale eps K (initGroup L).A (initGroup L).C (initGroup L).D a v,
    nextScale_pos heps hK _ _ _ ha v, ?_⟩
  apply Prod.ext
  · rw [step, standardBlock_pair (by have := NoPELayout.physical_min (nl L); omega) heps hK _ _ _ _ _ ha]
    exact congrArg (fun z : Vec p => nextScale eps K (initGroup L).A (initGroup L).C (initGroup L).D a v • pair z) (init_eval L v)
  · rfl

theorem horner_physical {p t d : ℕ} (L : Layout p) (eps K : ℚ)
    (heps : 0 < eps) (hK : 0 < K) (head : Head p d) (past : Cache t d)
    (v : Vec p) {a : ℝ} (ha : 0 < a) :
    ∃ b : ℝ, 0 < b ∧ step eps K head (hornerGroup L) past (a • pair v) =
      (b • pair (hornerTarget L v), appendKV past (bornKV head (a • pair v))) := by
  refine ⟨nextScale eps K (hornerGroup L).A (hornerGroup L).C (hornerGroup L).D a v,
    nextScale_pos heps hK _ _ _ ha v, ?_⟩
  apply Prod.ext
  · rw [step, standardBlock_pair (by have := NoPELayout.physical_min (nl L); omega) heps hK _ _ _ _ _ ha]
    exact congrArg (fun z : Vec p => nextScale eps K (hornerGroup L).A (hornerGroup L).C (hornerGroup L).D a v • pair z) (horner_eval L v)
  · rfl

theorem cache_old {p t d : ℕ} (eps K : ℚ) (head : Head p d)
    (g : Groups.Group p 1) (past : Cache t d) (u : Phys p) (j : Fin t) :
    (step eps K head g past u).2 j.castSucc = past j :=
  standardBlock_cache_old eps K head 0 g.A g.C g.D past u j

theorem cache_current {p t d : ℕ} (eps K : ℚ) (head : Head p d)
    (g : Groups.Group p 1) (past : Cache t d) (u : Phys p) :
    (step eps K head g past u).2 (Fin.last t) = bornKV head u :=
  standardBlock_cache_current eps K head 0 g.A g.C g.D past u


/-- The first digit consumes A after initialization consumed B. This is
one digit only, with a Boolean input port; no digital reciprocal algorithm
or digit-production loop is being assumed proved. -/
theorem init_horner_values {p : ℕ} (L : Layout p) (v : Vec p)
    (hh : v (h L) = 1) (hA : 0 ≤ v (obsA L) ∧ v (obsA L) ≤ 1)
    (hdigit : v (digit L) = 0 ∨ v (digit L) = 1) :
    let w := hornerTarget L (initTarget L v)
    w (h L) = 1 ∧ w (x L) = 1-v (obsB L) ∧
      w (y L) = v (digit L)*v (obsA L)/2 ∧
      w (obsA L) = v (obsA L) ∧ w (obsB L) = v (obsB L) := by
  dsimp only
  have hc : initTarget L v (h L) = 1 := (init_ports L v).2.2 0 |>.trans hh
  have hAp := (init_ports L v).2.2 19
  have hBp := (init_ports L v).2.2 20
  have hd : initTarget L v (digit L) = v (digit L) := by
    simp [initTarget,digit,x,y]
  have hy := horner_value L (initTarget L v) hc (by rwa [hAp]) (by rwa [hd])
  rw [(init_ports L v).2.1,hd,hAp,zero_add] at hy
  refine ⟨(horner_public L _ 0).trans hc, ?_, hy,
    (horner_public L _ 19).trans hAp, (horner_public L _ 20).trans hBp⟩
  rw [horner_keeps L _ _ (by simp [x,y]),(init_ports L v).1,hh]

/-- Two actual standard blocks with separate old layer caches. Their
weights and count are fixed before seeing either observations or the digit.
This local two-block fragment has not been merged into the loader network. -/
theorem init_horner_physical {p t d : ℕ} (L : Layout p) (eps K : ℚ)
    (heps : 0 < eps) (hK : 0 < K) (heads : ℕ → Head p d) (past : ℕ → Cache t d)
    (v : Vec p) {a : ℝ} (ha : 0 < a) :
    ∃ b : ℝ, 0 < b ∧
      (Groups.runStandard eps K heads past [initGroup L,hornerGroup L] 0 (a • pair v)).1 =
        b • pair (hornerTarget L (initTarget L v)) ∧
      (Groups.runStandard eps K heads past [initGroup L,hornerGroup L] 0 (a • pair v)).2.length = 2 := by
  refine ⟨Groups.runScale eps K [initGroup L,hornerGroup L] a v,
    Groups.runScale_pos eps K heps hK _ ha v, ?_, ?_⟩
  · rw [Groups.runStandard_pair (by have := NoPELayout.physical_min (nl L); omega)
      eps K heps hK _ _ _ _ ha]
    simp only [Groups.run,init_eval,horner_eval]
  · exact Groups.runStandard_cache_count eps K heads past _ 0 _

/-- A physical port contract; the quotient appears only in the theorem. -/
theorem init_physical_ports {p t d : ℕ} (L : Layout p) (eps K : ℚ)
    (heps : 0 < eps) (hK : 0 < K) (head : Head p d) (past : Cache t d)
    (v : Vec p) {a : ℝ} (ha : 0 < a) (hh : v (h L) = 1) :
    let u := (step eps K head (initGroup L) past (a • pair v)).1
    0 < u (.inl (h L)) ∧
      u (.inl (x L)) / u (.inl (h L)) = 1-v (obsB L) ∧
      u (.inl (y L)) = 0 ∧
      u (.inl (obsA L)) / u (.inl (h L)) = v (obsA L) ∧
      u (.inl (obsB L)) / u (.inl (h L)) = v (obsB L) := by
  dsimp only
  obtain ⟨b,hb,he⟩ := init_physical L eps K heps hK head past v ha
  have hf := congrArg Prod.fst he
  have hc : initTarget L v (h L) = 1 := (init_ports L v).2.2 0 |>.trans hh
  have hr (i : Fin p) := RepeatCallerHandoff.coordinate_ratio (h L) i
    (initTarget L v) hb hc _ hf
  have hp : 0 < (step eps K head (initGroup L) past (a • pair v)).1 (.inl (h L)) := by
    rw [hf]; change 0 < b * initTarget L v (h L); rwa [hc,mul_one]
  refine ⟨hp, (hr (x L)).trans ?_, ?_, (hr (obsA L)).trans ((init_ports L v).2.2 19),
    (hr (obsB L)).trans ((init_ports L v).2.2 20)⟩
  · rw [(init_ports L v).1,hh]
  · rw [hf]; change b * initTarget L v (y L) = 0
    rw [(init_ports L v).2.1,mul_zero]

theorem horner_physical_ports {p t d : ℕ} (L : Layout p) (eps K : ℚ)
    (heps : 0 < eps) (hK : 0 < K) (head : Head p d) (past : Cache t d)
    (v : Vec p) {a : ℝ} (ha : 0 < a) (hh : v (h L) = 1)
    (hA : 0 ≤ v (obsA L) ∧ v (obsA L) ≤ 1)
    (hdigit : v (digit L) = 0 ∨ v (digit L) = 1) :
    let u := (step eps K head (hornerGroup L) past (a • pair v)).1
    0 < u (.inl (h L)) ∧
      u (.inl (y L)) / u (.inl (h L)) = (v (y L)+v (digit L)*v (obsA L))/2 ∧
      u (.inl (obsA L)) / u (.inl (h L)) = v (obsA L) ∧
      u (.inl (obsB L)) / u (.inl (h L)) = v (obsB L) := by
  dsimp only
  obtain ⟨b,hb,he⟩ := horner_physical L eps K heps hK head past v ha
  have hf := congrArg Prod.fst he
  have hc : hornerTarget L v (h L) = 1 := (horner_public L v 0).trans hh
  have hr (i : Fin p) := RepeatCallerHandoff.coordinate_ratio (h L) i
    (hornerTarget L v) hb hc _ hf
  have hp : 0 < (step eps K head (hornerGroup L) past (a • pair v)).1 (.inl (h L)) := by
    rw [hf]; change 0 < b * hornerTarget L v (h L); rwa [hc,mul_one]
  exact ⟨hp, (hr (y L)).trans (horner_value L v hh hA hdigit),
    (hr (obsA L)).trans (horner_public L v 19), (hr (obsB L)).trans (horner_public L v 20)⟩

/-- Explicit boundary-composition contract. The INPUT is the actual reached
R35 ISSUE state, with no coordinate injection. The OUTPUT is a new local
consumer invocation with a supplied cache. This is NOT a theorem that the
consumer is a layer/pass of the same network that produced that input. -/
theorem raw_local_init_contract {p n t d : ℕ} (L : Layout p) (eps c K : ℚ)
    (heps : 0 < eps) (hK : 0 < K) (hc : -1 ≤ (c : ℝ) ∧ (c : ℝ) ≤ 1)
    (hn : 2 ≤ n) (seed : Phys p) (bits : Fin n → Bool)
    (head : Head p d) (past : Cache t d) :
    let q := RepeatCallerExecution.resume
    let G := DispatchMergeBudget.gain L (23/100) eps q
    let bs := DispatchMergeNetwork.network L eps G c (23/100) q heps
    let out := DispatchMergeNetwork.result L eps G c (23/100) q heps
      (DispatchMergeReadEntry.terminal L eps G c q heps seed bits)
    let ret := DispatchMergeReturnResult.after L eps G c q heps seed bits 2
    let s₂ := Prefill.continueRun bs (Prefill.continueRun bs ret 1) 1
    let u := (step eps K head (initGroup L) past s₂.hidden).1
    0 < u (.inl (h L)) ∧
      u (.inl (x L)) / u (.inl (h L)) =
        1-out (.inl (DispatchMergeMarkers.reg L 16))/out (.inl (h L)) ∧
      u (.inl (y L)) = 0 ∧
      u (.inl (obsA L)) / u (.inl (h L)) =
        out (.inl (DispatchMergeMarkers.reg L 15))/out (.inl (h L)) ∧
      u (.inl (obsB L)) / u (.inl (h L)) =
        out (.inl (DispatchMergeMarkers.reg L 16))/out (.inl (h L)) := by
  dsimp only
  obtain ⟨a,b,w,z,_,hb,_,_,_,he,_,hz,_,_,hA,hB,_,_,_⟩ :=
    RepeatCallerHandoff.raw_handoff L eps c heps hc hn seed bits
  rw [he]
  have hp := init_physical_ports L eps K heps hK head past z hb.1 hz.carrier
  dsimp only at hp
  refine ⟨hp.1, hp.2.1.trans ?_, hp.2.2.1, hp.2.2.2.1.trans hA, hp.2.2.2.2.trans hB⟩
  exact congrArg (fun v : ℝ => 1-v) hB

end Coconut.DivisionConsumer
