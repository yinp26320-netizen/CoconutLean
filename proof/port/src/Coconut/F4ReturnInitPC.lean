import Coconut.DivisionConsumer

/-! The F.4 initialization instruction in the existing merge tail. The guard
lives in the existing final group and retains the two normalizations and
the layer count. -/
namespace Coconut.F4ReturnInitPC

open ReturnSlots FiniteCircuit
open DivisionConsumer (h x y obsA obsB)
set_option maxHeartbeats 4000000

def ratioPC : Fin 15 := 10

/-- Projection for the two division fields at paper offsets 17 and 18. -/
def paperDivisionPort {p : ℕ} (L : Layout p) (i : {j : ℕ // j = 17 ∨ j = 18}) : Fin p :=
  if i.val = 17 then x L else y L

theorem paperDivisionPort_indices {p : ℕ} (L : Layout p) :
    paperDivisionPort L ⟨17, Or.inl rfl⟩ = x L ∧ paperDivisionPort L ⟨18, Or.inr rfl⟩ = y L ∧
    (x L).val = NoPELayout.analogStart (nl L) + 10 ∧
    (y L).val = NoPELayout.analogStart (nl L) + 11 :=
  ⟨rfl, rfl, rfl, rfl⟩

abbrev pc {p : ℕ} (L : Layout p) (q : Fin 15) := PrepareSlots.pc (pl L) q

def oldRows {p : ℕ} (L : Layout p) := (DispatchMergeFront.fend L).A

noncomputable def oldValue {p : ℕ} (L : Layout p) (v : Vec p) : Vec p :=
  Groups.eval (DispatchMergeFront.fend L) v

def xDelta {p : ℕ} (L : Layout p) : Fin p → ℚ :=
  oldRows L (h L) - oldRows L (obsB L) - oldRows L (x L)

def yDelta {p : ℕ} (L : Layout p) : Fin p → ℚ := oldRows L (y L)

def pcWeight {p : ℕ} (L : Layout p) (next : Fin 15) (i : Fin p) : ℚ :=
  (if i = pc L next then 1 else 0) - (if i = pc L ratioPC then 1 else 0)

def bias {p : ℕ} (L : Layout p) (G : ℚ) : Fin p → ℚ :=
  G • (basis (pc L ratioPC) - basis (h L))

/-- Replace the final group at the same width, with a one-hot control update
and two ReLUs for the two nonnegative write corrections at the entry. -/
def initGuard {p : ℕ} (L : Layout p) (G : ℚ) (next : Fin 15) : Groups.Group p 2 where
  A i := oldRows L i + pcWeight L next i • basis (pc L ratioPC)
  C := ![xDelta L + bias L G, yDelta L + bias L G]
  D i := ![if i = x L then 1 else 0, if i = y L then -1 else 0]

private theorem oldValue_row {p : ℕ} (L : Layout p) (v : Vec p) (i : Fin p) :
    oldValue L v i = dot (oldRows L i) v := by
  change dot (oldRows L i) v + dot (0 : Fin 2 → ℚ) _ = _
  rw [dot_zero, add_zero]

private theorem xDelta_eval {p : ℕ} (L : Layout p) (v : Vec p) :
    dot (xDelta L) v = oldValue L v (h L) - oldValue L v (obsB L) - oldValue L v (x L) := by
  rw [xDelta, dot_sub, dot_sub]
  simp only [oldValue_row]

private theorem yDelta_eval {p : ℕ} (L : Layout p) (v : Vec p) :
    dot (yDelta L) v = oldValue L v (y L) := (oldValue_row L v (y L)).symm

theorem eval_coord {p : ℕ} (L : Layout p) (G : ℚ) (next : Fin 15) (v : Vec p) (i : Fin p) :
    Groups.eval (initGuard L G next) v i =
      oldValue L v i + (pcWeight L next i : ℝ) * v (pc L ratioPC) +
        (if i = x L then relu (dot (xDelta L) v + dot (bias L G) v) else 0) -
        (if i = y L then relu (dot (yDelta L) v + dot (bias L G) v) else 0) := by
  change dot ((initGuard L G next).A i) v +
     dot ((initGuard L G next).D i) (fun j => relu (dot ((initGuard L G next).C j) v)) = _
  rw [show dot ((initGuard L G next).A i) v =
      oldValue L v i + (pcWeight L next i : ℝ) * v (pc L ratioPC) by
    rw [oldValue_row]
    simp only [initGuard, dot_add, dot_smul, dot_basis]]
  have hd : dot ((initGuard L G next).D i) (fun j => relu (dot ((initGuard L G next).C j) v)) =
      (if i = x L then relu (dot (xDelta L) v + dot (bias L G) v) else 0) -
        (if i = y L then relu (dot (yDelta L) v + dot (bias L G) v) else 0) := by
    by_cases hx : i = x L <;> by_cases hy : i = y L <;>
      simp [initGuard, dot, Fin.sum_univ_two, hx, hy, sub_eq_add_neg, add_mul, Finset.sum_add_distrib]
  rw [hd]
  ring

theorem init_guard_off {p : ℕ} (L : Layout p) (G : ℚ) (next : Fin 15) (v : Vec p)
    (hpc : v (pc L ratioPC) = 0)
    (hx : dot (xDelta L) v ≤ (G : ℝ) * v (h L))
    (hy : dot (yDelta L) v ≤ (G : ℝ) * v (h L)) :
    Groups.eval (initGuard L G next) v = oldValue L v := by
  have hb : dot (bias L G) v = -((G : ℝ)*v (h L)) := by
    simp [bias, dot_smul, dot_sub, dot_basis, hpc]
  funext i
  rw [eval_coord, hpc, hb, relu_of_nonpos (by linarith only [hx]),
    relu_of_nonpos (by linarith only [hy])]
  simp

theorem init_guard_on {p : ℕ} (L : Layout p) (G : ℚ) (next : Fin 15) (v : Vec p)
    (hpc : v (pc L ratioPC) = v (h L))
    (hx : 0 ≤ dot (xDelta L) v)
    (hy : 0 ≤ dot (yDelta L) v) :
    Groups.eval (initGuard L G next) v = fun i =>
      DivisionConsumer.initTarget L (oldValue L v) i +
        (pcWeight L next i : ℝ) * v (h L) := by
  have hb : dot (bias L G) v = 0 := by
    simp [bias, dot_smul, dot_sub, dot_basis, hpc]
  have hxy : x L ≠ y L := by
    intro he
    exact (by decide : (0 : Fin 6) ≠ 1) ((DivisionConsumer.slot_inj L 0 1).mp he)
  funext i
  rw [eval_coord, hb, add_zero, add_zero, relu_of_nonneg hx, relu_of_nonneg hy,
    xDelta_eval, yDelta_eval, hpc]
  unfold DivisionConsumer.initTarget
  by_cases hix : i = x L
  · subst i
    simp only [hxy, if_true, if_false, sub_zero]
    ring
  · by_cases hiy : i = y L
    · subst i
      simp only [hix, if_true, if_false, add_zero]
      ring
    · simp [hix, hiy]

theorem init_physical_off {p : ℕ} (L : Layout p) (eps K G : ℚ) (next : Fin 15)
    (hp : 0 < p) (heps : 0 < eps) (hK : 0 < K) (v : Vec p) {a : ℝ} (ha : 0 < a)
    (hpc : v (pc L ratioPC) = 0)
    (hx : dot (xDelta L) v ≤ (G : ℝ) * v (h L))
    (hy : dot (yDelta L) v ≤ (G : ℝ) * v (h L)) :
    Groups.runBlocks eps K [initGuard L G next] (a • pair v) =
      Groups.runBlocks eps K [DispatchMergeFront.fend L] (a • pair v) := by
  simp only [Groups.runBlocks, computationBlock_pair hp heps hK _ _ _ ha]
  have he := init_guard_off L G next v hpc hx hy
  change source (initGuard L G next).A (initGuard L G next).C (initGuard L G next).D v =
    source (DispatchMergeFront.fend L).A (DispatchMergeFront.fend L).C
      (DispatchMergeFront.fend L).D v at he
  unfold nextScale
  rw [he]

def mergePrefix {p : ℕ} (L : Layout p) (theta : ℚ) :=
  DispatchMergeCommit.selectedPrefix L theta ++
    DispatchMergeOrdinary.groups L (DispatchMergeCommit.radius L theta) ratioPC

def guardBudget {p : ℕ} (L : Layout p) (theta : ℚ) : ℚ :=
  1 + GroupBudget.radius (mergePrefix L theta) *
    (UnifiedMask.budget (xDelta L) + UnifiedMask.budget (yDelta L))

private theorem prefix_before {p : ℕ} (L : Layout p) (theta : ℚ) (v : Vec p)
    (i : Fin p) (hi : i.val < start L) :
    Groups.run (mergePrefix L theta) v i = DispatchMergeCommit.selected L theta v i := by
  have hselected : Groups.run (DispatchMergeCommit.selectedPrefix L theta) v =
      DispatchMergeCommit.selected L theta v := by
    rw [DispatchMergeCommit.selectedPrefix, Groups.run_append]
    rfl
  rw [mergePrefix, Groups.run_append, hselected]
  exact DispatchMergeOrdinary.groups_before L (DispatchMergeCommit.radius L theta) ratioPC
    (DispatchMergeCommit.selected L theta v) i hi

theorem prefix_pc {p : ℕ} (L : Layout p) (theta : ℚ) (v : Vec p) (q : Fin 15) :
    Groups.run (mergePrefix L theta) v (pc L q) = v (pc L q) := by
  have hi := persistent_before L _ (PrepareSlots.pc_before (pl L) q)
  exact (prefix_before L theta v (pc L q) hi).trans
    ((DispatchMergeCommit.selected_before L theta v (pc L q) hi).trans
      (DispatchMergeCompatible.pending_pc L theta v q))

theorem prefix_carrier {p : ℕ} (L : Layout p) (theta : ℚ) (v : Vec p) :
    Groups.run (mergePrefix L theta) v (h L) = v (h L) := by
  have hi : (SeedSlots.reg L.base 0).val < start L :=
    persistent_before L _ (SeedSlots.reg_before L.base 0)
  exact (prefix_before L theta v (SeedSlots.reg L.base 0) hi).trans
    (DispatchMergeCommit.selected_carrier L theta v)

theorem prefix_guard_bounds {p : ℕ} (L : Layout p) (theta : ℚ) (v : Vec p)
    (hv : WaitClock.Box v) (hh : v (h L) = 1) :
    let w := Groups.run (mergePrefix L theta) v
    dot (xDelta L) w ≤ (guardBudget L theta : ℝ) * w (h L) ∧
    dot (yDelta L) w ≤ (guardBudget L theta : ℝ) * w (h L) := by
  let R := GroupBudget.radius (mergePrefix L theta)
  let w := Groups.run (mergePrefix L theta) v
  have hw := GroupBudget.prefix_bound (mergePrefix L theta) v hv (mergePrefix L theta).length
  rw [List.take_length] at hw
  have hR : 0 ≤ (R : ℝ) := by
    exact_mod_cast le_trans (by norm_num : (0 : ℚ) ≤ 1) (GroupBudget.radius_one (mergePrefix L theta))
  have hx := (le_abs_self _).trans (GroupBudget.row_scaled (xDelta L) hR w hw)
  have hy := (le_abs_self _).trans (GroupBudget.row_scaled (yDelta L) hR w hw)
  have hbX : 0 ≤ (UnifiedMask.budget (xDelta L) : ℝ) := by
    exact_mod_cast UnifiedMask.budget_nonneg (xDelta L)
  have hbY : 0 ≤ (UnifiedMask.budget (yDelta L) : ℝ) := by
    exact_mod_cast UnifiedMask.budget_nonneg (yDelta L)
  have hh' : w (h L) = 1 := (prefix_carrier L theta v).trans hh
  change dot (xDelta L) w ≤ (guardBudget L theta : ℝ) * w (h L) ∧
    dot (yDelta L) w ≤ (guardBudget L theta : ℝ) * w (h L)
  rw [hh', mul_one, guardBudget]
  push_cast
  change dot (xDelta L) w ≤ 1 + (R : ℝ) * _ ∧ dot (yDelta L) w ≤ 1 + (R : ℝ) * _
  exact ⟨by nlinarith only [mul_nonneg hR hbY, hx], by nlinarith only [mul_nonneg hR hbX, hy]⟩

def groups {p : ℕ} (L : Layout p) (theta G : ℚ) (next : Fin 15) :=
  mergePrefix L theta ++ [initGuard L G next]

def network {p : ℕ} (L : Layout p) (eps K c theta G : ℚ) (next : Fin 15)
    (heps : 0 < eps) : CausalNetwork.Network p 2 p 2 :=
  BootSampleNetwork.withTail (sl L) eps K c heps (groups L theta G next)

def compiledNetwork {p : ℕ} (L : Layout p) (eps K c theta : ℚ) (next : Fin 15)
    (heps : 0 < eps) : CausalNetwork.Network p 2 p 2 :=
  network L eps K c theta (guardBudget L theta) next heps

theorem prefix_physical_off {p : ℕ} (L : Layout p) (eps K theta G : ℚ) (next : Fin 15)
    (hp : 0 < p) (heps : 0 < eps) (hK : 0 < K) (v : Vec p) {a : ℝ} (ha : 0 < a)
    (hpc : Groups.run (mergePrefix L theta) v (pc L ratioPC) = 0)
    (hx : dot (xDelta L) (Groups.run (mergePrefix L theta) v) ≤
      (G : ℝ) * Groups.run (mergePrefix L theta) v (h L))
    (hy : dot (yDelta L) (Groups.run (mergePrefix L theta) v) ≤
      (G : ℝ) * Groups.run (mergePrefix L theta) v (h L)) :
    Groups.runBlocks eps K (groups L theta G next) (a • pair v) =
      Groups.runBlocks eps K (DispatchMergeCommit.groups L theta ratioPC) (a • pair v) := by
  change Groups.runBlocks eps K (mergePrefix L theta ++ [initGuard L G next]) (a • pair v) =
    Groups.runBlocks eps K (mergePrefix L theta ++ [DispatchMergeFront.fend L]) (a • pair v)
  rw [Groups.runBlocks_append, Groups.runBlocks_append,
    Groups.runBlocks_pair hp eps K heps hK _ ha]
  exact init_physical_off L eps K G next hp heps hK _ (Groups.runScale_pos eps K heps hK _ ha v)
    hpc hx hy

theorem groups_length {p : ℕ} (L : Layout p) (theta G : ℚ) (next : Fin 15) :
    (groups L theta G next).length = (DispatchMergeCommit.groups L theta ratioPC).length := by
  simp only [groups, mergePrefix, DispatchMergeCommit.groups, List.length_append, List.length_singleton]

theorem compiled_prefix_off {p : ℕ} (L : Layout p) (eps K theta : ℚ) (next : Fin 15)
    (hp : 0 < p) (heps : 0 < eps) (hK : 0 < K) (v : Vec p) {a : ℝ} (ha : 0 < a)
    (hv : WaitClock.Box v) (hh : v (h L) = 1) (hpc : v (pc L ratioPC) = 0) :
    Groups.runBlocks eps K (groups L theta (guardBudget L theta) next) (a • pair v) =
      Groups.runBlocks eps K (DispatchMergeCommit.groups L theta ratioPC) (a • pair v) :=
  prefix_physical_off L eps K theta (guardBudget L theta) next hp heps hK v ha
    ((prefix_pc L theta v ratioPC).trans hpc)
    (prefix_guard_bounds L theta v hv hh).1 (prefix_guard_bounds L theta v hv hh).2

theorem raw_prefill_tokens_hidden {p n : ℕ} (L : Layout p) (eps K c theta : ℚ) (next : Fin 15)
    (heps : 0 < eps) (hK : 0 < K) (hc : -1 ≤ (c : ℝ) ∧ (c : ℝ) ≤ 1)
    (seed : Phys p) (tokens : Fin (n+1) → BosProtocol.Token)
    (ht : ∀ j, tokens j = .bos ↔ j.val = 0) :
    let prompt := fun j => BosProtocol.embed (nl L).base.reader.base (tokens j)
    (Prefill.prefill (compiledNetwork L eps K c theta next heps) seed prompt).hidden =
      (Prefill.prefill (DispatchMergeNetwork.network L eps K c theta ratioPC heps) seed prompt).hidden := by
  let v := BootTransition.profile (nl L) c (BosRead.fingerprint n) false
  let a := nextScale eps K (Initialization.matrix (nl L).base c) (0 : Matrix (Fin 0) (Fin p) ℚ) 0
    (BosBounds.kappa p eps K n)
    (BosBounds.profile (nl L).base.reader.base (tokens (Fin.last n)) n)
  have ha : 0 < a := nextScale_pos heps hK _ _ _ (BosBounds.kappa_pos heps hK n) _
  have hp : 0 < p := (ReturnSource.reg (pl L) 0).isLt
  let gs := groups L theta (guardBudget L theta) next
  let old := DispatchMergeCommit.groups L theta ratioPC
  change (Prefill.prefill (BootSampleNetwork.withTail (sl L) eps K c heps gs) seed _).hidden =
    (Prefill.prefill (BootSampleNetwork.withTail (sl L) eps K c heps old) seed _).hidden
  rw [BootSampleNetwork.prefill_tail (sl L) eps K c heps hK gs seed tokens ht,
    BootSampleNetwork.prefill_tail (sl L) eps K c heps hK old seed tokens ht]
  change Groups.runScale eps K gs a v • pair (Groups.run gs v) =
    Groups.runScale eps K old a v • pair (Groups.run old v)
  rw [← Groups.runBlocks_pair hp eps K heps hK gs ha v,
    ← Groups.runBlocks_pair hp eps K heps hK old ha v]
  exact compiled_prefix_off L eps K theta next hp heps hK v ha
    (UnifiedInput.profile_box (sl L) c _ false hc (UnifiedInput.fingerprint_box n))
    (BootTransition.profile_front (nl L) c _ false 0)
    (ReturnInput.profile_inactive L c _ false ratioPC (by decide) (by decide))

theorem raw_prompt_prefix_hidden {p n m : ℕ} (L : Layout p) (eps K c theta : ℚ) (next : Fin 15)
    (heps : 0 < eps) (hK : 0 < K) (hc : -1 ≤ (c : ℝ) ∧ (c : ℝ) ≤ 1)
    (seed : Phys p) (bits : Fin n → Bool) (hm : m+1 ≤ n+2) :
    let prompt := fun j : Fin (m+1) => BosProtocol.embed (nl L).base.reader.base
      (BootSampleInput.prompt bits (Fin.castLE hm j))
    (Prefill.prefill (compiledNetwork L eps K c theta next heps) seed prompt).hidden =
      (Prefill.prefill (DispatchMergeNetwork.network L eps K c theta ratioPC heps) seed prompt).hidden :=
  raw_prefill_tokens_hidden L eps K c theta next heps hK hc seed
    (fun j => BootSampleInput.prompt bits (Fin.castLE hm j))
    (fun j => BootSampleInput.prompt_bos bits (Fin.castLE hm j))

theorem raw_empty_prefix_hidden {p : ℕ} (L : Layout p) (eps K c theta : ℚ) (next : Fin 15)
    (heps : 0 < eps) (seed : Phys p) (prompt : Fin 0 → Phys p) :
    (Prefill.prefill (compiledNetwork L eps K c theta next heps) seed prompt).hidden =
      (Prefill.prefill (DispatchMergeNetwork.network L eps K c theta ratioPC heps) seed prompt).hidden := by
  have hseed (bs : CausalNetwork.Network p 2 p 2) : (Prefill.prefill bs seed prompt).hidden = seed :=
    Prefill.empty_first_input bs seed prompt
  exact (hseed (compiledNetwork L eps K c theta next heps)).trans
    (hseed (DispatchMergeNetwork.network L eps K c theta ratioPC heps)).symm

theorem raw_prefill_hidden {p n : ℕ} (L : Layout p) (eps K c theta : ℚ) (next : Fin 15)
    (heps : 0 < eps) (hK : 0 < K) (hc : -1 ≤ (c : ℝ) ∧ (c : ℝ) ≤ 1)
    (seed : Phys p) (bits : Fin n → Bool) :
    let prompt := fun j => BosProtocol.embed (nl L).base.reader.base (BootSampleInput.prompt bits j)
    (Prefill.prefill (compiledNetwork L eps K c theta next heps) seed prompt).hidden =
      (Prefill.prefill (DispatchMergeNetwork.network L eps K c theta ratioPC heps) seed prompt).hidden :=
  raw_prefill_tokens_hidden L eps K c theta next heps hK hc seed
    (BootSampleInput.prompt bits) (BootSampleInput.prompt_bos bits)

private theorem public_ne_pc {p : ℕ} (L : Layout p) (i : Fin 24) (q : Fin 15) :
    ReturnSource.reg (pl L) i ≠ pc L q := by
  have hr := ReadySlots.control_range (PrepareSlots.rl (pl L))
    ⟨q.val, lt_of_lt_of_le q.isLt (pl L).controls⟩
  have hi := i.isLt
  intro he
  have he' := congrArg Fin.val he
  change i.val = (pc L q).val at he'
  change 24 ≤ (pc L q).val ∧ _ at hr
  omega

private theorem slot_ne_pc {p : ℕ} (L : Layout p) (i : Fin 6) (q : Fin 15) :
    DivisionConsumer.slot L i ≠ pc L q := by
  have hr := ReadySlots.control_range (PrepareSlots.rl (pl L))
    ⟨q.val, lt_of_lt_of_le q.isLt (pl L).controls⟩
  have ha := NoPELayout.analog_range (nl L)
    ⟨10+i.val, by have := (nl L).analog_ge; have := i.isLt; omega⟩
  have hb := ReadySlots.bounds (PrepareSlots.rl (pl L))
  intro he
  have he' := congrArg Fin.val he
  change (DivisionConsumer.slot L i).val = (pc L q).val at he'
  change _ ∧ (pc L q).val < NoPELayout.digitalStart (nl L) at hr
  change NoPELayout.analogStart (nl L) ≤ (DivisionConsumer.slot L i).val ∧ _ at ha
  have ht := hb.2.2.1.trans (hb.2.2.2.1.trans ha.1)
  rw [he'] at ht
  exact (not_lt_of_ge ht) hr.2

private theorem slot_not_control {p : ℕ} (L : Layout p) (i : Fin 6) :
    ¬ PrepareSource.InControl (pl L) (DivisionConsumer.slot L i) := by
  intro hi
  have ha := NoPELayout.analog_range (nl L)
    ⟨10+i.val, by have := (nl L).analog_ge; have := i.isLt; omega⟩
  have hb := ReadySlots.bounds (PrepareSlots.rl (pl L))
  change _ ∧ (DivisionConsumer.slot L i).val < NoPELayout.digitalStart (nl L) at hi
  change NoPELayout.analogStart (nl L) ≤ (DivisionConsumer.slot L i).val ∧ _ at ha
  exact (not_lt_of_ge (hb.2.2.1.trans (hb.2.2.2.1.trans ha.1))) hi.2

noncomputable def ratioTarget {p : ℕ} (L : Layout p) (next : Fin 15) (v : Vec p) : Vec p :=
  fun i => DivisionConsumer.initTarget L v i + (pcWeight L next i : ℝ)

theorem ratioTarget_ports {p : ℕ} (L : Layout p) (next : Fin 15) (v : Vec p) :
    ratioTarget L next v (x L) = v (h L) - v (obsB L) ∧
      ratioTarget L next v (y L) = 0 ∧
      ∀ i : Fin 24, ratioTarget L next v (ReturnSource.reg (pl L) i) = v (ReturnSource.reg (pl L) i) := by
  obtain ⟨hx, hy, hPublic⟩ := DivisionConsumer.init_ports L v
  refine ⟨?_, ?_, ?_⟩
  · simp only [ratioTarget, hx, pcWeight, slot_ne_pc, if_false, sub_self, Rat.cast_zero, add_zero]
  · simp only [ratioTarget, hy, pcWeight, slot_ne_pc, if_false, sub_self, Rat.cast_zero, add_zero]
  · intro i
    simp only [ratioTarget, hPublic, pcWeight, public_ne_pc, if_false, sub_self, Rat.cast_zero, add_zero]

theorem ratioTarget_control {p : ℕ} (L : Layout p) (next : Fin 15) (v : Vec p)
    (hv : PrepareData.Control (pl L) v ratioPC) :
    PrepareData.Control (pl L) (ratioTarget L next v) next := by
  intro i hi
  have hx : i ≠ x L := by intro he; subst i; exact slot_not_control L 0 hi
  have hy : i ≠ y L := by intro he; subst i; exact slot_not_control L 1 hi
  have hpc := hv i hi
  change v i = (if i = pc L ratioPC then 1 else 0) at hpc
  change ratioTarget L next v i = if i = pc L next then 1 else 0
  rw [ratioTarget, DivisionConsumer.initTarget, if_neg hx, if_neg hy, hpc]
  unfold pcWeight
  rw [Rat.cast_sub]
  split_ifs <;> norm_num

theorem ratioTarget_frame {p : ℕ} (L : Layout p) (next : Fin 15) (v : Vec p) (i : Fin p)
    (hx : i ≠ x L) (hy : i ≠ y L) (hpc : i ≠ pc L ratioPC) (hnext : i ≠ pc L next) :
    ratioTarget L next v i = v i := by
  simp [ratioTarget, DivisionConsumer.initTarget, pcWeight, hx, hy, hpc, hnext]

theorem init_guard_ports {p : ℕ} (L : Layout p) (G : ℚ) (next : Fin 15) (v : Vec p)
    (hpc : v (pc L ratioPC) = v (h L)) (hx : 0 ≤ dot (xDelta L) v) (hy : 0 ≤ dot (yDelta L) v) :
    let z := Groups.eval (initGuard L G next) v
    let w := oldValue L v
    z (x L) = w (h L) - w (obsB L) ∧ z (y L) = 0 ∧
      ∀ i : Fin 24, z (ReturnSource.reg (pl L) i) = w (ReturnSource.reg (pl L) i) := by
  dsimp only
  rw [init_guard_on L G next v hpc hx hy]
  obtain ⟨hX, hY, hPublic⟩ := DivisionConsumer.init_ports L (oldValue L v)
  refine ⟨?_, ?_, ?_⟩
  · simp only [hX, pcWeight, slot_ne_pc, if_false, sub_self, Rat.cast_zero, zero_mul, add_zero]
  · simp only [hY, pcWeight, slot_ne_pc, if_false, sub_self, Rat.cast_zero, zero_mul, add_zero]
  · intro i
    simp only [hPublic, pcWeight, public_ne_pc, if_false, sub_self, Rat.cast_zero, zero_mul, add_zero]

theorem ratio_stationary {p : ℕ} (L : Layout p) (theta : ℚ) (v : Vec p)
    (hv : PrepareData.State (pl L) ratioPC v) :
    Groups.run (DispatchMergeCommit.groups L theta ratioPC) v = v := by
  rw [DispatchMergeCompatible.state L theta ratioPC ratioPC v hv (by decide),
    ReturnCompatible.state_off L theta v ratioPC hv (by decide)]
  have hr := SeedCompile.state_ready_zero L.base v ratioPC hv (by decide)
  have hpc13 : v (SeedSlots.pc L.base 13) = 0 := by
    simpa [ratioPC] using SeedCompile.state_pc L.base v ratioPC hv 13
  have hpc14 : v (SeedSlots.pc L.base 14) = 0 := by
    simpa [ratioPC] using SeedCompile.state_pc L.base v ratioPC hv 14
  have hquiet : PrepareCompile.Quiet (pl L) v := by
    intro j
    rw [PrepareData.control_pc (pl L) v ratioPC hv.control]
    apply if_neg
    fin_cases j <;> decide
  have hb : v (BootSampleSlots.boot (sl L)) = 0 := by
    rw [← PrepareCompile.pc_boot (pl L), PrepareData.control_pc (pl L) v ratioPC hv.control]
    rfl
  have hl : v (SampleSlots.pc (sl L) 0) = 0 := by
    rw [← PrepareCompile.pc_length (pl L), PrepareData.control_pc (pl L) v ratioPC hv.control]
    rfl
  have hs : v (SampleSlots.pc (sl L) 1) = 0 := by
    rw [← PrepareCompile.pc_sample (pl L), PrepareData.control_pc (pl L) v ratioPC hv.control]
    rfl
  rw [SeedCompile.compatible L.base theta v hv.idle hv.box hv.carrier hr hpc13 hpc14,
    PrepareCompile.compiled_old (pl L) theta v hv.idle hv.box hv.carrier hr hquiet,
    BootSampleCommit.step_sample _ theta v hb]
  exact BootSampleFlow.sample_stationary (sl L) theta v hv.idle hl hs (hv.box _) hv.bit hv.clean

/-- Execute the actual next pass of the replacement network. The two reader
caches here are fields of that pass's input state in the same network. -/
theorem continue_init {p t : ℕ} (L : Layout p) (eps K c theta G : ℚ) (next : Fin 15)
    (heps : 0 < eps) (hK : 0 < K)
    (s : FeedbackPrefix.State (network L eps K c theta G next heps) t)
    (hh : s.caches.1 1 = s.caches.1 0 ∧ s.caches.2.1 1 = s.caches.2.1 0)
    (v : Vec p) (hr : Initialization.Ready (nl L).base v) (hC : v (SampleSlots.reg (sl L) 9) = 0)
    {a : ℝ} (ha : 0 < a) (hs : s.hidden = a • pair v)
    (hpc : Groups.run (mergePrefix L theta) v (pc L ratioPC) = Groups.run (mergePrefix L theta) v (h L))
    (hx : 0 ≤ dot (xDelta L) (Groups.run (mergePrefix L theta) v))
    (hy : 0 ≤ dot (yDelta L) (Groups.run (mergePrefix L theta) v)) :
    let w := Groups.run (mergePrefix L theta) v
    ∃ b : ℝ, 0 < b ∧
      (Prefill.continueRun (network L eps K c theta G next heps) s 1).hidden =
        b • pair (fun i => DivisionConsumer.initTarget L (oldValue L w) i +
          (pcWeight L next i : ℝ) * w (h L)) := by
  obtain ⟨b, hb, he⟩ := WaitNetwork.reading_tail (sl L) eps K c heps hK
    (groups L theta G next) s.caches hh v hr hC ha
  change (CausalNetwork.pass (network L eps K c theta G next heps) s.caches (a • pair v)).1 =
    b • pair (Groups.run (groups L theta G next) v) at he
  refine ⟨b, hb, ?_⟩
  rw [SampleFeedback.continue_hidden]
  change (CausalNetwork.pass (network L eps K c theta G next heps) s.caches s.hidden).1 = _
  rw [hs, he, groups, Groups.run_append]
  change b • pair (Groups.eval (initGuard L G next) (Groups.run (mergePrefix L theta) v)) = _
  rw [init_guard_on L G next _ hpc hx hy]

/-- On the ratio entry, the old table is stationary. The replacement writes
the scratch initialization in the actual next pass and moves the one-hot PC. -/
theorem continue_ratio {p t : ℕ} (L : Layout p) (eps K c theta : ℚ) (next : Fin 15)
    (heps : 0 < eps) (hK : 0 < K)
    (s : FeedbackPrefix.State (compiledNetwork L eps K c theta next heps) t)
    (hh : s.caches.1 1 = s.caches.1 0 ∧ s.caches.2.1 1 = s.caches.2.1 0)
    (v : Vec p) (hv : PrepareData.State (pl L) ratioPC v)
    {a : ℝ} (ha : 0 < a) (hs : s.hidden = a • pair v)
    (hx : v (x L) ≤ 1-v (obsB L)) (hy : 0 ≤ v (y L)) :
    ∃ b : ℝ, 0 < b ∧
      (Prefill.continueRun (compiledNetwork L eps K c theta next heps) s 1).hidden =
        b • pair (ratioTarget L next v) := by
  let w := Groups.run (mergePrefix L theta) v
  have hw : oldValue L w = v := by
    have he := ratio_stationary L theta v hv
    change Groups.run (mergePrefix L theta ++ [DispatchMergeFront.fend L]) v = v at he
    rw [Groups.run_append] at he
    exact he
  have hwh : w (h L) = 1 := (prefix_carrier L theta v).trans hv.carrier
  have hpc : w (pc L ratioPC) = w (h L) := by
    rw [hwh]
    exact (prefix_pc L theta v ratioPC).trans (by
      rw [PrepareData.control_pc (pl L) v ratioPC hv.control]
      simp)
  have hx' : 0 ≤ dot (xDelta L) w := by
    have hc : v (h L) = 1 := hv.carrier
    rw [xDelta_eval, hw, hc]
    exact sub_nonneg.mpr hx
  have hy' : 0 ≤ dot (yDelta L) w := by rwa [yDelta_eval, hw]
  obtain ⟨b, hb, he⟩ := continue_init L eps K c theta (guardBudget L theta) next heps hK
    s hh v hv.initialized (hv.idle 9 (by decide)) ha hs hpc hx' hy'
  change (Prefill.continueRun (compiledNetwork L eps K c theta next heps) s 1).hidden =
    b • pair (fun i => DivisionConsumer.initTarget L (oldValue L w) i +
      (pcWeight L next i : ℝ) * w (h L)) at he
  exact ⟨b, hb, by simpa only [hw, hwh, mul_one, ratioTarget] using! he⟩

theorem continue_ratio_ports {p t : ℕ} (L : Layout p) (eps K c theta : ℚ) (next : Fin 15)
    (heps : 0 < eps) (hK : 0 < K)
    (s : FeedbackPrefix.State (compiledNetwork L eps K c theta next heps) t)
    (hh : s.caches.1 1 = s.caches.1 0 ∧ s.caches.2.1 1 = s.caches.2.1 0)
    (v : Vec p) (hv : PrepareData.State (pl L) ratioPC v)
    {a : ℝ} (ha : 0 < a) (hs : s.hidden = a • pair v)
    (hx : v (x L) ≤ 1-v (obsB L)) (hy : 0 ≤ v (y L)) :
    let out := (Prefill.continueRun (compiledNetwork L eps K c theta next heps) s 1).hidden
    0 < out (Sum.inl (h L)) ∧
      out (Sum.inl (x L)) / out (Sum.inl (h L)) = 1-v (obsB L) ∧
      out (Sum.inl (y L)) = 0 ∧
      ∀ j : Fin 24, out (Sum.inl (ReturnSource.reg (pl L) j)) / out (Sum.inl (h L)) =
        v (ReturnSource.reg (pl L) j) := by
  let out := (Prefill.continueRun (compiledNetwork L eps K c theta next heps) s 1).hidden
  let z := ratioTarget L next v
  obtain ⟨b,hb,hout⟩ := continue_ratio L eps K c theta next heps hK s hh v hv ha hs hx hy
  obtain ⟨hX,hY,hPublic⟩ := ratioTarget_ports L next v
  have hc : v (h L) = 1 := hv.carrier
  have hz : z (h L) = 1 := (hPublic 0).trans hv.carrier
  have hPos : 0 < out (Sum.inl (h L)) := by
    change 0 < (Prefill.continueRun (compiledNetwork L eps K c theta next heps) s 1).hidden _
    rw [hout]
    change 0 < b * z (h L)
    simpa only [hz, mul_one] using hb
  refine ⟨hPos, ?_, ?_, ?_⟩
  · exact (RepeatCallerHandoff.coordinate_ratio _ _ z hb hz out hout).trans
      (hX.trans (by rw [hc]))
  · rw [hout]
    change b * ratioTarget L next v (y L) = 0
    rw [hY, mul_zero]
  · intro j
    exact (RepeatCallerHandoff.coordinate_ratio _ _ z hb hz out hout).trans (hPublic j)

theorem continuation_keeps_cache {p t : ℕ} (L : Layout p) (eps K c theta G : ℚ)
    (next : Fin 15) (heps : 0 < eps)
    (s : FeedbackPrefix.State (network L eps K c theta G next heps) t)
    (i : Fin (network L eps K c theta G next heps).length) (j : Fin 2) (k : Fin t) :
    CausalNetwork.cacheAt (network L eps K c theta G next heps)
      (Prefill.continueRun (network L eps K c theta G next heps) s 1).caches i j k.castSucc =
    CausalNetwork.cacheAt (network L eps K c theta G next heps) s.caches i j k :=
  CausalNetwork.pass_old _ s.caches s.hidden i j k

private theorem ratio_scratch_unlisted {p : ℕ} (L : Layout p) (j : Fin 6) :
    (DivisionConsumer.slot L j).val < width L ∧ (¬ PrepareSource.InControl (pl L) (DivisionConsumer.slot L j)) ∧
    (24 ≤ (DivisionConsumer.slot L j).val) ∧ ∀ k : Fin 6, DivisionConsumer.slot L j ≠ PrepareSlots.caller (pl L) k := by
  let a : Fin (nl L).analogCount := ⟨10+j.val, by have := (nl L).analog_ge; have := j.isLt; omega⟩
  have hr := NoPELayout.analog_range (nl L) a
  have hidx : (DivisionConsumer.slot L j).val = NoPELayout.analogStart (nl L) + 10 + j.val := by
    change NoPELayout.analogStart (nl L) + (10 + j.val) = _
    omega
  have hd : 32 ≤ NoPELayout.digitalStart (nl L) := Initialization.constant_large _
  have ha : NoPELayout.digitalStart (nl L) + 3 ≤ NoPELayout.analogStart (nl L) := by
    have := (nl L).digital_ge
    unfold NoPELayout.analogStart NoPELayout.shadowStart
    omega
  have hj := j.isLt
  refine ⟨hr.2, PrepareData.analog_not_control (pl L) a, by omega, ?_⟩
  intro k hne
  have he := congrArg Fin.val hne
  rw [ReturnRows.caller_index, hidx] at he
  change NoPELayout.analogStart (PrepareSlots.nl (pl L)) + 10 + j.val = _ at he
  change NoPELayout.digitalStart (PrepareSlots.nl (pl L)) + 3 ≤
    NoPELayout.analogStart (PrepareSlots.nl (pl L)) at ha
  change 32 ≤ NoPELayout.digitalStart (PrepareSlots.nl (pl L)) at hd
  fin_cases k <;> norm_num at he <;> omega

private theorem ratio_scratch_return_zero {p : ℕ} (L : Layout p) (z : Vec p) (j : Fin 6) :
    DispatchMergeReturnResult.returned L z (DivisionConsumer.slot L j) = 0 := by
  obtain ⟨hb,hctl,h24,hne⟩ := ratio_scratch_unlisted L j
  have hp : PrepareSlots.persistent (pl L) ⟨(DivisionConsumer.slot L j).val, hb⟩ = DivisionConsumer.slot L j := Fin.ext rfl
  unfold DispatchMergeReturnResult.returned ReturnSource.target
  rw [dif_pos hb]
  simp only [ReturnSource.route, hp, if_neg (show ¬ ((DivisionConsumer.slot L j).val = 0 ∨ (DivisionConsumer.slot L j).val = 6) by omega),
    if_neg hctl, Fin.reduceEq, if_false, hne, if_neg (show (DivisionConsumer.slot L j).val ≠ 19 by omega),
    if_neg (show (DivisionConsumer.slot L j).val ≠ 20 by omega)]

private theorem ratio_scratch_dispatch_zero {p : ℕ} (L : Layout p) (z : Vec p) (q : Fin 15) (j : Fin 6) :
    DispatchSource.target L 3 q (DispatchMergeReturnResult.returned L z) (DivisionConsumer.slot L j) = 0 := by
  obtain ⟨hb,hctl,_,hne⟩ := ratio_scratch_unlisted L j
  exact (DispatchSource.target_keeps L 3 q _ _ hb (hne 1) hctl).trans (ratio_scratch_return_zero L z j)

/-- The original caller configured with the ratio address delivers the
same A and B to that address. Its state is indexed by the original caller. -/
theorem raw_ratio_dispatch {p n : ℕ} (L : Layout p) (eps c : ℚ) (heps : 0 < eps)
    (hc : -1 ≤ (c : ℝ) ∧ (c : ℝ) ≤ 1) (hn : 2 ≤ n) (seed : Phys p) (bits : Fin n → Bool) :
    let K := DispatchMergeBudget.gain L (23/100) eps ratioPC
    let bs := DispatchMergeNetwork.network L eps K c (23/100) ratioPC heps
    let out := DispatchMergeNetwork.result L eps K c (23/100) ratioPC heps
      (DispatchMergeReadEntry.terminal L eps K c ratioPC heps seed bits)
    let prompt := fun j => BosProtocol.embed (nl L).base.reader.base (BootSampleInput.prompt bits j)
    let s := Prefill.continueRun bs (Prefill.prefill bs seed prompt) (DispatchMergeReadEntry.steps p+3)
    ∃ b : ℝ, ∃ w : Vec p, 1/2 ≤ b ∧ s.hidden = b • pair w ∧
      PrepareData.State (pl L) ratioPC w ∧ w (x L) = 0 ∧ w (y L) = 0 ∧
      w (NoPELayout.vlen (nl L)) =
        (PrepareSource.target (pl L) 0 (PrepareSample.second (pl L) c (n+1))) (NoPELayout.vlen (nl L)) ∧
      w (NoPELayout.dreq (nl L)) = Stack.encode PrepareSlots.requestWord ∧
      w (obsA L) = out (Sum.inl (DispatchMergeMarkers.reg L 15)) / out (Sum.inl (h L)) ∧
      w (obsB L) = out (Sum.inl (DispatchMergeMarkers.reg L 16)) / out (Sum.inl (h L)) := by
  let θ : ℚ := 23/100
  let K := DispatchMergeBudget.gain L θ eps ratioPC
  let old := DispatchMergeNetwork.network L eps K c θ ratioPC heps
  let prompt := fun j => BosProtocol.embed (nl L).base.reader.base (BootSampleInput.prompt bits j)
  let ret := DispatchMergeReturnResult.after L eps K c ratioPC heps seed bits 2
  obtain ⟨r,a,z,hz,hzh,hr,_,_,hread,hret,hcaller,hpc,ha,_⟩ :=
    DispatchMergeReturnResult.raw_return L eps c ratioPC heps hc hn seed bits
  let v := DispatchMergeReturnResult.returned L z
  let w := DispatchSource.target L 3 ratioPC v
  have hv := DispatchMergeDispatchEntry.returned_box L z hz
  have hvh := DispatchMergeDispatchEntry.returned_carrier L z hzh
  have hvR := DispatchMergeDispatchEntry.returned_ready L z
  have hc0 := DispatchMergeDispatchEntry.returned_capture_zero L z
  have hnRet : v (NoPELayout.dret (nl L)) = Stack.encode PrepareSlots.returnWord :=
    (hcaller 1).trans (DispatchMergeDispatchEntry.prepared_codes L c n hc hn).1
  have hh := DispatchMergeNetwork.continue_heads L eps K c θ ratioPC heps seed prompt
    (DispatchMergeReadEntry.steps p+2)
  obtain ⟨b,_,_,hb,_,hout,_⟩ := DispatchMergeDispatchExecution.dispatch_step L eps c θ ratioPC heps
    ret hh v hv hvR hvh hc0 (DispatchMergeDispatchEntry.returned_stopped L z)
    (by simpa using hpc 4) hnRet ha hret
  have hrun : (Prefill.continueRun old ret 1).hidden =
      (Prefill.continueRun old (Prefill.prefill old seed prompt) (DispatchMergeReadEntry.steps p+3)).hidden :=
    FeedbackComposition.observe_eq old (fun _ s => s.hidden) (by omega) _ _
      (FeedbackComposition.continue_add old (Prefill.prefill old seed prompt) (DispatchMergeReadEntry.steps p+2) 1)
  have hkeeps (j : Fin 6) (hne : j ≠ 1) :
      w (PrepareSlots.caller (pl L) j) = v (PrepareSlots.caller (pl L) j) := by
    apply DispatchSource.target_keeps
    · exact PrepareSlots.caller_before _ j
    · intro he
      exact hne ((ReturnRows.caller_inj (pl L) j 1).mp he)
    · exact ReturnRows.caller_not_control _ j
  have hw : PrepareData.State (pl L) ratioPC w := by
    refine ⟨DispatchSource.target_box L 3 ratioPC [] v hv hvh hnRet,
      DispatchSource.target_ready L 3 ratioPC v hvR,
      (DispatchSource.target_carrier L 3 ratioPC v).trans hvh, ?_,
      DispatchSource.target_clean L 3 ratioPC v, DispatchSource.target_control L 3 ratioPC v hvh, ?_⟩
    · intro j hj
      change w (ReturnSource.reg (pl L) ⟨j.val, by have := j.isLt; omega⟩) = _
      exact (DispatchSource.target_reg L 3 ratioPC v _).trans
        (DispatchMergeDispatchEntry.returned_idle L z j hj)
    · have he : w (SampleSlots.bit (sl L)) = v (SampleSlots.bit (sl L)) := hkeeps 5 (by decide)
      have hbit : v (SampleSlots.bit (sl L)) =
          (PrepareSource.target (pl L) 0 (PrepareSample.second (pl L) c (n+1))) (SampleSlots.bit (sl L)) := hcaller 5
      rw [he, hbit]
      exact (DispatchMergeDispatchEntry.prepared_codes L c n hc hn).2.2
  have hScratch (j : Fin 6) := ratio_scratch_dispatch_zero L z ratioPC j
  have hFresh := ReturnRows.fresh_outputs (pl L) z
  have hA := RepeatCallerHandoff.coordinate_ratio (h L) (DispatchMergeMarkers.reg L 15) z hr hzh _ hread
  have hB := RepeatCallerHandoff.coordinate_ratio (h L) (DispatchMergeMarkers.reg L 16) z hr hzh _ hread
  refine ⟨b,w,hb,hrun.symm.trans hout,hw,hScratch 0,hScratch 1,
    (hkeeps 4 (by decide)).trans (hcaller 4), (hkeeps 2 (by decide)).trans
      ((hcaller 2).trans (DispatchMergeDispatchEntry.prepared_codes L c n hc hn).2.1), ?_, ?_⟩
  · exact ((DispatchSource.target_reg L 3 ratioPC v 19).trans hFresh.1).trans hA.symm
  · exact ((DispatchSource.target_reg L 3 ratioPC v 20).trans hFresh.2).trans hB.symm

namespace Reference

open AttentionPrefix CausalNetwork

theorem bootSamplePrefill_readers_eq {p n : ℕ} (L : SampleSlots.Layout p) (eps K c : ℚ)
    (heps : 0 < eps) (old new : List (Groups.Group p 2)) (seed : Phys p) (prompt : Fin n → Phys p) :
    let oldState := Prefill.prefill (BootSampleNetwork.withTail L eps K c heps old) seed prompt
    let newState := Prefill.prefill (BootSampleNetwork.withTail L eps K c heps new) seed prompt
    oldState.caches.1 = newState.caches.1 ∧ oldState.caches.2.1 = newState.caches.2.1 := by
  dsimp only
  rw [Prefill.prefill_caches, Prefill.prefill_caches]
  exact ⟨rfl, rfl⟩

noncomputable def tailInput {p t : ℕ} (L : SampleSlots.Layout p) (eps K c : ℚ)
    (heps : 0 < eps) (gs : List (Groups.Group p 2))
    (past : Caches (BootSampleNetwork.withTail L eps K c heps gs) t) (x : Phys p) : Phys p :=
  (AttentionBlock.step (ReaderPadding.initial (r := 2) L.base.base eps K c heps) past.2.1
    (AttentionBlock.step (BosRead.parameters (r := 2) L.base.base.reader.base eps K heps) past.1 x).1).1

theorem tailInput_inactive {p t : ℕ} (L : SampleSlots.Layout p) (eps K c : ℚ)
    (heps : 0 < eps) (hK : 0 < K) (gs : List (Groups.Group p 2))
    (past : Caches (BootSampleNetwork.withTail L eps K c heps gs) t)
    (hh : past.1 1 = past.1 0 ∧ past.2.1 1 = past.2.1 0) (v : Vec p)
    (hr : Initialization.Ready L.base.base v) (hc : v (SampleSlots.reg L 9) = 0)
    {a : ℝ} (ha : 0 < a) :
    tailInput L eps K c heps gs past (a • pair v) =
      BosProtocol.gainScale eps K (BosProtocol.gainScale eps K a v) v • pair v := by
  have hraw : BosRead.raw L.base.base.reader.base (a • pair v) = 0 := by
    rw [← pair_smul]
    exact ReadoutFeedback.ready_raw L.base.base _ (Initialization.ready_smul L.base.base _ v hr)
  unfold tailInput
  rw [BosProtocol.inactive_paired L.base.base.reader.base eps K heps hK _ ha v hh.1 hraw,
    ReaderPadding.initial_step_zero,
    ReadoutFeedback.inactive_initialized L.base.base eps K c heps hK _ hh.2 v hr hc
      (BosProtocol.gainScale_pos heps hK ha v)]

theorem bootSamplePass_eq {p t : ℕ} (L : SampleSlots.Layout p) (eps K c : ℚ) (heps : 0 < eps)
    (old new : List (Groups.Group p 2))
    (pastOld : Caches (BootSampleNetwork.withTail L eps K c heps old) t)
    (pastNew : Caches (BootSampleNetwork.withTail L eps K c heps new) t)
    (hsame : pastOld.1 = pastNew.1 ∧ pastOld.2.1 = pastNew.2.1) (x : Phys p)
    (hoff : let z := tailInput L eps K c heps old pastOld x
      Groups.runBlocks eps K old z = Groups.runBlocks eps K new z) :
    let oldPass := pass (BootSampleNetwork.withTail L eps K c heps old) pastOld x
    let newPass := pass (BootSampleNetwork.withTail L eps K c heps new) pastNew x
    oldPass.1 = newPass.1 ∧ oldPass.2.1 = newPass.2.1 ∧ oldPass.2.2.1 = newPass.2.2.1 := by
  dsimp only at hoff ⊢
  have hi : tailInput L eps K c heps old pastOld x = tailInput L eps K c heps new pastNew x := by
    unfold tailInput
    rw [hsame.1, hsame.2]
  refine ⟨?_, ?_, ?_⟩
  · rw [ReturnTrajectory.reading_tail L eps K c heps old pastOld,
      ReturnTrajectory.reading_tail L eps K c heps new pastNew]
    change Groups.runBlocks eps K old (tailInput L eps K c heps old pastOld x) =
      Groups.runBlocks eps K new (tailInput L eps K c heps new pastNew x)
    rw [← hi]
    exact hoff
  · change (AttentionBlock.step (BosRead.parameters (r := 2) L.base.base.reader.base eps K heps)
        pastOld.1 x).2 = (AttentionBlock.step (BosRead.parameters (r := 2) L.base.base.reader.base eps K heps)
        pastNew.1 x).2
    rw [hsame.1]
  · change (AttentionBlock.step (ReaderPadding.initial (r := 2) L.base.base eps K c heps) pastOld.2.1
        (AttentionBlock.step (BosRead.parameters (r := 2) L.base.base.reader.base eps K heps) pastOld.1 x).1).2 =
      (AttentionBlock.step (ReaderPadding.initial (r := 2) L.base.base eps K c heps) pastNew.2.1
        (AttentionBlock.step (BosRead.parameters (r := 2) L.base.base.reader.base eps K heps) pastNew.1 x).1).2
    rw [hsame.1, hsame.2]

/-- Evaluate the actual old readout at each step, including any active readout,
and transfer the checked physical suffix equality through actual passes. -/
theorem bootSamplePrefix_eq {p n : ℕ} (L : SampleSlots.Layout p) (eps K c : ℚ)
    (heps : 0 < eps) (old new : List (Groups.Group p 2)) (seed : Phys p) (prompt : Fin n → Phys p)
    (steps : ℕ)
    (hzero : (Prefill.prefill (BootSampleNetwork.withTail L eps K c heps old) seed prompt).hidden =
      (Prefill.prefill (BootSampleNetwork.withTail L eps K c heps new) seed prompt).hidden)
    (hoff : ∀ k < steps,
      let oldNet := BootSampleNetwork.withTail L eps K c heps old
      let s := Prefill.continueRun oldNet (Prefill.prefill oldNet seed prompt) k
      let z := tailInput L eps K c heps old s.caches s.hidden
      Groups.runBlocks eps K old z = Groups.runBlocks eps K new z) :
    ∀ k ≤ steps,
      let oldNet := BootSampleNetwork.withTail L eps K c heps old
      let newNet := BootSampleNetwork.withTail L eps K c heps new
      let s := Prefill.continueRun oldNet (Prefill.prefill oldNet seed prompt) k
      let t := Prefill.continueRun newNet (Prefill.prefill newNet seed prompt) k
      s.hidden = t.hidden ∧ s.caches.1 = t.caches.1 ∧ s.caches.2.1 = t.caches.2.1 := by
  intro k hk
  let oldNet := BootSampleNetwork.withTail L eps K c heps old
  let newNet := BootSampleNetwork.withTail L eps K c heps new
  let s (j : ℕ) := Prefill.continueRun oldNet (Prefill.prefill oldNet seed prompt) j
  let t (j : ℕ) := Prefill.continueRun newNet (Prefill.prefill newNet seed prompt) j
  change (s k).hidden = (t k).hidden ∧ (s k).caches.1 = (t k).caches.1 ∧
    (s k).caches.2.1 = (t k).caches.2.1
  induction k with
  | zero => exact ⟨hzero, bootSamplePrefill_readers_eq L eps K c heps old new seed prompt⟩
  | succ k ih =>
    have hh := ih (by omega)
    have he := bootSamplePass_eq L eps K c heps old new (s k).caches (t k).caches hh.2
      (s k).hidden (hoff k (by omega))
    change (pass oldNet (s k).caches (s k).hidden).1 = (pass newNet (t k).caches (t k).hidden).1 ∧
      (pass oldNet (s k).caches (s k).hidden).2.1 = (pass newNet (t k).caches (t k).hidden).2.1 ∧
      (pass oldNet (s k).caches (s k).hidden).2.2.1 = (pass newNet (t k).caches (t k).hidden).2.2.1
    rw [← hh.1]
    exact he

section RawActual

open ReturnSlots DispatchMergeBudget
open DispatchMergeNetwork (result)
local notation "ratio" => ratioPC
local notation "θ" => (23/100 : ℚ)
set_option maxHeartbeats 8000000 in
theorem raw_tail_guard {p n : ℕ} (L : Layout p) (eps c : ℚ) (heps : 0 < eps)
    (hc : -1 ≤ (c : ℝ) ∧ (c : ℝ) ≤ 1) (hn : 2 ≤ n) (seed : Phys p) (bits : Fin n → Bool)
    (k : ℕ) (hk : k < DispatchMergeReadEntry.steps p + 3) :
    let K := gain L θ eps ratio
    let bs := DispatchMergeNetwork.network L eps K c θ ratio heps
    let x := fun j => BosProtocol.embed (nl L).base.reader.base (BootSampleInput.prompt bits j)
    let s := Prefill.continueRun bs (Prefill.prefill bs seed x) k
    ∃ a : ℝ, ∃ v : Vec p, 0 < a ∧ result L eps K c θ ratio heps s = a • pair v ∧
      WaitClock.Box v ∧ v (ReturnSource.reg (pl L) 0) = 1 ∧ v (PrepareSlots.pc (pl L) ratio) = 0 := by
  let K := gain L θ eps ratio
  let bs := DispatchMergeNetwork.network L eps K c θ ratio heps
  let x := fun j => BosProtocol.embed (nl L).base.reader.base (BootSampleInput.prompt bits j)
  let init := Prefill.prefill bs seed x
  let s (j : ℕ) := Prefill.continueRun bs init j
  let m := SeedCounter.rounds p 0
  let e := DispatchMergeReadEntry.steps p
  have hlen : e = (m+9)+(m+2) := rfl
  change ∃ a : ℝ, ∃ v : Vec p, 0 < a ∧ result L eps K c θ ratio heps (s k) = a • pair v ∧
    WaitClock.Box v ∧ v (ReturnSource.reg (pl L) 0) = 1 ∧ v (PrepareSlots.pc (pl L) ratio) = 0
  have hK : 0 < K := gain_pos L θ eps ratio heps
  have h10 : 10 < (rl L).base.base.base.controls := lt_of_lt_of_le (by decide : 10 < 15) (pl L).controls
  have inactive (j : ℕ) (v : Vec p) {a : ℝ} (ha : 0 < a) (he : (s j).hidden = a • pair v)
      (hr : Initialization.Ready (nl L).base v) (hC : v (SampleSlots.reg (sl L) 9) = 0) :
      ∃ b : ℝ, 0 < b ∧ result L eps K c θ ratio heps (s j) = b • pair v := by
    let b := BosProtocol.gainScale eps K (BosProtocol.gainScale eps K a v) v
    refine ⟨b, BosProtocol.gainScale_pos heps hK (BosProtocol.gainScale_pos heps hK ha v) v, ?_⟩
    change tailInput (sl L) eps K c heps (DispatchMergeCommit.groups L θ ratio) (s j).caches (s j).hidden = _
    rw [he]
    exact tailInput_inactive (sl L) eps K c heps hK _ _
      (DispatchMergeNetwork.continue_heads L eps K c θ ratio heps seed x j) v hr hC ha
  have domainState (j : ℕ) (v : Vec p) {a : ℝ} (ha : 0 < a) (he : (s j).hidden = a • pair v)
      (q : Fin 15) (hq : ratio ≠ q) (hv : PrepareData.State (pl L) q v) :
      ∃ b : ℝ, ∃ w : Vec p, 0 < b ∧ result L eps K c θ ratio heps (s j) = b • pair w ∧
        WaitClock.Box w ∧ w (ReturnSource.reg (pl L) 0) = 1 ∧ w (PrepareSlots.pc (pl L) ratio) = 0 := by
    obtain ⟨b, hb, hresult⟩ := inactive j v ha he hv.initialized (hv.idle 9 (by decide))
    refine ⟨b, v, hb, hresult, hv.box, hv.carrier, ?_⟩
    simpa [hq] using PrepareData.control_pc (pl L) v q hv.control ratio
  have compose (i j : ℕ) : (Prefill.continueRun bs (s i) j).hidden = (s (i+j)).hidden :=
    FeedbackComposition.observe_eq bs (fun _ state => state.hidden) (Nat.add_assoc _ _ _) _ _
      (FeedbackComposition.continue_add bs init i j)
  by_cases h0 : k = 0
  · subst k
    let v := BootTransition.profile (nl L) c (BosRead.fingerprint (n+1)) true
    obtain ⟨a, ha, he⟩ := DispatchMergeInput.prefill_profile (n := n+1) L eps K c θ ratio heps hK hc seed
      (BootSampleInput.prompt bits) (BootSampleInput.prompt_bos bits)
    obtain ⟨b, hb, hresult⟩ := inactive 0 v ha he (DispatchMergeCompatible.profile_initialized L c _ true)
      (BootSampleFlow.profile_idle (sl L) c _ true 9 (by decide))
    exact ⟨b, v, hb, hresult, UnifiedInput.profile_box (sl L) c _ true hc (UnifiedInput.fingerprint_box _),
      BootTransition.profile_front (nl L) c _ true 0,
      ReturnInput.profile_inactive L c _ true ratio (by decide) (by decide)⟩
  by_cases h1 : k = 1
  · subst k
    obtain ⟨a, ha, he⟩ := DispatchMergeInput.raw_sample_entry (n := n+1) L eps K c ratio heps hK hc seed
      (BootSampleInput.prompt bits) (BootSampleInput.prompt_bos bits)
    exact domainState 1 _ ha he 8 (by decide) (PrepareSample.first_state (pl L) c (n+1) hc)
  by_cases h7 : k ≤ 7
  · let j := k-2
    have hkj : k = 2+j := by dsimp [j]; omega
    obtain ⟨a, ha, _, _, _, he, hv⟩ := DispatchMergePrefixScale.word_prefix L eps c ratio heps hc hn seed bits j (by omega)
    have hj : ratio ≠ PreparePrefix.nextPC j := by
      by_cases h : j < 5
      · intro heq
        rw [PreparePrefix.nextPC, dif_pos h] at heq
        generalize hj' : (⟨j,h⟩ : Fin 5) = j' at heq
        fin_cases j' <;> contradiction
      · rw [PreparePrefix.nextPC, dif_neg h]
        decide
    rw [hkj]
    exact domainState (2+j) _ ha.1 he _ hj hv
  by_cases hm : k ≤ m+8
  · let j := k-8
    have hkj : k = 8+j := by dsimp [j]; omega
    obtain ⟨a, ha, _, _, _, he, hv⟩ := DispatchMergeSeedScale.raw_loop L eps c ratio heps hc hn seed bits j (by omega)
    rw [hkj]
    exact domainState (8+j) _ ha.1 he 14 (by decide) hv
  by_cases hinit : k = m+9
  · obtain ⟨a, ha, _, _, _, he, _, hv⟩ := DispatchMergeSeedScale.raw_prepared L eps c ratio heps hc hn seed bits
    rw [hinit]
    exact domainState (m+9) _ ha.1 he 7 (by decide) hv
  by_cases hwait : k < e
  · let j := k - (m+9) - 1
    have hkj : k = (m+9)+(j+1) := by dsimp [j]; omega
    have hj : j ≤ m := by omega
    obtain ⟨a, ha, _, _, _, he, hv, hstate⟩ := DispatchMergeSeedScale.raw_prepared L eps c ratio heps hc hn seed bits
    obtain ⟨b, hb, _, hrun, _⟩ := DispatchMergeWaitScale.simulation L eps c θ ratio heps (s (m+9))
      (DispatchMergeNetwork.continue_heads L eps K c θ ratio heps seed x (m+9)) _ hv hstate.box hstate.control
      ha he j (by omega)
    let v := WaitFeedback.run (sl L) (ReadyReset.reset (rl L) (SeedEntry.endpoint L.base c n)) j
    have hw : WaitState.Waiting (sl L) (m-j) v :=
      WaitFeedback.run_wait (sl L) (m-j) j _ (by
        rw [Nat.sub_add_cancel hj]
        exact ReadyNetwork.prepared_waiting (rl L) _ _ hv)
    have hpc : v (PrepareSlots.pc (pl L) ratio) = 0 := by
      change WaitFeedback.run (sl L) (ReadyReset.reset (rl L) (SeedEntry.endpoint L.base c n)) j
        (ReadySlots.control (rl L) ⟨10, h10⟩) = 0
      rw [ReadyFeedback.canonical_controls]
      norm_num
    obtain ⟨d, hd, hresult⟩ := inactive k v hb.1
      (by rw [hkj, ← compose (m+9) (j+1)]; exact hrun) hw.ready hw.capture
    exact ⟨d, v, hd, hresult, hw.box, hw.carrier, hpc⟩
  by_cases hcapt : k = e
  · subst k
    obtain ⟨z, a, _, ha, _, _, _, _, hz, _, hh, hresult, _, _, _, _, _, he⟩ :=
      DispatchMergeCapture.raw_capture L eps c ratio heps hc hn seed bits
    have hpc : z (PrepareSlots.pc (pl L) ratio) = 0 := by
      have hhigh : 24 ≤ (PrepareSlots.pc (pl L) ratio).val :=
        (ReadySlots.control_range (rl L) ⟨10, h10⟩).1
      have hne15 : PrepareSlots.pc (pl L) ratio ≠ DispatchMergeMarkers.reg L 15 := by
        intro h
        have hv := congrArg Fin.val h
        change (PrepareSlots.pc (pl L) ratio).val = 15 at hv
        omega
      have hne16 : PrepareSlots.pc (pl L) ratio ≠ DispatchMergeMarkers.reg L 16 := by
        intro h
        have hv := congrArg Fin.val h
        change (PrepareSlots.pc (pl L) ratio).val = 16 at hv
        omega
      rw [he _ hne15 hne16]
      change WaitFeedback.run (sl L) (ReadyReset.reset (rl L) (SeedEntry.endpoint L.base c n)) _
        (ReadySlots.control (rl L) ⟨10, h10⟩) = 0
      rw [ReadyFeedback.canonical_controls]
      norm_num
    exact ⟨a, z, ha.1, hresult, hz, hh, hpc⟩
  by_cases hret : k = e+1
  · obtain ⟨z, _, a, _, ha, _, _, _, hz, _, hh, _, hhidden, _, _, _, _, _⟩ :=
      DispatchMergeCapture.raw_capture L eps c ratio heps hc hn seed bits
    let v := ReturnSource.target (pl L) 0 z
    change (Prefill.continueRun bs (s e) 1).hidden = a • pair v at hhidden
    have he : (s k).hidden = a • pair v := by
      rw [hret]
      exact (compose e 1).symm.trans hhidden
    obtain ⟨b, hb, hresult⟩ := inactive k v ha.1 he (ReturnRows.target_ready (pl L) 0 z)
      (DispatchMergeReturnExecution.captured_controls L z).1
    refine ⟨b, v, hb, hresult, ReturnSource.target_box (pl L) 0 z hz,
      (ReturnRows.target_carrier (pl L) 0 z).trans hh, ?_⟩
    change ReturnSource.target (pl L) 0 z (PrepareSlots.pc (pl L) ratio) = 0
    rw [ReturnSource.target_pc]
    norm_num [ratioPC, ReturnSource.successor, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  have hfinal : k = e+2 := by omega
  obtain ⟨b, v, hb, _, _, _, he, hv, hr, hh, _, _, _, hC, hpc, _, _, _, _⟩ :=
    DispatchMergeDispatchEntry.raw_domain L eps c ratio heps hc hn seed bits
  have hh' : (s k).hidden = b • pair v := by rw [hfinal]; exact he
  obtain ⟨d, hd, hresult⟩ := inactive k v hb.1 hh' hr hC
  exact ⟨d, v, hd, hresult, hv, hh, by simpa using! hpc ratio⟩

end RawActual

end Reference

/-- The run of the fixed ratio caller, from its own raw BOS, word, and EOS. -/
noncomputable def rawState {p n : ℕ} (L : Layout p) (eps c : ℚ) (next : Fin 15)
    (heps : 0 < eps) (seed : Phys p) (bits : Fin n → Bool) (k : ℕ) :=
  let K := DispatchMergeBudget.gain L (23/100) eps ratioPC
  let bs := compiledNetwork L eps K c (23/100) next heps
  Prefill.continueRun bs (Prefill.prefill bs seed
    (fun j => BosProtocol.embed (nl L).base.reader.base (BootSampleInput.prompt bits j))) k

/-- The two fixed networks agree physically through DISPATCH. The comparison
is between runs from their own prompts, with exact reader cache equality. -/
theorem raw_prefix {p n : ℕ} (L : Layout p) (eps c : ℚ) (next : Fin 15)
    (heps : 0 < eps) (hc : -1 ≤ (c : ℝ) ∧ (c : ℝ) ≤ 1) (hn : 2 ≤ n)
    (seed : Phys p) (bits : Fin n → Bool) (k : ℕ) (hk : k ≤ DispatchMergeReadEntry.steps p+3) :
    let K := DispatchMergeBudget.gain L (23/100) eps ratioPC
    let old := DispatchMergeNetwork.network L eps K c (23/100) ratioPC heps
    let prompt := fun j => BosProtocol.embed (nl L).base.reader.base (BootSampleInput.prompt bits j)
    let s := Prefill.continueRun old (Prefill.prefill old seed prompt) k
    let t := rawState L eps c next heps seed bits k
    s.hidden = t.hidden ∧ s.caches.1 = t.caches.1 ∧ s.caches.2.1 = t.caches.2.1 := by
  let θ : ℚ := 23/100
  let K := DispatchMergeBudget.gain L θ eps ratioPC
  let old := DispatchMergeCommit.groups L θ ratioPC
  let new := groups L θ (guardBudget L θ) next
  have hK := DispatchMergeBudget.gain_pos L θ eps ratioPC heps
  refine Reference.bootSamplePrefix_eq (sl L) eps K c heps old new seed _
    (DispatchMergeReadEntry.steps p+3) (raw_prefill_hidden L eps K c θ next heps hK hc seed bits).symm
    ?_ k hk
  intro j hj
  let oldNet := BootSampleNetwork.withTail (sl L) eps K c heps old
  let prompt := fun k => BosProtocol.embed (nl L).base.reader.base (BootSampleInput.prompt bits k)
  let s := Prefill.continueRun oldNet (Prefill.prefill oldNet seed prompt) j
  let z := Reference.tailInput (sl L) eps K c heps old s.caches s.hidden
  obtain ⟨a,v,ha,he,hbox,hcarrier,hpc⟩ := Reference.raw_tail_guard L eps c heps hc hn seed bits j hj
  change z = a • pair v at he
  change Groups.runBlocks eps K old z = Groups.runBlocks eps K new z
  rw [he]
  exact (compiled_prefix_off L eps K θ next (ReturnSource.reg (pl L) 0).isLt heps hK v ha hbox hcarrier hpc).symm

/-- The A/B reader result of this same raw run, before the two return rows. -/
noncomputable def rawRead {p n : ℕ} (L : Layout p) (eps c : ℚ) (next : Fin 15)
    (heps : 0 < eps) (seed : Phys p) (bits : Fin n → Bool) : Phys p :=
  let K := DispatchMergeBudget.gain L (23/100) eps ratioPC
  let s := rawState L eps c next heps seed bits (DispatchMergeReadEntry.steps p)
  Reference.tailInput (sl L) eps K c heps (groups L (23/100) (guardBudget L (23/100)) next) s.caches s.hidden

theorem raw_read_eq {p n : ℕ} (L : Layout p) (eps c : ℚ) (next : Fin 15)
    (heps : 0 < eps) (hc : -1 ≤ (c : ℝ) ∧ (c : ℝ) ≤ 1) (hn : 2 ≤ n)
    (seed : Phys p) (bits : Fin n → Bool) :
    let K := DispatchMergeBudget.gain L (23/100) eps ratioPC
    rawRead L eps c next heps seed bits = DispatchMergeNetwork.result L eps K c (23/100) ratioPC heps
      (DispatchMergeReadEntry.terminal L eps K c ratioPC heps seed bits) := by
  let s := DispatchMergeReadEntry.terminal L eps (DispatchMergeBudget.gain L (23/100) eps ratioPC)
    c ratioPC heps seed bits
  let t := rawState L eps c next heps seed bits (DispatchMergeReadEntry.steps p)
  obtain ⟨hh,h1,h2⟩ := raw_prefix L eps c next heps hc hn seed bits (DispatchMergeReadEntry.steps p) (by omega)
  have hh' : s.hidden = t.hidden := hh
  have h1' : s.caches.1 = t.caches.1 := h1
  have h2' : s.caches.2.1 = t.caches.2.1 := h2
  let K := DispatchMergeBudget.gain L (23/100) eps ratioPC
  let reader := BosRead.parameters (r := 2) (nl L).base.reader.base eps K heps
  let readout := ReaderPadding.initial (r := 2) (nl L).base eps K c heps
  change (AttentionBlock.step readout t.caches.2.1 (AttentionBlock.step reader t.caches.1 t.hidden).1).1 =
    (AttentionBlock.step readout s.caches.2.1 (AttentionBlock.step reader s.caches.1 s.hidden).1).1
  rw [← hh', ← h1', ← h2']

theorem ratioTarget_keeps_caller {p : ℕ} (L : Layout p) (next : Fin 15) (v : Vec p) (j : Fin 6) :
    ratioTarget L next v (PrepareSlots.caller (pl L) j) = v (PrepareSlots.caller (pl L) j) := by
  have hn (q : Fin 15) : PrepareSlots.caller (pl L) j ≠ pc L q := by
    intro he
    apply ReturnRows.caller_not_control (pl L) j
    rw [he]
    exact PrepareSource.pc_control (pl L) q
  exact ratioTarget_frame L next v _ ((ratio_scratch_unlisted L 0).2.2.2 j).symm
    ((ratio_scratch_unlisted L 1).2.2.2 j).symm (hn ratioPC) (hn next)

set_option maxHeartbeats 6000000 in
/-- The actual entry to the arithmetic instruction, after DISPATCH. -/
theorem raw_ratio_entry {p n : ℕ} (L : Layout p) (eps c : ℚ) (next : Fin 15)
    (heps : 0 < eps) (hc : -1 ≤ (c : ℝ) ∧ (c : ℝ) ≤ 1) (hn : 2 ≤ n)
    (seed : Phys p) (bits : Fin n → Bool) :
    let s := rawState L eps c next heps seed bits (DispatchMergeReadEntry.steps p+3)
    let read := rawRead L eps c next heps seed bits
    (s.caches.1 1 = s.caches.1 0 ∧ s.caches.2.1 1 = s.caches.2.1 0) ∧
    ∃ a : ℝ, ∃ v : Vec p, 0 < a ∧ s.hidden = a • pair v ∧
      PrepareData.State (pl L) ratioPC v ∧ v (x L) = 0 ∧ v (y L) = 0 ∧
      v (NoPELayout.vlen (nl L)) =
        (PrepareSource.target (pl L) 0 (PrepareSample.second (pl L) c (n+1))) (NoPELayout.vlen (nl L)) ∧
      v (NoPELayout.dreq (nl L)) = Stack.encode PrepareSlots.requestWord ∧
      v (obsA L) = read (Sum.inl (DispatchMergeMarkers.reg L 15)) / read (Sum.inl (h L)) ∧
      v (obsB L) = read (Sum.inl (DispatchMergeMarkers.reg L 16)) / read (Sum.inl (h L)) := by
  let θ : ℚ := 23/100
  let K := DispatchMergeBudget.gain L θ eps ratioPC
  let k := DispatchMergeReadEntry.steps p+3
  let old := DispatchMergeNetwork.network L eps K c θ ratioPC heps
  let prompt := fun j => BosProtocol.embed (nl L).base.reader.base (BootSampleInput.prompt bits j)
  let w := Prefill.continueRun old (Prefill.prefill old seed prompt) k
  let s := rawState L eps c next heps seed bits k
  obtain ⟨a,v,ha,he,hv,hx,hy,hLen,hReq,hA,hB⟩ := raw_ratio_dispatch L eps c heps hc hn seed bits
  obtain ⟨hh,h1,h2⟩ := raw_prefix L eps c next heps hc hn seed bits k le_rfl
  change w.hidden = s.hidden at hh
  change w.caches.1 = s.caches.1 at h1
  change w.caches.2.1 = s.caches.2.1 at h2
  change w.hidden = a • pair v at he
  have hs : s.hidden = a • pair v := hh.symm.trans he
  have ha' : 0 < a := by linarith
  have hHeads : w.caches.1 1 = w.caches.1 0 ∧ w.caches.2.1 1 = w.caches.2.1 0 :=
    DispatchMergeNetwork.continue_heads L eps K c θ ratioPC heps seed prompt k
  have hSame : s.caches.1 1 = s.caches.1 0 ∧ s.caches.2.1 1 = s.caches.2.1 0 := by
    rw [← h1, ← h2]
    exact hHeads
  have hRead := raw_read_eq L eps c next heps hc hn seed bits
  refine ⟨hSame,a,v,ha',hs,hv,hx,hy,hLen,hReq,?_,?_⟩
  · simpa only [hRead] using hA
  · simpa only [hRead] using hB

theorem rawState_step_hidden {p n : ℕ} (L : Layout p) (eps c : ℚ) (next : Fin 15)
    (heps : 0 < eps) (seed : Phys p) (bits : Fin n → Bool) (k : ℕ) :
    let K := DispatchMergeBudget.gain L (23/100) eps ratioPC
    let bs := compiledNetwork L eps K c (23/100) next heps
    (Prefill.continueRun bs (rawState L eps c next heps seed bits k) 1).hidden =
      (rawState L eps c next heps seed bits (k+1)).hidden := by
  let K := DispatchMergeBudget.gain L (23/100) eps ratioPC
  let bs := compiledNetwork L eps K c (23/100) next heps
  let prompt := fun j => BosProtocol.embed (nl L).base.reader.base (BootSampleInput.prompt bits j)
  let s := Prefill.prefill bs seed prompt
  change (Prefill.continueRun bs (Prefill.continueRun bs s k) 1).hidden =
    (Prefill.continueRun bs s (k+1)).hidden
  exact FeedbackComposition.observe_eq bs (fun _ s => s.hidden) (Nat.add_assoc _ _ _) _ _
    (FeedbackComposition.continue_add bs s k 1)

/-- One more actual pass after reached DISPATCH writes the F.4 scratch
initialization. All fields here come from the same raw run. -/
theorem raw_first_init {p n : ℕ} (L : Layout p) (eps c : ℚ) (next : Fin 15)
    (heps : 0 < eps) (hc : -1 ≤ (c : ℝ) ∧ (c : ℝ) ≤ 1) (hn : 2 ≤ n)
    (seed : Phys p) (bits : Fin n → Bool) :
    let s := rawState L eps c next heps seed bits (DispatchMergeReadEntry.steps p+3)
    let read := rawRead L eps c next heps seed bits
    let out := (rawState L eps c next heps seed bits (DispatchMergeReadEntry.steps p+3+1)).hidden
    ∃ a b : ℝ, ∃ v : Vec p, 0 < a ∧ 0 < b ∧ s.hidden = a • pair v ∧
      PrepareData.State (pl L) ratioPC v ∧ v (x L) = 0 ∧ v (y L) = 0 ∧
      out = b • pair (ratioTarget L next v) ∧ PrepareData.Control (pl L) (ratioTarget L next v) next ∧
      0 < out (Sum.inl (h L)) ∧
      out (Sum.inl (x L)) / out (Sum.inl (h L)) = 1 - v (obsB L) ∧ out (Sum.inl (y L)) = 0 ∧
      out (Sum.inl (obsA L)) / out (Sum.inl (h L)) = read (Sum.inl (DispatchMergeMarkers.reg L 15)) / read (Sum.inl (h L)) ∧
      out (Sum.inl (obsB L)) / out (Sum.inl (h L)) = read (Sum.inl (DispatchMergeMarkers.reg L 16)) / read (Sum.inl (h L)) ∧
      (∀ j : Fin 6, out (Sum.inl (PrepareSlots.caller (pl L) j)) / out (Sum.inl (h L)) = v (PrepareSlots.caller (pl L) j)) ∧
      v (NoPELayout.vlen (nl L)) =
        (PrepareSource.target (pl L) 0 (PrepareSample.second (pl L) c (n+1))) (NoPELayout.vlen (nl L)) ∧
      v (NoPELayout.dreq (nl L)) = Stack.encode PrepareSlots.requestWord := by
  intro s read out
  let θ : ℚ := 23/100
  let K := DispatchMergeBudget.gain L θ eps ratioPC
  let k := DispatchMergeReadEntry.steps p+3
  let bs := compiledNetwork L eps K c θ next heps
  obtain ⟨hh,a,v,ha,hs,hv,hx,hy,hLen,hReq,hA,hB⟩ := raw_ratio_entry L eps c next heps hc hn seed bits
  have hs' : s.hidden = a • pair v := hs
  have hh' : s.caches.1 1 = s.caches.1 0 ∧ s.caches.2.1 1 = s.caches.2.1 0 := hh
  have hK := DispatchMergeBudget.gain_pos L θ eps ratioPC heps
  have hx' : v (x L) ≤ 1-v (obsB L) := by rw [hx]; exact sub_nonneg.mpr (hv.box _).2
  have hy' : 0 ≤ v (y L) := by rw [hy]
  have hStep : (Prefill.continueRun bs s 1).hidden = out := rawState_step_hidden L eps c next heps seed bits k
  obtain ⟨b,hb,hout⟩ := continue_ratio L eps K c θ next heps hK s hh' v hv ha hs' hx' hy'
  have hOut : out = b • pair (ratioTarget L next v) := hStep.symm.trans hout
  obtain ⟨hX,hY,hPublic⟩ := ratioTarget_ports L next v
  have hCarrier : v (h L) = 1 := hv.carrier
  have hZ : ratioTarget L next v (h L) = 1 := (hPublic 0).trans hCarrier
  have hPos : 0 < out (Sum.inl (h L)) := by
    rw [hOut]
    change 0 < b * ratioTarget L next v (h L)
    simpa only [hZ, mul_one] using hb
  have hReadback (j : Fin p) : out (Sum.inl j) / out (Sum.inl (h L)) = ratioTarget L next v j :=
    RepeatCallerHandoff.coordinate_ratio (h L) j _ hb hZ out hOut
  have hZero : out (Sum.inl (y L)) = 0 := by
    rw [hOut]
    change b * ratioTarget L next v (y L) = 0
    rw [hY, mul_zero]
  have hXRead : out (Sum.inl (x L)) / out (Sum.inl (h L)) = 1 - v (obsB L) :=
    (hReadback (x L)).trans (hX.trans (by rw [hCarrier]))
  have hARead : out (Sum.inl (obsA L)) / out (Sum.inl (h L)) =
      read (Sum.inl (DispatchMergeMarkers.reg L 15)) / read (Sum.inl (h L)) :=
    (hReadback (obsA L)).trans ((hPublic 19).trans hA)
  have hBRead : out (Sum.inl (obsB L)) / out (Sum.inl (h L)) =
      read (Sum.inl (DispatchMergeMarkers.reg L 16)) / read (Sum.inl (h L)) :=
    (hReadback (obsB L)).trans ((hPublic 20).trans hB)
  have hCaller (j : Fin 6) : out (Sum.inl (PrepareSlots.caller (pl L) j)) / out (Sum.inl (h L)) =
      v (PrepareSlots.caller (pl L) j) :=
    (hReadback (PrepareSlots.caller (pl L) j)).trans (ratioTarget_keeps_caller L next v j)
  exact ⟨a,b,v,ha,hb,hs',hv,hx,hy,hOut,ratioTarget_control L next v hv.control,hPos,
    hXRead,hZero,hARead,hBRead,hCaller,hLen,hReq⟩

end Coconut.F4ReturnInitPC
