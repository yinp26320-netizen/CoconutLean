import Coconut.BootParserFeedbackEntry
import Coconut.BootSampleNetwork
import Coconut.BootSampleInput

/-! Same-width BOOT and first parser feedback for C.4–C.5 of the 139-page
manuscript. The first two fixed layers are native reading blocks. All
seven layers have two head slots of width p. The added group runs before the original BOOT commit, consumes old LENGTH,
and writes the first parser state into a disjoint compiler region. Full
hidden feedback and per-layer histories use the same network at each position. -/

noncomputable section
namespace Coconut.FixedWidthBootParser

open FiniteCircuit EncodedParserGates EncodedParserFeedbackRun BootTransition

structure Layout (p : ℕ) where
  base : SampleSlots.Layout p
  room : NoPELayout.workStart base.base + 10 + ParserWidth ≤ p

def parserAddr {p : ℕ} (L : Layout p) (j : Fin ParserWidth) : Fin p :=
  ⟨NoPELayout.workStart L.base.base + 10 + j.val, by have := L.room; have := j.isLt; omega⟩

def addr {p : ℕ} (L : Layout p) (s : Slot) : Fin p := parserAddr L (slotIndex s)
def parserView {p : ℕ} (L : Layout p) (v : Vec p) : Vec ParserWidth := fun j => v (parserAddr L j)

theorem parserAddr_injective {p : ℕ} (L : Layout p) : Function.Injective (parserAddr L) := by
  intro a b h
  apply Fin.ext
  exact Nat.add_left_cancel (congrArg Fin.val h)

@[simp] theorem addr_eq_addr {p : ℕ} (L : Layout p) (s t : Slot) : addr L s = addr L t ↔ s = t :=
  (parserAddr_injective L).eq_iff.trans slotIndex.injective.eq_iff

theorem parserAddr_after_work {p : ℕ} (L : Layout p) (j : Fin ParserWidth) :
    NoPELayout.workStart L.base.base + 10 ≤ (parserAddr L j).val := Nat.le_add_right _ _

@[simp] theorem addr_ne_pcLength {p : ℕ} (L : Layout p) (s : Slot) : addr L s ≠ pcLength L.base.base := by
  rw [← SampleSlots.pc_length L.base]
  intro h
  have hi := congrArg Fin.val h
  have ha := parserAddr_after_work L (slotIndex s)
  have hb := SampleSlots.pc_before L.base 0
  change (parserAddr L (slotIndex s)).val = _ at hi
  omega

private def lengthTargets {p : ℕ} (L : Layout p) (i : Fin p) : Prop :=
  i = addr L (.reg .carrier) ∨ i = addr L (.reg (.control (.len 0)))

private def constantTargets {p : ℕ} (L : Layout p) (i : Fin p) : Prop :=
  i = addr L (.reg .constant) ∨ i = addr L (.reg .unread)

open Classical in
def stageGroup {p : ℕ} (L : Layout p) : Groups.Group p 2 where
  A i := if i = pcLength L.base.base then 0
    else if lengthTargets L i then basis i + basis (pcLength L.base.base) else basis i
  C j := (if j = 0 then basis (NoPELayout.dconst L.base.base) else basis (reg L.base.base 7))
    + basis (pcLength L.base.base) - basis (reg L.base.base 0)
  D i := if constantTargets L i then basis 0 else if i = addr L (.reg .fingerprint) then basis 1 else 0

open Classical in
def stage {p : ℕ} (L : Layout p) (v : Vec p) : Vec p := fun i =>
  (if i = pcLength L.base.base then 0
   else if lengthTargets L i then v i + v (pcLength L.base.base) else v i) +
  (if constantTargets L i then relu (v (NoPELayout.dconst L.base.base) + v (pcLength L.base.base) - v (reg L.base.base 0))
   else if i = addr L (.reg .fingerprint) then relu (v (reg L.base.base 7) + v (pcLength L.base.base) - v (reg L.base.base 0))
   else 0)

theorem stage_eval {p : ℕ} (L : Layout p) (v : Vec p) : Groups.eval (stageGroup L) v = stage L v := by
  funext i
  change dot ((stageGroup L).A i) v + dot ((stageGroup L).D i) (fun j => relu (dot ((stageGroup L).C j) v)) = _
  simp only [stageGroup, stage]
  split_ifs <;> simp [*]

theorem stage_keeps {p : ℕ} (L : Layout p) (v : Vec p) (i : Fin p)
    (hp : i ≠ pcLength L.base.base) (hh : i ≠ addr L (.reg .carrier))
    (hl : i ≠ addr L (.reg (.control (.len 0)))) (hc : i ≠ addr L (.reg .constant))
    (hr : i ≠ addr L (.reg .unread)) (hf : i ≠ addr L (.reg .fingerprint)) : stage L v i = v i := by
  simp [stage, lengthTargets, constantTargets, hp, hh, hl, hc, hr, hf]

theorem stage_clears_length {p : ℕ} (L : Layout p) (v : Vec p) :
    stage L v (pcLength L.base.base) = 0 := by
  have h (s : Slot) : pcLength L.base.base ≠ addr L s := (addr_ne_pcLength L s).symm
  simp [stage, constantTargets, h]
private theorem prof_constant {p : ℕ} (L : Layout p) (c : ℚ) (f : ℝ) (b : Bool) :
    profile L.base.base c f b (NoPELayout.dconst L.base.base) = c := by
  rw [NoPELayout.dconst_eq]
  have hc : pcLength L.base.base ≠ Initialization.constant L.base.base.base := by
    have h := L.base.base.base.controls_ge
    simp only [pcLength, Initialization.boot, Initialization.constant, ne_eq, Fin.mk.injEq]
    omega
  have hd : 17 ≤ (Initialization.constant L.base.base.base).val := by
    have := Initialization.constant_large L.base.base.base
    omega
  have hb := (Initialization.boot_ne_constant L.base.base.base).symm
  change Initialization.constant L.base.base.base ≠ pcBoot L.base.base at hb
  cases b <;> simp [profile, BosRead.unit, high_ne_reg _ _ hd, Ne.symm hc, hb]

private theorem prof_length {p : ℕ} (L : Layout p) (c : ℚ) (f : ℝ) (b : Bool) :
    profile L.base.base c f b (pcLength L.base.base) = if b then 1 else 0 := by
  rw [← SampleSlots.pc_length]
  simpa using BootSampleFlow.profile_pc L.base c f b 0

private theorem prof_snapshot {p : ℕ} (L : Layout p) (c : ℚ) (f : ℝ) (b : Bool) :
    profile L.base.base c f b (reg L.base.base 7) = f := by
  have hh := profile_front L.base.base c f b 7
  rwa [if_neg (by decide), if_neg (by decide), if_pos rfl] at hh

private theorem prof_carrier {p : ℕ} (L : Layout p) (c : ℚ) (f : ℝ) (b : Bool) :
    profile L.base.base c f b (reg L.base.base 0) = 1 := by
  simpa using profile_front L.base.base c f b 0

private theorem prof_bank {p : ℕ} (L : Layout p) (c : ℚ) (f : ℝ) (b : Bool) (s : Slot) :
    profile L.base.base c f b (addr L s) = 0 := by
  apply BootSampleFlow.profile_work
  exact le_trans (Nat.le_add_right _ 10) (parserAddr_after_work L (slotIndex s))

theorem stage_cold {p : ℕ} (L : Layout p) (c : ℚ) (f : ℝ) (hc : 0 ≤ (c : ℝ) ∧ (c : ℝ) ≤ 1)
    (hf : 0 ≤ f ∧ f ≤ 1) :
    stage L (profile L.base.base c f false) = profile L.base.base c f false := by
  funext i
  have hl : profile L.base.base c f false (pcLength L.base.base) = 0 := prof_length L c f false
  simp only [stage, hl, prof_constant, prof_snapshot, prof_carrier, add_zero,
    relu_of_nonpos (sub_nonpos.mpr hc.2), relu_of_nonpos (sub_nonpos.mpr hf.2), ite_self]
  split_ifs with h
  · subst i
    exact hl.symm
  · rfl

theorem stage_length_view {p : ℕ} (L : Layout p) (word : List Bool) (f : ℝ) (hf : 0 ≤ f ∧ f ≤ 1) :
    let c := BootstrapConstant.encode (word.map EncodedConstantParser.bitGlyph)
    parserView L (stage L (profile L.base.base c f true)) =
      parserInput (EncodedConstantParser.encode (ConstantParserPrefixCost.parsePrefix f word 1)) := by
  dsimp only
  let c := BootstrapConstant.encode (word.map EncodedConstantParser.bitGlyph)
  have hc : 0 ≤ (c : ℝ) := by
    dsimp only [c]
    rw [BootstrapConstant.cast_encode]
    exact (Stack.encode_bounds _).1
  have he : EncodedConstantParser.encode (ConstantParserPrefixCost.parsePrefix f word 1) =
      EncodedConstantParser.step (EncodedConstantParser.start f c) := by
    change EncodedConstantParser.encode (ConstantParserPrefixCost.step (ConstantParserPrefixCost.start f word)) = _
    rw [← EncodedConstantParser.encoded_step_refines (ConstantParserPrefixCost.start f word) trivial, ← EncodedConstantParser.boot_entry]
  rw [he]
  funext i
  obtain ⟨s, rfl⟩ := slotIndex.surjective i
  change stage L (profile L.base.base c f true) (addr L s) =
    liftRegisters (EncodedConstantParser.step (EncodedConstantParser.start f c)) (slotIndex.symm (slotIndex s))
  simp only [Equiv.symm_apply_apply, stage, addr_ne_pcLength, if_false, prof_bank,
    prof_length, prof_carrier, prof_constant, prof_snapshot, ite_true,
    add_sub_cancel_right, relu_of_nonneg hc, relu_of_nonneg hf.1, lengthTargets, constantTargets, addr_eq_addr]
  cases s with
  | flag r => simp [liftRegisters]
  | test port top => simp [liftRegisters]
  | reg r =>
    cases r with
    | control q =>
      cases q <;> simp [liftRegisters, registerVector, EncodedConstantParser.step, EncodedConstantParser.start]
    | _ => simp [liftRegisters, registerVector, EncodedConstantParser.step, EncodedConstantParser.start]

end Coconut.FixedWidthBootParser

namespace Coconut.FixedWidthBootParser

open BootTransition

/-- The two clock groups, BOOT correction, and simultaneous commit preserve the
whole vector while BOOT, the clock registers, and its scratch coordinate are idle. -/
theorem bootTail_fixed {p : ℕ} (L : BootTransition.Layout p) (v : Vec p)
    (hBoot : v (pcBoot L) = 0) (hWork : v (work L) = 0)
    (hClock : ∀ j : Fin 17, 9 ≤ j.val → j.val ≤ 14 → v (reg L j) = 0) :
    Groups.run (groups L) v = v := by
  have h10 := hClock 10 (by decide) (by decide)
  have h11 := hClock 11 (by decide) (by decide)
  have h12 := hClock 12 (by decide) (by decide)
  have h13 := hClock 13 (by decide) (by decide)
  have h14 := hClock 14 (by decide) (by decide)
  have hc : clock12 L v = v := by
    funext i
    by_cases h : i = reg L 12
    · simp [clock12, h, h10, h11, h12, relu]
    · simp only [clock12, if_neg h]
      split_ifs with h'
      · simp [h', h10, h11, h13, relu]
      · rfl
  have hd : clockV L v = v := by
    funext i
    by_cases h : i = reg L 14 <;> simp [clockV, h, h11, h12, h13, h14, relu]
  have ho : ordinary L v = v := by
    funext i
    by_cases h : i = work L <;> simp [ordinary, h, hBoot, hWork, h10, relu]
  rw [run_eval, hc, hd, ho]
  funext i
  unfold commit
  split_ifs with hb hl hi10 hi9 hi11 hz
  · simp [hWork]
  · simp [hWork]
  · simp [h12, h13]
  · simp [h12, h13]
  · simp [hi11, h11, h14]
  · rcases hz with h | h | h | h <;> subst i <;> simp [h12, h13, h14, hWork]
  · rfl

end Coconut.FixedWidthBootParser

namespace Coconut.FixedWidthBootParser

open BootSampleNetwork CausalNetwork

/-- Both native readers have equal head histories after actual prefill,
independently of the computation groups following the readers. -/
theorem prefill_withTail_heads {p n : ℕ} (L : SampleSlots.Layout p) (eps K c : ℚ)
    (heps : 0 < eps) (gs : List (Groups.Group p 2)) (seed : Phys p) (x : Fin n → Phys p) :
    let pref := Prefill.prefill (withTail L eps K c heps gs) seed x
    pref.caches.1 1 = pref.caches.1 0 ∧ pref.caches.2.1 1 = pref.caches.2.1 0 := by
  dsimp only
  rw [Prefill.prefill_caches]
  exact ⟨rfl, rfl⟩

/-- On an initialized idle prompt output, the first complete feedback pass
applies the specified groups with the original network's two live readers. -/
theorem firstFeedback_withTail_hidden {p n : ℕ} (L : SampleSlots.Layout p) (eps K c : ℚ)
    (heps : 0 < eps) (hK : 0 < K) (gs : List (Groups.Group p 2)) (seed : Phys p)
    (x : Fin n → Phys p) (v : Vec p) (hr : Initialization.Ready L.base.base v)
    (hv : SampleCommit.Idle L v) {a : ℝ} (ha : 0 < a)
    (hpre : (Prefill.prefill (withTail L eps K c heps gs) seed x).hidden = a • pair v) :
    let bs := withTail L eps K c heps gs
    ∃ b : ℝ, 0 < b ∧
      (Prefill.continueRun bs (Prefill.prefill bs seed x) 1).hidden = b • pair (Groups.run gs v) := by
  intro bs
  change ∃ b : ℝ, 0 < b ∧
    (pass bs (Prefill.prefill bs seed x).caches (Prefill.prefill bs seed x).hidden).1 = _
  rw [show (Prefill.prefill bs seed x).hidden = a • pair v from hpre]
  exact SampleNetwork.reading_tail L eps K c heps hK gs _
    (prefill_withTail_heads L eps K c heps gs seed x) v hr hv ha

end Coconut.FixedWidthBootParser

namespace Coconut.FixedWidthBootParser

open EncodedParserGates EncodedParserFeedbackRun

/-- Read the old LENGTH before the existing BOOT commit can create it. -/
noncomputable def programGroups {p : ℕ} (L : Layout p) : List (Groups.Group p 2) :=
  stageGroup L :: BootTransition.groups L.base.base

noncomputable def network {p : ℕ} (L : Layout p) (eps K c : ℚ) (heps : 0 < eps) :
    CausalNetwork.Network p 2 p 2 :=
  BootSampleNetwork.withTail L.base eps K c heps (programGroups L)

theorem fixedWidth_depth {p : ℕ} (L : Layout p) (eps K c : ℚ) (heps : 0 < eps) :
    (network L eps K c heps).length = 7 := rfl

def promptInput {p n : ℕ} (L : Layout p) (tokens : Fin n → BosProtocol.Token) (i : Fin n) : Phys p :=
  BosProtocol.embed L.base.base.base.reader.base (tokens i)

noncomputable def fixedPrefill {p n : ℕ} (L : Layout p) (eps K c : ℚ)
    (heps : 0 < eps) (seed : Phys p) (tokens : Fin n → BosProtocol.Token) :
    FeedbackPrefix.State (network L eps K c heps) n :=
  Prefill.prefill (network L eps K c heps) seed (promptInput L tokens)

/-- The subsequent pass consumes the full returned hidden and all
returned histories of exactly the prefill network. -/
noncomputable def fixedRun {p n : ℕ} (L : Layout p) (eps K c : ℚ)
    (heps : 0 < eps) (seed : Phys p) (tokens : Fin n → BosProtocol.Token) (fuel : ℕ) :
    FeedbackPrefix.State (network L eps K c heps) (n + fuel) :=
  Prefill.continueRun (network L eps K c heps) (fixedPrefill L eps K c heps seed tokens) fuel

private theorem fingerprint_unit (n : ℕ) :
    0 ≤ BosRead.fingerprint n ∧ BosRead.fingerprint n ≤ 1 := by
  constructor
  · cases n with
    | zero => simp [BosRead.fingerprint_zero]
    | succ n => exact (BosRead.fingerprint_pos (Nat.succ_pos _)).le
  · unfold BosRead.fingerprint
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    have hdiv : Real.exp 1 / (Real.exp 1 + n) ≤ 1 :=
      (div_le_iff₀ (add_pos_of_pos_of_nonneg (Real.exp_pos _) hn)).mpr (by linarith)
    have ht : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
    linarith

private theorem constant_unit (word : List Bool) :
    0 ≤ (BootParserFeedbackEntry.encodedConstant word : ℝ) ∧
      (BootParserFeedbackEntry.encodedConstant word : ℝ) ≤ 1 := by
  have h := BootstrapConstant.encode_interval (word.map EncodedConstantParser.bitGlyph)
  change 0 ≤ BootParserFeedbackEntry.encodedConstant word ∧
    BootParserFeedbackEntry.encodedConstant word < 1 / 2 at h
  constructor
  · exact_mod_cast h.1
  · exact_mod_cast (h.2.le.trans (by norm_num : (1 / 2 : ℚ) ≤ 1))

private theorem addr_high {p : ℕ} (L : Layout p) (s : Slot) :
    NoPELayout.workStart L.base.base + 10 ≤ (addr L s).val := by
  change NoPELayout.workStart L.base.base + 10 ≤
    NoPELayout.workStart L.base.base + 10 + (slotIndex s).val
  omega

private theorem stage_keeps_before_parser {p : ℕ} (L : Layout p) (v : Vec p) (i : Fin p)
    (hi : i.val < NoPELayout.workStart L.base.base + 10)
    (hL : i ≠ BootTransition.pcLength L.base.base) : stage L v i = v i := by
  have hsep (s : Slot) : i ≠ addr L s := by
    intro he
    have h := congrArg Fin.val he
    have hb := addr_high L s
    omega
  exact stage_keeps L v i hL (hsep _) (hsep _) (hsep _) (hsep _) (hsep _)

private theorem stage_keeps_front {p : ℕ} (L : Layout p) (v : Vec p) (j : Fin 17) :
    stage L v (BootTransition.reg L.base.base j) = v (BootTransition.reg L.base.base j) := by
  apply stage_keeps_before_parser L v
  · have h := NoPELayout.firstWork_high L.base.base
    have hj := BootTransition.reg_low L.base.base j
    change (BootTransition.reg L.base.base j).val < (NoPELayout.firstWork L.base.base).val + 10
    omega
  · exact (BootTransition.high_ne_reg L.base.base _ (by have := BootTransition.length_high L.base.base; omega) j).symm

private theorem groups_length {p : ℕ} (L : Layout p) (c : ℚ) (u : ℝ) :
    Groups.run (programGroups L) (BootTransition.profile L.base.base c u true) =
      stage L (BootTransition.profile L.base.base c u true) := by
  simp only [programGroups, Groups.run, stage_eval]
  apply bootTail_fixed
  · rw [stage_keeps_before_parser L _ _ _ (BootTransition.controls_distinct L.base.base).1]
    · simp [BootTransition.profile_boot]
    · have h := NoPELayout.firstWork_after_data L.base.base
      have hcontrols := L.base.base.base.controls_ge
      change (BootTransition.pcBoot L.base.base).val < (NoPELayout.firstWork L.base.base).val + 10
      simp only [BootTransition.pcBoot, Initialization.boot, Initialization.constant] at h ⊢
      omega
  · rw [stage_keeps_before_parser L _ _ _ (BootTransition.controls_distinct L.base.base).2.2.symm]
    · exact BootTransition.profile_work L.base.base c u true
    · change NoPELayout.workStart L.base.base < NoPELayout.workStart L.base.base + 10
      omega
  · intro j hj _
    rw [stage_keeps_front, BootTransition.profile_front]
    have h0 : j ≠ 0 := by intro he; subst j; change 9 ≤ 0 at hj; omega
    have h6 : j ≠ 6 := by intro he; subst j; change 9 ≤ 6 at hj; omega
    have h7 : j ≠ 7 := by intro he; subst j; change 9 ≤ 7 at hj; omega
    simp [h0, h6, h7]

/-- On the actual prefill pass the added group sees BOOT rather than
LENGTH. The same network leaves the final raw output at LENGTH. -/
theorem fixedWidth_prefill_length {p n : ℕ} (L : Layout p) (eps K : ℚ)
    (heps : 0 < eps) (hK : 0 < K) (seed : Phys p)
    (tokens : Fin (n + 1) → BosProtocol.Token) (ht : ∀ j, tokens j = .bos ↔ j.val = 0)
    (word : List Bool) :
    let c := BootParserFeedbackEntry.encodedConstant word
    ∃ a : ℝ, 0 < a ∧ (fixedPrefill L eps K c heps seed tokens).hidden =
      a • pair (BootTransition.profile L.base.base c (BosRead.fingerprint n) true) := by
  dsimp only
  let c := BootParserFeedbackEntry.encodedConstant word
  let u := BosRead.fingerprint n
  have h := BootSampleNetwork.prefill_tail L.base eps K c heps hK (programGroups L) seed tokens ht
  dsimp only at h
  have hc := constant_unit word
  have hu := fingerprint_unit n
  have he : Groups.run (programGroups L) (BootTransition.profile L.base.base c u false) =
      BootTransition.profile L.base.base c u true := by
    simpa only [programGroups, Groups.run, stage_eval, stage_cold L c u hc hu] using
      BootTransition.run_profile L.base.base c u false
  rw [he] at h
  refine ⟨_, ?_, h⟩
  exact Groups.runScale_pos eps K heps hK _
    (nextScale_pos heps hK _ _ _ (BosBounds.kappa_pos heps hK n) _) _

/-- Actual first feedback on the same network that performed the prefill. -/
theorem fixedWidth_first_scaled {p n : ℕ} (L : Layout p) (eps K : ℚ)
    (heps : 0 < eps) (hK : 0 < K) (seed : Phys p)
    (tokens : Fin (n + 1) → BosProtocol.Token) (ht : ∀ j, tokens j = .bos ↔ j.val = 0)
    (word : List Bool) :
    let c := BootParserFeedbackEntry.encodedConstant word
    ∃ b : ℝ, 0 < b ∧ (fixedRun L eps K c heps seed tokens 1).hidden =
      b • pair (stage L (BootTransition.profile L.base.base c (BosRead.fingerprint n) true)) := by
  dsimp only
  let c := BootParserFeedbackEntry.encodedConstant word
  let u := BosRead.fingerprint n
  let v := BootTransition.profile L.base.base c u true
  obtain ⟨a, ha, hpre⟩ := fixedWidth_prefill_length L eps K heps hK seed tokens ht word
  have hs := firstFeedback_withTail_hidden L.base eps K c heps hK (programGroups L) seed
    (promptInput L tokens) v (BootFeedback.handoff_ready L.base.base c n)
    (BootSampleFlow.profile_idle L.base c u true) ha hpre
  obtain ⟨b, hb, hout⟩ := hs
  refine ⟨b, hb, ?_⟩
  rw [groups_length L c u] at hout
  exact hout

noncomputable def readParser {p : ℕ} (L : Layout p) (x : Phys p) : Vec ParserWidth :=
  fun i => x (.inl (parserAddr L i)) / x (.inl (BootTransition.reg L.base.base 0))

theorem fixedWidth_first_feedback {p n : ℕ} (L : Layout p) (eps K : ℚ)
    (heps : 0 < eps) (hK : 0 < K) (seed : Phys p)
    (tokens : Fin (n + 1) → BosProtocol.Token) (ht : ∀ j, tokens j = .bos ↔ j.val = 0)
    (word : List Bool) :
    let c := BootParserFeedbackEntry.encodedConstant word
    let x := (fixedRun L eps K c heps seed tokens 1).hidden
    0 < x (.inl (BootTransition.reg L.base.base 0)) ∧
      x (.inl (BootTransition.pcLength L.base.base)) = 0 ∧
      readParser L x = parserInput (EncodedConstantParser.encode
        (ConstantParserPrefixCost.parsePrefix (BosRead.fingerprint n) word 1)) := by
  dsimp only
  let c := BootParserFeedbackEntry.encodedConstant word
  let u := BosRead.fingerprint n
  let v := BootTransition.profile L.base.base c u true
  obtain ⟨scale, hs, hx⟩ := fixedWidth_first_scaled L eps K heps hK seed tokens ht word
  have hc : stage L v (BootTransition.reg L.base.base 0) = 1 := by
    rw [stage_keeps_front]
    simpa [v] using BootTransition.profile_front L.base.base c u true 0
  have hL := stage_clears_length L v
  change (fixedRun L eps K c heps seed tokens 1).hidden = scale • pair (stage L v) at hx
  rw [hx]
  refine ⟨?_, ?_, ?_⟩
  · simpa [Pi.smul_apply, smul_eq_mul, hc] using hs
  · simp [Pi.smul_apply, smul_eq_mul, hL]
  · calc
      _ = parserView L (stage L v) := by
        funext i
        simp [readParser, parserView, Pi.smul_apply, smul_eq_mul, hc, ne_of_gt hs]
      _ = _ := stage_length_view L word u (fingerprint_unit n)

theorem fixedWidth_cache_frozen {p n : ℕ} (L : Layout p) (eps K c : ℚ)
    (heps : 0 < eps) (seed : Phys p) (tokens : Fin n → BosProtocol.Token) (fuel : ℕ)
    (i : Fin (network L eps K c heps).length) (a : Fin 2) (j : Fin n) :
    CausalNetwork.cacheAt (network L eps K c heps) (fixedRun L eps K c heps seed tokens fuel).caches
        i a (j.castAdd fuel) =
      CausalNetwork.cacheAt (network L eps K c heps) (fixedPrefill L eps K c heps seed tokens).caches i a j :=
  Prefill.prompt_frozen (network L eps K c heps) seed (promptInput L tokens) fuel i a j

theorem fixedWidth_cache_birth {p n : ℕ} (L : Layout p) (eps K c : ℚ)
    (heps : 0 < eps) (seed : Phys p) (tokens : Fin n → BosProtocol.Token) (fuel : ℕ)
    (i : Fin (network L eps K c heps).length) (a : Fin 2) :
    let bs := network L eps K c heps
    let old := fixedRun L eps K c heps seed tokens fuel
    CausalNetwork.cacheAt bs (fixedRun L eps K c heps seed tokens (fuel + 1)).caches
        i a (Fin.last (n + fuel)) =
      bornKV (CausalNetwork.layerHead bs i a) (CausalNetwork.passInput bs old.caches old.hidden i) :=
  Prefill.continue_birth (network L eps K c heps) seed (promptInput L tokens) fuel i a

end Coconut.FixedWidthBootParser

namespace Coconut.FixedWidthBootParser

open EncodedParserGates EncodedParserFeedbackRun

theorem fixedWidth_prefill_slots {p n : ℕ} (L : Layout p) (eps K : ℚ)
    (heps : 0 < eps) (hK : 0 < K) (seed : Phys p)
    (tokens : Fin (n + 1) → BosProtocol.Token) (ht : ∀ j, tokens j = .bos ↔ j.val = 0)
    (word : List Bool) :
    let c := BootParserFeedbackEntry.encodedConstant word
    let x := (fixedPrefill L eps K c heps seed tokens).hidden
    0 < x (.inl (BootTransition.reg L.base.base 0)) ∧
      x (.inl (BootTransition.pcLength L.base.base)) = x (.inl (BootTransition.reg L.base.base 0)) ∧
      ∀ j : Fin ParserWidth, x (.inl (parserAddr L j)) = 0 := by
  dsimp only
  let c := BootParserFeedbackEntry.encodedConstant word
  let u := BosRead.fingerprint n
  obtain ⟨a, ha, hx⟩ := fixedWidth_prefill_length L eps K heps hK seed tokens ht word
  have hh : BootTransition.profile L.base.base c u true (BootTransition.reg L.base.base 0) = 1 := by
    simpa using BootTransition.profile_front L.base.base c u true 0
  have hl : BootTransition.profile L.base.base c u true (BootTransition.pcLength L.base.base) = 1 := by
    rw [← SampleSlots.pc_length L.base]
    simpa using BootSampleFlow.profile_pc L.base c u true 0
  change (fixedPrefill L eps K c heps seed tokens).hidden =
    a • pair (BootTransition.profile L.base.base c u true) at hx
  rw [hx]
  refine ⟨?_, ?_, ?_⟩
  · simpa [Pi.smul_apply, smul_eq_mul, hh] using ha
  · simp [Pi.smul_apply, smul_eq_mul, hh, hl]
  · intro j
    have h := BootSampleFlow.profile_work L.base c u true (parserAddr L j)
      (le_trans (Nat.le_add_right _ 10) (parserAddr_after_work L j))
    simp [Pi.smul_apply, smul_eq_mul, h]

/-- A literal BOS/binary word/EOS uses the identical seven-layer network
for the whole prompt and for the first parser feedback. -/
theorem fixedWidth_word_first {p n : ℕ} (L : Layout p) (eps K : ℚ)
    (heps : 0 < eps) (hK : 0 < K) (seed : Phys p) (bits : Fin n → Bool) (word : List Bool) :
    let c := BootParserFeedbackEntry.encodedConstant word
    let x := (fixedRun L eps K c heps seed (BootSampleInput.prompt bits) 1).hidden
    0 < x (.inl (BootTransition.reg L.base.base 0)) ∧
      x (.inl (BootTransition.pcLength L.base.base)) = 0 ∧
      readParser L x = parserInput (EncodedConstantParser.encode
        (ConstantParserPrefixCost.parsePrefix (BosRead.fingerprint (n + 1)) word 1)) :=
  fixedWidth_first_feedback L eps K heps hK seed (BootSampleInput.prompt bits)
    (BootSampleInput.prompt_bos bits) word

set_option maxRecDepth 8192 in
private def testLayout : Layout 225 where
  base := {
    base := {
      base := {
        reader := { base := ⟨by decide, 15, by decide⟩, room := by decide }
        states := 1
        controls := 11
        controls_ge := by decide
        room := by decide }
      digitalCount := 3
      digital_ge := by decide
      shadowCount := 1
      analogCount := 40
      analog_ge := by decide
      room := by decide }
    controls_ge := by decide
    work_ge := by decide }
  room := by decide

private def emptyPrompt : Fin 2 → BosProtocol.Token :=
  BootSampleInput.prompt (Fin.elim0 : Fin 0 → Bool)

private def testWord := ConstantParserPrefixCost.packed
  [[true], [false], [false, true], [true], [false], [true, true]]

example :
    let c := BootParserFeedbackEntry.encodedConstant testWord
    let before := (fixedPrefill testLayout 1 1 c (by decide) (0 : Phys 225) emptyPrompt).hidden
    let after := (fixedRun testLayout 1 1 c (by decide) (0 : Phys 225) emptyPrompt 1).hidden
    let length := BootTransition.pcLength testLayout.base.base
    let h := BootTransition.reg testLayout.base.base 0
    before (.inl length) = before (.inl h) ∧ after (.inl length) = 0 ∧
      readParser testLayout after (slotIndex (.reg .unread)) = (c : ℝ) ∧
      readParser testLayout after (slotIndex (.reg (.control (.len 0)))) = 1 := by
  dsimp only
  have h0 := fixedWidth_prefill_slots testLayout 1 1 (by decide) (by decide) (0 : Phys 225)
    emptyPrompt (BootSampleInput.prompt_bos _) testWord
  have h1 := fixedWidth_word_first testLayout 1 1 (by decide) (by decide) (0 : Phys 225)
    (Fin.elim0 : Fin 0 → Bool) testWord
  refine ⟨h0.2.1, h1.2.1, ?_, ?_⟩
  · unfold emptyPrompt
    rw [h1.2.2, parserInput_register]
    exact (BootstrapConstant.cast_encode _).symm
  · unfold emptyPrompt
    rw [h1.2.2, parserInput_register]
    rfl

private def bosOnly : Fin 1 → BosProtocol.Token := fun _ => .bos

example (word : List Bool) :
    let c := BootParserFeedbackEntry.encodedConstant word
    let x := (fixedRun testLayout 1 1 c (by decide) (0 : Phys 225) bosOnly 1).hidden
    readParser testLayout x (slotIndex (.reg .fingerprint)) = 0 := by
  dsimp only
  have ht (j : Fin 1) : bosOnly j = .bos ↔ j.val = 0 := by
    simp [bosOnly]
  have h := fixedWidth_first_feedback testLayout 1 1 (by decide) (by decide)
    (0 : Phys 225) bosOnly ht word
  rw [h.2.2, parserInput_register]
  exact BosRead.fingerprint_zero

end Coconut.FixedWidthBootParser
