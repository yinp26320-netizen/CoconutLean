import Coconut.BootFeedback
import Coconut.BootSampleInput
import Coconut.EncodedParserFeedbackRun

/-! The C.4/C.5 handoff of the 139-page manuscript (pp. 62–64).
The six-layer BOOT prefill has logical width p and two heads of width p.
The rectangular matrix converts its paired LENGTH output to the parser
layout. Each of the parser's four one-dimensional cache slots reads a
separate computation layer of the same prefill result. -/

noncomputable section
namespace Coconut.BootParserFeedbackEntry

open BootTransition EncodedParserGates EncodedParserFeedbackRun FiniteCircuit

/-- The four live entrance registers each read one positive physical coordinate. -/
def entryRow {p : ℕ} (L : BootTransition.Layout p) : Slot → (Fin p ⊕ Fin p) → ℚ
  | .reg .carrier => basis (.inl (reg L 0))
  | .reg .constant => basis (.inl (NoPELayout.dconst L))
  | .reg .fingerprint => basis (.inl (reg L 7))
  | .reg (.control .entry) => basis (.inl (pcLength L))
  | _ => 0

/-- Rectangular physical interface. The negative row reproduces the paired half. -/
def entryRows {p : ℕ} (L : BootTransition.Layout p) :
    Matrix (Fin ParserWidth ⊕ Fin ParserWidth) (Fin p ⊕ Fin p) ℚ
  | .inl i => entryRow L (slotIndex.symm i)
  | .inr i => -entryRow L (slotIndex.symm i)

private theorem profile_length_constant {p : ℕ} (L : BootTransition.Layout p) (c : ℚ) (u : ℝ) :
    profile L c u true (pcLength L) = 1 ∧ profile L c u true (NoPELayout.dconst L) = c := by
  rw [NoPELayout.dconst_eq]
  have hc : pcLength L ≠ Initialization.constant L.base := by
    have h := L.base.controls_ge
    simp only [pcLength, Initialization.boot, Initialization.constant, ne_eq, Fin.mk.injEq]
    omega
  have hl : 17 ≤ (pcLength L).val := by have := length_high L; omega
  have hd : 17 ≤ (Initialization.constant L.base).val := by have := Initialization.constant_large L.base; omega
  simp [profile, BosRead.unit, high_ne_reg L _ hl, high_ne_reg L _ hd, hc, Ne.symm hc]

private theorem entryRow_eval {p : ℕ} (L : BootTransition.Layout p) (c : ℚ) (u : ℝ) (s : Slot) :
    dot (entryRow L s) (pair (profile L c u true)) =
      liftRegisters (EncodedConstantParser.start u c) s := by
  obtain ⟨hl, hc⟩ := profile_length_constant L c u
  cases s with
  | test _ _ => simp [entryRow, liftRegisters]
  | flag _ => simp [entryRow, liftRegisters]
  | reg i =>
    cases i with
    | carrier => simpa [entryRow, liftRegisters, registerVector] using profile_front L c u true 0
    | fingerprint =>
      have h := profile_front L c u true 7
      rw [if_neg (by decide), if_neg (by decide), if_pos rfl] at h
      simpa [entryRow, liftRegisters, registerVector, EncodedConstantParser.start] using h
    | constant => simpa [entryRow, liftRegisters, registerVector, EncodedConstantParser.start] using hc
    | control q =>
      cases q <;> simp [entryRow, liftRegisters, registerVector, EncodedConstantParser.start, hl]
    | unread | markers | left _ | right _ =>
      simp [entryRow, liftRegisters, registerVector, EncodedConstantParser.start]

theorem entryRows_eval {p : ℕ} (L : BootTransition.Layout p) (word : List Bool) (u scale : ℝ) :
    qmul (entryRows L) (scale • pair (profile L (BootstrapConstant.encode
      (word.map EncodedConstantParser.bitGlyph)) u true)) =
      scale • pair (parserInput (EncodedConstantParser.encode (ConstantParserPrefixCost.start u word))) := by
  rw [qmul_smul, ← EncodedConstantParser.boot_entry]
  apply congrArg (fun x : Phys ParserWidth => scale • x)
  funext i
  cases i with
  | inl i => exact entryRow_eval L _ u (slotIndex.symm i)
  | inr i =>
    change dot (-(entryRow L (slotIndex.symm i))) _ = -_
    rw [dot_neg, entryRow_eval]
    rfl

end Coconut.BootParserFeedbackEntry

noncomputable section
namespace Coconut.BootParserFeedbackEntry
open BootNetwork EncodedParserFeedbackRun

/-- The four cache slots refer to the four computation layers after the two reading blocks. -/
def bootCacheLayer {p : ℕ} (L : BootTransition.Layout p) (eps K c : ℚ) (heps : 0 < eps)
    (i : CacheSlot) : Fin (network L eps K c heps).length :=
  ⟨2 + i.val, by rw [fixed_depth]; have hi : i.val < 4 := i.isLt; omega⟩

theorem bootCacheLayer_injective {p : ℕ} (L : BootTransition.Layout p) (eps K c : ℚ)
    (heps : 0 < eps) : Function.Injective (bootCacheLayer L eps K c heps) := by
  intro i j hij
  apply Fin.ext
  exact Nat.add_left_cancel (congrArg Fin.val hij)

/-- Each projected head reads logical slot 0 of its source K/V vectors. -/
def projectBootCaches {p t : ℕ} (L : BootTransition.Layout p) (eps K c : ℚ) (heps : 0 < eps)
    (past : CausalNetwork.Caches (network L eps K c heps) t) (i : CacheSlot) : Cache t 1 :=
  fun j =>
    let old := CausalNetwork.cacheAt (network L eps K c heps) past (bootCacheLayer L eps K c heps i) 0 j
    ⟨fun _ => old.key (Initialization.slot L.base 0),
     fun _ => old.value (Initialization.slot L.base 0)⟩

theorem projectBootCaches_source {p t : ℕ} (L : BootTransition.Layout p) (eps K c : ℚ)
    (heps : 0 < eps) (past : CausalNetwork.Caches (network L eps K c heps) t)
    (i : CacheSlot) (j : Fin t) :
    let old := CausalNetwork.cacheAt (network L eps K c heps) past (bootCacheLayer L eps K c heps i) 0 j
    (projectBootCaches L eps K c heps past i j).key 0 = old.key (Initialization.slot L.base 0) ∧
    (projectBootCaches L eps K c heps past i j).value 0 = old.value (Initialization.slot L.base 0) :=
  ⟨rfl, rfl⟩

private theorem bootCacheLayer_head {p : ℕ} (L : BootTransition.Layout p) (eps K c : ℚ)
    (heps : 0 < eps) (i : CacheSlot) :
    CausalNetwork.layerHead (network L eps K c heps) (bootCacheLayer L eps K c heps i) 0 = zeroHead L := by
  change Fin 4 at i
  fin_cases i <;> rfl

/-- Prefilling the actual six-layer network writes exactly the same one-dimensional K/V
as the parser's computation head, on every historical row. Both projections have zero K/V maps. -/
theorem projectBootCaches_prefill_compatible {p t : ℕ} (L : BootTransition.Layout p)
    (eps K c : ℚ) (heps : 0 < eps) (seed : Phys p) (raw : Fin t → Phys p)
    (i : CacheSlot) (j : Fin t) (v : Phys (Fintype.card EncodedParserGates.Slot)) :
    projectBootCaches L eps K c heps ((Prefill.prefill (network L eps K c heps) seed raw).caches) i j =
      bornKV (Circuit.computationHead (Fintype.card EncodedParserGates.Slot)) v := by
  unfold projectBootCaches
  rw [Prefill.prefill_caches, CausalNetwork.cacheAt_history, bootCacheLayer_head]
  simp only [bornKV, KV.mk.injEq]
  constructor <;> funext k <;> simp [zeroHead, Circuit.computationHead, qmul]

end Coconut.BootParserFeedbackEntry

namespace Coconut.BootParserFeedbackEntry

open EncodedParserFeedbackRun EncodedParserGates ConstantParserPrefixCost

/-- The BOOT parameter carries the parser constants, independently of the
raw word whose BOS fingerprint is read during prefill. -/
def encodedConstant (raw : List Bool) : ℚ :=
  BootstrapConstant.encode (raw.map EncodedConstantParser.bitGlyph)

/-- A single BOOT prefill produces both objects consumed by the adapter. -/
noncomputable def bootActual {p n : ℕ} (L : BootTransition.Layout p) (eps K : ℚ)
    (heps : 0 < eps) (seed : Phys p) (tokens : Fin (n + 1) → BosProtocol.Token) (raw : List Bool) :
    FeedbackPrefix.State (BootNetwork.network L eps K (encodedConstant raw) heps) (n + 1) :=
  Prefill.prefill (BootNetwork.network L eps K (encodedConstant raw) heps) seed
    (fun j => BosProtocol.embed L.base.reader.base (tokens j))

/-- The bridge is a fixed rectangular hidden-state map followed by the
specified projection of four actual BOOT tail caches. LENGTH becomes
parser entry, leaving the first parser copy to its first feedback pass. -/
noncomputable def bootPrefill_frame {p n : ℕ} (L : BootTransition.Layout p) (eps K : ℚ)
    (heps : 0 < eps) (seed : Phys p) (tokens : Fin (n + 1) → BosProtocol.Token) (raw : List Bool) :
    Frame (n + 1) :=
  let actual := bootActual L eps K heps seed tokens raw
  ⟨qmul (entryRows L) actual.hidden, projectBootCaches L eps K (encodedConstant raw) heps actual.caches⟩

theorem bootPrefill_frame_cache {p n : ℕ} (L : BootTransition.Layout p) (eps K : ℚ)
    (heps : 0 < eps) (seed : Phys p) (tokens : Fin (n + 1) → BosProtocol.Token) (raw : List Bool) :
    (bootPrefill_frame L eps K heps seed tokens raw).caches =
      projectBootCaches L eps K (encodedConstant raw) heps (bootActual L eps K heps seed tokens raw).caches :=
  rfl

/-- Each row inherited from the actual prefill is compatible with the
one-dimensional parser computation head. -/
theorem bootPrefill_frame_cache_compatible {p n : ℕ} (L : BootTransition.Layout p) (eps K : ℚ)
    (heps : 0 < eps) (seed : Phys p) (tokens : Fin (n + 1) → BosProtocol.Token) (raw : List Bool)
    (i : CacheSlot) (j : Fin (n + 1)) (v : Phys ParserWidth) :
    (bootPrefill_frame L eps K heps seed tokens raw).caches i j =
      bornKV (Circuit.computationHead ParserWidth) v := by
  rw [bootPrefill_frame_cache]
  exact projectBootCaches_prefill_compatible L eps K (encodedConstant raw) heps seed
    (fun k => BosProtocol.embed L.base.reader.base (tokens k)) i j v

/-- The histories read from BOOT remain the prefix of the real cache
in every parser pass, including passes beyond completion. -/
theorem bootParser_keeps_projected {p n : ℕ} (L : BootTransition.Layout p) (eps K : ℚ)
    (heps : 0 < eps) (seed : Phys p) (tokens : Fin (n + 1) → BosProtocol.Token) (raw : List Bool)
    (fuel : ℕ) (i : CacheSlot) (j : Fin (n + 1)) :
    (runFeedback eps K (bootPrefill_frame L eps K heps seed tokens raw) fuel).caches i
        (j.castAdd fuel) =
      projectBootCaches L eps K (encodedConstant raw) heps (bootActual L eps K heps seed tokens raw).caches i j := by
  rw [feedbackCache_keeps_initial, bootPrefill_frame_cache]

/-- The parser's paired entrance is an output of the matrix on the actual
positive BOOT/LENGTH hidden. No target-register initialization is a premise. -/
theorem bootPrefill_entry {p n : ℕ} (L : BootTransition.Layout p) (eps K : ℚ)
    (heps : 0 < eps) (hK : 0 < K) (seed : Phys p) (tokens : Fin (n + 1) → BosProtocol.Token)
    (ht : ∀ j, tokens j = .bos ↔ j.val = 0) (raw : List Bool) :
    ∃ scale : ℝ, 0 < scale ∧
      (bootPrefill_frame L eps K heps seed tokens raw).hidden =
        scale • pair (parserInput (EncodedConstantParser.encode (start (BosRead.fingerprint n) raw))) := by
  obtain ⟨scale, hs, hx⟩ := BootFeedback.prefill_handoff L eps K (encodedConstant raw)
    heps hK seed tokens ht
  refine ⟨scale, hs, ?_⟩
  unfold bootPrefill_frame bootActual
  dsimp only
  rw [hx]
  exact entryRows_eval L raw (BosRead.fingerprint n) scale

theorem bootParser_prefix {p n : ℕ} (L : BootTransition.Layout p) (eps K : ℚ)
    (heps : 0 < eps) (hK : 0 < K) (seed : Phys p) (tokens : Fin (n + 1) → BosProtocol.Token)
    (ht : ∀ j, tokens j = .bos ↔ j.val = 0) (raw : List Bool) (fuel : ℕ) :
    Represents (runFeedback eps K (bootPrefill_frame L eps K heps seed tokens raw) fuel).hidden
      (parsePrefix (BosRead.fingerprint n) raw fuel) := by
  obtain ⟨_, hs, hinit⟩ := bootPrefill_entry L eps K heps hK seed tokens ht raw
  exact feedbackPrefix_correct eps K heps hK _ (BosRead.fingerprint n) raw hs hinit fuel

theorem bootParser_fingerprint {p n : ℕ} (L : BootTransition.Layout p) (eps K : ℚ)
    (heps : 0 < eps) (hK : 0 < K) (seed : Phys p) (tokens : Fin (n + 1) → BosProtocol.Token)
    (ht : ∀ j, tokens j = .bos ↔ j.val = 0) (raw : List Bool) (fuel : ℕ) :
    readRegister (runFeedback eps K (bootPrefill_frame L eps K heps seed tokens raw) fuel).hidden
      .fingerprint = BosRead.fingerprint n := by
  rw [(bootParser_prefix L eps K heps hK seed tokens ht raw fuel).readRegister_eq]
  exact (parsePrefix_preserved (BosRead.fingerprint n) raw fuel).2

theorem bootParser_first {p n : ℕ} (L : BootTransition.Layout p) (eps K : ℚ)
    (heps : 0 < eps) (hK : 0 < K) (seed : Phys p) (tokens : Fin (n + 1) → BosProtocol.Token)
    (ht : ∀ j, tokens j = .bos ↔ j.val = 0) (raw : List Bool) :
    let out := (runFeedback eps K (bootPrefill_frame L eps K heps seed tokens raw) 1).hidden
    readRegister out (.control (.len 0)) = 1 ∧
      readRegister out .unread = (encodedConstant raw : ℝ) ∧
      readRegister out .constant = (encodedConstant raw : ℝ) ∧
      readRegister out .fingerprint = BosRead.fingerprint n ∧
      readRegister out .markers = 0 ∧
      ∀ j : Fin 6, readRegister out (.left j) = 0 ∧ readRegister out (.right j) = 0 := by
  dsimp only
  have hr := bootParser_prefix L eps K heps hK seed tokens ht raw 1
  have hc : EncodedConstantParser.bitStack raw = (encodedConstant raw : ℝ) :=
    (BootstrapConstant.cast_encode _).symm
  refine ⟨(hr.readRegister_eq _).trans rfl, (hr.readRegister_eq _).trans hc,
    (hr.readRegister_eq _).trans hc, (hr.readRegister_eq _).trans rfl, (hr.readRegister_eq _).trans rfl, ?_⟩
  intro j
  constructor
  · rw [hr.readRegister_eq]
    change (EncodedConstantParser.encode (parsePrefix (BosRead.fingerprint n) raw 1)).left j = 0
    rw [encoded_left]
    split <;> rfl
  · rw [hr.readRegister_eq]
    change (EncodedConstantParser.encode (parsePrefix (BosRead.fingerprint n) raw 1)).right j = 0
    rw [encoded_right]
    split <;> rfl

/-- The same prefill starts the first parser pass and the entire six-field
feedback run. Completion occurs at the C.5 count measured from LENGTH. -/
theorem bootParser_six {p n : ℕ} (L : BootTransition.Layout p) (eps K : ℚ)
    (heps : 0 < eps) (hK : 0 < K) (seed : Phys p) (tokens : Fin (n + 1) → BosProtocol.Token)
    (ht : ∀ j, tokens j = .bos ↔ j.val = 0) (payloads : List (List Bool)) (h : payloads.length = 6)
    (fuel : ℕ) :
    let out := (runFeedback eps K (bootPrefill_frame L eps K heps seed tokens (packed payloads)) fuel).hidden
    (readRegister out (.control .done) = 1 ↔ parserTicks payloads ≤ fuel) ∧
      (parserTicks payloads ≤ fuel → ∀ i : Reg,
        readRegister out i = finishedValue (BosRead.fingerprint n) payloads h i) := by
  dsimp only
  obtain ⟨_, hs, hinit⟩ := bootPrefill_entry L eps K heps hK seed tokens ht (packed payloads)
  exact ⟨(feedbackSix_spec eps K heps hK _ (BosRead.fingerprint n) payloads h hs hinit fuel).1,
    fun hf i => feedbackSix_registers eps K heps hK _ (BosRead.fingerprint n) payloads h hs hinit fuel hf i⟩

end Coconut.BootParserFeedbackEntry

namespace Coconut.BootParserFeedbackEntry

open EncodedParserFeedbackRun EncodedParserGates ConstantParserPrefixCost

/-- Feed the existing BOS, bits, EOS prompt through the six BOOT layers.
The input word and the six serialized numeric fields are independent. -/
noncomputable def bootWord_frame {p n : ℕ} (L : BootTransition.Layout p) (eps K : ℚ)
    (heps : 0 < eps) (seed : Phys p) (bits : Fin n → Bool) (raw : List Bool) :
    Frame (n + 2) :=
  bootPrefill_frame L eps K heps seed (BootSampleInput.prompt bits) raw

theorem bootWord_six {p n : ℕ} (L : BootTransition.Layout p) (eps K : ℚ)
    (heps : 0 < eps) (hK : 0 < K) (seed : Phys p) (bits : Fin n → Bool)
    (payloads : List (List Bool)) (h : payloads.length = 6) (fuel : ℕ) :
    let out := (runFeedback eps K (bootWord_frame L eps K heps seed bits (packed payloads)) fuel).hidden
    (readRegister out (.control .done) = 1 ↔ parserTicks payloads ≤ fuel) ∧
      (parserTicks payloads ≤ fuel → ∀ i : Reg,
        readRegister out i = finishedValue (BosRead.fingerprint (n + 1)) payloads h i) :=
  bootParser_six L eps K heps hK seed (BootSampleInput.prompt bits) (BootSampleInput.prompt_bos bits)
    payloads h fuel

private def bosOnly : Fin 1 → BosProtocol.Token := fun _ => .bos

private theorem bosOnly_guard (j : Fin 1) : bosOnly j = .bos ↔ j.val = 0 := by
  simp [bosOnly]

example {p : ℕ} (L : BootTransition.Layout p) (eps K : ℚ)
    (heps : 0 < eps) (hK : 0 < K) (seed : Phys p) (raw : List Bool) :
    let out := (runFeedback eps K (bootPrefill_frame L eps K heps seed bosOnly raw) 1).hidden
    readRegister out (.control (.len 0)) = 1 ∧ readRegister out .fingerprint = 0 := by
  have hs := bootParser_first L eps K heps hK seed bosOnly bosOnly_guard raw
  exact ⟨hs.1, hs.2.2.2.1.trans BosRead.fingerprint_zero⟩

private def sixFields : List (List Bool) := [[true], [false], [true, false], [true], [true, true], [true]]

example {p : ℕ} (L : BootTransition.Layout p) (eps K : ℚ)
    (heps : 0 < eps) (hK : 0 < K) (seed : Phys p) :
    let bits : Fin 0 → Bool := Fin.elim0
    let frame := bootWord_frame L eps K heps seed bits (packed sixFields)
    let out := (runFeedback eps K frame (parserTicks sixFields)).hidden
    BootSampleInput.prompt bits 0 = .bos ∧ BootSampleInput.prompt bits 1 = .eos ∧
      0 < readRegister out .fingerprint ∧ readRegister out (.control .done) = 1 ∧
      readRegister out (.right 5) = EncodedConstantParser.symbolStack [.plus, .digit true, .stop] := by
  dsimp only
  have h := bootWord_six L eps K heps hK seed (Fin.elim0 : Fin 0 → Bool) sixFields rfl (parserTicks sixFields)
  refine ⟨(BootSampleInput.prompt_bos _ 0).2 rfl, (BootSampleInput.prompt_eos _ 1).2 rfl, ?_,
    h.1.mpr le_rfl, (h.2 le_rfl (.right 5)).trans rfl⟩
  rw [h.2 le_rfl .fingerprint]
  exact BosRead.fingerprint_pos (by decide)

end Coconut.BootParserFeedbackEntry
