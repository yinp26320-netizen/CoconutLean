import Coconut.EncodedParserGates

/-! Continuous exact-real feedback for the fixed four-group C.5 parser
in the 139-page manuscript (pp. 63–64). Every runtime step uses the
actual complete returned hidden and its four actual returned histories.
The symbolic parser and common carrier are verification data. -/

namespace Coconut.EncodedParserFeedbackRun

open EncodedParserGates

abbrev CacheSlot := Fin (parserProgram.layers.length + 1)

/-- Read a layer's actual updated history at its index in the compiled pass. -/
noncomputable def returnedCache {t : ℕ} (eps K : ℚ) (past : CacheSlot → Cache t 1)
    (hidden : Phys (Fintype.card Slot)) (i : CacheSlot) : Cache (t + 1) 1 :=
  (Circuit.execute eps K parserProgram past hidden).2[i.val]'(by
    rw [Circuit.execute_cache_count]
    exact i.isLt)

private theorem runStandard_cache_append {t p r d : ℕ} (eps K : ℚ)
    (heads : ℕ → Head p d) (past : ℕ → Cache t d)
    (gs : List (Groups.Group p r)) (offset : ℕ) (x : Phys p) (n : ℕ) (hn : n < gs.length) :
    (Groups.runStandard eps K heads past gs offset x).2[n]'(by
      rw [Groups.runStandard_cache_count]; exact hn) =
      appendKV (past (offset + n))
        (bornKV (heads (offset + n)) (Groups.runBlocks eps K (gs.take n) x)) := by
  induction gs generalizing offset x n with
  | nil => simp at hn
  | cons g gs ih =>
    cases n with
    | zero =>
      simp only [Groups.runStandard, List.getElem_cons_zero, Nat.add_zero, List.take_zero,
        Groups.runBlocks]
      rfl
    | succ n =>
      have h := ih (offset + 1) (standardBlock eps K (heads offset) 0 g.A g.C g.D (past offset) x).1
        n (Nat.lt_of_succ_lt_succ hn)
      simpa only [Groups.runStandard, List.getElem_cons_succ, List.take_succ_cons,
        Groups.runBlocks, standardBlock_zero_projection, Nat.add_assoc, Nat.add_left_comm,
        Nat.add_comm] using h

theorem returnedCache_append {t : ℕ} (eps K : ℚ) (past : CacheSlot → Cache t 1)
    (hidden : Phys (Fintype.card Slot)) (i : CacheSlot) :
    returnedCache eps K past hidden i = appendKV (past i)
      (bornKV (Circuit.computationHead (Fintype.card Slot))
        (Groups.runBlocks eps K ((Circuit.compile parserProgram).take i.val) hidden)) := by
  have hi : i.val < (Circuit.compile parserProgram).length := by
    rw [Circuit.compile_length]; exact i.isLt
  have hslot : Circuit.layerSlot parserProgram i.val = i :=
    Fin.ext (Circuit.layerSlot_val _ _ i.isLt)
  simpa only [returnedCache, Circuit.execute, Nat.zero_add, hslot] using
    runStandard_cache_append eps K (fun _ => Circuit.computationHead (Fintype.card Slot))
      (fun n => past (Circuit.layerSlot parserProgram n)) (Circuit.compile parserProgram)
      0 hidden i.val hi

theorem returnedCache_old {t : ℕ} (eps K : ℚ) (past : CacheSlot → Cache t 1)
    (hidden : Phys (Fintype.card Slot)) (i : CacheSlot) (j : Fin t) :
    returnedCache eps K past hidden i j.castSucc = past i j := by
  rw [returnedCache_append, appendKV_old]

theorem returnedCache_current {t : ℕ} (eps K : ℚ) (past : CacheSlot → Cache t 1)
    (hidden : Phys (Fintype.card Slot)) (i : CacheSlot) :
    returnedCache eps K past hidden i (Fin.last t) =
      bornKV (Circuit.computationHead (Fintype.card Slot))
        (Groups.runBlocks eps K ((Circuit.compile parserProgram).take i.val) hidden) := by
  rw [returnedCache_append, appendKV_current]

end Coconut.EncodedParserFeedbackRun

namespace Coconut.EncodedParserFeedbackRun

open ConstantParserPrefixCost
open EncodedConstantParser (validIndex)

theorem parsePrefix_succ (u : ℝ) (raw : List Bool) (n : ℕ) :
    parsePrefix u raw (n + 1) = step (parsePrefix u raw n) := by
  unfold parsePrefix
  generalize start u raw = s
  induction n generalizing s with
  | zero => rfl
  | succ n ih => exact ih (step s)

private theorem step_validIndex (s : State ℝ) (hs : validIndex s) : validIndex (step s) := by
  rcases s with ⟨src,u,phase,r,t,l,right,done,k⟩
  cases phase with
  | entry => simp [step, validIndex]
  | len =>
    cases r with
    | nil => simp [step, validIndex]
    | cons b r => cases b <;> simpa [step, validIndex] using hs
  | bit => cases t <;> cases r <;> simp_all [step, validIndex]
  | rev =>
    cases l with
    | cons b l => simpa [step, validIndex] using hs
    | nil =>
      have h : done.length < 6 := hs
      by_cases ht : done.length + 1 = 6
      · simp [step, fieldMode, validIndex, ht]
      · have hn : done.length + 1 < 6 := by omega
        simp [step, fieldMode, validIndex, ht, hn]
  | done => trivial
  | invalid => trivial

theorem parsePrefix_validIndex (u : ℝ) (raw : List Bool) (n : ℕ) :
    validIndex (parsePrefix u raw n) := by
  induction n with
  | zero => trivial
  | succ n ih => rw [parsePrefix_succ]; exact step_validIndex _ ih

private theorem fixed_of_ticks_eq (s : State ℝ) (h : (step s).ticks = s.ticks) : step s = s := by
  rcases s with ⟨src,u,phase,r,t,l,right,done,k⟩
  cases phase with
  | entry => simp [step] at h
  | len => cases r with
    | nil => simp [step] at h
    | cons b r => cases b <;> simp [step] at h
  | bit => cases t <;> cases r <;> simp [step] at h
  | rev => cases l <;> simp [step] at h
  | done => rfl
  | invalid => rfl

theorem parsePrefix_eq_parseSix_of_ge (u : ℝ) (payloads : List (List Bool))
    (h : payloads.length = 6) {fuel : ℕ} (hf : parserTicks payloads ≤ fuel) :
    parsePrefix u (packed payloads) fuel = parseSix u (packed payloads) := by
  let T := parserTicks payloads
  let P := 2 * (packed payloads).length + 7
  have clock := parsePrefix_bound u payloads h
  have fixed : step (parsePrefix u (packed payloads) T) = parsePrefix u (packed payloads) T := by
    apply fixed_of_ticks_eq
    rw [← parsePrefix_succ, clock, clock]
    change min (T+1) T = min T T
    omega
  have same (k : ℕ) : parsePrefix u (packed payloads) (T+k) = parsePrefix u (packed payloads) T := by
    induction k with
    | zero => rfl
    | succ k ih => rw [Nat.add_succ, parsePrefix_succ, ih, fixed]
  obtain ⟨_, _, _, _, _, _, _, _, full⟩ := parseSix_spec u payloads h
  have padded := clock P
  change (parseSix u (packed payloads)).ticks = min P T at padded
  change (parseSix u (packed payloads)).ticks = T at full
  have hP : T ≤ P := by omega
  change T ≤ fuel at hf
  calc
    _ = parsePrefix u (packed payloads) T := by simpa [Nat.add_sub_of_le hf] using same (fuel-T)
    _ = parsePrefix u (packed payloads) P := by simpa [Nat.add_sub_of_le hP] using (same (P-T)).symm
    _ = _ := rfl

theorem parsePrefix_done_iff (u : ℝ) (payloads : List (List Bool))
    (h : payloads.length = 6) (fuel : ℕ) :
    (parsePrefix u (packed payloads) fuel).phase = .done ↔ parserTicks payloads ≤ fuel := by
  constructor
  · intro done
    have fixed : step (parsePrefix u (packed payloads) fuel) = parsePrefix u (packed payloads) fuel := by
      simp [step, done]
    have tick := congrArg State.ticks ((parsePrefix_succ u (packed payloads) fuel).trans fixed)
    rw [parsePrefix_bound u payloads h, parsePrefix_bound u payloads h] at tick
    omega
  · intro hf
    rw [parsePrefix_eq_parseSix_of_ge u payloads h hf]
    exact (parseSix_spec u payloads h).1

end Coconut.EncodedParserFeedbackRun

namespace Coconut.EncodedParserFeedbackRun

open EncodedParserGates

abbrev ParserWidth := Fintype.card Slot

/-- The actual recurrent state of the four computation groups.
The cache length is the number of positions already processed. -/
structure Frame (t : ℕ) where
  hidden : Phys ParserWidth
  caches : CacheSlot → Cache t 1

/-- Use the complete hidden and every cache returned by the same pass. -/
noncomputable def advance {t : ℕ} (eps K : ℚ) (s : Frame t) : Frame (t + 1) :=
  let actual := Circuit.execute eps K parserProgram s.caches s.hidden
  ⟨feedback actual.1, fun i => actual.2[i.val]'(by
    change i.val < (Circuit.execute eps K parserProgram s.caches s.hidden).2.length
    rw [Circuit.execute_cache_count]
    exact i.isLt)⟩

noncomputable def runFeedback {t : ℕ} (eps K : ℚ) (initial : Frame t) :
    (fuel : ℕ) → Frame (t + fuel)
  | 0 => initial
  | n + 1 => advance eps K (runFeedback eps K initial n)

@[simp] theorem runFeedback_zero {t : ℕ} (eps K : ℚ) (initial : Frame t) :
    runFeedback eps K initial 0 = initial := rfl

theorem runFeedback_hidden_succ {t : ℕ} (eps K : ℚ) (initial : Frame t) (n : ℕ) :
    (runFeedback eps K initial (n + 1)).hidden =
      (Circuit.execute eps K parserProgram (runFeedback eps K initial n).caches
        (runFeedback eps K initial n).hidden).1 := rfl

theorem runFeedback_cache_succ {t : ℕ} (eps K : ℚ) (initial : Frame t)
    (n : ℕ) (i : CacheSlot) :
    (runFeedback eps K initial (n + 1)).caches i =
      returnedCache eps K (runFeedback eps K initial n).caches
        (runFeedback eps K initial n).hidden i := rfl

noncomputable def carrierIndex : Fin ParserWidth := slotIndex (.reg .carrier)

/-- The carrier and each numerator come from the real returned hidden. -/
noncomputable def normalized (x : Phys ParserWidth) : Vec ParserWidth :=
  fun i => x (.inl i) / x (.inl carrierIndex)

noncomputable def readRegister (x : Phys ParserWidth) (i : Reg) : ℝ :=
  normalized x (slotIndex (.reg i))

/-- A relation used only in the verification. In particular the
runtime Frame has neither a symbolic state nor a separate scale. -/
structure Represents (x : Phys ParserWidth) (s : ConstantParserPrefixCost.State ℝ) : Prop where
  carrier_pos : 0 < x (.inl carrierIndex)
  paired : x = x (.inl carrierIndex) • pair (parserInput (EncodedConstantParser.encode s))

theorem represents_of_scaled {x : Phys ParserWidth}
    {s : ConstantParserPrefixCost.State ℝ} {c : ℝ} (hc : 0 < c)
    (hx : x = c • pair (parserInput (EncodedConstantParser.encode s))) : Represents x s := by
  have hcarrier : x (.inl carrierIndex) = c := by
    rw [hx]
    simp [Pi.smul_apply, smul_eq_mul, registerVector, carrierIndex]
  constructor
  · rw [hcarrier]
    exact hc
  · rwa [hcarrier]

theorem Represents.normalized_eq {x : Phys ParserWidth} {s : ConstantParserPrefixCost.State ℝ}
    (h : Represents x s) : normalized x = parserInput (EncodedConstantParser.encode s) := by
  funext i
  change x (.inl i) / x (.inl carrierIndex) = _
  rw [congrFun h.paired (.inl i)]
  simp [Pi.smul_apply, smul_eq_mul, ne_of_gt h.carrier_pos]

theorem Represents.readRegister_eq {x : Phys ParserWidth} {s : ConstantParserPrefixCost.State ℝ}
    (h : Represents x s) (i : Reg) :
    readRegister x i = registerVector (EncodedConstantParser.encode s) i := by
  rw [readRegister, h.normalized_eq, parserInput_register]

end Coconut.EncodedParserFeedbackRun

namespace Coconut.EncodedParserFeedbackRun

open EncodedParserGates ConstantParserPrefixCost

/-- A single admissible paired entrance suffices for every prefix. Both
cache state and the full paired hidden are supplied by the actual run. -/
theorem feedbackPrefix_correct {t : ℕ} (eps K : ℚ) (heps : 0 < eps) (hK : 0 < K)
    (initial : Frame t) (u : ℝ) (raw : List Bool) {c : ℝ} (hc : 0 < c)
    (hinit : initial.hidden = c • pair (parserInput (EncodedConstantParser.encode (start u raw))))
    (fuel : ℕ) :
    Represents (runFeedback eps K initial fuel).hidden (parsePrefix u raw fuel) := by
  induction fuel with
  | zero =>
    change Represents initial.hidden (start u raw)
    exact represents_of_scaled hc hinit
  | succ n ih =>
    obtain ⟨scale, hscale, hnext⟩ :=
      parserGate_forward eps K heps hK (runFeedback eps K initial n).caches
        ih.carrier_pos (parsePrefix u raw n)
    apply represents_of_scaled hscale
    rw [runFeedback_hidden_succ, ih.paired, hnext, parsePrefix_succ,
      EncodedConstantParser.encoded_step_refines _ (parsePrefix_validIndex u raw n)]

/-- The new row is born from this group's actual layer input. The old
rows in that same group are preserved by appendKV. -/
theorem feedbackCache_append {t : ℕ} (eps K : ℚ) (initial : Frame t) (n : ℕ) (i : CacheSlot) :
    (runFeedback eps K initial (n + 1)).caches i =
      appendKV ((runFeedback eps K initial n).caches i)
        (bornKV (Circuit.computationHead ParserWidth)
          (Groups.runBlocks eps K ((Circuit.compile parserProgram).take i.val)
            (runFeedback eps K initial n).hidden)) := by
  rw [runFeedback_cache_succ, returnedCache_append]

theorem feedbackCache_keeps_initial {t : ℕ} (eps K : ℚ) (initial : Frame t)
    (i : CacheSlot) (j : Fin t) (fuel : ℕ) :
    (runFeedback eps K initial fuel).caches i (j.castAdd fuel) = initial.caches i j := by
  induction fuel with
  | zero => rfl
  | succ n ih =>
    have hj : j.castAdd (n + 1) = (j.castAdd n).castSucc := Fin.ext rfl
    rw [feedbackCache_append, hj, appendKV_old, ih]

private theorem encoded_done_iff (s : State ℝ) :
    registerVector (EncodedConstantParser.encode s) (.control .done) = 1 ↔ s.phase = .done := by
  unfold registerVector EncodedConstantParser.encode
  cases s.phase <;> simp [EncodedConstantParser.controlOf] <;> split <;> simp

/-- The first done control is read at precisely parserTicks. Further
physical passes keep extending the returned histories, with the entire
normalized vector fixed at the completed six-field state. -/
theorem feedbackSix_spec {t : ℕ} (eps K : ℚ) (heps : 0 < eps) (hK : 0 < K)
    (initial : Frame t) (u : ℝ) (payloads : List (List Bool)) (h : payloads.length = 6)
    {c : ℝ} (hc : 0 < c)
    (hinit : initial.hidden = c • pair (parserInput (EncodedConstantParser.encode (start u (packed payloads)))))
    (fuel : ℕ) :
    let out := runFeedback eps K initial fuel
    (readRegister out.hidden (.control .done) = 1 ↔ parserTicks payloads ≤ fuel) ∧
    (parserTicks payloads ≤ fuel →
      normalized out.hidden = parserInput (EncodedConstantParser.encode (parseSix u (packed payloads)))) := by
  dsimp only
  have hr := feedbackPrefix_correct eps K heps hK initial u (packed payloads) hc hinit fuel
  constructor
  · rw [hr.readRegister_eq, encoded_done_iff, parsePrefix_done_iff u payloads h]
  · intro hf
    rw [hr.normalized_eq, parsePrefix_eq_parseSix_of_ge u payloads h hf]

end Coconut.EncodedParserFeedbackRun

noncomputable section
namespace Coconut.EncodedParserFeedbackRun
open EncodedConstantParser EncodedParserGates ConstantParserPrefixCost

/-- Contents of a logical parser register at the six-field exit. -/
def finishedValue (u : ℝ) (payloads : List (List Bool)) (h : payloads.length = 6) : Reg → ℝ
  | .carrier => 1
  | .constant => (BootstrapConstant.encode ((packed payloads).map bitGlyph) : ℝ)
  | .fingerprint => u
  | .unread | .markers | .left _ => 0
  | .control q => if q = .done then 1 else 0
  | .right j => symbolStack (signedRecord (payloads.get ⟨j.val, h.symm ▸ j.isLt⟩))

/-- Read every field and control from its actual encoded coordinate at q_out. -/
theorem finished_registers (u : ℝ) (payloads : List (List Bool)) (h : payloads.length = 6)
    (i : Reg) :
    registerVector (EncodedConstantParser.encode (parseSix u (packed payloads))) i =
      finishedValue u payloads h i := by
  let raw := packed payloads
  have ho := encoded_parse_spec u payloads h
  dsimp only at ho
  rw [encoded_prefix_spec] at ho
  change let out := EncodedConstantParser.encode (parseSix u raw)
         out.pc = .done ∧ out.unread = 0 ∧ out.markers = 0 ∧
         out.constant = (BootstrapConstant.encode (raw.map bitGlyph) : ℝ) ∧ out.fingerprint = u ∧ _ at ho
  rcases ho with ⟨hq, hu, hm, hc, hf, hout⟩
  cases i with
  | carrier => rfl
  | constant => exact hc
  | fingerprint => exact hf
  | unread => exact hu
  | markers => exact hm
  | left j => exact (hout j).1
  | control q =>
    change (if q = (EncodedConstantParser.encode (parseSix u raw)).pc then 1 else 0 : ℝ) = _
    rw [hq]
    rfl
  | right j =>
    rw [show registerVector (EncodedConstantParser.encode (parseSix u (packed payloads))) (.right j) = _ from (hout j).2]
    have hj : j.val < payloads.length := h.symm ▸ j.isLt
    simp [finishedValue, List.getElem?_map, List.getElem?_eq_getElem hj]

end Coconut.EncodedParserFeedbackRun

namespace Coconut.EncodedParserFeedbackRun

open EncodedParserGates ConstantParserPrefixCost

/-- Every committed tape and control is read directly from the actual
feedback state, at the exact completion time or any later pass. -/
theorem feedbackSix_registers {t : ℕ} (eps K : ℚ) (heps : 0 < eps) (hK : 0 < K)
    (initial : Frame t) (u : ℝ) (payloads : List (List Bool)) (h : payloads.length = 6)
    {c : ℝ} (hc : 0 < c)
    (hinit : initial.hidden = c • pair (parserInput (EncodedConstantParser.encode (start u (packed payloads)))))
    (fuel : ℕ) (hf : parserTicks payloads ≤ fuel) (i : Reg) :
    readRegister (runFeedback eps K initial fuel).hidden i = finishedValue u payloads h i := by
  have hr := feedbackPrefix_correct eps K heps hK initial u (packed payloads) hc hinit fuel
  rw [hr.readRegister_eq, parsePrefix_eq_parseSix_of_ge u payloads h hf]
  exact finished_registers u payloads h i

private def samples : List (List Bool) := [[], [false, true], [true], [false], [true, false], [true]]

example : parserTicks samples = 40 := rfl

example {t : ℕ} (eps K : ℚ) (heps : 0 < eps) (hK : 0 < K) (initial : Frame t)
    (u c : ℝ) (hc : 0 < c)
    (hinit : initial.hidden = c • pair (parserInput (EncodedConstantParser.encode (start u (packed samples))))) :
    runFeedback eps K initial 0 = initial ∧
      readRegister (runFeedback eps K initial 1).hidden (.control (.len 0)) = 1 ∧
      readRegister (runFeedback eps K initial 4).hidden (.control (.len 1)) = 1 ∧
      readRegister (runFeedback eps K initial 4).hidden (.right 0) =
        EncodedConstantParser.symbolStack [.plus, .stop] := by
  have h1 := feedbackPrefix_correct eps K heps hK initial u (packed samples) hc hinit 1
  have h4 := feedbackPrefix_correct eps K heps hK initial u (packed samples) hc hinit 4
  exact ⟨rfl, (h1.readRegister_eq _).trans rfl, (h4.readRegister_eq _).trans rfl,
    (h4.readRegister_eq _).trans rfl⟩

example {t : ℕ} (eps K : ℚ) (heps : 0 < eps) (hK : 0 < K) (initial : Frame t)
    (u c : ℝ) (hc : 0 < c)
    (hinit : initial.hidden = c • pair (parserInput (EncodedConstantParser.encode (start u (packed samples))))) :
    readRegister (runFeedback eps K initial 39).hidden (.control .done) ≠ 1 ∧
      readRegister (runFeedback eps K initial 40).hidden (.control .done) = 1 ∧
      normalized (runFeedback eps K initial 40).hidden =
        normalized (runFeedback eps K initial 41).hidden ∧
      readRegister (runFeedback eps K initial 41).hidden (.right 5) =
        EncodedConstantParser.symbolStack [.plus, .digit true, .stop] := by
  have h39 := feedbackSix_spec eps K heps hK initial u samples rfl hc hinit 39
  have h40 := feedbackSix_spec eps K heps hK initial u samples rfl hc hinit 40
  have h41 := feedbackSix_spec eps K heps hK initial u samples rfl hc hinit 41
  exact ⟨fun hd => (by decide : ¬parserTicks samples ≤ 39) (h39.1.mp hd),
    h40.1.mpr (by decide), (h40.2 (by decide)).trans (h41.2 (by decide)).symm,
    (feedbackSix_registers eps K heps hK initial u samples rfl hc hinit 41 (by decide) (.right 5)).trans rfl⟩

end Coconut.EncodedParserFeedbackRun
