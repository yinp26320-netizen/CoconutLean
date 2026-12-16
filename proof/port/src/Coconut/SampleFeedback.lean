import Coconut.SampleNetwork
import Coconut.SampleProtected

/-! Exact finite SAMPLE execution in the actual full-hidden recurrence.
The initialized LENGTH entry and its captured observation are explicit premises.
The runtime state consists only of hidden and birth-frozen layer caches. -/
namespace Coconut.SampleFeedback

open SampleSlots SampleCommit SampleFlow SampleNetwork

noncomputable def sourceRun {p : ℕ} (L : Layout p) (theta : ℚ) (v : Vec p) : ℕ → Vec p
  | 0 => v
  | k + 1 => step L theta (sourceRun L theta v k)

theorem source_idle {p : ℕ} (L : Layout p) (theta : ℚ) (v : Vec p) (hv : Idle L v) (k : ℕ) :
    Idle L (sourceRun L theta v k) := by
  induction k with
  | zero => exact hv
  | succ k ih => exact step_idle L theta _ ih

theorem source_reg {p : ℕ} (L : Layout p) (theta : ℚ) (v : Vec p) (hv : Idle L v) (k : ℕ) (j : Fin 17) :
    sourceRun L theta v k (reg L j) = v (reg L j) := by
  induction k with
  | zero => rfl
  | succ k ih => exact (step_reg L theta _ (source_idle L theta v hv k) j).trans ih

theorem source_ready {p : ℕ} (L : Layout p) (theta : ℚ) (v : Vec p) (hv : Idle L v)
    (hr : Initialization.Ready L.base.base v) (k : ℕ) : Initialization.Ready L.base.base (sourceRun L theta v k) := by
  induction k with
  | zero => exact hr
  | succ k ih => exact step_ready L theta _ (source_idle L theta v hv k) ih

theorem continue_hidden {p H d r t : ℕ} (bs : CausalNetwork.Network p H d r)
    (initial : FeedbackPrefix.State bs t) (k : ℕ) :
    (Prefill.continueRun bs initial (k + 1)).hidden =
      (CausalNetwork.pass bs (Prefill.continueRun bs initial k).caches (Prefill.continueRun bs initial k).hidden).1 := rfl

theorem continue_cache {p H d r t : ℕ} (bs : CausalNetwork.Network p H d r)
    (initial : FeedbackPrefix.State bs t) (k : ℕ) :
    (Prefill.continueRun bs initial (k + 1)).caches =
      (CausalNetwork.pass bs (Prefill.continueRun bs initial k).caches (Prefill.continueRun bs initial k).hidden).2 := rfl

/-- No normalization or logical-state repair occurs between feedback positions.
The positive common scale and the source vector are proof witnesses only. -/
theorem simulation {p t : ℕ} (L : Layout p) (eps K c theta : ℚ) (heps : 0 < eps) (hK : 0 < K)
    (initial : FeedbackPrefix.State (network L eps K c theta heps) t)
    (hh : EqualHeads L eps K c theta heps initial.caches) (v : Vec p)
    (hv : Idle L v) (hr : Initialization.Ready L.base.base v) (h0 : v (reg L 0) = 1)
    {a : ℝ} (ha : 0 < a) (hi : initial.hidden = a • pair v) (k : ℕ) :
    ∃ b : ℝ, 0 < b ∧
      (Prefill.continueRun (network L eps K c theta heps) initial k).hidden = b • pair (sourceRun L theta v k) ∧
      EqualHeads L eps K c theta heps (Prefill.continueRun (network L eps K c theta heps) initial k).caches := by
  induction k with
  | zero => exact ⟨a, ha, hi, hh⟩
  | succ k ih =>
    obtain ⟨b, hb, he, hc⟩ := ih
    have hcarrier : sourceRun L theta v k (reg L 0) = 1 := (source_reg L theta v hv k 0).trans h0
    obtain ⟨d, hd, hout⟩ := pass_step L eps K c theta heps hK _ hc _
      (source_ready L theta v hv hr k) (source_idle L theta v hv k) hcarrier hb
    refine ⟨d, hd, ?_, ?_⟩
    · rw [continue_hidden, he]
      exact hout
    · rw [continue_cache]
      exact pass_heads L eps K c theta heps _ _ hc

/-- All previously born entries, at every layer and head, retain their values. -/
theorem old_frozen {p H d r t : ℕ} (bs : CausalNetwork.Network p H d r)
    (initial : FeedbackPrefix.State bs t) (k : ℕ) (i : Fin bs.length) (a : Fin H) (j : Fin t) :
    CausalNetwork.cacheAt bs (Prefill.continueRun bs initial k).caches i a (j.castAdd k) =
      CausalNetwork.cacheAt bs initial.caches i a j := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change CausalNetwork.cacheAt bs (CausalNetwork.pass bs (Prefill.continueRun bs initial k).caches
      (Prefill.continueRun bs initial k).hidden).2 i a (j.castAdd (k + 1)) = _
    have he : j.castAdd (k + 1) = (j.castAdd k).castSucc := by apply Fin.ext; rfl
    rw [he, CausalNetwork.pass_old, ih]

theorem generated_birth_zero {p t : ℕ} (L : Layout p) (eps K c theta : ℚ) (heps : 0 < eps) (hK : 0 < K)
    (initial : FeedbackPrefix.State (network L eps K c theta heps) t)
    (hh : EqualHeads L eps K c theta heps initial.caches) (v : Vec p)
    (hv : Idle L v) (hr : Initialization.Ready L.base.base v) (h0 : v (reg L 0) = 1)
    {a : ℝ} (ha : 0 < a) (hi : initial.hidden = a • pair v) (k : ℕ) (head : Fin 2) :
    let s := Prefill.continueRun (network L eps K c theta heps) initial k
    let kv := (CausalNetwork.pass (network L eps K c theta heps) s.caches s.hidden).2.2.1 head (Fin.last (t + k))
    kv.key = 0 ∧ kv.value = 0 := by
  dsimp only
  obtain ⟨b, hb, he, hc⟩ := simulation L eps K c theta heps hK initial hh v hv hr h0 ha hi k
  rw [he, ← pair_smul]
  let w := b • sourceRun L theta v k
  have hw : Initialization.Ready L.base.base w :=
    Initialization.ready_smul L.base.base b _ (source_ready L theta v hv hr k)
  change let y := (AttentionBlock.step (BosRead.parameters (r := 2) L.base.base.reader.base eps K heps) _ (pair w)).1
    let kv := (AttentionBlock.step (ReaderPadding.initial (r := 2) L.base.base eps K c heps) _ y).2 head (Fin.last (t + k))
    kv.key = 0 ∧ kv.value = 0
  rw [ReaderPadding.bos_step_extra (s := 0),
    ReadoutFeedback.first_ready L.base.base eps K heps hK _ hc.1 w hw]
  dsimp only
  rw [ReaderPadding.initial_step_zero, InitProtocol.step_birth, ← pair_smul]
  exact ReadoutFeedback.ready_birth_zero L.base.base _ (Initialization.ready_smul L.base.base _ w hw) _

/-- Source-level two-position result. The first commit exposes the exact bit
and SAMPLE PC; the next pass samples that old bit, never its own new output. -/
theorem first_two_source {p n : ℕ} (L : Layout p) (v : Vec p) (hn : 1 ≤ n)
    (hc : Control L v 0) (hb : 0 ≤ v (bit L) ∧ v (bit L) ≤ 1)
    (hu : v (reg L 7) = BosRead.fingerprint n) :
    Control L (sourceRun L (23 / 100) v 1) 1 ∧
    sourceRun L (23 / 100) v 1 (bit L) = boolReal (decide (n ≤ 2)) ∧
    Control L (sourceRun L (23 / 100) v 2) (target (decide (n ≤ 2))) ∧
    sourceRun L (23 / 100) v 2 (bit L) = boolReal (decide (n ≤ 2)) := by
  have hentry := entry_control L (23 / 100) v hc hb
  obtain ⟨hx, hbit⟩ := entry_first L v hc hn hu
  have hvalue : -1 ≤ step L (23 / 100) v (value L) ∧ step L (23 / 100) v (value L) ≤ 1 := by
    rw [hx]; split_ifs <;> norm_num
  have hbounded : 0 ≤ step L (23 / 100) v (bit L) ∧ step L (23 / 100) v (bit L) ≤ 1 := by
    rw [hbit]; unfold boolReal; split_ifs <;> norm_num
  have hpc : step L (23 / 100) v (pc L 0) = 0 := by simpa using hentry 0
  exact ⟨hentry, hbit, sample_control L (23 / 100) _ _ hentry hbit,
    (nonentry_values L (23 / 100) _ hpc hvalue hbounded).2.trans hbit⟩

/-- A fixed rational 43-block network takes the exact first length decision in
two complete hidden feedback positions, from the stated initialized entry. -/
theorem first_two_physical {p t n : ℕ} (L : Layout p) (eps K c : ℚ) (heps : 0 < eps) (hK : 0 < K)
    (initial : FeedbackPrefix.State (network L eps K c (23 / 100) heps) t)
    (hh : EqualHeads L eps K c (23 / 100) heps initial.caches) (v : Vec p)
    (hv : Idle L v) (hr : Initialization.Ready L.base.base v) (h0 : v (reg L 0) = 1)
    {a : ℝ} (ha : 0 < a) (hi : initial.hidden = a • pair v) (hn : 1 ≤ n)
    (hc : Control L v 0) (hb : 0 ≤ v (bit L) ∧ v (bit L) ≤ 1)
    (hu : v (reg L 7) = BosRead.fingerprint n) :
    ∃ b : ℝ, 0 < b ∧
      (∀ j : Fin 4, (Prefill.continueRun (network L eps K c (23 / 100) heps) initial 2).hidden (Sum.inl (pc L j)) =
        b * (if j = target (decide (n ≤ 2)) then 1 else 0)) ∧
      (Prefill.continueRun (network L eps K c (23 / 100) heps) initial 2).hidden (Sum.inl (bit L)) =
        b * boolReal (decide (n ≤ 2)) ∧
      (∀ i : Fin p, NoPELayout.workStart L.base ≤ i.val →
        (Prefill.continueRun (network L eps K c (23 / 100) heps) initial 2).hidden (Sum.inl i) = 0) := by
  obtain ⟨b, hp, he, _⟩ := simulation L eps K c (23 / 100) heps hK initial hh v hv hr h0 ha hi 2
  obtain ⟨_, _, hcontrol, hbit⟩ := first_two_source L v hn hc hb hu
  refine ⟨b, hp, ?_, ?_, ?_⟩
  · intro j
    rw [he]
    change b * sourceRun L (23 / 100) v 2 (pc L j) = _
    rw [hcontrol j]
  · rw [he]
    change b * sourceRun L (23 / 100) v 2 (bit L) = _
    rw [hbit]
  · intro i hiwork
    rw [he]
    change b * finish L _ _ i = 0
    rw [finish_work L _ _ i hiwork, mul_zero]

/-- The global control region, including every unused PC, remains one-hot. -/
theorem first_two_full_control {p n : ℕ} (L : Layout p) (v : Vec p) (hn : 1 ≤ n)
    (hc : SampleProtected.FullControl L v 0) (hb : 0 ≤ v (bit L) ∧ v (bit L) ≤ 1)
    (hu : v (reg L 7) = BosRead.fingerprint n) :
    SampleProtected.FullControl L (sourceRun L (23 / 100) v 1) 1 ∧
    SampleProtected.FullControl L (sourceRun L (23 / 100) v 2) (target (decide (n ≤ 2))) := by
  obtain ⟨h1, _, h2, _⟩ := first_two_source L v hn (SampleProtected.control_of_full L v 0 hc) hb hu
  have hf := SampleProtected.full_step L (23 / 100) v 0 1 hc h1
  exact ⟨hf, SampleProtected.full_step L (23 / 100) _ 1 _ hf h2⟩

theorem source_digital {p : ℕ} (L : Layout p) (theta : ℚ) (v : Vec p) (k : ℕ) (j : Fin L.base.digitalCount) :
    sourceRun L theta v k (NoPELayout.digital L.base j) = v (NoPELayout.digital L.base j) := by
  induction k with
  | zero => rfl
  | succ k ih => exact (SampleProtected.step_digital L theta _ j).trans ih

theorem source_shadow {p : ℕ} (L : Layout p) (theta : ℚ) (v : Vec p) (k : ℕ) (j : Fin L.base.shadowCount) :
    sourceRun L theta v k (NoPELayout.shadow L.base j) = v (NoPELayout.shadow L.base j) := by
  induction k with
  | zero => rfl
  | succ k ih => exact (SampleProtected.step_shadow L theta _ j).trans ih

end Coconut.SampleFeedback
