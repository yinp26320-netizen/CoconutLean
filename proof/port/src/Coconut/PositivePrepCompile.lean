import Coconut.PositivePrepReadyEntry

/-! # Positive PC6 in the fixed PREP schedule

The two positive copy rows use the free ReLU rows of the shared commit.
The original readers and ordinary group prefix are preserved.
-/
namespace Coconut.PositivePrepCompile

open SeedSlots FiniteCircuit
open PositivePrepReadyEntry (positivePrepRow suppliedPC11)
open DecodePrecisionSchedule (precision)

set_option maxHeartbeats 700000

def magnitudeSource {p : ℕ} (L : Layout p) : Fin p :=
  NoPELayout.analog (nl L) ⟨28, by have := (nl L).analog_ge; omega⟩

def seedSource {p : ℕ} (L : Layout p) : Fin p :=
  NoPELayout.analog (nl L) ⟨29, by have := (nl L).analog_ge; omega⟩

/-- A positive caller sets this persistent flag for the PC6 copy. -/
def positiveFlag {p : ℕ} (L : Layout p) : Fin p :=
  NoPELayout.analog (nl L) ⟨30, by have := (nl L).analog_ge; omega⟩

private def gateShift {p : ℕ} (L : Layout p) : Fin p → ℚ :=
  (2 : ℚ) • (basis (pc L 6) + basis (positiveFlag L) - (2 : ℚ) • basis (reg L 0))
private abbrev querySlot {p : ℕ} (L : Layout p) := ReadySlots.qprep (rl L)

private def queryRow {p : ℕ} (L : Layout p) :=
  positivePrepRow L (magnitudeSource L) (seedSource L)
    (PrepareSource.index (pl L) (querySlot L) (ReadySlots.qprep_before _))

private def seedRow {p : ℕ} (L : Layout p) :=
  positivePrepRow L (magnitudeSource L) (seedSource L)
    (PrepareSource.index (pl L) (seedprep L) (seed_before _))

private theorem prep_slots_ne {p : ℕ} (L : Layout p) : querySlot L ≠ seedprep L := by
  intro h
  have he := congrArg Fin.val h
  change NoPELayout.analogStart (nl L) + 26 = NoPELayout.analogStart (nl L) + 27 at he
  omega

def commit {p : ℕ} (L : Layout p) : Groups.Group p 2 where
  A := (SeedCommit.commit L).A
  C j := (if j = 0 then queryRow L else basis (reg L 0) - seedRow L) + gateShift L
  D i := if i = querySlot L then basis 0 else if i = seedprep L then -basis 1 else 0

def groups {p : ℕ} (L : Layout p) (θ : ℚ) : List (Groups.Group p 2) :=
  SeedBudget.beforeCommit L θ ++ [commit L]

def network {p : ℕ} (L : Layout p) (eps K c θ : ℚ) (heps : 0 < eps) :
    CausalNetwork.Network p 2 p 2 :=
  BootSampleNetwork.withTail (sl L) eps K c heps (groups L θ)

theorem network_length {p : ℕ} (L : Layout p) (eps K c θ : ℚ) (heps : 0 < eps) :
    (network L eps K c θ heps).length = (SeedNetwork.network L eps K c θ heps).length := by
  simp [network, SeedNetwork.network, BootSampleNetwork.withTail, BootNetwork.tail, groups,
    SeedBudget.decomposition]

private theorem shift_eval {p : ℕ} (L : Layout p) (v : Vec p) :
    dot (gateShift L) v = 2 * (v (pc L 6) + v (positiveFlag L) - 2 * v (reg L 0)) := by
  simp [gateShift, dot_smul, dot_add, dot_sub]

theorem commit_eval {p : ℕ} (L : Layout p) (v : Vec p) (i : Fin p) :
    Groups.eval (commit L) v i = Groups.eval (SeedCommit.commit L) v i +
      (if i = querySlot L then relu (v (magnitudeSource L) + dot (gateShift L) v)
      else if i = seedprep L then -relu (v (reg L 0) - v (seedSource L) + dot (gateShift L) v)
      else 0) := by
  obtain ⟨hq,hs⟩ := PositivePrepReadyEntry.positivePrepRow_eval L (magnitudeSource L) (seedSource L) v
  change dot (queryRow L) v = _ at hq
  change dot (seedRow L) v = _ at hs
  have hne := prep_slots_ne L
  change dot ((commit L).A i) v + dot ((commit L).D i) (fun j => relu (dot ((commit L).C j) v)) =
    (dot ((SeedCommit.commit L).A i) v +
      dot ((SeedCommit.commit L).D i) (fun j => relu (dot ((SeedCommit.commit L).C j) v))) + _
  have hOldD : (SeedCommit.commit L).D i = (0 : Fin 2 → ℚ) := rfl
  rw [hOldD,dot_zero,add_zero]
  by_cases hqi : i = querySlot L
  · subst i
    simp [commit, hq, dot_add]
  by_cases hsi : i = seedprep L
  · subst i
    simp [commit, hne.symm, hs, dot_sub, dot_add]
  · simp [commit, hqi, hsi]
private theorem before_eq {p : ℕ} (L : Layout p) (θ : ℚ) :
    SeedBudget.beforeCommit L θ = SeedCommit.ordinary L θ ++ SeedCircuit.groups L := by
  have h := SeedBudget.decomposition L θ
  change (SeedCommit.ordinary L θ ++ SeedCircuit.groups L) ++ [SeedCommit.commit L] =
    SeedBudget.beforeCommit L θ ++ [SeedCommit.commit L] at h
  exact (List.append_cancel_right h).symm

private theorem before_slot {p : ℕ} (L : Layout p) (θ : ℚ) (v : Vec p) (i : Fin p)
    (hi : i.val < width L) :
    Groups.run (SeedBudget.beforeCommit L θ) v i = WaitClock.clocked (sl L) v i := by
  rw [before_eq, Groups.run_append,
    SeedCircuit.groups_before L _ i (persistent_before L i hi), SeedCommit.ordinary_before L θ v i hi]

private theorem before_Hd {p : ℕ} (L : Layout p) (θ : ℚ) (v : Vec p) :
    Groups.run (SeedBudget.beforeCommit L θ) v (magnitudeSource L) = v (magnitudeSource L) := by
  rw [before_slot L θ v (magnitudeSource L) (by exact (NoPELayout.analog_range _ _).2), ReadyCommit.clocked_high]
  change 17 ≤ NoPELayout.analogStart (nl L) + 28
  omega

private theorem before_seed {p : ℕ} (L : Layout p) (θ : ℚ) (v : Vec p) :
    Groups.run (SeedBudget.beforeCommit L θ) v (seedSource L) = v (seedSource L) := by
  rw [before_slot L θ v (seedSource L) (by exact (NoPELayout.analog_range _ _).2), ReadyCommit.clocked_high]
  change 17 ≤ NoPELayout.analogStart (nl L) + 29
  omega

private theorem before_pc {p : ℕ} (L : Layout p) (θ : ℚ) (v : Vec p) :
    Groups.run (SeedBudget.beforeCommit L θ) v (pc L 6) = v (pc L 6) := by
  rw [before_slot L θ v _ (pc_before L 6), ReadyCommit.clocked_high]
  exact le_trans (by decide : 17 ≤ 24) (ReadySlots.control_range (rl L) _).1

private theorem before_carrier {p : ℕ} (L : Layout p) (θ : ℚ) (v : Vec p) :
    Groups.run (SeedBudget.beforeCommit L θ) v (reg L 0) = v (reg L 0) := by
  change Groups.run (SeedBudget.beforeCommit L θ) v (SampleSlots.reg (sl L) 0) = _
  rw [before_slot L θ v _ (reg_before L 0), WaitClock.clocked_reg]
  rfl

private theorem before_flag {p : ℕ} (L : Layout p) (θ : ℚ) (v : Vec p) :
    Groups.run (SeedBudget.beforeCommit L θ) v (positiveFlag L) = v (positiveFlag L) := by
  rw [before_slot L θ v (positiveFlag L) (by exact (NoPELayout.analog_range _ _).2), ReadyCommit.clocked_high]
  change 17 ≤ NoPELayout.analogStart (nl L) + 30
  omega

/-- On a bounded input the original commit is reproduced if either the
PC6 counter or the positive-request flag is zero. -/
theorem commit_disabled {p : ℕ} (L : Layout p) (θ : ℚ) (v : Vec p)
    (h : v (reg L 0) = 1) (hp : v (pc L 6) = 0 ∨ v (positiveFlag L) = 0)
    (box : WaitClock.Box v) :
    Groups.eval (commit L) (Groups.run (SeedBudget.beforeCommit L θ) v) =
      Groups.eval (SeedCommit.commit L) (Groups.run (SeedBudget.beforeCommit L θ) v) := by
  have hsum : v (pc L 6) + v (positiveFlag L) ≤ 1 := by
    rcases hp with hpc | hflag
    · rw [hpc,zero_add]; exact (box _).2
    · rw [hflag,add_zero]; exact (box _).2
  funext i
  rw [commit_eval, shift_eval, before_Hd, before_seed, before_pc, before_flag, before_carrier, h]
  have hq := (box (magnitudeSource L)).2
  have hs := (box (seedSource L)).1
  rw [relu_of_nonpos (by linarith : v (magnitudeSource L) + 2*(v (pc L 6)+v (positiveFlag L)-2*1) ≤ 0),
    relu_of_nonpos (by linarith : 1-v (seedSource L) + 2*(v (pc L 6)+v (positiveFlag L)-2*1) ≤ 0)]
  split_ifs <;> ring
/-- Logical result of the active PC6 group list. -/
theorem compiled_pc6 {p : ℕ} (L : Layout p) (θ : ℚ) (v : Vec p)
    (hv : PrepareData.State (pl L) 6 v) (enabled : v (positiveFlag L) = 1)
    (hq : 0 ≤ v (magnitudeSource L)) :
    Groups.run (groups L θ) v = suppliedPC11 L (PrepareSource.target (pl L) 2 v)
      (v (magnitudeSource L)) (v (seedSource L)) := by
  have hp : v (pc L 6) = 1 := by
    simpa using PrepareData.control_pc (pl L) v 6 hv.control 6
  have hold := SeedCompile.compiled_phase L θ v 2 hv
  rw [SeedBudget.decomposition, Groups.run_append, PrepareCommit.run_one] at hold
  rw [groups, Groups.run_append, PrepareCommit.run_one]
  funext i
  rw [commit_eval, shift_eval, before_Hd, before_seed, before_pc, before_flag, before_carrier,
    hp, enabled, hv.carrier, hold]
  norm_num only [mul_one, sub_self, mul_zero, add_zero]
  have hs : 0 ≤ 1 - v (seedSource L) := sub_nonneg.mpr (hv.box _).2
  simp only [relu_of_nonneg hq, relu_of_nonneg hs, suppliedPC11]
  by_cases hqi : i = querySlot L
  · subst i
    simp [PrepareData.target_query]
  by_cases hsi : i = seedprep L
  · subst i
    rw [(PositivePrepReadyEntry.raw_pc6_writes_zero L v hv.carrier).2]
    simp [hqi]
  · simp [hqi,hsi]

/-- A zero flag selects the existing PC6 assignment, including its
literal zero query and unit seed. -/
theorem compiled_legacy_pc6 {p : ℕ} (L : Layout p) (θ : ℚ) (v : Vec p)
    (hv : PrepareData.State (pl L) 6 v) (off : v (positiveFlag L) = 0) :
    Groups.run (groups L θ) v = PrepareSource.target (pl L) 2 v := by
  have h := commit_disabled L θ v hv.carrier (Or.inr off) hv.box
  rw [groups,Groups.run_append,PrepareCommit.run_one,h,← PrepareCommit.run_one,
    ← Groups.run_append,← SeedBudget.decomposition]
  exact SeedCompile.compiled_phase L θ v 2 hv
/-- A pass on the positive network uses its own reader caches. -/
def EqualHeads {p j : ℕ} (L : Layout p) (eps K c θ : ℚ) (heps : 0 < eps)
    (s : FeedbackPrefix.State (network L eps K c θ heps) j) : Prop :=
  s.caches.1 1 = s.caches.1 0 ∧ s.caches.2.1 1 = s.caches.2.1 0

/-- The explicitly computed logical result of the positive PC6 pass. -/
noncomputable def pc11Vector {p : ℕ} (L : Layout p) (v : Vec p) : Vec p :=
  suppliedPC11 L (PrepareSource.target (pl L) 2 v) (v (magnitudeSource L)) (v (seedSource L))

theorem pc6_to_pc11 {p j : ℕ} (L : Layout p) (eps c θ : ℚ) (heps : 0 < eps)
    (s : FeedbackPrefix.State (network L eps (SeedBudget.gain L θ eps) c θ heps) j)
    (v : Vec p) (hv : PrepareData.State (pl L) 6 v) (enabled : v (positiveFlag L) = 1)
    (hq : 0 ≤ v (magnitudeSource L)) (heads : EqualHeads L eps (SeedBudget.gain L θ eps) c θ heps s)
    {a : ℝ} (ha : ScaleBounds.Invariant p (SeedBudget.bound L θ : ℝ) a)
    (hidden : s.hidden = a • pair v) :
    let after := Prefill.continueRun (network L eps (SeedBudget.gain L θ eps) c θ heps) s 1
    PrepareData.State (pl L) 11 (pc11Vector L v) ∧
    ∃ b, ScaleBounds.Invariant p (SeedBudget.bound L θ : ℝ) b ∧
      after.hidden = b • pair (pc11Vector L v) := by
  dsimp only
  let K := SeedBudget.gain L θ eps
  let pre := SeedBudget.beforeCommit L θ
  let ar := BosProtocol.gainScale eps K (BosProtocol.gainScale eps K a v) v
  let b := Groups.runScale eps K (groups L θ) ar v
  have hp : 0 < p := by have := (nl L).base.room; omega
  have hB := SeedBudget.bound_one L θ
  have hK := SeedBudget.gain_pos L θ eps heps
  have hOut : Groups.run (groups L θ) v = pc11Vector L v := compiled_pc6 L θ v hv enabled hq
  have hw : PrepareData.State (pl L) 11 (pc11Vector L v) :=
    PositivePrepReadyEntry.suppliedPC11_state L
      (PrepareData.target_state (pl L) 2 v hv) (hv.box _) (hv.box _)
  have ht : ScaleBounds.Invariant p (SeedBudget.bound L θ : ℝ) ar :=
    SeedPassBudget.tail_entry L θ eps heps v hv.box hv.carrier ha
  have hpre := SeedBudget.prefix_invariant L θ eps heps v hv.box hv.initialized hv.carrier ht pre.length
  have hBound := SeedBudget.prefix_bound L θ v hv.box pre.length
  change ScaleBounds.Invariant p (SeedBudget.bound L θ : ℝ)
    (Groups.runScale eps K ((SeedCommit.groups L θ).take pre.length) ar v) at hpre
  rw [SeedBudget.decomposition, List.take_append_of_le_length (le_refl pre.length),
    List.take_length] at hpre hBound
  have he : Groups.eval (commit L) (Groups.run pre v) = pc11Vector L v := by
    rw [groups, Groups.run_append, PrepareCommit.run_one] at hOut
    exact hOut
  have hwb : ScaleBounds.Bounded (SeedBudget.bound L θ : ℝ) (pc11Vector L v) := fun i =>
    (abs_le.mpr (hw.box i)).trans (by exact_mod_cast hB)
  refine ⟨hw,b,?_,?_⟩
  · have hb := ScaleBudget.next_invariant hp hB heps (commit L) (reg L 0) (Groups.run pre v)
      hBound (by rw [he]; exact hwb) (by rw [he]; exact hw.carrier) hpre
    simpa only [b, groups, ScaleBudget.scale_append, Groups.runScale, K, SeedBudget.gain, pre] using hb
  · rw [SeedPassBudget.one_hidden, hidden]
    have hh := ReaderScale.tail_pair (sl L) eps K c heps hK (groups L θ) s.caches heads
      v hv.initialized (hv.idle 9 (by decide)) ha.1
    rw [hOut] at hh
    exact hh

/-- Copy cache entries in order across a shared prefix and one replaced
parameter block. Both final blocks have the same head and history type. -/
private def reframe {p j : ℕ} {B B' : AttentionBlock.Parameters p 2 p 2} :
    (pre : CausalNetwork.Network p 2 p 2) →
    CausalNetwork.Caches (pre ++ [B]) j → CausalNetwork.Caches (pre ++ [B']) j
  | [], cache => cache
  | _ :: rest, cache => (cache.1, reframe (B := B) (B' := B') rest cache.2)

@[macro_inline] private def oldTail {p j : ℕ} (L : Layout p) (eps K θ : ℚ) (heps : 0 < eps)
    (past : CausalNetwork.Caches (BootNetwork.tail (sl L).base eps K heps (groups L θ)) j) :
    CausalNetwork.Caches (BootNetwork.tail (sl L).base eps K heps (SeedCommit.groups L θ)) j := by
  let pre := BootNetwork.tail (sl L).base eps K heps (SeedBudget.beforeCommit L θ)
  let B := BootNetwork.computation (sl L).base eps K heps (commit L)
  let B' := BootNetwork.computation (sl L).base eps K heps (SeedCommit.commit L)
  have source : CausalNetwork.Caches (pre ++ [B]) j := by
    simpa only [pre, B, groups, BootNetwork.tail, List.map_append, List.map_cons, List.map_nil] using past
  simpa only [pre, B', SeedBudget.decomposition, BootNetwork.tail, List.map_append,
    List.map_cons, List.map_nil] using reframe (B := B) (B' := B') pre source

/-- An original-network comparison state with the actual modified-network
hidden row and corresponding cache entries. -/
@[macro_inline] def seedView {p j : ℕ} (L : Layout p) (eps K c θ : ℚ) (heps : 0 < eps)
    (s : FeedbackPrefix.State (network L eps K c θ heps) j) :
    FeedbackPrefix.State (SeedNetwork.network L eps K c θ heps) j :=
  ⟨s.hidden, (s.caches.1, s.caches.2.1, oldTail L eps K θ heps s.caches.2.2)⟩

private theorem seedView_heads {p j : ℕ} (L : Layout p) (eps K c θ : ℚ) (heps : 0 < eps)
    (s : FeedbackPrefix.State (network L eps K c θ heps) j)
    (h : EqualHeads L eps K c θ heps s) :
    SeedNetwork.EqualHeads L eps K c θ heps (seedView L eps K c θ heps s).caches := by
  dsimp only [SeedNetwork.EqualHeads, seedView, EqualHeads] at *
  exact h
private def ReaderMatch {p j : ℕ} (L : Layout p) (eps K c θ : ℚ) (heps : 0 < eps)
    (s : FeedbackPrefix.State (network L eps K c θ heps) j)
    (u : FeedbackPrefix.State (SeedNetwork.network L eps K c θ heps) j) : Prop :=
  s.hidden = u.hidden ∧ s.caches.1 = u.caches.1 ∧ s.caches.2.1 = u.caches.2.1

private theorem match_view {p j : ℕ} (L : Layout p) (eps K c θ : ℚ) (heps : 0 < eps)
    (s : FeedbackPrefix.State (network L eps K c θ heps) j) :
    ReaderMatch L eps K c θ heps s (seedView L eps K c θ heps s) := by
  dsimp only [ReaderMatch, seedView]
  exact And.intro (Eq.refl s.hidden)
    (And.intro (Eq.refl (α := AttentionBlock.History 2 j p) s.caches.1)
      (Eq.refl (α := AttentionBlock.History 2 j p) s.caches.2.1))

private theorem seedView_hidden {p j : ℕ} (L : Layout p) (eps K c θ : ℚ) (heps : 0 < eps)
    (s : FeedbackPrefix.State (network L eps K c θ heps) j) :
    (seedView L eps K c θ heps s).hidden = s.hidden := by
  have h := match_view L eps K c θ heps s
  unfold ReaderMatch at h
  exact h.1.symm
private theorem matching_reads {p j : ℕ} (L : Layout p) (eps K c θ : ℚ) (heps : 0 < eps)
    (s : FeedbackPrefix.State (network L eps K c θ heps) j)
    (u : FeedbackPrefix.State (SeedNetwork.network L eps K c θ heps) j)
    (h : ReaderMatch L eps K c θ heps s u) :
    let ns := FeedbackPrefix.advance (network L eps K c θ heps) s
    let nu := FeedbackPrefix.advance (SeedNetwork.network L eps K c θ heps) u
    ns.caches.1 = nu.caches.1 ∧ ns.caches.2.1 = nu.caches.2.1 := by
  obtain ⟨hv,h1,h2⟩ := h
  let B := BosRead.parameters (r := 2) (nl L).base.reader.base eps K heps
  let R := ReaderPadding.initial (r := 2) (nl L).base eps K c heps
  have hb : AttentionBlock.step B s.caches.1 s.hidden = AttentionBlock.step B u.caches.1 u.hidden :=
    congrArg₂ (AttentionBlock.step B) h1 hv
  exact ⟨congrArg Prod.snd hb,
    congrArg₂ (fun c x => (AttentionBlock.step R c x).2) h2 (congrArg Prod.fst hb)⟩

private theorem disabled_scales {p : ℕ} (L : Layout p) (eps K θ : ℚ) (v : Vec p) (a : ℝ)
    (hc : Groups.eval (commit L) (Groups.run (SeedBudget.beforeCommit L θ) v) =
      Groups.eval (SeedCommit.commit L) (Groups.run (SeedBudget.beforeCommit L θ) v)) :
    Groups.runScale eps K (groups L θ) a v =
      Groups.runScale eps K (SeedCommit.groups L θ) a v := by
  rw [groups, SeedBudget.decomposition, ScaleBudget.scale_append, ScaleBudget.scale_append]
  simp only [Groups.runScale, nextScale]
  simp only [Groups.eval] at hc
  rw [hc]

private theorem transfer_heads {H : Type} {f g : Fin 2 → H}
    (e : f = g) (h : g 1 = g 0) : f 1 = f 0 :=
  (congrFun e 1).trans (h.trans (congrFun e 0).symm)
private theorem matching_heads {p j : ℕ} (L : Layout p) (eps K c θ : ℚ) (heps : 0 < eps)
    (s : FeedbackPrefix.State (network L eps K c θ heps) j)
    (u : FeedbackPrefix.State (SeedNetwork.network L eps K c θ heps) j)
    (h : ReaderMatch L eps K c θ heps s u) (hu : SeedNetwork.EqualHeads L eps K c θ heps u.caches) :
    EqualHeads L eps K c θ heps s :=
  ⟨transfer_heads h.2.1 hu.1, transfer_heads h.2.2 hu.2⟩
private theorem advance_hidden {p H d r j : ℕ} (bs : CausalNetwork.Network p H d r)
    (s : FeedbackPrefix.State bs j) :
    (FeedbackPrefix.advance bs s).hidden = (CausalNetwork.pass bs s.caches s.hidden).1 := rfl
private theorem match_step {p j : ℕ} (L : Layout p) (eps K c θ : ℚ) (heps : 0 < eps) (hK : 0 < K)
    (s : FeedbackPrefix.State (network L eps K c θ heps) j)
    (u : FeedbackPrefix.State (SeedNetwork.network L eps K c θ heps) j)
    (h : ReaderMatch L eps K c θ heps s u) (heads : SeedNetwork.EqualHeads L eps K c θ heps u.caches)
    (v : Vec p) (hr : Initialization.Ready (nl L).base v) (hC : v (reg L 9) = 0)
    (hh : v (reg L 0) = 1) (hp : v (pc L 6) = 0) (box : WaitClock.Box v)
    {a : ℝ} (ha : 0 < a) (hv : u.hidden = a • pair v) :
    ReaderMatch L eps K c θ heps (FeedbackPrefix.advance (network L eps K c θ heps) s)
      (FeedbackPrefix.advance (SeedNetwork.network L eps K c θ heps) u) := by
  unfold ReaderMatch at h ⊢
  have eh := h.1.trans hv
  have heads' : EqualHeads L eps K c θ heps s :=
    ⟨transfer_heads h.2.1 heads.1,transfer_heads h.2.2 heads.2⟩
  refine And.intro ?_ (matching_reads L eps K c θ heps s u h)
  let bs := network L eps K c θ heps
  let bs' := SeedNetwork.network L eps K c θ heps
  have hn := ReaderScale.tail_pair (sl L) eps K c heps hK (groups L θ) s.caches heads' v hr hC ha
  have ho := SeedScale.pass_pair L eps K c θ heps hK u.caches heads v hr hC ha
  have hc := commit_disabled L θ v hh (Or.inl hp) box
  have hx : Groups.run (groups L θ) v = Groups.run (SeedCommit.groups L θ) v := by
    rw [groups, SeedBudget.decomposition, Groups.run_append, Groups.run_append,
      PrepareCommit.run_one, PrepareCommit.run_one, hc]
  have hrun := disabled_scales L eps K θ v
    (BosProtocol.gainScale eps K (BosProtocol.gainScale eps K a v) v) hc
  have hEq := congrArg₂ (fun (r : ℝ) (w : Vec p) => r • pair w) hrun hx
  have hs := congrArg (fun x => (CausalNetwork.pass bs s.caches x).1) eh
  have hu := congrArg (fun x => (CausalNetwork.pass bs' u.caches x).1) hv
  exact (advance_hidden bs s).trans (hs.trans (hn.trans (hEq.trans (ho.symm.trans
    (hu.symm.trans (advance_hidden bs' u).symm)))))
private def InactiveRow {p : ℕ} (L : Layout p) (x : Phys p) : Prop :=
  ∃ (v : Vec p) (a : ℝ), 0 < a ∧ x = a • pair v ∧ WaitClock.Box v ∧
    Initialization.Ready (nl L).base v ∧ v (reg L 0) = 1 ∧ v (reg L 9) = 0 ∧ v (pc L 6) = 0

private theorem match_continue {p j : ℕ} (L : Layout p) (eps K c θ : ℚ) (heps : 0 < eps) (hK : 0 < K)
    (s : FeedbackPrefix.State (network L eps K c θ heps) j)
    (u : FeedbackPrefix.State (SeedNetwork.network L eps K c θ heps) j)
    (h : ReaderMatch L eps K c θ heps s u) (heads : SeedNetwork.EqualHeads L eps K c θ heps u.caches)
    (n : ℕ) (trace : ∀ k < n, let uk := Prefill.continueRun (SeedNetwork.network L eps K c θ heps) u k
      InactiveRow L uk.hidden) :
    ReaderMatch L eps K c θ heps (Prefill.continueRun (network L eps K c θ heps) s n)
      (Prefill.continueRun (SeedNetwork.network L eps K c θ heps) u n) := by
  have hh (k : ℕ) : SeedNetwork.EqualHeads L eps K c θ heps
      (Prefill.continueRun (SeedNetwork.network L eps K c θ heps) u k).caches := by
    induction k with
    | zero => exact heads
    | succ k ih =>
      rw [SampleFeedback.continue_cache]
      exact SeedNetwork.pass_heads L eps K c θ heps _ _ ih
  induction n with
  | zero => exact h
  | succ n ih =>
    obtain ⟨v,a,ha,he,hbox,hr,h0,h9,h6⟩ := trace n (by omega)
    exact match_step L eps K c θ heps hK _ _
      (ih (fun k hk => trace k (by omega))) (hh n) v hr h9 h0 h6 hbox ha he

private theorem inactive_prep {p : ℕ} (L : Layout p) (v : Vec p) (tag : Fin 15)
    (hne : (6 : Fin 15) ≠ tag) (hv : PrepareData.State (pl L) tag v)
    {a : ℝ} (ha : 0 < a) {x : Phys p} (he : x = a • pair v) : InactiveRow L x :=
  ⟨v,a,ha,he,hv.box,hv.initialized,hv.carrier,hv.idle 9 (by decide),by
    simpa [hne] using PrepareData.control_pc (pl L) v tag hv.control 6⟩

private theorem continue_hidden_of_pass {p H d r j : ℕ} {bs : CausalNetwork.Network p H d r}
    (s : FeedbackPrefix.State bs j) (k : ℕ) {x y : Phys p}
    (hin : (Prefill.continueRun bs s k).hidden = x)
    (hout : (CausalNetwork.pass bs (Prefill.continueRun bs s k).caches x).1 = y) :
    (Prefill.continueRun bs s (k+1)).hidden = y := by
  rw [SampleFeedback.continue_hidden,hin]
  exact hout
private theorem ready_trace {p j : ℕ} (L : Layout p) (eps K c θ : ℚ) (heps : 0 < eps) (hK : 0 < K)
    (s : FeedbackPrefix.State (SeedNetwork.network L eps K c θ heps) j)
    (heads : SeedNetwork.EqualHeads L eps K c θ heps s.caches)
    (v : Vec p) (hv : PrepareData.State (pl L) 11 v) (t : ℕ) (hz : v (seedprep L) = precision t)
    {a : ℝ} (ha : 0 < a) (hidden : s.hidden = a • pair v) :
    ∀ k < PositivePrepReadyEntry.feedbackSteps p,
      InactiveRow L (Prefill.continueRun (SeedNetwork.network L eps K c θ heps) s k).hidden := by
  let bs := SeedNetwork.network L eps K c θ heps
  let m := SeedCounter.rounds p 0
  let v₁ := PrepareSource.target (pl L) 3 v
  let v₂ := PrepareSource.target (pl L) 4 v₁
  let v₃ := SeedSource.setup L v₂
  let s₁ := Prefill.continueRun bs s 1
  let s₂ := Prefill.continueRun bs s 2
  let s₃ := Prefill.continueRun bs s 3
  have hheads (k : ℕ) : SeedNetwork.EqualHeads L eps K c θ heps (Prefill.continueRun bs s k).caches := by
    induction k with
    | zero => exact heads
    | succ k ih =>
      rw [SampleFeedback.continue_cache]
      exact SeedNetwork.pass_heads L eps K c θ heps _ _ ih
  have hv₁ : PrepareData.State (pl L) 12 v₁ := PrepareData.target_state (pl L) 3 v hv
  have hv₂ : PrepareData.State (pl L) 13 v₂ := PrepareData.target_state (pl L) 4 v₁ hv₁
  have hv₃ : PrepareData.State (pl L) 14 v₃ := SeedSource.setup_state L v₂ hv₂
  obtain ⟨a₁,ha₁,h₁⟩ := SeedNetwork.pass_phase L eps K c θ heps hK s.caches heads 3 v hv ha
  have hs₁ : s₁.hidden = a₁ • pair v₁ := continue_hidden_of_pass s 0 hidden h₁
  obtain ⟨a₂,ha₂,h₂⟩ := SeedNetwork.pass_phase L eps K c θ heps hK s₁.caches (hheads 1) 4 v₁ hv₁ ha₁
  have hs₂ : s₂.hidden = a₂ • pair v₂ := continue_hidden_of_pass s 1 hs₁ h₂
  obtain ⟨a₃,ha₃,h₃⟩ := SeedNetwork.pass_setup L eps K c θ heps hK s₂.caches (hheads 2) v₂ hv₂ ha₂
  have hs₃ : s₃.hidden = a₃ • pair v₃ := continue_hidden_of_pass s 2 hs₂ h₃
  have hcount : v₃ (counter L) = SeedCounter.code m := SeedSource.assign_counter L 14 _ _ _
  have hseed : v₃ (seedprep L) = WaitClock.seed t := by
    simp only [v₃, SeedSource.setup, SeedSource.assign_seed, v₂, v₁]
    change PrepareSource.target (pl L) 4 (PrepareSource.target (pl L) 3 v)
      (ReadySlots.seedprep (rl L)) = _
    simp only [PrepareData.target_seed, Fin.reduceEq, false_or, true_or, ite_false, ite_true]
    change v (seedprep L) / 2 / 2 = _
    rw [hz]
    simp only [precision,zpow_neg,zpow_natCast,WaitClock.seed,pow_add,one_div_pow]
    norm_num
    ring
  intro k hk
  by_cases hk0 : k ≤ 2
  · interval_cases k
    · exact inactive_prep L v 11 (by decide) hv ha hidden
    · exact inactive_prep L v₁ 12 (by decide) hv₁ ha₁ hs₁
    · exact inactive_prep L v₂ 13 (by decide) hv₂ ha₂ hs₂
  obtain ⟨i, rfl⟩ : ∃ i, k = 3+i := ⟨k-3,by omega⟩
  have hk' : i ≤ m := by unfold PositivePrepReadyEntry.feedbackSteps at hk; omega
  obtain ⟨d,hd,he,_⟩ := SeedFeedback.simulation L eps K c θ heps hK s₃ v₃ hv₃ hcount
    hseed (hheads 3) ha₃ hs₃ i hk'
  have he' := FeedbackComposition.observe_eq bs (fun _ x => x.hidden) (by omega) _ _
    (FeedbackComposition.continue_add bs s 3 i)
  exact inactive_prep L _ 14 (by decide) (SeedLoop.invariant L v₃ hv₃ hcount hseed hk').1 hd
    (he'.symm.trans he)

private theorem readyVector_pc6 {p : ℕ} (L : Layout p) (v : Vec p) :
    PositivePrepReadyEntry.readyVector L v (pc L 6) = 0 := by
  have hc := PrepareSource.pc_control (pl L) 6
  have hq := SeedSource.control_ne_counter L _ hc
  have hs := SeedSource.control_ne_seed L _ hc
  have hm : pc L 6 ≠ pc L 7 := by simp [SeedSlots.pc]
  simp [PositivePrepReadyEntry.readyVector, SeedSource.finish, SeedSource.assign, hc, hq, hs, hm,
    Nat.not_le_of_lt (pc_before L 6)]
theorem pass_heads {p j : ℕ} (L : Layout p) (eps K c θ : ℚ) (heps : 0 < eps)
    (s : FeedbackPrefix.State (network L eps K c θ heps) j)
    (heads : EqualHeads L eps K c θ heps s) :
    EqualHeads L eps K c θ heps (FeedbackPrefix.advance (network L eps K c θ heps) s) := by
  let u := seedView L eps K c θ heps s
  have hr := matching_reads L eps K c θ heps s u (match_view L eps K c θ heps s)
  have ho := SeedNetwork.pass_heads L eps K c θ heps u.caches u.hidden
    (show SeedNetwork.EqualHeads L eps K c θ heps u.caches from heads)
  exact ⟨transfer_heads hr.1 ho.1,transfer_heads hr.2 ho.2⟩

/-- The READY premises for the actual positive-network state. -/
structure ReadyState {p j : ℕ} (L : Layout p) (eps c θ : ℚ) (heps : 0 < eps) (t : ℕ)
    (s : FeedbackPrefix.State (network L eps (SeedBudget.gain L θ eps) c θ heps) j)
    (v : Vec p) : Prop where
  prepared : ReadyNetwork.Prepared (rl L) (SeedCounter.rounds p t) v
  box : WaitClock.Box v
  heads : EqualHeads L eps (SeedBudget.gain L θ eps) c θ heps s
  paired : ∃ b, ScaleBounds.Invariant p (SeedBudget.bound L θ : ℝ) b ∧
    b⁻¹^2 ≤ 2 ∧ s.hidden = b • pair v
  positive : 0 < v (querySlot L)
  pc6_off : v (pc L 6) = 0

/-- One physical PC6 pass supplies the PC11 hypotheses of the checked
PREP suffix. All subsequent passes in the result are on the positive network. -/
theorem pc6_to_ready {p j : ℕ} (L : Layout p) (eps c θ : ℚ) (heps : 0 < eps)
    (s : FeedbackPrefix.State (network L eps (SeedBudget.gain L θ eps) c θ heps) j)
    (v : Vec p) (hv : PrepareData.State (pl L) 6 v) (enabled : v (positiveFlag L) = 1)
    (hq : 0 ≤ v (magnitudeSource L))
    (t : ℕ) (ℓ : ℚ) (A B : ℕ) (hs : v (seedSource L) = precision t)
    (record : PositiveQueryCalibration.PrepRecord L eps θ t ℓ A B (pc11Vector L v))
    (hH : CaptureCoefficients.H L eps (SeedBudget.gain L θ eps) θ (SeedCounter.rounds p t)
      (pc11Vector L v) ≤ 2)
    (heads : EqualHeads L eps (SeedBudget.gain L θ eps) c θ heps s)
    {a : ℝ} (ha : ScaleBounds.Invariant p (SeedBudget.bound L θ : ℝ) a)
    (hidden : s.hidden = a • pair v) :
    let bs := network L eps (SeedBudget.gain L θ eps) c θ heps
    let next := Prefill.continueRun bs s 1
    let terminal := Prefill.continueRun bs next (PositivePrepReadyEntry.feedbackSteps p)
    let w := PositivePrepReadyEntry.readyVector L (pc11Vector L v)
    ReadyState L eps c θ heps t terminal w ∧ PositiveQueryCalibration.PrepRecord L eps θ t ℓ A B w := by
  dsimp only
  let K := SeedBudget.gain L θ eps
  let bs := network L eps K c θ heps
  let next := Prefill.continueRun bs s 1
  let u := seedView L eps K c θ heps next
  let w := pc11Vector L v
  obtain ⟨hw,b,hb,he⟩ := pc6_to_pc11 L eps c θ heps s v hv enabled hq heads ha hidden
  have hu := (seedView_hidden L eps K c θ heps next).trans he
  have hh := seedView_heads L eps K c θ heps next (pass_heads L eps K c θ heps s heads)
  have hz : w (seedprep L) = precision t :=
    (PositivePrepReadyEntry.suppliedPC11_values L _ _ _).2.trans hs
  obtain ⟨hReady,hRec⟩ := PositivePrepReadyEntry.prep_to_ready L eps c θ heps t ℓ A B
    u w hw record hH hz hb hu hh
  have htrace := ready_trace L eps K c θ heps (SeedBudget.gain_pos L θ eps heps) u hh w hw t hz hb.1 hu
  have hmatch := match_continue L eps K c θ heps (SeedBudget.gain_pos L θ eps heps)
    next u (match_view L eps K c θ heps next) hh (PositivePrepReadyEntry.feedbackSteps p) htrace
  have hHeads := matching_heads L eps K c θ heps _ _ hmatch hReady.heads
  unfold ReaderMatch at hmatch
  obtain ⟨scale,hscale,hscale2,hhidden⟩ := hReady.paired
  exact ⟨⟨hReady.prepared,hReady.box,hHeads,⟨scale,hscale,hscale2,hmatch.1.trans hhidden⟩,
    hReady.positive,readyVector_pc6 L w⟩,hRec⟩

theorem old_cache_frozen {p j : ℕ} (L : Layout p) (eps K c θ : ℚ) (heps : 0 < eps)
    (s : FeedbackPrefix.State (network L eps K c θ heps) j) (n : ℕ)
    (layer : Fin (network L eps K c θ heps).length) (head : Fin 2) (i : Fin j) :
    CausalNetwork.cacheAt _ (Prefill.continueRun (network L eps K c θ heps) s n).caches
      layer head (i.castAdd n) = CausalNetwork.cacheAt _ s.caches layer head i :=
  SampleFeedback.old_frozen _ s n layer head i


/-- The actual paired input to L₂ uses the first reader and its actual cache. -/
noncomputable def readInput {p j : ℕ} (L : Layout p) (eps K c θ : ℚ) (heps : 0 < eps)
    (s : FeedbackPrefix.State (network L eps K c θ heps) j) : Phys p :=
  (AttentionBlock.step (BosRead.parameters (r := 2) (nl L).base.reader.base eps K heps)
    s.caches.1 s.hidden).1

/-- The two observations computed by the positive network's second reader. -/
noncomputable def observed {p j : ℕ} (L : Layout p) (eps K c θ : ℚ) (heps : 0 < eps)
    (s : FeedbackPrefix.State (network L eps K c θ heps) j) : Vec p :=
  EosRead.observations (nl L).base.reader (fun h =>
    attention ((Initialization.parameters (nl L).base eps K c heps).heads h)
      (s.caches.2.1 h) (readInput L eps K c θ heps s))
private theorem wait_trace {p j m : ℕ} (L : Layout p) (eps K c θ : ℚ) (heps : 0 < eps) (hK : 0 < K)
    (s : FeedbackPrefix.State (SeedNetwork.network L eps K c θ heps) j)
    (heads : SeedNetwork.EqualHeads L eps K c θ heps s.caches)
    (v : Vec p) (hv : ReadyNetwork.Prepared (rl L) m v) (box : WaitClock.Box v) (hoff : v (pc L 6) = 0)
    {a : ℝ} (ha : 0 < a) (hidden : s.hidden = a • pair v) :
    ∀ k < 1+(m+1), InactiveRow L (Prefill.continueRun (SeedNetwork.network L eps K c θ heps) s k).hidden := by
  intro k hk
  cases k with
  | zero => exact ⟨v,a,ha,hidden,box,hv.initialized,hv.carrier,hv.capture_zero,hoff⟩
  | succ k =>
    let v₀ := ReadyReset.reset (rl L) v
    let vk := WaitFeedback.run (sl L) v₀ k
    have hk' : k ≤ m := by omega
    have hW := ReadyNetwork.prepared_waiting (rl L) m v hv
    have hw : WaitState.Waiting (sl L) (m-k) vk :=
      WaitFeedback.run_wait (sl L) (m-k) k v₀ (by rwa [Nat.sub_add_cancel hk'])
    have hp : 17 ≤ (pc L 6).val := le_trans (by decide : 17 ≤ 24) (ReadySlots.control_range (rl L) _).1
    have hreset : v₀ (pc L 6) = 0 := by
      change ReadyReset.reset (rl L) v (ReadySlots.control (rl L) _) = _
      rw [ReadyReset.reset_control]
      rfl
    have hzero := (WaitFeedback.run_high (sl L) v₀ k (pc L 6) hp (pc_before L 6)).trans hreset
    obtain ⟨b,hb,he,_⟩ := SeedWait.simulation L eps K c θ heps hK s heads m v hv box ha hidden k (by omega)
    exact ⟨vk,b,hb,he,hw.box,hw.ready,hw.carrier,hw.capture,hzero⟩

private theorem matching_read_input {p j : ℕ} (L : Layout p) (eps K c θ : ℚ) (heps : 0 < eps)
    (s : FeedbackPrefix.State (network L eps K c θ heps) j)
    (u : FeedbackPrefix.State (SeedNetwork.network L eps K c θ heps) j)
    (h : ReaderMatch L eps K c θ heps s u) :
    readInput L eps K c θ heps s = CaptureScale.readInput L eps K c θ heps u := by
  have hcache : s.caches.1 = u.caches.1 := h.2.1
  have hhidden : s.hidden = u.hidden := h.1
  unfold readInput CaptureScale.readInput
  rw [hcache,hhidden]

private theorem matching_observed {p j : ℕ} (L : Layout p) (eps K c θ : ℚ) (heps : 0 < eps)
    (s : FeedbackPrefix.State (network L eps K c θ heps) j)
    (u : FeedbackPrefix.State (SeedNetwork.network L eps K c θ heps) j)
    (h : ReaderMatch L eps K c θ heps s u) :
    observed L eps K c θ heps s = CaptureObservation.observed L eps K c θ heps u := by
  have hcache : s.caches.2.1 = u.caches.2.1 := h.2.2
  unfold observed CaptureObservation.observed CaptureObservation.outputs
  rw [hcache,matching_read_input L eps K c θ heps s u h]

private def L2Bounds {p : ℕ} (L : Layout p) (t : ℕ) (ℓ : ℚ) (x : Phys p) : Prop :=
  0 < x (EosRead.pos (nl L).base.reader 9) ∧
    x (EosRead.pos (nl L).base.reader 8) ∈ Set.Ico (-(ℓ : ℝ)) 0 ∧
    |x (EosRead.pos (nl L).base.reader 8) + (ℓ : ℝ)| < precision t

private theorem calibrated_read_sum {p j : ℕ} (L : Layout p) (eps c θ : ℚ) (heps : 0 < eps)
    (t : ℕ) (ℓ : ℚ) (A B : ℕ)
    (u : FeedbackPrefix.State (SeedNetwork.network L eps (SeedBudget.gain L θ eps) c θ heps) j)
    (heads : SeedNetwork.EqualHeads L eps (SeedBudget.gain L θ eps) c θ heps u.caches)
    (v : Vec p) (ready : ReadyNetwork.Prepared (rl L) (SeedCounter.rounds p t) v)
    (box : WaitClock.Box v) (record : PositiveQueryCalibration.PrepRecord L eps θ t ℓ A B v)
    {a : ℝ} (ha : ScaleBounds.Invariant p (SeedBudget.bound L θ : ℝ) a)
    (hidden : u.hidden = a • pair v) :
    let K := SeedBudget.gain L θ eps
    let bs := SeedNetwork.network L eps K c θ heps
    L2Bounds L t ℓ (CaptureScale.readInput L eps K c θ heps
      (Prefill.continueRun bs u (1+(SeedCounter.rounds p t+1)))) := by
  let K := SeedBudget.gain L θ eps
  let bs := SeedNetwork.network L eps K c θ heps
  let w := SeedCounter.rounds p t + 1
  let f : ∀ k, FeedbackPrefix.State bs k → Phys p := fun _ => CaptureScale.readInput L eps K c θ heps
  let after := Prefill.continueRun bs u (1+w)
  let split := Prefill.continueRun bs (Prefill.continueRun bs u 1) w
  change L2Bounds L t ℓ (f _ after)
  have eq : f _ split = f _ after :=
    FeedbackComposition.observe_eq bs f (Nat.add_assoc j 1 w) split after
      (FeedbackComposition.continue_add bs u 1 w)
  rw [← eq]
  exact PositiveQueryCalibration.prepared_capture_spec L eps c θ heps t ℓ A B u heads v
    ready box record ha hidden

/-- After READY, the same physical WAIT schedule reaches the L₂ query slot
on the positive network with the calibrated query and unchanged readouts. -/
theorem ready_capture {p j : ℕ} (L : Layout p) (eps c θ : ℚ) (heps : 0 < eps) (t : ℕ) (ℓ : ℚ) (A B : ℕ)
    (s : FeedbackPrefix.State (network L eps (SeedBudget.gain L θ eps) c θ heps) j) (v : Vec p)
    (ready : ReadyState L eps c θ heps t s v)
    (record : PositiveQueryCalibration.PrepRecord L eps θ t ℓ A B v) :
    let K := SeedBudget.gain L θ eps
    let bs := network L eps K c θ heps
    let atRead := Prefill.continueRun bs s (1+(SeedCounter.rounds p t+1))
    let x := readInput L eps K c θ heps atRead
    (0 < x (EosRead.pos (nl L).base.reader 9) ∧
      x (EosRead.pos (nl L).base.reader 8) ∈ Set.Ico (-(ℓ : ℝ)) 0 ∧
      |x (EosRead.pos (nl L).base.reader 8) + (ℓ : ℝ)| < precision t) ∧
    observed L eps K c θ heps atRead = CaptureObservation.observed L eps K c θ heps
      (Prefill.continueRun (SeedNetwork.network L eps K c θ heps)
        (seedView L eps K c θ heps s) (1+(SeedCounter.rounds p t+1))) := by
  let K := SeedBudget.gain L θ eps
  let bs := network L eps K c θ heps
  let bs' := SeedNetwork.network L eps K c θ heps
  let u := seedView L eps K c θ heps s
  let m := SeedCounter.rounds p t
  let after := Prefill.continueRun bs s (1+(m+1))
  let after' := Prefill.continueRun bs' u (1+(m+1))
  have hK := SeedBudget.gain_pos L θ eps heps
  have heads := seedView_heads L eps K c θ heps s ready.heads
  obtain ⟨a,ha,_,he⟩ := ready.paired
  have he' : u.hidden = a • pair v := (seedView_hidden L eps K c θ heps s).trans he
  have hm : ReaderMatch L eps K c θ heps after after' :=
    match_continue L eps K c θ heps hK s u (match_view L eps K c θ heps s) heads (1+(m+1))
      (wait_trace L eps K c θ heps hK u heads v ready.prepared ready.box ready.pc6_off ha.1 he')
  change L2Bounds L t ℓ (readInput L eps K c θ heps after) ∧
    observed L eps K c θ heps after = CaptureObservation.observed L eps K c θ heps after'
  refine ⟨?_,matching_observed L eps K c θ heps after after' hm⟩
  rw [matching_read_input L eps K c θ heps after after' hm]
  exact calibrated_read_sum L eps c θ heps t ℓ A B u heads v ready.prepared ready.box record ha he'

end Coconut.PositivePrepCompile
