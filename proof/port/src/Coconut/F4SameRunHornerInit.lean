import Coconut.F4ReturnInitPC
import Coconut.C7RecoveredLengthRecords
import Coconut.DecodePrecisionSchedule
import Coconut.F4PopWriteGroup

/-! The length evidence at the F.4 caller is the EOS birth in the same
network's frozen reader cache. Its two key coordinates recover the length
fingerprint even when the caller has already overwritten the comparison slot. -/
namespace Coconut.F4SameRunHornerInit

open ReturnSlots
open F4ReturnInitPC (ratioPC compiledNetwork guardBudget rawState)
open DivisionConsumer (h x y obsA obsB)

theorem raw_eos_reader_birth {p n : ℕ} (L : Layout p) (eps c : ℚ) (next : Fin 15)
    (heps : 0 < eps) (seed : Phys p) (bits : Fin n → Bool) (k : ℕ) (a : Fin 2)
    (j : Fin (n+2)) :
    let K := DispatchMergeBudget.gain L (23/100) eps ratioPC
    (rawState L eps c next heps seed bits k).caches.2.1 a (j.castAdd k) =
      bornKV (EosRead.head (nl L).base.reader (a ≠ 0))
        (BosBounds.kappa p eps K j.val •
          pair (BosBounds.profile (nl L).base.reader.base (BootSampleInput.prompt bits j) j.val)) := by
  let theta : ℚ := 23/100
  let K := DispatchMergeBudget.gain L theta eps ratioPC
  let bs := compiledNetwork L eps K c theta next heps
  let prompt := fun j => BosProtocol.embed (nl L).base.reader.base (BootSampleInput.prompt bits j)
  have hlength : 1 < bs.length := by
    simp only [bs, compiledNetwork, F4ReturnInitPC.network, BootSampleNetwork.withTail, List.length_cons]
    omega
  have hfreeze := Prefill.prompt_frozen bs seed prompt k ⟨1,hlength⟩ a j
  change (rawState L eps c next heps seed bits k).caches.2.1 a (j.castAdd k) =
    (Prefill.prefill bs seed prompt).caches.2.1 a j at hfreeze
  let old := DispatchMergeCommit.groups L theta ratioPC
  let new := F4ReturnInitPC.groups L theta (guardBudget L theta) next
  have hheads := (F4ReturnInitPC.Reference.bootSamplePrefill_readers_eq
    (sl L) eps K c heps old new seed prompt).2
  have hold := DispatchMergeInput.prefill_birth_at (n := n+1) L eps K c theta ratioPC heps
    (DispatchMergeBudget.gain_pos L theta eps ratioPC heps) seed (BootSampleInput.prompt bits)
    (BootSampleInput.prompt_bos bits) a j
  exact hfreeze.trans ((congrFun (congrFun hheads.symm a) j).trans hold)

/-- A read-only interpretation of one already resident EOS key. -/
noncomputable def keyFingerprint {p : ℕ} (L : EosRead.Layout p) (kv : KV p) : ℝ :=
  kv.key (EosRead.slot L 0) / kv.key (EosRead.slot L 1)

def FirstEOS {p t : ℕ} (L : EosRead.Layout p) (past : Cache t p) (j : Fin t) : Prop :=
  0 < (past j).key (EosRead.slot L 1) ∧
  ∀ i : Fin t, i < j → (past i).key (EosRead.slot L 1) = 0

theorem firstEOS_unique {p t : ℕ} (L : EosRead.Layout p) (past : Cache t p)
    {i j : Fin t} (hi : FirstEOS L past i) (hj : FirstEOS L past j) : i = j := by
  rcases lt_trichotomy i j with h | h | h
  · exact (hi.1.ne' (hj.2 i h)).elim
  · exact h
  · exact (hj.1.ne' (hi.2 j h)).elim

/-- The first positive EOS key identifies the input length without reading the
comparison result or using the feedback-row number as a length register. -/
theorem raw_cached_eos_fingerprint {p n : ℕ} (L : Layout p) (eps c : ℚ) (next : Fin 15)
    (heps : 0 < eps) (seed : Phys p) (bits : Fin n → Bool) (k : ℕ) (a : Fin 2) :
    let past := (rawState L eps c next heps seed bits k).caches.2.1 a
    let j := (Fin.last (n+1)).castAdd k
    FirstEOS (nl L).base.reader past j ∧
      keyFingerprint (nl L).base.reader (past j) = BosRead.fingerprint (n+1) := by
  intro past j
  let r := (nl L).base.reader
  let K := DispatchMergeBudget.gain L (23/100) eps ratioPC
  have hK : 0 < K := DispatchMergeBudget.gain_pos L (23/100) eps ratioPC heps
  have hp : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by have := r.room; omega)
  have hkappa := BosBounds.kappa_pos (p := p) heps hK (n+1)
  have htok : BootSampleInput.prompt bits (Fin.last (n+1)) = .eos :=
    (BootSampleInput.prompt_eos bits _).2 rfl
  have hKey : (past j).key = EosRead.channels r (BosBounds.positionKey p eps K (n+1))
      (BosBounds.kappa p eps K (n+1) / p) := by
    have he := congrArg KV.key (raw_eos_reader_birth L eps c next heps seed bits k a (Fin.last (n+1)))
    change (past j).key = _ at he
    rw [he, EosSources.raw_key, htok, if_pos rfl]
    rfl
  have hden : 0 < BosBounds.kappa p eps K (n+1) / p := div_pos hkappa hp
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · change 0 < (past j).key (EosRead.slot r 1)
    rw [hKey, EosRead.channel_one]
    exact hden
  · intro i hi
    have hil : i.val < n+1 := hi
    let z : Fin (n+2) := ⟨i.val, by omega⟩
    have hz : z.castAdd k = i := Fin.ext rfl
    have hnot : BootSampleInput.prompt bits z ≠ .eos := by
      intro he
      exact (Nat.ne_of_lt hil) ((BootSampleInput.prompt_eos bits z).1 he)
    have he := congrArg KV.key (raw_eos_reader_birth L eps c next heps seed bits k a z)
    change (past (z.castAdd k)).key = _ at he
    rw [hz, EosSources.raw_key, if_neg hnot] at he
    change (past i).key (EosRead.slot r 1) = 0
    rw [he, EosRead.channel_one]
  · change (past j).key (EosRead.slot r 0) / (past j).key (EosRead.slot r 1) = _
    rw [hKey, EosRead.channel_zero, EosRead.channel_one, BosBounds.positionKey]
    field_simp [ne_of_gt hden, ne_of_gt hp, ne_of_gt hkappa]

abbrev fingerprintPort {p : ℕ} (L : Layout p) : Fin p := PrepareSlots.caller (pl L) 3

noncomputable def normalized {p : ℕ} (L : Layout p) (v : Phys p) (j : Fin p) : ℝ :=
  v (.inl j) / v (.inl (h L))

theorem prepared_fingerprint {p : ℕ} (L : Layout p) (c : ℚ) (n : ℕ) :
    PrepareSource.target (pl L) 0 (PrepareSample.second (pl L) c (n+1)) (fingerprintPort L) =
      BosRead.fingerprint (n+1) := by
  let S := sl L
  let state := PrepareSample.initial (pl L) c (n+1)
  have hi : SampleCommit.Idle S state := (SampleHandoff.entry_conditions S c (n+1)).1
  have hu : state (SampleSlots.reg S 7) = BosRead.fingerprint (n+1) :=
    (SampleHandoff.entry_conditions S c (n+1)).2.2.2.2.2
  change PrepareSource.target (pl L) 0
    (SampleCommit.step S (23/100) (SampleCommit.step S (23/100) state)) (SampleSlots.reg S 7) = _
  rw [PrepareSource.target_reg, SampleFlow.step_reg S _ _ (SampleFlow.step_idle S _ _ hi),
    SampleFlow.step_reg S _ _ hi]
  exact hu

theorem prepared_length_compare {p n : ℕ} (L : Layout p) (c : ℚ)
    (hc : -1 ≤ (c : ℝ) ∧ (c : ℝ) ≤ 1) (hn : 2 ≤ n) :
    PrepareSource.target (pl L) 0 (PrepareSample.second (pl L) c (n+1)) (NoPELayout.vlen (nl L)) = -1 := by
  let S := sl L
  let v := PrepareSample.first (pl L) c (n+1)
  have hv := PrepareSample.first_state (pl L) c (n+1) hc
  have hp : v (SampleSlots.pc S 0) = 0 := by
    simpa using SampleProtected.control_of_full S v 1 (PrepareSample.first_control (pl L) c (n+1)) 0
  have hx : v (SampleSlots.value S) = -1 :=
    (PrepareSample.first_long (pl L) c (by omega : 3 ≤ n+1)).1
  change PrepareSource.target (pl L) 0 (SampleCommit.step S (23/100) v) (SampleSlots.value S) = -1
  rw [PrepareData.target_value, (SampleFlow.nonentry_values S _ v hp (hv.box _) hv.bit).1, hx]

set_option maxHeartbeats 3000000 in
/-- The original dispatch physically retains the fingerprint restored by RETURN. -/
theorem raw_dispatch_fingerprint {p n : ℕ} (L : Layout p) (eps c : ℚ) (next : Fin 15)
    (heps : 0 < eps) (hc : -1 ≤ (c : ℝ) ∧ (c : ℝ) ≤ 1) (hn : 2 ≤ n)
    (seed : Phys p) (bits : Fin n → Bool) :
    let s := rawState L eps c next heps seed bits (DispatchMergeReadEntry.steps p+3)
    normalized L s.hidden (fingerprintPort L) = BosRead.fingerprint (n+1) := by
  intro s
  let theta : ℚ := 23/100
  let K := DispatchMergeBudget.gain L theta eps ratioPC
  let old := DispatchMergeNetwork.network L eps K c theta ratioPC heps
  let prompt := fun j => BosProtocol.embed (nl L).base.reader.base (BootSampleInput.prompt bits j)
  let ret := DispatchMergeReturnResult.after L eps K c ratioPC heps seed bits 2
  let dispatched := (Prefill.continueRun old ret 1).hidden
  obtain ⟨a,b,v,w,ha,hb,_,_,_,hv,hw,hTarget,_,_,_,_,hwh,_,_,_⟩ :=
    DispatchMergeDispatchExecution.raw_dispatch L eps c ratioPC heps hc hn seed bits
  obtain ⟨_,d,z,_,hz,_,hd,_,_,hout,hsaved,_,_,_⟩ :=
    DispatchMergeReturnResult.raw_return L eps c ratioPC heps hc hn seed bits
  let saved := DispatchMergeReturnResult.returned L z
  change ret.hidden = a • pair v at hv
  change ret.hidden = d • pair saved at hout
  change dispatched = b • pair w at hw
  have hvh : v (h L) = 1 := by
    have he := DispatchSource.target_carrier L 3 ratioPC v
    change DispatchSource.target L 3 ratioPC v (h L) = v (h L) at he
    rw [← hTarget] at he
    exact he.symm.trans hwh
  have hsh : saved (h L) = 1 := DispatchMergeDispatchEntry.returned_carrier L z hz
  have hU : v (fingerprintPort L) = BosRead.fingerprint (n+1) := by
    calc
      _ = normalized L ret.hidden (fingerprintPort L) :=
        (RepeatCallerHandoff.coordinate_ratio (h L) (fingerprintPort L) v ha.1 hvh ret.hidden hv).symm
      _ = saved (fingerprintPort L) :=
        RepeatCallerHandoff.coordinate_ratio (h L) (fingerprintPort L) saved (by linarith) hsh ret.hidden hout
      _ = _ := (hsaved 3).trans (prepared_fingerprint L c n)
  have hKeep : w (fingerprintPort L) = v (fingerprintPort L) := by
    rw [hTarget]
    apply DispatchSource.target_keeps
    · exact PrepareSlots.caller_before _ 3
    · intro he
      exact (by decide : (3 : Fin 6) ≠ 1) ((ReturnRows.caller_inj (pl L) 3 1).mp he)
    · exact ReturnRows.caller_not_control _ 3
  have hCompose : dispatched =
      (Prefill.continueRun old (Prefill.prefill old seed prompt) (DispatchMergeReadEntry.steps p+3)).hidden :=
    FeedbackComposition.observe_eq old (fun _ st => st.hidden) (by omega) _ _
      (FeedbackComposition.continue_add old (Prefill.prefill old seed prompt) (DispatchMergeReadEntry.steps p+2) 1)
  have hTrace := (F4ReturnInitPC.raw_prefix L eps c next heps hc hn seed bits
    (DispatchMergeReadEntry.steps p+3) le_rfl).1
  have hSame : dispatched = s.hidden := hCompose.trans hTrace
  rw [← hSame]
  exact (RepeatCallerHandoff.coordinate_ratio (h L) (fingerprintPort L) w hb.1 hwh dispatched hw).trans
    (hKeep.trans hU)

set_option maxHeartbeats 3000000 in
/-- The actual post-INIT hidden contains the original fingerprint and both
readings. The caller's comparison result is constant on the long branch. -/
theorem raw_horner_entry {p n : ℕ} (L : Layout p) (eps c : ℚ) (next : Fin 15)
    (heps : 0 < eps) (hc : -1 ≤ (c : ℝ) ∧ (c : ℝ) ≤ 1) (hn : 2 ≤ n)
    (seed : Phys p) (bits : Fin n → Bool) :
    let out := (rawState L eps c next heps seed bits (DispatchMergeReadEntry.steps p+3+1)).hidden
    let read := F4ReturnInitPC.rawRead L eps c next heps seed bits
    0 < out (.inl (h L)) ∧ normalized L out (fingerprintPort L) = BosRead.fingerprint (n+1) ∧
    normalized L out (NoPELayout.vlen (nl L)) = -1 ∧
    normalized L out (NoPELayout.dreq (nl L)) = Stack.encode PrepareSlots.requestWord ∧
    normalized L out (obsA L) = normalized L read (DispatchMergeMarkers.reg L 15) ∧
    normalized L out (obsB L) = normalized L read (DispatchMergeMarkers.reg L 16) ∧
    out (.inl (y L)) = 0 ∧ normalized L out (x L) = 1 - normalized L out (obsB L) := by
  intro out read
  obtain ⟨a,b,v,ha,hb,hv,hstate,_,_,hout,_,hpos,hx,hy,hA,hB,hcaller,hLen,hReq⟩ :=
    F4ReturnInitPC.raw_first_init L eps c next heps hc hn seed bits
  let s := rawState L eps c next heps seed bits (DispatchMergeReadEntry.steps p+3)
  change s.hidden = a • pair v at hv
  have hsU : normalized L s.hidden (fingerprintPort L) = BosRead.fingerprint (n+1) :=
    raw_dispatch_fingerprint L eps c next heps hc hn seed bits
  have hUnit : v (h L) = 1 := hstate.carrier
  have hIn : v (fingerprintPort L) = BosRead.fingerprint (n+1) :=
    (RepeatCallerHandoff.coordinate_ratio (h L) (fingerprintPort L) v ha hUnit s.hidden hv).symm.trans hsU
  have hSaved (j : Fin 6) : normalized L out (PrepareSlots.caller (pl L) j) = v (PrepareSlots.caller (pl L) j) :=
    hcaller j
  have hU : normalized L out (fingerprintPort L) = BosRead.fingerprint (n+1) := (hSaved 3).trans hIn
  have hComp : normalized L out (NoPELayout.vlen (nl L)) = -1 :=
    (hSaved 4).trans (hLen.trans (prepared_length_compare L c hc hn))
  have hDreq : normalized L out (NoPELayout.dreq (nl L)) = Stack.encode PrepareSlots.requestWord :=
    (hSaved 2).trans hReq
  have hARatio : normalized L out (obsA L) = normalized L read (DispatchMergeMarkers.reg L 15) := hA
  have hBRatio : normalized L out (obsB L) = normalized L read (DispatchMergeMarkers.reg L 16) := hB
  have hPositive : 0 < out (.inl (h L)) := hpos
  have hZero : out (.inl (y L)) = 0 := hy
  let w := F4ReturnInitPC.ratioTarget L next v
  change out = b • pair w at hout
  have hPublic := (F4ReturnInitPC.ratioTarget_ports L next v).2.2
  have hwh : w (h L) = 1 := (hPublic 0).trans hUnit
  have hObsB : normalized L out (obsB L) = v (obsB L) :=
    (RepeatCallerHandoff.coordinate_ratio (h L) (obsB L) w hb hwh out hout).trans (hPublic 20)
  have hX : normalized L out (x L) = 1 - normalized L out (obsB L) := by
    rw [hObsB]
    exact hx
  exact ⟨hPositive,hU,hComp,hDreq,hARatio,hBRatio,hZero,hX⟩

/-- At the actual post-INIT position, the caller's slot seven and the first
EOS key in each old second-reader head carry the same normalized fingerprint. -/
theorem raw_horner_fingerprint_agrees {p n : ℕ} (L : Layout p) (eps c : ℚ) (next : Fin 15)
    (heps : 0 < eps) (hc : -1 ≤ (c : ℝ) ∧ (c : ℝ) ≤ 1) (hn : 2 ≤ n)
    (seed : Phys p) (bits : Fin n → Bool) (a : Fin 2) :
    let k := DispatchMergeReadEntry.steps p+3+1
    let s := rawState L eps c next heps seed bits k
    let past := s.caches.2.1 a
    let j := (Fin.last (n+1)).castAdd k
    FirstEOS (nl L).base.reader past j ∧
      normalized L s.hidden (fingerprintPort L) = keyFingerprint (nl L).base.reader (past j) := by
  intro k s past j
  have hU : normalized L s.hidden (fingerprintPort L) = BosRead.fingerprint (n+1) :=
    (raw_horner_entry L eps c next heps hc hn seed bits).2.1
  obtain ⟨heos,hKey⟩ := raw_cached_eos_fingerprint L eps c next heps seed bits k a
  have hCached : keyFingerprint (nl L).base.reader (past j) = BosRead.fingerprint (n+1) := hKey
  exact ⟨heos,hU.trans hCached.symm⟩

end Coconut.F4SameRunHornerInit

namespace Coconut.F4SameRunHornerInit
open ReturnSlots
open F4ReturnInitPC (ratioPC compiledNetwork rawState ratioTarget pc)
open DivisionConsumer (h x y obsA obsB)
set_option maxHeartbeats 2000000

/-- After the physical first write, the new PC is accompanied by a full
ordinary state. Only the initialized x port needs the lower bound on B. -/
theorem postInit_state {p : ℕ} (L : Layout p) (next : Fin 15) (v : Vec p)
    (hv : PrepareData.State (pl L) ratioPC v) (hb : 0 ≤ v (obsB L)) :
    PrepareData.State (pl L) next (ratioTarget L next v) := by
  let w := ratioTarget L next v
  obtain ⟨hx,hy,hpub⟩ := F4ReturnInitPC.ratioTarget_ports L next v
  have hctrl := F4ReturnInitPC.ratioTarget_control L next v hv.control
  have hOther (i : Fin p) (hi : ¬ PrepareSource.InControl (pl L) i)
      (hix : i ≠ x L) (hiy : i ≠ y L) : w i = v i := by
    have hpc (q : Fin 15) : i ≠ pc L q := fun he => hi (he ▸ PrepareSource.pc_control (pl L) q)
    exact F4ReturnInitPC.ratioTarget_frame L next v i hix hiy (hpc _) (hpc _)
  have HH : v (h L) = 1 := hv.carrier
  refine ⟨?_, ?_, (hpub 0).trans HH, ?_, ?_, hctrl, ?_⟩
  · intro i
    by_cases hc : PrepareSource.InControl (pl L) i
    · rw [hctrl i hc]
      split_ifs <;> norm_num
    by_cases hix : i = x L
    · rw [hix,hx,HH]
      have H := (hv.box (obsB L)).2
      constructor <;> linarith
    by_cases hiy : i = y L
    · rw [hiy,hy]
      norm_num
    change -1 ≤ w i ∧ w i ≤ 1
    rw [hOther i hc hix hiy]
    exact hv.box i
  · constructor
    · intro i hi
      let j : Fin 24 := ⟨i.val, by omega⟩
      have hij : ReturnSource.reg (pl L) j = i := Fin.ext rfl
      rw [← hij, hpub, hij]
      exact hv.initialized.1 i hi
    · exact (hpub 6).trans (hv.initialized.2.trans (hpub 0).symm)
  · intro j hj
    exact (hpub ⟨j.val, by have := j.isLt; omega⟩).trans (hv.idle j hj)
  · intro i hi
    have H (j : Fin p) (hj : j.val < width L) : i ≠ j := by
      rintro rfl
      exact (Nat.not_lt_of_ge hi) hj
    have ha (j : Fin 6) : (DivisionConsumer.slot L j).val < width L :=
      (NoPELayout.analog_range (nl L) _).2
    rw [F4ReturnInitPC.ratioTarget_frame L next v i (H _ (ha 0)) (H _ (ha 1))
      (H _ (PrepareSlots.pc_before _ _)) (H _ (PrepareSlots.pc_before _ _))]
    exact hv.clean i hi
  · let j := SampleSlots.bit (sl L)
    have hj : ¬ PrepareSource.InControl (pl L) j := PrepareData.analog_not_control (pl L) _
    have hn (b : Fin 6) : j ≠ DivisionConsumer.slot L b := by
      intro he
      have he' := congrArg Fin.val he
      change NoPELayout.analogStart (nl L) + 24 = NoPELayout.analogStart (nl L) + (10+b.val) at he'
      have := b.isLt
      omega
    change 0 ≤ w j ∧ w j ≤ 1
    rw [hOther j hj (hn 0) (hn 1)]
    exact hv.bit

/-- The observation used at INIT is nonnegative on the same causal read. -/
theorem raw_denominator_nonneg {p n : ℕ} (L : Layout p) (eps c : ℚ) (next : Fin 15)
    (heps : 0 < eps) (hc : -1 ≤ (c : ℝ) ∧ (c : ℝ) ≤ 1) (hn : 2 ≤ n)
    (seed : Phys p) (bits : Fin n → Bool) :
    0 ≤ normalized L (F4ReturnInitPC.rawRead L eps c next heps seed bits)
      (DispatchMergeMarkers.reg L 16) := by
  unfold normalized
  rw [F4ReturnInitPC.raw_read_eq L eps c next heps hc hn seed bits]
  exact le_trans (by positivity) (DispatchMergeAnchor.paper_lower L eps c ratioPC heps hc hn seed bits)

/-- The physically reached post-INIT vector has the full operational state
at the chosen next PC, including the initialized arithmetic coordinates. -/
theorem raw_postInit_state {p n : ℕ} (L : Layout p) (eps c : ℚ) (next : Fin 15)
    (heps : 0 < eps) (hc : -1 ≤ (c : ℝ) ∧ (c : ℝ) ≤ 1) (hn : 2 ≤ n)
    (seed : Phys p) (bits : Fin n → Bool) :
    let k := DispatchMergeReadEntry.steps p+3+1
    let s := rawState L eps c next heps seed bits k
    ∃ a : ℝ, ∃ w : Vec p, 0 < a ∧ s.hidden = a • pair w ∧ PrepareData.State (pl L) next w ∧
      w (x L) = 1 - w (obsB L) ∧ w (y L) = 0 := by
  intro k s
  obtain ⟨_,b,v,_,hb,_,hv,_,_,hout,_,_,_,_,_,hB,_,_,_⟩ :=
    F4ReturnInitPC.raw_first_init L eps c next heps hc hn seed bits
  let w := ratioTarget L next v
  have hs : s.hidden = b • pair w := hout
  obtain ⟨hx,hy,hpub⟩ := F4ReturnInitPC.ratioTarget_ports L next v
  have H : w (h L) = 1 := (hpub 0).trans hv.carrier
  have HB := RepeatCallerHandoff.coordinate_ratio (h L) (obsB L) w hb H s.hidden hs
  have Hread := raw_denominator_nonneg L eps c next heps hc hn seed bits
  change 0 ≤ normalized L (F4ReturnInitPC.rawRead L eps c next heps seed bits)
    (DispatchMergeMarkers.reg L 16) at Hread
  change normalized L s.hidden (obsB L) = normalized L
    (F4ReturnInitPC.rawRead L eps c next heps seed bits) (DispatchMergeMarkers.reg L 16) at hB
  change normalized L s.hidden (obsB L) = w (obsB L) at HB
  have hnb : 0 ≤ v (obsB L) := Hread.trans (hB.symm.trans (HB.trans (hpub 20))).le
  refine ⟨b,w,hb,hs,postInit_state L next v hv hnb,?_,hy⟩
  have Hcar : v (h L) = 1 := hv.carrier
  have Hobs : w (obsB L) = v (obsB L) := hpub 20
  exact hx.trans (by rw [Hcar,Hobs])


end Coconut.F4SameRunHornerInit

namespace Coconut.F4SameRunHornerInit
open ReturnSlots C7RecoveredLengthRecords

namespace FirstTrial
/-- The original LENGTH instruction compares against 23/100. Translating
its operand makes that instruction compare the saved fingerprint against the
certified first C.7 threshold. The translation is independent of the input. -/
def shift : ℚ := 23/100 - Dyadic.thetaHat (trialBits 4) 4

def literal {p : ℕ} (L : Layout p) (i : Fin p) : ℚ :=
  if i = fingerprintPort L then shift else 0

noncomputable def shifted {p : ℕ} (L : Layout p) (v : Vec p) : Vec p := fun i =>
  v i + (literal L i : ℝ)

end FirstTrial

open FirstTrial (shift literal shifted)

private theorem threshold14 : trialBits 4 = 14 := by decide

/-- The true first-trial midpoint separates the two adjacent EOS indices even after
the certified downward truncation of the actual C.7 threshold. -/
theorem first_trial_margin {n : ℕ} (hn : 2 ≤ n) :
    let U := BosRead.fingerprint (n+1)
    let q : ℝ := Dyadic.thetaHat (trialBits 4) 4
    if n = 2 then 1 / 1000 < U - q else U - q < -(1 / 1000) := by
  intro U q
  have gap := adjacent_gap 3 (by decide)
  change 1 / (8 * ((3:ℝ)+2)^2) < BosRead.fingerprint 3 - BosRead.fingerprint 4 at gap
  have ht := Dyadic.thetaHat_error (trialBits 4) 4
  change 0 ≤ (BosRead.fingerprint 3 + BosRead.fingerprint 4) / 2 - q ∧
    (BosRead.fingerprint 3 + BosRead.fingerprint 4) / 2 - q ≤ 2 / (2:ℝ)^((trialBits 4)+12) at ht
  rw [threshold14] at ht
  split_ifs with h
  · have hU : U = BosRead.fingerprint 3 := by subst n; rfl
    rw [hU]
    linarith only [gap,ht.1]
  · have hge : 4 ≤ n+1 := by omega
    have tail (m : ℕ) (hm : 4 ≤ m) : BosRead.fingerprint m ≤ BosRead.fingerprint 4 := by
      induction m, hm using Nat.le_induction with
      | base => exact le_rfl
      | succ k hk ih => exact (LengthGap.fingerprint_decreasing (by omega : 2 ≤ k)).le.trans ih
    have bound : U ≤ BosRead.fingerprint 4 := tail (n+1) hge
    linarith only [gap, ht.2, bound]

/-- The old ten-stage SAMPLE amplifier already resolves this first trial. -/
theorem first_trial_amplify {n : ℕ} (hn : 2 ≤ n) :
    SignedAmplify.amplify 10 (BosRead.fingerprint (n+1) + (shift : ℝ) - (23/100 : ℚ)) =
      if n = 2 then 1 else -1 := by
  let q : ℝ := Dyadic.thetaHat (trialBits 4) 4
  have hq : 0 ≤ q ∧ q ≤ 1 := by dsimp only [q]; exact_mod_cast Dyadic.thetaHat_range (trialBits 4) 4
  have lo := BosBounds.fingerprint_nonneg (n+1)
  have hi := BosBounds.fingerprint_lt_quarter (n+1)
  have cancel : BosRead.fingerprint (n+1) + (shift : ℝ) - (23/100 : ℚ) =
      BosRead.fingerprint (n+1) - q := by rw [shift, Rat.cast_sub]; ring
  rw [cancel]
  have margin := first_trial_margin hn
  by_cases h : n = 2
  · rw [if_pos h]
    exact SignedAmplify.positive_ten (by simpa only [h, ↓reduceIte] using margin) (by linarith only [hi, hq.1])
  · rw [if_neg h]
    exact SignedAmplify.negative_ten (by simpa only [if_neg h] using margin) (by linarith only [lo, hq.2])

theorem first_trial_state {p n : ℕ} (L : Layout p) (pc : Fin 15) (v : Vec p)
    (hv : PrepareData.State (pl L) pc v) (hu : v (fingerprintPort L) = BosRead.fingerprint (n+1)) :
    PrepareData.State (pl L) pc (shifted L v) := by
  have idx : (fingerprintPort L).val = 7 := rfl
  have hf (i : Fin p) (hne : i.val ≠ 7) : shifted L v i = v i := by
    have ne : i ≠ fingerprintPort L := fun h => hne ((congrArg Fin.val h).trans idx)
    simp only [shifted,literal, if_neg ne, Rat.cast_zero, add_zero]
  have hfront (i : Fin 17) (hne : i.val ≠ 7) : shifted L v (SampleSlots.reg (sl L) i) = v (SampleSlots.reg (sl L) i) :=
    hf _ hne
  refine ⟨?_,?_, (hfront 0 (by decide)).trans hv.carrier,?_,?_,?_,?_⟩
  · intro i
    by_cases he : i = fingerprintPort L
    · subst i
      have hq : 0 ≤ (Dyadic.thetaHat (trialBits 4) 4 : ℝ) ∧ (Dyadic.thetaHat (trialBits 4) 4 : ℝ) ≤ 1 := by
        exact_mod_cast Dyadic.thetaHat_range (trialBits 4) 4
      simp only [shifted,literal, ↓reduceIte, hu, shift, Rat.cast_sub, Rat.cast_div, Rat.cast_ofNat]
      constructor <;> linarith only [hq.1,hq.2,BosBounds.fingerprint_nonneg (n+1),BosBounds.fingerprint_lt_quarter (n+1)]
    · simpa only [shifted,literal, if_neg he, Rat.cast_zero, add_zero] using hv.box i
  · exact SeedInitialized.ready_transfer (sl L) v _ hv.initialized (fun j hj => hfront j (by omega))
  · intro j hj
    exact (hfront j (by omega)).trans (hv.idle j hj)
  · intro i hi
    have hw := NoPELayout.firstWork_high (nl L)
    change 75 ≤ width L at hw
    change width L ≤ i.val at hi
    exact (hf i (by omega)).trans (hv.clean i hi)
  · intro i hi
    have low := Initialization.boot_large (nl L).base
    have h1 := hi.1
    change (Initialization.boot (nl L).base).val ≤ i.val at h1
    exact (hf i (by omega)).trans (hv.control i hi)
  · have ha := LengthCompare.vlen_high (nl L)
    rw [NoPELayout.vlen_index] at ha
    have hbit : (SampleSlots.bit (sl L)).val = NoPELayout.analogStart (nl L)+24 := rfl
    rw [hf (SampleSlots.bit (sl L)) (by rw [hbit]; omega)]
    exact hv.bit

end Coconut.F4SameRunHornerInit



namespace Coconut.F4SameRunHornerInit.RecordEmit
open ReturnSlots FiniteCircuit F4ReturnInitPC
open DivisionConsumer (h x y obsA obsB)
set_option maxHeartbeats 2500000

def word (k : Nat) := F4ReciprocalBitStream.frame (C7RecoveredLengthRecords.payload k)

/-- The six write destinations form a contiguous slice of the cleared RETURN work area. -/
def sixPort {p : ℕ} (L : Layout p) (j : Fin 6) : Fin p :=
  work L (ReturnSource.ri (pl L) (j.castLE (by decide : 6 ≤ 24)))

private theorem sixPort_inj {p : ℕ} (L : Layout p) (a b : Fin 6) :
    sixPort L a = sixPort L b ↔ a = b := by
  constructor
  · intro he
    have hv := congrArg Fin.val he
    change start L + a.val = start L + b.val at hv
    exact Fin.ext (Nat.add_left_cancel hv)
  · rintro rfl
    rfl

/-- Values in the six positive signed frames, on the verified N=4 leaf. -/
def leafValue (p : ℕ) (j : Fin 6) : ℕ :=
  let b := CaptureAnchorPrecision.anchorBits p (DispatchMergeAnchor.prefixLength p 2)
  let t := DecodePrecisionSchedule.queryBits p 2
  ![4,2,b,t,F4ReciprocalBitStream.precision b t,F4ReciprocalBitStream.digitBudget 2 b t] j

open scoped BigOperators

def coeff {p : ℕ} (L : Layout p) (i : Fin p) : ℚ :=
  ∑ j : Fin 6, if sixPort L j = i then BootstrapConstant.encode (word (leafValue p j)) else 0

def vRow {p : ℕ} (L : Layout p) := oldRows L (NoPELayout.vlen (nl L))

def budget {p : ℕ} (L : Layout p) (θ : ℚ) : ℚ :=
  UnifiedMask.budget (vRow L) * GroupBudget.radius (mergePrefix L θ)

/-- All six output words use the same clipped comparison value, sampled only
at PC10. The x correction, one-hot control rows and U translation are the
same as in FirstTrial. The new row retains y. -/
def commit {p : ℕ} (L : Layout p) (θ : ℚ) (next : Fin 15) : Groups.Group p 2 where
  A i := (initGuard L (guardBudget L θ) next).A i + FirstTrial.literal L i • basis (pc L ratioPC)
  C := ![xDelta L + bias L (guardBudget L θ), vRow L + bias L (budget L θ)]
  D i := ![if i = x L then 1 else 0, coeff L i]

def layers {p : ℕ} (L : Layout p) (θ : ℚ) (next : Fin 15) :=
  mergePrefix L θ ++ [commit L θ next]

private theorem dot2 (a b : ℚ) (f : Fin 2 → ℝ) : dot ![a,b] f = (a:ℝ)*f 0 + (b:ℝ)*f 1 := by
  simp [dot,Fin.sum_univ_two]

theorem eval_change {p : ℕ} (L : Layout p) (θ : ℚ) (next : Fin 15)
    (z : Vec p) (i : Fin p) :
    Groups.eval (commit L θ next) z i =
      Groups.eval (initGuard L (guardBudget L θ) next) z i +
      (FirstTrial.literal L i : ℝ) * z (pc L ratioPC) +
      (if i = y L then relu (dot (yDelta L + bias L (guardBudget L θ)) z) else 0) +
      (coeff L i : ℝ) * relu (dot (vRow L + bias L (budget L θ)) z) := by
  let G := guardBudget L θ
  let ax := xDelta L + bias L G
  let ay := yDelta L + bias L G
  let av := vRow L + bias L (budget L θ)
  let A := (initGuard L G next).A i
  change dot (A + FirstTrial.literal L i • basis (pc L ratioPC)) z +
    dot ![if i = x L then 1 else 0,coeff L i]
      (fun j => relu (dot ((![ax,av] : Fin 2 → Fin p → ℚ) j) z)) =
    (dot A z + dot ![if i = x L then 1 else 0,if i = y L then -1 else 0]
      (fun j => relu (dot ((![ax,ay] : Fin 2 → Fin p → ℚ) j) z))) + _ + _ + _
  rw [dot_add,dot_smul,dot_basis,dot2,dot2]
  change dot A z + (FirstTrial.literal L i : ℝ)*z (pc L ratioPC) +
    (((if i=x L then 1 else 0 : ℚ):ℝ)*relu (dot ax z) + (coeff L i : ℝ)*relu (dot av z)) =
    (dot A z + (((if i=x L then 1 else 0 : ℚ):ℝ)*relu (dot ax z) +
        ((if i=y L then -1 else 0 : ℚ):ℝ)*relu (dot ay z))) + _ +
          (if i=y L then relu (dot ay z) else 0) + (coeff L i : ℝ)*relu (dot av z)
  by_cases hy : i = y L <;> simp only [hy,ite_true,ite_false,Rat.cast_neg,Rat.cast_one,Rat.cast_zero] <;> ring

private theorem vRow_bound {p : ℕ} (L : Layout p) (θ : ℚ) (v : Vec p) (hv : WaitClock.Box v) :
    dot (vRow L) (Groups.run (mergePrefix L θ) v) ≤ (budget L θ : ℝ) := by
  let gs := mergePrefix L θ
  have hr : (0 : ℝ) ≤ (GroupBudget.radius gs : ℝ) := by
    exact_mod_cast le_trans (by norm_num : (0 : ℚ) ≤ 1) (GroupBudget.radius_one gs)
  have hw := GroupBudget.prefix_bound gs v hv gs.length
  rw [List.take_length] at hw
  exact (le_abs_self _).trans ((GroupBudget.row_scaled (vRow L) hr _ hw).trans_eq
    (by simp only [budget, Rat.cast_mul,gs]))

theorem run_off {p : ℕ} (L : Layout p) (θ : ℚ) (next : Fin 15)
    (v : Vec p) (hv : WaitClock.Box v) (hh : v (h L)=1) (hp : v (pc L ratioPC)=0) :
    Groups.run (layers L θ next) v = Groups.run (groups L θ (guardBudget L θ) next) v := by
  let z := Groups.run (mergePrefix L θ) v
  have hpc : z (pc L ratioPC)=0 := (prefix_pc L θ v _).trans hp
  have hcar : z (h L)=1 := (prefix_carrier L θ v).trans hh
  have hgate (b : ℚ) : dot (bias L b) z = -(b : ℝ) := by
    simp [bias,dot_smul,dot_sub,dot_basis,hpc,hcar]
  have hy := (prefix_guard_bounds L θ v hv hh).2
  change dot (yDelta L) z ≤ (guardBudget L θ : ℝ) * z (h L) at hy
  rw [hcar,mul_one] at hy
  have hV : dot (vRow L) z ≤ (budget L θ : ℝ) := vRow_bound L θ v hv
  rw [layers,groups,Groups.run_append,Groups.run_append]
  funext i
  change Groups.eval (commit L θ next) z i = Groups.eval (initGuard L (guardBudget L θ) next) z i
  rw [eval_change,hpc,mul_zero,add_zero,dot_add,dot_add,hgate,hgate,
    relu_of_nonpos (by linarith only [hy] : dot (yDelta L) z + -(guardBudget L θ : ℝ) ≤ 0),
    relu_of_nonpos (by linarith only [hV] : dot (vRow L) z + -(budget L θ : ℝ) ≤ 0)]
  simp

/-- A common prefix and equal complete last-group output give the same
physical output including the last block's positive normalization scale. -/
theorem pass_congr {p : ℕ} (L : Layout p) (eps K θ : ℚ) (next : Fin 15)
    (heps : 0 < eps) (hK : 0 < K) (v : Vec p) {a : ℝ} (ha : 0 < a)
    (hr : Groups.run (layers L θ next) v = Groups.run (groups L θ (guardBudget L θ) next) v) :
    Groups.runBlocks eps K (layers L θ next) (a • pair v) =
      Groups.runBlocks eps K (groups L θ (guardBudget L θ) next) (a • pair v) := by
  let pre := mergePrefix L θ
  let z := Groups.run pre v
  rw [layers,groups,Groups.run_append,Groups.run_append] at hr
  change Groups.eval (commit L θ next) z = Groups.eval (initGuard L (guardBudget L θ) next) z at hr
  have hp : 0 < p := (ReturnSource.reg (pl L) 0).isLt
  rw [layers,groups,Groups.runBlocks_append,Groups.runBlocks_append,
    Groups.runBlocks_pair hp eps K heps hK _ ha]
  let b := Groups.runScale eps K pre a v
  have hb : 0 < b := Groups.runScale_pos eps K heps hK pre ha v
  change computationBlock eps K _ _ _ (b • pair z) = computationBlock eps K _ _ _ (b • pair z)
  rw [computationBlock_pair hp heps hK _ _ _ hb, computationBlock_pair hp heps hK _ _ _ hb]
  unfold Groups.eval at hr
  unfold nextScale
  rw [hr]

theorem pass_off {p : ℕ} (L : Layout p) (eps K θ : ℚ) (next : Fin 15)
    (heps : 0 < eps) (hK : 0 < K) (v : Vec p) {a : ℝ} (ha : 0 < a)
    (hv : WaitClock.Box v) (hh : v (h L)=1) (hp : v (pc L ratioPC)=0) :
    Groups.runBlocks eps K (layers L θ next) (a • pair v) =
      Groups.runBlocks eps K (groups L θ (guardBudget L θ) next) (a • pair v) :=
  pass_congr L eps K θ next heps hK v ha (run_off L θ next v hv hh hp)

/-- The same matrix sees negative vlen at INIT and positive vlen after
the successful first trial. No length is supplied to the group. -/
theorem run_on {p : ℕ} (L : Layout p) (θ : ℚ) (next : Fin 15)
    (v : Vec p) (hv : PrepareData.State (pl L) ratioPC v) (hy : v (y L)=0) :
    Groups.run (layers L θ next) v = fun i =>
      Groups.run (groups L θ (guardBudget L θ) next) v i + (FirstTrial.literal L i : ℝ) + (coeff L i : ℝ) * relu (v (NoPELayout.vlen (nl L))) := by
  let z := Groups.run (mergePrefix L θ) v
  have H := ratio_stationary L θ v hv
  change Groups.run (mergePrefix L θ ++ [DispatchMergeFront.fend L]) v = v at H
  rw [Groups.run_append] at H
  change oldValue L z = v at H
  have row (i : Fin p) : dot (oldRows L i) z = v i := by
    have hi := congrFun H i
    change dot (oldRows L i) z + dot (0 : Fin 2 → ℚ) _ = v i at hi
    simpa only [dot_zero,add_zero] using hi
  have hpc : z (pc L ratioPC) = 1 := (prefix_pc L θ v _).trans
    (by simpa only [if_pos rfl,if_true] using! PrepareData.control_pc (pl L) v ratioPC hv.control ratioPC)
  have hh : z (h L) = 1 := (prefix_carrier L θ v).trans hv.carrier
  have hgate (b : ℚ) : dot (bias L b) z = 0 := by
    simp [bias,dot_smul,dot_sub,dot_basis,hpc,hh]
  rw [layers,groups,Groups.run_append,Groups.run_append]
  funext i
  change Groups.eval (commit L θ next) z i = Groups.eval (initGuard L (guardBudget L θ) next) z i + _ + _
  rw [eval_change,hpc,mul_one,dot_add,dot_add,hgate,hgate,add_zero,add_zero,yDelta,vRow,row,row,hy]
  simp [relu]

/-- The old first neuron still implements x := h−B, including the
second entry when x already has that value. -/
theorem target_on {p : ℕ} (L : Layout p) (θ : ℚ) (next : Fin 15)
    (v : Vec p) (hv : PrepareData.State (pl L) ratioPC v) (hy : v (y L)=0)
    (hx : v (x L) ≤ 1-v (obsB L)) :
    Groups.run (layers L θ next) v = fun i => FirstTrial.shifted L (ratioTarget L next v) i +
      (coeff L i : ℝ)*relu (v (NoPELayout.vlen (nl L))) := by
  let z := Groups.run (mergePrefix L θ) v
  have H := ratio_stationary L θ v hv
  change Groups.run (mergePrefix L θ ++ [DispatchMergeFront.fend L]) v = v at H
  rw [Groups.run_append] at H
  change oldValue L z = v at H
  have row (i : Fin p) : dot (oldRows L i) z = v i := by
    have hi := congrFun H i
    change dot (oldRows L i) z + dot (0 : Fin 2 → ℚ) _ = v i at hi
    simpa only [dot_zero,add_zero] using hi
  have hh : z (h L) = 1 := (prefix_carrier L θ v).trans hv.carrier
  have hp : z (pc L ratioPC) = 1 := (prefix_pc L θ v _).trans
    (by simpa only [if_pos rfl,if_true] using! PrepareData.control_pc (pl L) v ratioPC hv.control ratioPC)
  have hX : 0 ≤ dot (xDelta L) z := by
    rw [xDelta,dot_sub,dot_sub,row,row,row,show v (h L) = 1 from hv.carrier]
    linarith only [hx]
  have hY : 0 ≤ dot (yDelta L) z := by change 0 ≤ dot (oldRows L (y L)) z; rw [row,hy]
  have hg := init_guard_on L (guardBudget L θ) next z (hp.trans hh.symm) hX hY
  have he : Groups.run (groups L θ (guardBudget L θ) next) v = ratioTarget L next v := by
    rw [groups,Groups.run_append]
    change Groups.eval (initGuard L (guardBudget L θ) next) z = _
    simpa only [H,hh,mul_one,ratioTarget] using! hg
  rw [run_on L θ next v hv hy,he]
  rfl

theorem target_first {p : ℕ} (L : Layout p) (θ : ℚ) (next : Fin 15)
    (v : Vec p) (hv : PrepareData.State (pl L) ratioPC v) (hy : v (y L)=0)
    (hx : v (x L) ≤ 1-v (obsB L)) (hlen : v (NoPELayout.vlen (nl L)) = -1) :
    Groups.run (layers L θ next) v = FirstTrial.shifted L (ratioTarget L next v) := by
  rw [target_on L θ next v hv hy hx,hlen,relu_of_nonpos (by norm_num : (-1:ℝ) ≤ 0)]
  simp only [mul_zero,add_zero]

theorem sixPort_after {p : ℕ} (L : Layout p) (j : Fin 6) : width L ≤ (sixPort L j).val := by
  change width L ≤ 3 * width L + 17 + j.val
  omega

/-- The positive comparison writes six signed records in the same last group. -/
theorem target_yes_six {p : ℕ} (L : Layout p) (θ : ℚ) (next : Fin 15)
    (v : Vec p) (hv : PrepareData.State (pl L) ratioPC v) (hy : v (y L)=0)
    (hx : v (x L) ≤ 1-v (obsB L)) (hlen : v (NoPELayout.vlen (nl L)) = 1) :
    let out := Groups.run (layers L θ next) v
    (∀ j, out (sixPort L j) = Stack.encode (word (leafValue p j))) ∧
    ∀ i : Fin p, (∀ j, i ≠ sixPort L j) → out i = FirstTrial.shifted L (ratioTarget L next v) i := by
  intro out
  have hg : ∀ i, out i = FirstTrial.shifted L (ratioTarget L next v) i + (coeff L i : ℝ) := by
    intro i
    have E := congrFun (target_on L θ next v hv hy hx) i
    simpa only [hlen,relu_of_nonneg (by norm_num : (0:ℝ) ≤ 1),mul_one] using E
  have empty (j : Fin 6) : FirstTrial.shifted L (ratioTarget L next v) (sixPort L j) = 0 := by
    have ne (i : Fin p) (hi : i.val < width L) : sixPort L j ≠ i :=
      fun e => (Nat.not_lt_of_ge (sixPort_after L j)) (e.symm ▸ hi)
    have ha (a : Fin 6) : (DivisionConsumer.slot L a).val < width L := (NoPELayout.analog_range (nl L) _).2
    have hn : sixPort L j ≠ fingerprintPort L := ne _ (PrepareSlots.caller_before (pl L) 3)
    have keep := ratioTarget_frame L next v (sixPort L j) (ne _ (ha 0)) (ne _ (ha 1))
      (ne _ (PrepareSlots.pc_before _ _)) (ne _ (PrepareSlots.pc_before _ _))
    simp only [FirstTrial.shifted,keep,FirstTrial.literal,if_neg hn,Rat.cast_zero,add_zero]
    exact hv.clean _ (sixPort_after L j)
  constructor
  · intro j
    rw [hg,empty]
    simp [coeff, sixPort_inj, BootstrapConstant.cast_encode]
  · intro i hi
    have hn (j : Fin 6) : sixPort L j ≠ i := (hi j).symm
    simp [hg,coeff,hn]

/-- The ordinary record reader reads the emitted positive integer
words in their native MSB-first format. -/
theorem word_read (k : ℕ) :
    (F4ReciprocalBitStream.readRecord (word k)).map
      (fun r => F4ReciprocalBitStream.valueLE r.bitsLE) = some k := by
  have H := F4ReciprocalBitStream.readRecord_framed (C7RecoveredLengthRecords.payload k) []
  rw [List.append_nil] at H
  rw [word,H]
  simp

/-- The successful branch uses its own caches for the next inclusive
feedback. It writes all six records under its new positive carrier and
retains every old key and value in every layer and head. -/
private theorem positive {P : ℕ} {u : Phys P} {w : Vec P} {b : ℝ} {q : Fin P}
    (hu : u = b • pair w) (hb : 0 < b) (hw : w q = 1) : 0 < u (.inl q) := by
  rw [hu]
  change 0 < b * w q
  simpa only [hw,mul_one] using hb

theorem emit_pass {p t : ℕ} (L : Layout p) (eps K c θ : ℚ) (next : Fin 15)
    (heps : 0 < eps) (hK : 0 < K)
    (s : FeedbackPrefix.State (BootSampleNetwork.withTail (sl L) eps K c heps (layers L θ next)) t)
    (hh : s.caches.1 1 = s.caches.1 0 ∧ s.caches.2.1 1 = s.caches.2.1 0)
    (v : Vec p) (hv : PrepareData.State (pl L) ratioPC v)
    {a : ℝ} (ha : 0 < a) (hs : s.hidden = a • pair v)
    (hx : v (x L) = 1 - v (obsB L)) (hy : v (y L)=0) (hlen : v (NoPELayout.vlen (nl L)) = 1) :
    let bs := BootSampleNetwork.withTail (sl L) eps K c heps (layers L θ next)
    let out := Prefill.continueRun bs s 1
    let z := normalized L out.hidden
    (∃ b : ℝ, 0 < b ∧ out.hidden = b • pair z) ∧ 0 < out.hidden (.inl (h L)) ∧
      (∀ j, z (sixPort L j) = Stack.encode (word (leafValue p j))) ∧
      (∀ i : Fin p, (∀ j, i ≠ sixPort L j) → z i = FirstTrial.shifted L (ratioTarget L next v) i) ∧
      (∀ layer head (j : Fin t), CausalNetwork.cacheAt bs out.caches layer head j.castSucc =
        CausalNetwork.cacheAt bs s.caches layer head j) := by
  intro bs out z
  let w := Groups.run (layers L θ next) v
  obtain ⟨hsix,keep⟩ := target_yes_six L θ next v hv hy hx.le hlen
  obtain ⟨b,hb,hpass⟩ := WaitNetwork.reading_tail (sl L) eps K c heps hK (layers L θ next)
    s.caches hh v hv.initialized (hv.idle 9 (by decide)) ha
  have one {P H D R m : ℕ} (net : CausalNetwork.Network P H D R)
      (st : FeedbackPrefix.State net m) :
      (Prefill.continueRun net st 1).hidden = (CausalNetwork.pass (n := m) net st.caches st.hidden).1 := rfl
  have hout : out.hidden = b • pair w :=
    (one bs s).trans ((congrArg (fun u => (CausalNetwork.pass (n := t) bs s.caches u).1) hs).trans hpass)
  have ne (j : Fin 6) : h L ≠ sixPort L j :=
    fun e => (Nat.not_lt_of_ge (sixPort_after L j)) (e ▸ ReturnSource.reg_before (pl L) 0)
  have h0 : h L ≠ fingerprintPort L := fun e => (by decide : ¬(0:ℕ)=7) (congrArg Fin.val e)
  have hc : v (h L) = 1 := hv.carrier
  have hw : w (h L) = 1 := by
    have hu := (ratioTarget_ports L next v).2.2 0
    change ratioTarget L next v (h L) = v (h L) at hu
    exact (keep _ ne).trans (by simp [FirstTrial.shifted,FirstTrial.literal,h0,hu,hc])
  have hz : z = w := funext fun i => RepeatCallerHandoff.coordinate_ratio (h L) i w hb hw out.hidden hout
  rw [hz]
  refine ⟨⟨b,hb,hout⟩,?_,hsix,keep,?_⟩
  · exact positive (q := h L) hout hb hw
  · intro layer head j
    exact CausalNetwork.pass_old (n := t) bs s.caches s.hidden layer head j


end Coconut.F4SameRunHornerInit.RecordEmit

namespace Coconut.F4SameRunHornerInit

open ReturnSlots
open F4ReturnInitPC (ratioPC rawState)
open DivisionConsumer (h x y obsA obsB)
namespace FirstTrial

open FiniteCircuit
open F4ReturnInitPC
open C7RecoveredLengthRecords

abbrev layers {p : ℕ} (L : Layout p) (θ : ℚ) (next : Fin 15) := RecordEmit.layers L θ next

def network {p : ℕ} (L : Layout p) (eps c : ℚ) (next : Fin 15) (heps : 0 < eps) :=
  let θ : ℚ := 23/100
  let K := DispatchMergeBudget.gain L θ eps ratioPC
  BootSampleNetwork.withTail (sl L) eps K c heps (layers L θ next)

noncomputable def state {p n : ℕ} (L : Layout p) (eps c : ℚ) (next : Fin 15) (heps : 0 < eps)
    (seed : Phys p) (bits : Fin n → Bool) (k : ℕ) :=
  let bs := network L eps c next heps
  Prefill.continueRun bs (Prefill.prefill bs seed (fun j =>
    BosProtocol.embed (nl L).base.reader.base (BootSampleInput.prompt bits j))) k

private theorem prefill_eq {p n : ℕ} (L : Layout p) (eps K c θ : ℚ) (next : Fin 15)
    (heps : 0 < eps) (hK : 0 < K) (hc : -1 ≤ (c : ℝ) ∧ (c : ℝ) ≤ 1) (seed : Phys p) (bits : Fin n → Bool) :
    let prompt := fun j => BosProtocol.embed (nl L).base.reader.base (BootSampleInput.prompt bits j)
    (Prefill.prefill (BootSampleNetwork.withTail (sl L) eps K c heps (layers L θ next)) seed prompt).hidden =
      (Prefill.prefill (compiledNetwork L eps K c θ next heps) seed prompt).hidden := by
  dsimp only
  change (Prefill.prefill (BootSampleNetwork.withTail _ _ _ _ _ _) _ _).hidden =
    (Prefill.prefill (BootSampleNetwork.withTail _ _ _ _ _ _) _ _).hidden
  rw [BootSampleNetwork.prefill_tail (sl L) eps K c heps hK _ seed _ (BootSampleInput.prompt_bos bits),
    BootSampleNetwork.prefill_tail (sl L) eps K c heps hK _ seed _ (BootSampleInput.prompt_bos bits)]
  let v := BootTransition.profile (nl L) c (BosRead.fingerprint (n+1)) false
  let a := nextScale eps K (Initialization.matrix (nl L).base c) (0 : Matrix (Fin 0) (Fin p) ℚ) 0
    (BosBounds.kappa p eps K (n+1))
    (BosBounds.profile (nl L).base.reader.base (BootSampleInput.prompt bits (Fin.last (n+1))) (n+1))
  have ha : 0 < a := nextScale_pos heps hK _ _ _ (BosBounds.kappa_pos heps hK _) _
  have hp : 0 < p := (ReturnSource.reg (pl L) 0).isLt
  change Groups.runScale eps K _ a v • pair (Groups.run _ v) = Groups.runScale eps K _ a v • pair (Groups.run _ v)
  rw [← Groups.runBlocks_pair hp eps K heps hK _ ha, ← Groups.runBlocks_pair hp eps K heps hK _ ha]
  exact RecordEmit.pass_off L eps K θ next heps hK v ha
    (UnifiedInput.profile_box (sl L) c _ false hc (UnifiedInput.fingerprint_box (n+1)))
    (BootTransition.profile_front (nl L) c _ false 0)
    (ReturnInput.profile_inactive L c _ false ratioPC (by decide) (by decide))

set_option maxHeartbeats 4000000 in
/-- Both runs start from the raw prompt. Equality includes the full physical
hidden and both reader histories through the reached DISPATCH row. -/
theorem raw_prefix {p n : ℕ} (L : Layout p) (eps c : ℚ) (next : Fin 15)
    (heps : 0 < eps) (hc : -1 ≤ (c : ℝ) ∧ (c : ℝ) ≤ 1) (hn : 2 ≤ n)
    (seed : Phys p) (bits : Fin n → Bool) (k : ℕ) (hk : k ≤ DispatchMergeReadEntry.steps p + 3) :
    let t := state L eps c next heps seed bits k
    let s := rawState L eps c next heps seed bits k
    s.hidden = t.hidden ∧ s.caches.1 = t.caches.1 ∧ s.caches.2.1 = t.caches.2.1 := by
  let θ : ℚ := 23/100
  let K := DispatchMergeBudget.gain L θ eps ratioPC
  let old := DispatchMergeCommit.groups L θ ratioPC
  let new := layers L θ next
  let prompt := fun j => BosProtocol.embed (nl L).base.reader.base (BootSampleInput.prompt bits j)
  have hK := DispatchMergeBudget.gain_pos L θ eps ratioPC heps
  have init := (prefill_eq L eps K c θ next heps hK hc seed bits).trans
    (raw_prefill_hidden L eps K c θ next heps hK hc seed bits)
  have eqref := Reference.bootSamplePrefix_eq (sl L) eps K c heps old new seed prompt
    (DispatchMergeReadEntry.steps p+3) init.symm (by
      intro j hj
      obtain ⟨a,v,ha,he,hbox,hh,hpc⟩ := Reference.raw_tail_guard L eps c heps hc hn seed bits j hj
      let ref := BootSampleNetwork.withTail (sl L) eps K c heps old
      let s := Prefill.continueRun ref (Prefill.prefill ref seed prompt) j
      let z := Reference.tailInput (sl L) eps K c heps old s.caches s.hidden
      change Groups.runBlocks eps K old z = Groups.runBlocks eps K new z
      change z = a • pair v at he
      rw [he]
      exact (compiled_prefix_off L eps K θ next (ReturnSource.reg (pl L) 0).isLt heps hK v ha hbox hh hpc).symm.trans
        (RecordEmit.pass_off L eps K θ next heps hK v ha hbox hh hpc).symm) k hk
  obtain ⟨hold,h1,h2⟩ := F4ReturnInitPC.raw_prefix L eps c next heps hc hn seed bits k hk
  exact ⟨hold.symm.trans eqref.1,h1.symm.trans eqref.2.1,h2.symm.trans eqref.2.2⟩


theorem state_step {p n : ℕ} (L : Layout p) (eps c : ℚ) (next : Fin 15)
    (heps : 0 < eps) (seed : Phys p) (bits : Fin n → Bool) (k : ℕ) :
    let bs := network L eps c next heps
    let s := state L eps c next heps seed bits k
    (state L eps c next heps seed bits (k+1)).hidden = (CausalNetwork.pass (n := n+2+k) bs s.caches s.hidden).1 := by
  let bs := network L eps c next heps
  let prompt := fun j => BosProtocol.embed (nl L).base.reader.base (BootSampleInput.prompt bits j)
  have one {P H D R m : ℕ} (net : CausalNetwork.Network P H D R)
      (initial : FeedbackPrefix.State net m) (j : ℕ) :
      (Prefill.continueRun net initial (j+1)).hidden =
        (CausalNetwork.pass (n := m+j) net (Prefill.continueRun net initial j).caches
          (Prefill.continueRun net initial j).hidden).1 := rfl
  exact one bs (Prefill.prefill bs seed prompt) k

set_option maxHeartbeats 250000 in
/-- The launch uses its own prefill and old KV. The only logical correction to the original INIT output is on slot seven. -/
theorem raw_launch {p n : ℕ} (L : Layout p) (eps c : ℚ) (next : Fin 15)
    (heps : 0 < eps) (hc : -1 ≤ (c : ℝ) ∧ (c : ℝ) ≤ 1) (hn : 2 ≤ n)
    (seed : Phys p) (bits : Fin n → Bool) :
    let k := DispatchMergeReadEntry.steps p + 3
    let out := (state L eps c next heps seed bits (k+1)).hidden
    let ref := (rawState L eps c next heps seed bits (k+1)).hidden
    normalized L out = shifted L (normalized L ref) ∧
      ∃ a : ℝ, 0 < a ∧ out = a • pair (shifted L (normalized L ref)) := by
  intro k out ref
  let θ : ℚ := 23/100
  let K := DispatchMergeBudget.gain L θ eps ratioPC
  let bs := network L eps c next heps
  let s := state L eps c next heps seed bits k
  let orig := rawState L eps c next heps seed bits k
  have hK := DispatchMergeBudget.gain_pos L θ eps ratioPC heps
  obtain ⟨a,b,v,ha,hb,hpre,hv,hx,hy,href,_,_,_,_,_,_,_,hLen,_⟩ :=
    raw_first_init L eps c next heps hc hn seed bits
  have hxB : v (x L) ≤ 1-v (obsB L) := by rw [hx]; exact sub_nonneg.mpr (hv.box _).2
  have len := hLen.trans (prepared_length_compare L c hc hn)
  have hold : orig.hidden = a • pair v := hpre
  have hR : ref = b • pair (ratioTarget L next v) := href
  obtain ⟨he,h1,h2⟩ := raw_prefix L eps c next heps hc hn seed bits k le_rfl
  have hv' : s.hidden = a • pair v := he.symm.trans hold
  have hheads := (raw_ratio_entry L eps c next heps hc hn seed bits).1
  have hh : s.caches.1 1 = s.caches.1 0 ∧ s.caches.2.1 1 = s.caches.2.1 0 := by
    change orig.caches.1 = s.caches.1 at h1
    change orig.caches.2.1 = s.caches.2.1 at h2
    rw [← h1, ← h2]
    exact hheads
  obtain ⟨d,hd,hpass⟩ := WaitNetwork.reading_tail (t := n+2+k) (sl L) eps K c heps hK (layers L θ next)
    s.caches hh v hv.initialized (hv.idle 9 (by decide)) ha
  let w := ratioTarget L next v
  let z : Vec p := fun i => w i + (literal L i : ℝ)
  have hOut : out = d • pair z := by
    calc
      out = (CausalNetwork.pass (n := n+2+k) bs s.caches s.hidden).1 := state_step L eps c next heps seed bits k
      _ = (CausalNetwork.pass (n := n+2+k) bs s.caches (a • pair v)).1 :=
        congrArg (fun input => (CausalNetwork.pass (n := n+2+k) bs s.caches input).1) hv'
      _ = d • pair (Groups.run (layers L θ next) v) := hpass
      _ = d • pair z := congrArg (fun u : Vec p => d • pair u) (RecordEmit.target_first L θ next v hv hy hxB len)
  have hwh : w (h L) = 1 := ((ratioTarget_ports L next v).2.2 0).trans hv.carrier
  have hne : h L ≠ fingerprintPort L := fun eq => (by decide : ¬(0 : ℕ) = 7) (congrArg Fin.val eq)
  have hz : z (h L) = 1 := by simp only [z, literal, if_neg hne, Rat.cast_zero, add_zero, hwh]
  have hZ : normalized L out = z := funext fun i =>
    RepeatCallerHandoff.coordinate_ratio (h L) i z hd hz out hOut
  have hW : normalized L ref = w := funext fun i =>
    RepeatCallerHandoff.coordinate_ratio (h L) i w hb hwh ref hR
  rw [hW]
  exact ⟨hZ,d,hd,hOut⟩

end FirstTrial
end Coconut.F4SameRunHornerInit

namespace Coconut.F4SameRunHornerInit.FirstTrial

open ReturnSlots
open F4ReturnInitPC (ratioPC rawState)
open DivisionConsumer (h x y obsA obsB)

noncomputable def reading {p n : ℕ} (L : Layout p) (eps c : ℚ) (next : Fin 15)
    (heps : 0 < eps) (seed : Phys p) (bits : Fin n → Bool) : Phys p :=
  let θ : ℚ := 23/100
  let K := DispatchMergeBudget.gain L θ eps ratioPC
  let s := state L eps c next heps seed bits (DispatchMergeReadEntry.steps p)
  F4ReturnInitPC.Reference.tailInput (sl L) eps K c heps (layers L θ next) s.caches s.hidden

private theorem reading_eq {p n : ℕ} (L : Layout p) (eps c : ℚ) (next : Fin 15)
    (heps : 0 < eps) (hc : -1 ≤ (c : ℝ) ∧ (c : ℝ) ≤ 1) (hn : 2 ≤ n) (seed : Phys p) (bits : Fin n → Bool) :
    reading L eps c next heps seed bits = F4ReturnInitPC.rawRead L eps c next heps seed bits := by
  let θ : ℚ := 23/100
  let K := DispatchMergeBudget.gain L θ eps ratioPC
  let k := DispatchMergeReadEntry.steps p
  let r := rawState L eps c next heps seed bits k
  let s := state L eps c next heps seed bits k
  obtain ⟨he,h1,h2⟩ := raw_prefix L eps c next heps hc hn seed bits k (by omega)
  have he' : r.hidden = s.hidden := he
  have h1' : r.caches.1 = s.caches.1 := h1
  have h2' : r.caches.2.1 = s.caches.2.1 := h2
  let bos := BosRead.parameters (r := 2) (nl L).base.reader.base eps K heps
  let eos := ReaderPadding.initial (r := 2) (nl L).base eps K c heps
  change (AttentionBlock.step eos s.caches.2.1 (AttentionBlock.step bos s.caches.1 s.hidden).1).1 =
    (AttentionBlock.step eos r.caches.2.1 (AttentionBlock.step bos r.caches.1 r.hidden).1).1
  rw [he',h1',h2']

/-- Full launch-row state. The observations are the two ports of the
extended network's own read, before its RETURN, and the shift is reversible. -/
theorem raw_reached {p n : ℕ} (L : Layout p) (eps c : ℚ) (next : Fin 15)
    (heps : 0 < eps) (hc : -1 ≤ (c : ℝ) ∧ (c : ℝ) ≤ 1) (hn : 2 ≤ n) (seed : Phys p) (bits : Fin n → Bool) :
    let k := DispatchMergeReadEntry.steps p+3+1
    let s := state L eps c next heps seed bits k
    let v := normalized L s.hidden
    let read := reading L eps c next heps seed bits
    (∃ a : ℝ, 0 < a ∧ s.hidden = a • pair v) ∧ PrepareData.State (pl L) next v ∧
      v (fingerprintPort L) = BosRead.fingerprint (n+1) + (shift : ℝ) ∧
      v (x L) = 1-v (obsB L) ∧ v (y L) = 0 ∧
      v (obsA L) = normalized L read (DispatchMergeMarkers.reg L 15) ∧
      v (obsB L) = normalized L read (DispatchMergeMarkers.reg L 16) := by
  intro k s v read
  let r := rawState L eps c next heps seed bits k
  obtain ⟨a,w,ha,hr,hw,hx,hy⟩ := raw_postInit_state L eps c next heps hc hn seed bits
  have hR : r.hidden = a • pair w := hr
  have hW : normalized L r.hidden = w := funext fun i =>
    RepeatCallerHandoff.coordinate_ratio (h L) i w ha hw.carrier r.hidden hR
  obtain ⟨hvec,b,hb,hout⟩ := raw_launch L eps c next heps hc hn seed bits
  have hV : v = shifted L w := hvec.trans (congrArg (shifted L) hW)
  have hscale : s.hidden = b • pair v := by
    calc s.hidden = b • pair (shifted L (normalized L r.hidden)) := hout
         _ = b • pair v := congrArg (fun z : Vec p => b • pair z) hvec.symm
  obtain ⟨_,hU,_,_,hA,hB,_,_⟩ := raw_horner_entry L eps c next heps hc hn seed bits
  have hread : read = F4ReturnInitPC.rawRead L eps c next heps seed bits := reading_eq L eps c next heps hc hn seed bits
  have hwU : w (fingerprintPort L) = BosRead.fingerprint (n+1) := (congrFun hW _).symm.trans hU
  have hstate : PrepareData.State (pl L) next (shifted L w) := first_trial_state L next w hw hwU
  have preserve (i : Fin p) (hi : i.val ≠ 7) : v i = w i := by
    have hne : i ≠ fingerprintPort L := fun e => hi (congrArg Fin.val e)
    exact (congrFun hV i).trans (by simp only [shifted,literal,if_neg hne,Rat.cast_zero,add_zero])
  have keepA := preserve (obsA L) (by decide : 19 ≠ 7)
  have keepB := preserve (obsB L) (by decide : 20 ≠ 7)
  have hA' := keepA.trans ((congrFun hW _).symm.trans hA)
  have hB' := keepB.trans ((congrFun hW _).symm.trans hB)
  have hnslot (j : Fin 6) : (DivisionConsumer.slot L j).val ≠ 7 := by
    have high := LengthCompare.vlen_high (nl L)
    rw [NoPELayout.vlen_index] at high
    change NoPELayout.analogStart (nl L) + (10+j.val) ≠ 7
    omega
  refine ⟨⟨b,hb,hscale⟩,hV.symm ▸ hstate,?_,?_,(preserve _ (hnslot 1)).trans hy,?_,?_⟩
  · exact (congrFun hV _).trans (by simp [shifted,literal,hwU])
  · calc v (x L) = w (x L) := preserve _ (hnslot 0)
         _ = 1-w (obsB L) := hx
         _ = 1-v (obsB L) := congrArg (fun b : ℝ => 1-b) keepB.symm
  · exact hA'.trans (congrArg (fun p => normalized L p (DispatchMergeMarkers.reg L 15)) hread.symm)
  · exact hB'.trans (congrArg (fun p => normalized L p (DispatchMergeMarkers.reg L 16)) hread.symm)

end Coconut.F4SameRunHornerInit.FirstTrial

namespace Coconut.F4SameRunHornerInit.FirstTrial

open ReturnSlots
open F4ReturnInitPC (rawState ratioPC)
open DivisionConsumer (h x y obsA obsB)

/-- The physical query coordinate entering the raw second reader is zero,
and the bits computed from this capture position bound its retained B. -/
theorem raw_query_anchor {p n : ℕ} (L : Layout p) (eps c : ℚ) (next : Fin 15)
    (heps : 0 < eps) (hc : -1 ≤ (c : ℝ) ∧ (c : ℝ) ≤ 1) (hn : 2 ≤ n)
    (seed : Phys p) (bits : Fin n → Bool) :
    let K := DispatchMergeBudget.gain L (23/100) eps ratioPC
    let k := DispatchMergeReadEntry.steps p
    let atRead := state L eps c next heps seed bits k
    let input := (AttentionBlock.step
      (BosRead.parameters (r := 2) (nl L).base.reader.base eps K heps) atRead.caches.1 atRead.hidden).1
    let out := (state L eps c next heps seed bits (k+3+1)).hidden
    input (EosRead.pos (nl L).base.reader 8) = 0 ∧
      (2 : ℝ)^(-(CaptureAnchorPrecision.anchorBits p (DispatchMergeAnchor.prefixLength p n) : ℤ)) ≤
        normalized L out (obsB L) := by
  intro K k atRead input out
  obtain ⟨h0,h1,_⟩ := raw_prefix L eps c next heps hc hn seed bits k (by omega)
  obtain ⟨r0,r1,_⟩ := F4ReturnInitPC.raw_prefix L eps c next heps hc hn seed bits k (by omega)
  let orig := DispatchMergeReadEntry.terminal L eps K c ratioPC heps seed bits
  have hh : orig.hidden = atRead.hidden := r0.trans h0
  have hk : orig.caches.1 = atRead.caches.1 := r1.trans h1
  constructor
  · change (AttentionBlock.step _ atRead.caches.1 atRead.hidden).1 _ = 0
    rw [← hh, ← hk]
    exact DispatchMergeQuery.raw_query_zero L eps c ratioPC heps hc hn seed bits
  · let ref := (rawState L eps c next heps seed bits (k+3+1)).hidden
    have hEq : normalized L out = shifted L (normalized L ref) :=
      (raw_launch L eps c next heps hc hn seed bits).1
    have hsame : normalized L out (obsB L) = normalized L ref (obsB L) := by
      rw [hEq]
      have hn7 : obsB L ≠ fingerprintPort L := fun eq => (by decide : ¬(20 : ℕ) = 7) (congrArg Fin.val eq)
      simp [shifted, literal, hn7]
    obtain ⟨_,_,_,_,_,hB,_,_⟩ := raw_horner_entry L eps c next heps hc hn seed bits
    change normalized L ref (obsB L) = normalized L (F4ReturnInitPC.rawRead L eps c next heps seed bits)
      (DispatchMergeMarkers.reg L 16) at hB
    rw [hsame,hB, normalized, F4ReturnInitPC.raw_read_eq L eps c next heps hc hn seed bits]
    exact CaptureAnchorPrecision.dyadic_le_capture (ReturnSource.reg (pl L) 0).isLt
      (by unfold DispatchMergeAnchor.prefixLength; omega) le_rfl
      (DispatchMergeAnchor.paper_lower L eps c ratioPC heps hc hn seed bits)

/-- A step in this program retains every old layer/head KV entry. -/
theorem raw_old_kv {p n : ℕ} (L : Layout p) (eps c : ℚ) (next : Fin 15)
    (heps : 0 < eps) (seed : Phys p) (bits : Fin n → Bool) (k : ℕ)
    (layer : Fin (network L eps c next heps).length) (head : Fin 2) (i : Fin (n+2+k)) :
    let bs := network L eps c next heps
    CausalNetwork.cacheAt bs (state L eps c next heps seed bits (k+1)).caches layer head i.castSucc =
      CausalNetwork.cacheAt bs (state L eps c next heps seed bits k).caches layer head i := by
  let bs := network L eps c next heps
  let prompt := fun j => BosProtocol.embed (nl L).base.reader.base (BootSampleInput.prompt bits j)
  have step {P H D R m : ℕ} (net : CausalNetwork.Network P H D R) (initial : FeedbackPrefix.State net m)
      (j : ℕ) (l : Fin net.length) (a : Fin H) (z : Fin (m+j)) :
      CausalNetwork.cacheAt net (Prefill.continueRun net initial (j+1)).caches l a z.castSucc =
        CausalNetwork.cacheAt net (Prefill.continueRun net initial j).caches l a z :=
    CausalNetwork.pass_old net _ _ l a z
  exact step bs (Prefill.prefill bs seed prompt) k layer head i

end Coconut.F4SameRunHornerInit.FirstTrial

namespace Coconut.F4SameRunHornerInit
open ReturnSlots
open F4ReturnInitPC (ratioPC pc mergePrefix initGuard guardBudget)
open DivisionConsumer (h x y obsA obsB)
set_option maxHeartbeats 600000

/-- The unchanged merged table executes the original sample circuit at
both its comparison and branch PCs for an arbitrary legal caller state. -/
theorem sample_rows {p : ℕ} (L : Layout p) (θ : ℚ) (q : Fin 15) (v : Vec p)
    (hv : PrepareData.State (pl L) q v) (hq : q = 1 ∨ q = 8) :
    Groups.run (DispatchMergeCommit.groups L θ ratioPC) v = SampleCommit.step (sl L) θ v := by
  have hR := SeedCompile.state_ready_zero L.base v q hv (by rcases hq with rfl|rfl <;> decide)
  have hOff (j : Fin 15) (hj : j ≠ q) : v (PrepareSlots.pc (pl L) j) = 0 := by
    rw [PrepareData.control_pc (pl L) v q hv.control, if_neg hj]
  have hQ := PrepareInput.quiet_control (pl L) v q hv.control (fun k => by
    rcases hq with rfl|rfl
    · exact (PrepareCompile.phase_not_old k).2.1
    · exact (PrepareCompile.phase_not_old k).2.2)
  have hBoot := hOff 0 (by rcases hq with rfl|rfl <;> decide)
  rw [PrepareCompile.pc_boot] at hBoot
  rw [DispatchMergeCompatible.state L θ ratioPC q v hv (by rcases hq with rfl|rfl <;> decide),
    ReturnCompatible.state_off L θ v q hv (by rcases hq with rfl|rfl <;> decide),
    SeedCompile.compatible L.base θ v hv.idle hv.box hv.carrier hR
      (hOff 13 (by rcases hq with rfl|rfl <;> decide)) (hOff 14 (by rcases hq with rfl|rfl <;> decide)),
    PrepareCompile.compiled_old (pl L) θ v hv.idle hv.box hv.carrier hR hQ,
    BootSampleCommit.step_sample (sl L) θ v hBoot]

/-- The physical feedback theorem needs only the matrix-level off law
of the replacement INIT group; the old table's behavior is derived. -/
theorem continue_compare {p t : ℕ} (L : Layout p) (eps K c θ : ℚ) (next : Fin 15)
    (heps : 0 < eps) (hK : 0 < K) (g : Groups.Group p 2)
    (hoff : ∀ v : Vec p, WaitClock.Box v → v (h L) = 1 → v (pc L ratioPC) = 0 →
      Groups.run (mergePrefix L θ ++ [g]) v = Groups.run (F4ReturnInitPC.groups L θ (guardBudget L θ) next) v)
    (s : FeedbackPrefix.State (BootSampleNetwork.withTail (sl L) eps K c heps (mergePrefix L θ ++ [g])) t)
    (hh : s.caches.1 1 = s.caches.1 0 ∧ s.caches.2.1 1 = s.caches.2.1 0)
    (v : Vec p) (q : Fin 15) (hv : PrepareData.State (pl L) q v) (hq : q = 1 ∨ q = 8)
    {a : ℝ} (ha : 0 < a) (hs : s.hidden = a • pair v) :
    ∃ b : ℝ, 0 < b ∧ (Prefill.continueRun
        (BootSampleNetwork.withTail (sl L) eps K c heps (mergePrefix L θ ++ [g])) s 1).hidden =
      b • pair (SampleCommit.step (sl L) θ v) := by
  let gs := mergePrefix L θ ++ [g]
  have hp : v (pc L ratioPC) = 0 := by
    rw [PrepareData.control_pc (pl L) v _ hv.control]
    exact if_neg (by rcases hq with rfl|rfl <;> decide)
  have hp' := (F4ReturnInitPC.prefix_pc L θ v ratioPC).trans hp
  obtain ⟨bx,by'⟩ := F4ReturnInitPC.prefix_guard_bounds L θ v hv.box hv.carrier
  have law : Groups.run gs v = Groups.run (DispatchMergeCommit.groups L θ ratioPC) v := by
    refine (hoff v hv.box hv.carrier hp).trans ?_
    change Groups.run (mergePrefix L θ ++ [_]) v = Groups.run (mergePrefix L θ ++ [_]) v
    rw [Groups.run_append,Groups.run_append]
    exact F4ReturnInitPC.init_guard_off L (guardBudget L θ) next _ hp' bx by'
  obtain ⟨b,hb,hpass⟩ := WaitNetwork.reading_tail (sl L) eps K c heps hK gs s.caches hh v
    hv.initialized (hv.idle 9 (by decide)) ha
  rw [law,sample_rows L θ q v hv hq] at hpass
  refine ⟨b,hb,?_⟩
  rw [SampleFeedback.continue_hidden]
  change (CausalNetwork.pass _ s.caches s.hidden).1 = _
  rw [hs]
  exact hpass

private theorem small_control {p : ℕ} (L : Layout p) (q : Fin 4) (v : Vec p)
    (hv : PrepareData.Control (pl L) v (PrepareSample.oldPC q)) : SampleFlow.Control (sl L) v q := by
  intro j
  rw [← PrepareSample.old_pc (pl L) j, PrepareData.control_pc _ _ _ hv]
  fin_cases j <;> fin_cases q <;> rfl

private theorem sampleCtrlFrame {p : ℕ} (L : Layout p) (θ : ℚ) (q r : Fin 4) (v : Vec p)
    (hv : PrepareData.Control (pl L) v (PrepareSample.oldPC q))
    (hc : SampleFlow.Control (sl L) (SampleCommit.step (sl L) θ v) r) :
    PrepareData.Control (pl L) (SampleCommit.step (sl L) θ v) (PrepareSample.oldPC r) := by
  intro i hi
  rw [PrepareSample.old_pc]
  by_cases hpc : ∃ j : Fin 4, i = SampleSlots.pc (sl L) j
  · obtain ⟨j,rfl⟩ := hpc
    simpa using hc j
  have hn (j : Fin 4) : i ≠ SampleSlots.pc (sl L) j := fun he => hpc ⟨j,he⟩
  have hlo : 17 ≤ i.val := by have h := (Initialization.boot_large (nl L).base).trans hi.1; omega
  have hhi : i.val < NoPELayout.digitalStart (nl L) := hi.2
  have ha : NoPELayout.digitalStart (nl L) ≤ NoPELayout.analogStart (nl L) := by
    unfold NoPELayout.analogStart NoPELayout.shadowStart; omega
  have hvv : i ≠ SampleSlots.value (sl L) := by
    intro he
    have E := congrArg Fin.val he
    change i.val = NoPELayout.analogStart (nl L) + 0 at E
    omega
  have hbb : i ≠ SampleSlots.bit (sl L) := by
    intro he
    have E := congrArg Fin.val he
    change i.val = NoPELayout.analogStart (nl L) + 24 at E
    omega
  have hw : i.val < width L := by change i.val < NoPELayout.analogStart (nl L) + _; omega
  rw [SampleProtected.step_other (sl L) θ v i hlo hw hn hvv hbb,hv i hi,
    PrepareSample.old_pc,if_neg (hn q),if_neg (hn r)]

/-- The comparison writes both the signed result and the sampled bit on
the LENGTH pass, and installs the whole legal state at PC8. -/
theorem trial_comparison {p n : ℕ} (L : Layout p) (v : Vec p) (θ : ℚ) (τ : ℝ)
    (hv : PrepareData.State (pl L) 1 v)
    (hu : v (SampleSlots.reg (sl L) 7) = BosRead.fingerprint (n+1) + ((θ : ℝ)-τ))
    (hm : SignedAmplify.amplify 10 (BosRead.fingerprint (n+1)-τ) = if n=2 then 1 else -1) :
    let w := SampleCommit.step (sl L) θ v
    PrepareData.State (pl L) 8 w ∧ w (NoPELayout.vlen (nl L)) = (if n=2 then 1 else -1) ∧
      w (SampleSlots.bit (sl L)) = (if n=2 then 1 else 0) := by
  intro w
  have h0 := small_control L 0 v hv.control
  have pc1 := SampleFlow.entry_control (sl L) θ v h0 hv.bit
  have he := SampleFlow.entry_value (sl L) θ v h0
  rw [hu,show BosRead.fingerprint (n+1)+((θ:ℝ)-τ)-θ = BosRead.fingerprint (n+1)-τ by ring,hm] at he
  have hx : w (SampleSlots.value (sl L)) = (if n=2 then 1 else -1) := he.1
  have hb : w (SampleSlots.bit (sl L)) = (if n=2 then 1 else 0) := by
    rcases he with ⟨_,he⟩
    change w _ = _ at he
    by_cases hn : n=2 <;> simpa [hn] using he
  have xb : -1 ≤ w (SampleSlots.value (sl L)) ∧ w (SampleSlots.value (sl L)) ≤ 1 := by
    rw [hx]; split_ifs <;> norm_num
  have bb : 0 ≤ w (SampleSlots.bit (sl L)) ∧ w (SampleSlots.bit (sl L)) ≤ 1 := by
    rw [hb]; split_ifs <;> norm_num
  have hw : PrepareData.State (pl L) 8 w :=
    ⟨PrepareSample.step_box (sl L) θ v hv.box hv.idle 1 pc1 xb bb,
      SampleFlow.step_ready (sl L) θ v hv.idle hv.initialized,
      (SampleFlow.step_reg (sl L) θ v hv.idle 0).trans hv.carrier, SampleFlow.step_idle (sl L) θ v hv.idle,
      PrepareSample.step_clean (sl L) θ v,sampleCtrlFrame L θ 0 1 v hv.control pc1,bb⟩
  exact ⟨hw,hx,hb⟩

/-- Both sample passes preserve every low public field, including A/B,
and all six division data ports, including x and y. -/
theorem sample_data_frame {p : ℕ} (L : Layout p) (θ : ℚ) (v : Vec p)
    (hi : SampleCommit.Idle (sl L) v) :
    let w := SampleCommit.step (sl L) θ v
    (∀ j : Fin 24, w (ReturnSource.reg (pl L) j) = v (ReturnSource.reg (pl L) j)) ∧
    (∀ j : Fin 6, w (DivisionConsumer.slot L j) = v (DivisionConsumer.slot L j)) := by
  intro w
  have ha : 35 ≤ NoPELayout.analogStart (nl L) := LengthCompare.vlen_high (nl L)
  constructor
  · intro j
    by_cases hj : j.val < 17
    · exact SampleFlow.step_reg (sl L) θ v hi ⟨j.val,hj⟩
    apply SampleProtected.step_other (sl L) θ v
    · exact Nat.le_of_not_lt hj
    · exact ReturnSource.reg_before (pl L) j
    · intro q hq
      have e := congrArg Fin.val hq
      have h := SampleSlots.pc_high (sl L) q
      change j.val = _ at e
      have := j.isLt
      omega
    · intro he
      have e := congrArg Fin.val he
      change j.val = NoPELayout.analogStart (nl L) at e
      have := j.isLt
      omega
    · intro he
      have e := congrArg Fin.val he
      change j.val = NoPELayout.analogStart (nl L) + 24 at e
      have := j.isLt
      omega
  · intro j
    let a : Fin (nl L).analogCount := ⟨10+j.val, by have := (nl L).analog_ge; have := j.isLt; omega⟩
    have hr := NoPELayout.analog_range (nl L) a
    change _ ∧ (DivisionConsumer.slot L j).val < _ at hr
    apply SampleProtected.step_other (sl L) θ v
    · change 17 ≤ NoPELayout.analogStart (nl L) + (10+j.val)
      omega
    · exact hr.2
    · intro q he
      have hq := SampleSlots.pc_low (sl L) q
      have e := congrArg Fin.val he
      change NoPELayout.analogStart (nl L) + (10+j.val) = _ at e
      change _ < NoPELayout.digitalStart (nl L) at hq
      unfold NoPELayout.analogStart NoPELayout.shadowStart at e
      omega
    · intro he
      have e := congrArg Fin.val he
      change NoPELayout.analogStart (nl L) + (10+j.val) = NoPELayout.analogStart (nl L) + 0 at e
      omega
    · intro he
      have e := congrArg Fin.val he
      change NoPELayout.analogStart (nl L) + (10+j.val) = NoPELayout.analogStart (nl L) + 24 at e
      have := j.isLt
      omega

/-- The following SAMPLE uses the bit already resident on the preceding
row. The yes successor is PC10 and the no successor is PC9. -/
theorem trial_sample {p : ℕ} (L : Layout p) (θ : ℚ) (v : Vec p) (b : Bool)
    (hv : PrepareData.State (pl L) 8 v)
    (hb : v (SampleSlots.bit (sl L)) = SampleFlow.boolReal b) :
    let w := SampleCommit.step (sl L) θ v
    PrepareData.State (pl L) (if b then 10 else 9) w ∧
    w (SampleSlots.value (sl L)) = v (SampleSlots.value (sl L)) ∧
    w (SampleSlots.bit (sl L)) = v (SampleSlots.bit (sl L)) := by
  intro w
  have h1 := small_control L 1 v hv.control
  have pcB := SampleFlow.sample_control (sl L) θ v b h1 hb
  have hz : v (SampleSlots.pc (sl L) 0) = 0 := by simpa using h1 0
  obtain ⟨hx, hbit⟩ := SampleFlow.nonentry_values (sl L) θ v hz (hv.box _) hv.bit
  change w _ = _ at hx hbit
  have xb : -1 ≤ w (SampleSlots.value (sl L)) ∧ w (SampleSlots.value (sl L)) ≤ 1 := by rw [hx]; exact hv.box _
  have bb : 0 ≤ w (SampleSlots.bit (sl L)) ∧ w (SampleSlots.bit (sl L)) ≤ 1 := by rw [hbit]; exact hv.bit
  have hw : PrepareData.State (pl L) (PrepareSample.oldPC (SampleFlow.target b)) w :=
    ⟨PrepareSample.step_box (sl L) θ v hv.box hv.idle _ pcB xb bb,
      SampleFlow.step_ready (sl L) θ v hv.idle hv.initialized,
      (SampleFlow.step_reg (sl L) θ v hv.idle 0).trans hv.carrier, SampleFlow.step_idle (sl L) θ v hv.idle,
      PrepareSample.step_clean (sl L) θ v,sampleCtrlFrame L θ 1 _ v hv.control pcB,bb⟩
  refine ⟨?_,hx,hbit⟩
  cases b <;> exact hw

end Coconut.F4SameRunHornerInit

namespace Coconut.F4SameRunHornerInit.FirstTrial

open ReturnSlots C7RecoveredLengthRecords
open F4ReturnInitPC (ratioPC)
open DivisionConsumer (h x y obsA obsB)

private theorem sample_pass {p n : ℕ} (L : Layout p) (eps c : ℚ) (heps : 0 < eps)
    (seed : Phys p) (bits : Fin n → Bool) (k : ℕ) (v : Vec p) {a : ℝ} (ha : 0 < a)
    (hs : (state L eps c 1 heps seed bits k).hidden = a • pair v)
    (q : Fin 15) (hq : q = 1 ∨ q = 8) (hv : PrepareData.State (pl L) q v) :
    ∃ b : ℝ, 0 < b ∧ (state L eps c 1 heps seed bits (k+1)).hidden =
      b • pair (SampleCommit.step (sl L) (23/100) v) := by
  let bs := network L eps c 1 heps
  let s := state L eps c 1 heps seed bits k
  let θ : ℚ := 23/100
  let K := DispatchMergeBudget.gain L θ eps ratioPC
  let g := RecordEmit.commit L θ 1
  have hh : s.caches.1 1 = s.caches.1 0 ∧ s.caches.2.1 1 = s.caches.2.1 0 := by
    dsimp only [s,state]
    rw [Prefill.continue_caches]
    exact ⟨rfl,rfl⟩
  obtain ⟨b,hb,he⟩ := @continue_compare p (n+2+k) L eps K c θ 1 heps (DispatchMergeBudget.gain_pos L θ eps ratioPC heps)
    g (RecordEmit.run_off L θ 1) s hh v q hv hq a ha hs
  have compose {P H D R m : ℕ} (bnet : CausalNetwork.Network P H D R) (initial : FeedbackPrefix.State bnet m) (j : ℕ) :
      (Prefill.continueRun bnet initial (j+1)).hidden =
      (Prefill.continueRun bnet (Prefill.continueRun bnet initial j) 1).hidden :=
    (FeedbackComposition.observe_eq bnet (fun _ st => st.hidden) (Nat.add_assoc _ _ _) _ _
      (FeedbackComposition.continue_add bnet initial j 1)).symm
  exact ⟨b,hb,(compose bs (Prefill.prefill bs seed (fun j => BosProtocol.embed (nl L).base.reader.base
    (BootSampleInput.prompt bits j))) k).trans he⟩

/-- Two more feedback rows of the same raw network execute LENGTH and SAMPLE.
The positive branch certifies that the content has length two. -/
theorem raw_first_decision {p n : ℕ} (L : Layout p) (eps c : ℚ) (heps : 0 < eps)
    (hc : -1 ≤ (c : ℝ) ∧ (c : ℝ) ≤ 1) (hn : 2 ≤ n) (seed : Phys p) (bits : Fin n → Bool) :
    let k := DispatchMergeReadEntry.steps p+3+1
    let launch := (state L eps c 1 heps seed bits k).hidden
    let compared := (state L eps c 1 heps seed bits (k+1)).hidden
    let branched := (state L eps c 1 heps seed bits (k+1+1)).hidden
    let v := normalized L launch
    let w := normalized L compared
    let z := normalized L branched
    (∃ b : ℝ, 0 < b ∧ compared = b • pair w) ∧ PrepareData.State (pl L) 8 w ∧
      (∃ d : ℝ, 0 < d ∧ branched = d • pair z) ∧ PrepareData.State (pl L) (if n=2 then 10 else 9) z ∧
      w (NoPELayout.vlen (nl L)) = (if n=2 then 1 else -1) ∧
      w (SampleSlots.bit (sl L)) = (if n=2 then 1 else 0) ∧
      z (NoPELayout.vlen (nl L)) = w (NoPELayout.vlen (nl L)) ∧
      z (SampleSlots.bit (sl L)) = w (SampleSlots.bit (sl L)) ∧
      (∀ j : Fin 24, z (ReturnSource.reg (pl L) j) = v (ReturnSource.reg (pl L) j)) ∧
      (∀ j : Fin 6, z (DivisionConsumer.slot L j) = v (DivisionConsumer.slot L j)) := by
  intro k launch compared branched v w z
  let θ : ℚ := 23/100
  let τ := (Dyadic.thetaHat (trialBits 4) 4 : ℝ)
  obtain ⟨⟨a,ha,hl⟩,hv,hU,_,_,_,_⟩ := raw_reached L eps c 1 heps hc hn seed bits
  change launch = a • pair v at hl
  change PrepareData.State (pl L) 1 v at hv
  have hshift : (shift : ℝ) = (θ : ℝ) - τ := by rw [shift, Rat.cast_sub]
  have hu : v (SampleSlots.reg (sl L) 7) = BosRead.fingerprint (n+1) + ((θ : ℝ)-τ) := by
    change v (fingerprintPort L) = BosRead.fingerprint (n+1) + (shift : ℝ) at hU
    rwa [hshift] at hU
  have hm := first_trial_amplify hn
  change SignedAmplify.amplify 10 (BosRead.fingerprint (n+1) + (shift : ℝ) - (θ : ℝ)) = _ at hm
  rw [hshift,show BosRead.fingerprint (n+1) + ((θ:ℝ)-τ) - θ = BosRead.fingerprint (n+1)-τ by ring] at hm
  let step := SampleCommit.step (sl L) θ
  have H := trial_comparison L v θ τ hv hu hm
  obtain ⟨b,hb,hcomp⟩ := sample_pass L eps c heps seed bits k v ha hl 1 (Or.inl rfl) hv
  have hc' : compared = b • pair (step v) := hcomp
  have hw : w = step v := funext fun i =>
    RepeatCallerHandoff.coordinate_ratio (h L) i _ hb H.1.carrier compared hc'
  have hbit : (step v) (SampleSlots.bit (sl L)) = SampleFlow.boolReal (decide (n=2)) := by
    rw [show (step v) (SampleSlots.bit (sl L)) = _ from H.2.2]
    by_cases eq : n=2 <;> simp [eq,SampleFlow.boolReal]
  have J := trial_sample L θ (step v) (decide (n=2)) H.1 hbit
  obtain ⟨d,hd,hbranch⟩ := sample_pass L eps c heps seed bits (k+1) (step v) hb hc' 8 (Or.inr rfl) H.1
  have hz' : branched = d • pair (step (step v)) := hbranch
  have hz : z = step (step v) := funext fun i =>
    RepeatCallerHandoff.coordinate_ratio (h L) i _ hd J.1.carrier branched hz'
  rw [hw,hz]
  have F := sample_data_frame L θ v hv.idle
  have G := sample_data_frame L θ (step v) H.1.idle
  exact ⟨⟨b,hb,hc'⟩,H.1,⟨d,hd,hz'⟩,by simpa only [decide_eq_true_eq] using J.1,
    H.2.1,H.2.2,J.2.1,J.2.2,fun j => (G.1 j).trans (F.1 j),fun j => (G.2 j).trans (F.2 j)⟩

end Coconut.F4SameRunHornerInit.FirstTrial

namespace Coconut.F4SameRunHornerInit.FirstTrial
open ReturnSlots F4ReturnInitPC
open DivisionConsumer (h x y obsB)

set_option maxHeartbeats 240000

private def Outputs {p m : ℕ} (L : Layout p) (next : Fin 15)
    {d r : ℕ} (net : CausalNetwork.Network p 2 d r) (s : FeedbackPrefix.State net m)
    (v : Vec p) (out : FeedbackPrefix.State net (m+1)) : Prop :=
  let z := normalized L out.hidden
  (∃ b : ℝ, 0 < b ∧ out.hidden = b • pair z) ∧ 0 < out.hidden (.inl (h L)) ∧
    (∀ j : Fin 6, z (RecordEmit.sixPort L j) = Stack.encode (RecordEmit.word (RecordEmit.leafValue p j))) ∧
    (∀ i : Fin p, (∀ j, i ≠ RecordEmit.sixPort L j) → z i = shifted L (ratioTarget L next v) i) ∧
    (∀ layer head (j : Fin m), CausalNetwork.cacheAt (n := m+1) net out.caches layer head j.castSucc =
      CausalNetwork.cacheAt (n := m) net s.caches layer head j)

private theorem post_on {p t : ℕ} (L : Layout p) (eps K c θ : ℚ) (next : Fin 15)
    (heps : 0 < eps) (hK : 0 < K)
    (s : FeedbackPrefix.State (BootSampleNetwork.withTail (sl L) eps K c heps (RecordEmit.layers L θ next)) t)
    (hh : s.caches.1 1 = s.caches.1 0 ∧ s.caches.2.1 1 = s.caches.2.1 0)
    (v : Vec p) (hv : PrepareData.State (pl L) ratioPC v)
    {a : ℝ} (ha : 0 < a) (hs : s.hidden = a • pair v)
    (hx : v (x L) = 1 - v (obsB L)) (hy : v (y L)=0) (hlen : v (NoPELayout.vlen (nl L)) = 1) :
    let bs := BootSampleNetwork.withTail (sl L) eps K c heps (RecordEmit.layers L θ next)
    Outputs L next bs s v (Prefill.continueRun bs s 1) :=
  RecordEmit.emit_pass L eps K c θ next heps hK s hh v hv ha hs hx hy hlen

private theorem transport {p t d r : ℕ} (L : Layout p) (next : Fin 15) (bs : CausalNetwork.Network p 2 d r)
    (s : FeedbackPrefix.State bs t) (v : Vec p) (u w : FeedbackPrefix.State bs (t+1))
    (ho : u = w) (hu : Outputs L next bs s v u) : Outputs L next bs s v w := ho ▸ hu

/-- For each two-bit prompt the successful first threshold comparison takes
the same compiled network through its record-writing row. The six normalized
work ports and every older layer/head cache entry refer to this one run. -/
theorem raw_two_records {p : ℕ} (L : Layout p) (eps c : ℚ) (heps : 0 < eps)
    (hc : -1 ≤ (c : ℝ) ∧ (c : ℝ) ≤ 1) (seed : Phys p) (bits : Fin 2 → Bool) :
    let bs := network L eps c 1 heps
    let k := DispatchMergeReadEntry.steps p+3+1+1+1
    let s := state L eps c 1 heps seed bits k
    let out := state L eps c 1 heps seed bits (k+1)
    let v := normalized L s.hidden
    let z := normalized L out.hidden
    (∃ b : ℝ, 0 < b ∧ out.hidden = b • pair z) ∧ 0 < out.hidden (.inl (h L)) ∧
      (∀ j : Fin 6, z (RecordEmit.sixPort L j) = Stack.encode (RecordEmit.word (RecordEmit.leafValue p j))) ∧
      (∀ i : Fin p, (∀ j, i ≠ RecordEmit.sixPort L j) → z i = shifted L (ratioTarget L 1 v) i) ∧
      (∀ layer head (j : Fin (2+2+k)), CausalNetwork.cacheAt bs out.caches layer head j.castSucc =
        CausalNetwork.cacheAt bs s.caches layer head j) := by
  intro bs k s out v z
  let θ : ℚ := 23/100
  let K := DispatchMergeBudget.gain L θ eps ratioPC
  let launch := normalized L (state L eps c 1 heps seed bits (DispatchMergeReadEntry.steps p+3+1)).hidden
  obtain ⟨_,_,⟨a,ha,hs⟩,hv,hcmp,_,hback,_,hreg,hslot⟩ := raw_first_decision L eps c heps hc (by decide : 2 ≤ 2) seed bits
  obtain ⟨_,_,_,hx,hy,_,_⟩ := raw_reached L eps c 1 heps hc (by decide : 2 ≤ 2) seed bits
  have hB : v (obsB L) = launch (obsB L) := hreg 20
  have hX : v (x L) = 1-v (obsB L) :=
    (hslot 0).trans (hx.trans (congrArg (fun b : ℝ => 1-b) hB.symm))
  have hY : v (y L) = 0 := (hslot 1).trans hy
  have hLen : v (NoPELayout.vlen (nl L)) = 1 := hback.trans (by simpa only [if_pos rfl,if_true] using! hcmp)
  have hs' : s.hidden = a • pair v := hs
  have hv' : PrepareData.State (pl L) ratioPC v := hv
  have hh : s.caches.1 1 = s.caches.1 0 ∧ s.caches.2.1 1 = s.caches.2.1 0 := by
    dsimp only [s,state]
    rw [Prefill.continue_caches]
    exact ⟨rfl,rfl⟩
  have result := post_on (t := 2+2+k) L eps K c θ 1 heps
    (DispatchMergeBudget.gain_pos L θ eps ratioPC heps) s hh v hv' ha hs' hX hY hLen
  have compose {P H D R m : ℕ} (net : CausalNetwork.Network P H D R)
      (init : FeedbackPrefix.State net m) (j : ℕ) :
      Prefill.continueRun net (Prefill.continueRun net init j) 1 =
      Prefill.continueRun net init (j+1) := rfl
  have ho : Prefill.continueRun bs s 1 = out :=
    compose bs (Prefill.prefill bs seed (fun j => BosProtocol.embed (nl L).base.reader.base
      (BootSampleInput.prompt bits j))) k
  have conclusion := transport (t := 2+2+k) L 1 bs s v (Prefill.continueRun bs s 1) out ho result
  exact conclusion

end Coconut.F4SameRunHornerInit.FirstTrial

namespace Coconut.F4SameRunHornerInit.FirstTrial
open ReturnSlots

/-- The terminal record-writing row has live RETURN work. The next caller
must read these words before using an interface that requires all work zero. -/
theorem raw_two_live_work {p : ℕ} (L : Layout p) (eps c : ℚ) (heps : 0 < eps)
    (hc : -1 ≤ (c : ℝ) ∧ (c : ℝ) ≤ 1) (seed : Phys p) (bits : Fin 2 → Bool) :
    let k := DispatchMergeReadEntry.steps p+3+1+1+1+1
    let z := normalized L (state L eps c 1 heps seed bits k).hidden
    ∀ q : Fin 15, ¬ PrepareData.State (pl L) q z := by
  intro k z q hv
  have he := (raw_two_records L eps c heps hc seed bits).2.2.1 0
  have hz : z (RecordEmit.sixPort L 0) = 0 := hv.clean _ (RecordEmit.sixPort_after L 0)
  have code : Stack.encode (RecordEmit.word (RecordEmit.leafValue p 0)) = Stack.encode ([] : List (Fin 4)) := he.symm.trans hz
  have empty := Stack.encode_injective code
  change _ :: _ = [] at empty
  contradiction

end Coconut.F4SameRunHornerInit.FirstTrial

namespace Coconut.F4SameRunHornerInit
open F4ReciprocalBitStream

/-- The three positive signed tapes read by the divider are stored at leaf
ports 1, 2 and 3 (content length, anchor budget, iteration parameter). -/
def StoresDividerInputs (ports : Fin 6 → ℝ) (r : Records) : Prop :=
  ports 1 = Stack.encode r.length ∧
    ports 2 = Stack.encode r.anchor ∧ ports 3 = Stack.encode r.iteration

private theorem dividerInputs_unique {ports : Fin 6 → ℝ} {r s : Records}
    (hr : StoresDividerInputs ports r) (hs : StoresDividerInputs ports s) : r = s := by
  have hn := Stack.encode_injective (hr.1.symm.trans hs.1)
  have hb := Stack.encode_injective (hr.2.1.symm.trans hs.2.1)
  have ht := Stack.encode_injective (hr.2.2.symm.trans hs.2.2)
  cases r
  cases s
  congr

/-- The digital run consumes the unique three tapes encoded by the hidden
coordinates. Its output precision and quotient length match the two other
physical records. The reference fold uses the digits of this very run. -/
def LeafDividerResult (ports : Fin 6 → ℝ) (A : ℝ) : Prop :=
  ∃ (r : Records) (s : Stream), StoresDividerInputs ports r ∧
    (∀ other, StoresDividerInputs ports other → other = r) ∧
    run r = some (.reciprocal s) ∧
    ports 4 = Stack.encode (RecordEmit.word s.precision) ∧
    ports 5 = Stack.encode (RecordEmit.word s.budget) ∧
    s.unread = ⟨[], [], []⟩ ∧ s.bits.length = s.budget ∧
    valueLE s.bits = 2^s.budget/2 ∧ valueLE s.remainder = 2^s.budget%2 ∧
    (∀ j < s.budget, pop (popPrefix j s.bits).2 =
      some ((2^s.budget/2 : ℕ).testBit j, s.bits.drop (j+1))) ∧
    (∀ j, pop (popPrefix j s.bits).2 = none ↔ s.budget ≤ j) ∧
    popPrefix s.budget s.bits = (s.bits, []) ∧
    F4EncodedPopGate.reference A s.bits 0 =
      A * ((2^s.budget/2 : ℕ) : ℝ) / ((2^s.budget : ℕ) : ℝ) ∧
    F4EncodedPopGate.reference A s.bits 0 = A/2

theorem leaf_divider_two (ports : Fin 6 → ℝ) (A : ℝ) (b t : ℕ)
    (hn : ports 1 = Stack.encode (RecordEmit.word 2))
    (hb : ports 2 = Stack.encode (RecordEmit.word b))
    (ht : ports 3 = Stack.encode (RecordEmit.word t))
    (hP : ports 4 = Stack.encode (RecordEmit.word (precision b t)))
    (hu : ports 5 = Stack.encode (RecordEmit.word (digitBudget 2 b t))) :
    LeafDividerResult ports A := by
  let w := C7RecoveredLengthRecords.payload
  let tail : Records := ⟨[], [], []⟩
  let r := framedRecords (w 2) (w b) (w t) tail
  have htwo : 1 < valueLE (w 2).reverse := by simp [w]
  obtain ⟨s,hs,hpr,hub,hlen,_,hq,hm,_,htail⟩ := run_framed (w 2) (w b) (w t) tail htwo
  obtain ⟨s',hs',hpops,hstop,hend⟩ := run_pop_trace (w 2) (w b) (w t) tail htwo
  rw [hs] at hs'
  have heq : s' = s := by injection hs' with he; injection he with e; exact e.symm
  subst s'
  simp only [w,C7RecoveredLengthRecords.payload_value] at hpr hub hlen hq hm hpops hstop hend
  rw [← hub] at hlen hq hm hpops hstop hend
  have hrec : StoresDividerInputs ports r := by
    simpa only [StoresDividerInputs,r,framedRecords,tail,w,List.append_nil,RecordEmit.word] using
      And.intro hn (And.intro hb ht)
  have href : F4EncodedPopGate.reference A s.bits 0 =
      A * ((2^s.budget/2 : ℕ) : ℝ) / ((2^s.budget : ℕ) : ℝ) := by
    have he := F4EncodedPopGate.amount_consume A s.bits ⟨0,1,0⟩ (by decide)
    rw [F4HornerReplay.consume_spec] at he
    simpa [F4EncodedPopGate.amount,hlen,hq] using he.symm
  have hpos : 0 < s.budget := by rw [hub]; unfold digitBudget; omega
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
  refine ⟨r,s,hrec,fun _ h => dividerInputs_unique h hrec,hs,hpr ▸ hP,hub ▸ hu,htail,
    hlen,hq,hm,hpops,hstop,hend,href,?_⟩
  rw [href,hk,pow_succ,Nat.mul_div_cancel _ (by decide : 0 < 2)]
  push_cast
  field_simp

namespace FirstTrial
open ReturnSlots F4ReturnInitPC
open DivisionConsumer (obsA)

/-- On the two-symbol branch, the unique digital input comes from the emitted
coordinates of the raw feedback state. The numerator is the earlier capture
of the same run. -/
theorem raw_two_divider {p : ℕ} (L : Layout p) (eps c : ℚ) (heps : 0 < eps)
    (hc : -1 ≤ (c : ℝ) ∧ (c : ℝ) ≤ 1) (seed : Phys p) (bits : Fin 2 → Bool) :
    let k := DispatchMergeReadEntry.steps p+3+1+1+1
    let z := normalized L (state L eps c 1 heps seed bits (k+1)).hidden
    let A := normalized L (reading L eps c 1 heps seed bits) (DispatchMergeMarkers.reg L 15)
    z (obsA L) = A ∧ LeafDividerResult (fun j => z (RecordEmit.sixPort L j)) A := by
  intro k z A
  let v := normalized L (state L eps c 1 heps seed bits k).hidden
  obtain ⟨_,_,hsix,keep,_⟩ := raw_two_records L eps c heps hc seed bits
  obtain ⟨_,_,_,_,_,_,_,_,hregs,_⟩ := raw_first_decision L eps c heps hc (by decide : 2 ≤ 2) seed bits
  obtain ⟨_,_,_,_,_,hA,_⟩ := raw_reached L eps c 1 heps hc (by decide : 2 ≤ 2) seed bits
  have hsaved : v (obsA L) = A := (hregs 19).trans hA
  have hg (j : Fin 6) : obsA L ≠ RecordEmit.sixPort L j :=
    fun e => (Nat.not_lt_of_ge (RecordEmit.sixPort_after L j)) (e ▸ ReturnSource.reg_before (pl L) 19)
  have hn : obsA L ≠ fingerprintPort L := fun e => (by decide : ¬(19:ℕ)=7) (congrArg Fin.val e)
  have he := (ratioTarget_ports L 1 v).2.2 19
  have hfinal : z (obsA L) = A := (keep _ hg).trans (by
    simp only [shifted,literal,if_neg hn,Rat.cast_zero,add_zero]
    exact he.trans hsaved)
  refine ⟨hfinal,?_⟩
  exact leaf_divider_two _ _
    (CaptureAnchorPrecision.anchorBits p (DispatchMergeAnchor.prefixLength p 2))
    (DecodePrecisionSchedule.queryBits p 2) (hsix 1) (hsix 2) (hsix 3) (hsix 4) (hsix 5)

end FirstTrial

end Coconut.F4SameRunHornerInit

namespace Coconut.F4SameRunHornerInit

open ReturnSlots F4ReturnInitPC
open DivisionConsumer (h x y obsA obsB)
set_option maxHeartbeats 4000000

private theorem early_guard {p n : ℕ} (L : Layout p) (eps c : ℚ) (heps : 0 < eps)
    (hc : -1 ≤ (c : ℝ) ∧ (c : ℝ) ≤ 1) (seed : Phys p) (bits : Fin n → Bool) (k : ℕ) (hk : k < 2) :
    let θ : ℚ := 23/100
    let K := DispatchMergeBudget.gain L θ eps ratioPC
    let bs := DispatchMergeNetwork.network L eps K c θ ratioPC heps
    let prompt := fun j => BosProtocol.embed (nl L).base.reader.base (BootSampleInput.prompt bits j)
    let s := Prefill.continueRun bs (Prefill.prefill bs seed prompt) k
    ∃ a : ℝ, ∃ v : Vec p, 0 < a ∧ DispatchMergeNetwork.result L eps K c θ ratioPC heps s = a • pair v ∧
        WaitClock.Box v ∧ v (h L) = 1 ∧ v (pc L ratioPC) = 0 := by
  let θ : ℚ := 23/100
  let K := DispatchMergeBudget.gain L θ eps ratioPC
  let bs := DispatchMergeNetwork.network L eps K c θ ratioPC heps
  let prompt := fun j => BosProtocol.embed (nl L).base.reader.base (BootSampleInput.prompt bits j)
  let s (j : ℕ) := Prefill.continueRun bs (Prefill.prefill bs seed prompt) j
  change ∃ a : ℝ, ∃ v : Vec p, 0 < a ∧ DispatchMergeNetwork.result L eps K c θ ratioPC heps (s k) = a • pair v ∧
    WaitClock.Box v ∧ v (h L) = 1 ∧ v (pc L ratioPC) = 0
  have hK := DispatchMergeBudget.gain_pos L θ eps ratioPC heps
  have inactive (j : ℕ) (v : Vec p) {a : ℝ} (ha : 0 < a) (hs : (s j).hidden = a • pair v)
      (hr : Initialization.Ready (nl L).base v) (hC : v (SampleSlots.reg (sl L) 9) = 0) :
      ∃ b : ℝ, 0 < b ∧ DispatchMergeNetwork.result L eps K c θ ratioPC heps (s j) = b • pair v := by
    let b := BosProtocol.gainScale eps K (BosProtocol.gainScale eps K a v) v
    refine ⟨b, BosProtocol.gainScale_pos heps hK (BosProtocol.gainScale_pos heps hK ha v) v, ?_⟩
    change Reference.tailInput (sl L) eps K c heps (DispatchMergeCommit.groups L θ ratioPC) (s j).caches (s j).hidden = _
    rw [hs]
    exact Reference.tailInput_inactive (sl L) eps K c heps hK _ _
      (DispatchMergeNetwork.continue_heads L eps K c θ ratioPC heps seed prompt j) v hr hC ha
  by_cases hzero : k = 0
  · subst k
    let v := BootTransition.profile (nl L) c (BosRead.fingerprint (n+1)) true
    obtain ⟨a,ha,he⟩ := DispatchMergeInput.prefill_profile (n := n+1) L eps K c θ ratioPC heps hK hc seed
      (BootSampleInput.prompt bits) (BootSampleInput.prompt_bos bits)
    obtain ⟨b,hb,hres⟩ := inactive 0 v ha he (DispatchMergeCompatible.profile_initialized L c _ true)
      (BootSampleFlow.profile_idle (sl L) c _ true 9 (by decide))
    exact ⟨b,v,hb,hres,UnifiedInput.profile_box (sl L) c _ true hc (UnifiedInput.fingerprint_box _),
      BootTransition.profile_front (nl L) c _ true 0,
      ReturnInput.profile_inactive L c _ true ratioPC (by decide) (by decide)⟩
  · have hone : k = 1 := by omega
    subst k
    let v := PrepareSample.first (pl L) c (n+1)
    obtain ⟨a,ha,he⟩ := DispatchMergeInput.raw_sample_entry (n := n+1) L eps K c ratioPC heps hK hc seed
      (BootSampleInput.prompt bits) (BootSampleInput.prompt_bos bits)
    have st := PrepareSample.first_state (pl L) c (n+1) hc
    obtain ⟨b,hb,hres⟩ := inactive 1 v ha he st.initialized (st.idle 9 (by decide))
    exact ⟨b,v,hb,hres,st.box,st.carrier,by simpa [ratioPC] using PrepareData.control_pc _ _ _ st.control ratioPC⟩

private theorem early_prefix {p n : ℕ} (L : Layout p) (eps c : ℚ) (next : Fin 15)
    (heps : 0 < eps) (hc : -1 ≤ (c : ℝ) ∧ (c : ℝ) ≤ 1)
    (seed : Phys p) (bits : Fin n → Bool) :
    let θ : ℚ := 23/100
    let K := DispatchMergeBudget.gain L θ eps ratioPC
    let old := DispatchMergeNetwork.network L eps K c θ ratioPC heps
    let prompt := fun j => BosProtocol.embed (nl L).base.reader.base (BootSampleInput.prompt bits j)
    let s := Prefill.continueRun old (Prefill.prefill old seed prompt) 2
    let t := rawState L eps c next heps seed bits 2
    s.hidden = t.hidden ∧ s.caches.1 = t.caches.1 ∧ s.caches.2.1 = t.caches.2.1 := by
  intro θ K oldNet prompt s t
  have hK := DispatchMergeBudget.gain_pos L θ eps ratioPC heps
  let old := DispatchMergeCommit.groups L θ ratioPC
  let new := groups L θ (guardBudget L θ) next
  refine Reference.bootSamplePrefix_eq (sl L) eps K c heps old new seed prompt 2
    (raw_prefill_hidden L eps K c θ next heps hK hc seed bits).symm ?_ 2 le_rfl
  intro k hk
  obtain ⟨a,v,ha,hv,hbox,hh,hpc⟩ := early_guard L eps c heps hc seed bits k hk
  let sk := Prefill.continueRun oldNet (Prefill.prefill oldNet seed prompt) k
  change Reference.tailInput (sl L) eps K c heps old sk.caches sk.hidden = a • pair v at hv
  change Groups.runBlocks eps K old (Reference.tailInput (sl L) eps K c heps old sk.caches sk.hidden) =
    Groups.runBlocks eps K new (Reference.tailInput (sl L) eps K c heps old sk.caches sk.hidden)
  rw [hv]
  exact (compiled_prefix_off L eps K θ next (ReturnSource.reg (pl L) 0).isLt heps hK v ha hbox hh hpc).symm

private theorem singleton_state {p : ℕ} (L : Layout p) (c : ℚ) (hc : -1 ≤ (c : ℝ) ∧ (c : ℝ) ≤ 1) :
    PrepareData.State (pl L) ratioPC (PrepareSample.second (pl L) c 2) := by
  let v := PrepareSample.initial (pl L) c 2
  obtain ⟨_, _, _, hpc, hb, hu⟩ := SampleHandoff.entry_conditions (sl L) c 2
  have hsecond := (SampleFeedback.first_two_full_control (sl L) v (by decide : 1 ≤ 2) hpc hb hu).2
  have hv := PrepareSample.first_state (pl L) c 2 hc
  have hf := PrepareSample.first_control (pl L) c 2
  have hp : PrepareSample.first (pl L) c 2 (SampleSlots.pc (sl L) 0) = 0 := by
    simpa using SampleProtected.control_of_full _ _ _ hf 0
  have he := SampleFlow.nonentry_values (sl L) (23/100) (PrepareSample.first (pl L) c 2) hp (hv.box _) hv.bit
  exact PrepareSample.step_state (pl L) _ _ hv.box hv.idle hv.initialized hv.carrier 3 hsecond
    (by rw [he.1]; exact hv.box _) (by rw [he.2]; exact hv.bit)

theorem raw_singleton_sample {p : ℕ} (L : Layout p) (eps c : ℚ) (next : Fin 15)
    (heps : 0 < eps) (hc : -1 ≤ (c : ℝ) ∧ (c : ℝ) ≤ 1) (seed : Phys p) (bits : Fin 1 → Bool) :
    let s := rawState L eps c next heps seed bits 2
    let v := PrepareSample.second (pl L) c 2
    (∃ a : ℝ, 0 < a ∧ s.hidden = a • pair v) ∧ PrepareData.State (pl L) ratioPC v ∧
    s.caches.1 1 = s.caches.1 0 ∧ s.caches.2.1 1 = s.caches.2.1 0 := by
  intro s v
  let θ : ℚ := 23/100
  let K := DispatchMergeBudget.gain L θ eps ratioPC
  have hK := DispatchMergeBudget.gain_pos L θ eps ratioPC heps
  let prompt := fun j => BosProtocol.embed (nl L).base.reader.base (BootSampleInput.prompt bits j)
  let oldNet := DispatchMergeNetwork.network L eps K c θ ratioPC heps
  let old := Prefill.continueRun oldNet (Prefill.prefill oldNet seed prompt) 2
  obtain ⟨hh,h1,h2⟩ := early_prefix L eps c next heps hc seed bits
  obtain ⟨a,ha,hv⟩ := DispatchMergePhase.raw_successor (n := 2) L eps K c ratioPC heps hK hc seed
    (BootSampleInput.prompt bits) (BootSampleInput.prompt_bos bits)
  have hreaders := DispatchMergeNetwork.continue_heads L eps K c θ ratioPC heps seed prompt 2
  have h1' : old.caches.1 = s.caches.1 := h1
  have h2' : old.caches.2.1 = s.caches.2.1 := h2
  exact ⟨⟨a,ha,hh.symm.trans hv⟩, singleton_state L c hc, by rw [← h1']; exact hreaders.1, by rw [← h2']; exact hreaders.2⟩


private theorem sample_scratch_zero {p n : ℕ} (L : Layout p) (c : ℚ) (j : Fin 6) :
    PrepareSample.second (pl L) c n (DivisionConsumer.slot L j) = 0 := by
  let i := DivisionConsumer.slot L j
  have hi : i.val = NoPELayout.analogStart (nl L) + (10+j.val) := rfl
  have hj := j.isLt
  have hd : 32 ≤ NoPELayout.digitalStart (nl L) := Initialization.constant_large _
  have ha : NoPELayout.digitalStart (nl L) ≤ NoPELayout.analogStart (nl L) := by
    unfold NoPELayout.analogStart NoPELayout.shadowStart
    omega
  have hw : i.val < NoPELayout.workStart (nl L) := (NoPELayout.analog_range (nl L) _).2
  have hkeep (v : Vec p) := SampleProtected.step_other (sl L) (23/100) v i (by omega) hw
    (by intro k hEq; have hv := congrArg Fin.val hEq; have hlo := SampleSlots.pc_low (sl L) k
        change (SampleSlots.pc (sl L) k).val < NoPELayout.digitalStart (nl L) at hlo; omega)
    (by intro hEq; have hv := congrArg Fin.val hEq; change i.val = NoPELayout.analogStart (nl L) + 0 at hv; omega)
    (by intro hEq; have hv := congrArg Fin.val hEq; change i.val = NoPELayout.analogStart (nl L) + 24 at hv; omega)
  change SampleCommit.step (sl L) _ (SampleCommit.step (sl L) _ (PrepareSample.initial (pl L) c n)) i = 0
  rw [hkeep,hkeep]
  exact BootSampleFlow.profile_analog (sl L) c _ true _

private theorem sample_unsaved_zero {p n : ℕ} (L : Layout p) (c : ℚ) (j : Fin 24) (hj : 17 ≤ j.val) :
    PrepareSample.second (pl L) c n (ReturnSource.reg (pl L) j) = 0 := by
  let i := ReturnSource.reg (pl L) j
  have hi : i.val = j.val := rfl
  have hj' := j.isLt
  have hw : i.val < NoPELayout.workStart (nl L) := ReturnSource.reg_before (pl L) j
  have hlo := LengthCompare.vlen_high (nl L)
  rw [NoPELayout.vlen_index] at hlo
  have hd : 32 ≤ NoPELayout.digitalStart (nl L) := Initialization.constant_large _
  have ha : NoPELayout.digitalStart (nl L) ≤ NoPELayout.analogStart (nl L) := by
    unfold NoPELayout.analogStart NoPELayout.shadowStart
    omega
  have hkeep (v : Vec p) := SampleProtected.step_other (sl L) (23/100) v i (by omega) hw
    (by intro k hEq; have hv := congrArg Fin.val hEq; have hlo' := SampleSlots.pc_high (sl L) k; omega)
    (by intro hEq; have hv := congrArg Fin.val hEq; change i.val = NoPELayout.analogStart (nl L) + 0 at hv; omega)
    (by intro hEq; have hv := congrArg Fin.val hEq; change i.val = NoPELayout.analogStart (nl L) + 24 at hv; omega)
  change SampleCommit.step (sl L) _ (SampleCommit.step (sl L) _ (PrepareSample.initial (pl L) c n)) i = 0
  rw [hkeep,hkeep]
  have hf := BootTransition.high_ne_reg (nl L) i (by omega)
  have hl : i ≠ BootTransition.pcLength (nl L) := by
    intro he; have := congrArg Fin.val he; have := BootTransition.length_high (nl L); omega
  have hd' : i ≠ Initialization.constant (nl L).base := by
    intro he; have he' := congrArg Fin.val he
    change i.val = NoPELayout.digitalStart (nl L) at he'; omega
  simp [PrepareSample.initial, BootTransition.profile, BosRead.unit, hf, hl, hd']

private theorem singleton_guard_ports {p : ℕ} (L : Layout p) (next : Fin 15) (v : Vec p)
    (out : Phys p) {b : ℝ} (hb : 0 < b) (he : out = b • pair (ratioTarget L next v))
    (hh : v (h L) = 1) (hA : v (obsA L) = 0) (hB : v (obsB L) = 0) :
    0 < out (.inl (h L)) ∧ normalized L out (x L) = 1 ∧ out (.inl (y L)) = 0 ∧
    normalized L out (obsA L) = 0 ∧ normalized L out (obsB L) = 0 := by
  obtain ⟨hx,hy,hf⟩ := ratioTarget_ports L next v
  have hh' : ratioTarget L next v (h L) = 1 := (hf 0).trans hh
  have hp : 0 < out (.inl (h L)) := by
    rw [he]; change 0 < b * ratioTarget L next v (h L); simpa only [hh', mul_one] using hb
  have hz : out (.inl (y L)) = 0 := by
    rw [he]; change b * ratioTarget L next v (y L) = 0; rw [hy, mul_zero]
  have hr (i : Fin p) : normalized L out i = ratioTarget L next v i :=
    RepeatCallerHandoff.coordinate_ratio (h L) i _ hb hh' out he
  exact ⟨hp, (hr _).trans (hx.trans (by rw [hh,hB,sub_zero])), hz,
    (hr _).trans ((hf 19).trans hA), (hr _).trans ((hf 20).trans hB)⟩

/-- A singleton takes the short SAMPLE edge to PC 10 at feedback two, before any caller read.
The enabled ratio guard at the next feedback therefore sees two zero observation slots. -/
theorem raw_singleton_guard {p : ℕ} (L : Layout p) (eps c : ℚ) (next : Fin 15)
    (heps : 0 < eps) (hc : -1 ≤ (c : ℝ) ∧ (c : ℝ) ≤ 1) (seed : Phys p) (bits : Fin 1 → Bool) :
    let out := (rawState L eps c next heps seed bits 3).hidden
    0 < out (.inl (h L)) ∧ normalized L out (x L) = 1 ∧ out (.inl (y L)) = 0 ∧
      normalized L out (obsA L) = 0 ∧ normalized L out (obsB L) = 0 := by
  intro out
  let v := PrepareSample.second (pl L) c 2
  let θ : ℚ := 23/100
  let K := DispatchMergeBudget.gain L θ eps ratioPC
  let s := rawState L eps c next heps seed bits 2
  obtain ⟨⟨a,ha,hs⟩,hv,h1,h2⟩ := raw_singleton_sample L eps c next heps hc seed bits
  have hB : v (obsB L) = 0 := sample_unsaved_zero L c 20 (by decide)
  have hA : v (obsA L) = 0 := sample_unsaved_zero L c 19 (by decide)
  have hx : v (x L) = 0 := sample_scratch_zero L c 0
  have hy : v (y L) = 0 := sample_scratch_zero L c 1
  let out' : Phys p := (Prefill.continueRun (compiledNetwork L eps K c θ next heps) s 1).hidden
  have hstep : out' = out := rawState_step_hidden L eps c next heps seed bits 2
  have hK : 0 < K := DispatchMergeBudget.gain_pos L θ eps ratioPC heps
  have hh : s.caches.1 1 = s.caches.1 0 ∧ s.caches.2.1 1 = s.caches.2.1 0 := ⟨h1,h2⟩
  have hstate : PrepareData.State (pl L) ratioPC v := hv
  have hpair : s.hidden = a • pair v := hs
  have hxok : v (x L) ≤ 1-v (obsB L) := by rw [hx,hB]; norm_num
  have hyok : 0 ≤ v (y L) := le_of_eq hy.symm
  obtain ⟨b,hb,hout⟩ := @continue_ratio p (1+2+2) L eps K c θ next heps hK s hh v hstate a ha hpair hxok hyok
  have he : out = b • pair (ratioTarget L next v) := hstep.symm.trans hout
  exact singleton_guard_ports L next v out hb he hv.carrier hA hB

end Coconut.F4SameRunHornerInit

namespace Coconut.F4SameRunHornerInit.FirstTrial

open ReturnSlots F4ReturnInitPC
open DivisionConsumer (h x y obsA obsB)

set_option maxHeartbeats 550000 in
/-- Singleton control reaches PC10 at feedback two, before either capture.
The following physical pass has zero A and B and cannot supply a positive
denominator for the paper's direct-A entry. -/
theorem raw_singleton_cut {p : ℕ} (L : Layout p) (eps c : ℚ) (next : Fin 15)
    (heps : 0 < eps) (hc : -1 ≤ (c : ℝ) ∧ (c : ℝ) ≤ 1) (seed : Phys p) (bits : Fin 1 → Bool) :
    let z := (state L eps c next heps seed bits 3).hidden
    0 < z (.inl (h L)) ∧ normalized L z (x L) = 1 ∧ normalized L z (y L) = 0 ∧
      normalized L z (obsA L) = 0 ∧ normalized L z (obsB L) = 0 := by
  intro z
  let θ : ℚ := 23/100
  let K := DispatchMergeBudget.gain L θ eps ratioPC
  let old := DispatchMergeCommit.groups L θ ratioPC
  let new := layers L θ next
  let bs := network L eps c next heps
  let prompt := fun j => BosProtocol.embed (nl L).base.reader.base (BootSampleInput.prompt bits j)
  let s := state L eps c next heps seed bits 2
  let v := PrepareSample.second (pl L) c 2
  have hK := DispatchMergeBudget.gain_pos L θ eps ratioPC heps
  have eqpre := (prefill_eq L eps K c θ next heps hK hc seed bits).trans
    (raw_prefill_hidden L eps K c θ next heps hK hc seed bits)
  have eqref := Reference.bootSamplePrefix_eq (sl L) eps K c heps old new seed prompt 2 eqpre.symm (by
    intro k hk
    obtain ⟨a,v,ha,he,hbox,hh,hpc⟩ := early_guard L eps c heps hc seed bits k hk
    let ref := BootSampleNetwork.withTail (sl L) eps K c heps old
    let sk := Prefill.continueRun ref (Prefill.prefill ref seed prompt) k
    let u := Reference.tailInput (sl L) eps K c heps old sk.caches sk.hidden
    change Groups.runBlocks eps K old u = Groups.runBlocks eps K new u
    change u = a • pair v at he
    rw [he]
    exact (compiled_prefix_off L eps K θ next (ReturnSource.reg (pl L) 0).isLt heps hK v ha hbox hh hpc).symm.trans
      (RecordEmit.pass_off L eps K θ next heps hK v ha hbox hh hpc).symm) 2 le_rfl
  have E := early_prefix L eps c next heps hc seed bits
  obtain ⟨⟨a,ha,hraw⟩,hv,_,_⟩ := raw_singleton_sample L eps c next heps hc seed bits
  have hs : s.hidden = a • pair v := eqref.1.symm.trans (E.1.trans hraw)
  have hh : s.caches.1 1 = s.caches.1 0 ∧ s.caches.2.1 1 = s.caches.2.1 0 := by
    dsimp only [s,state]
    rw [Prefill.continue_caches]
    exact ⟨rfl,rfl⟩
  have hA : v (obsA L) = 0 := sample_unsaved_zero L c 19 (by decide)
  have hB : v (obsB L) = 0 := sample_unsaved_zero L c 20 (by decide)
  have hx : v (x L) = 0 := sample_scratch_zero L c 0
  have hy : v (y L) = 0 := sample_scratch_zero L c 1
  have hX : v (x L) ≤ 1-v (obsB L) := by rw [hx,hB]; norm_num
  let g := Groups.run new v
  have step := RecordEmit.target_on L θ next v hv hy hX
  have low (i : Fin p) (hi : i.val < width L) (hn : i.val ≠ 7) : g i = ratioTarget L next v i := by
    have ne (j : Fin 6) : RecordEmit.sixPort L j ≠ i :=
      fun e => (Nat.not_lt_of_ge (RecordEmit.sixPort_after L j)) (e.symm ▸ hi)
    have hu : i ≠ fingerprintPort L := fun e => hn (congrArg Fin.val e)
    simpa [shifted,literal,hu,RecordEmit.coeff,ne] using congrFun step i
  have hhh : v (h L)=1 := hv.carrier
  obtain ⟨hxt,hyt,hf⟩ := ratioTarget_ports L next v
  have gh : g (h L) = 1 := (low _ (ReturnSource.reg_before (pl L) 0) (by decide : 0 ≠ 7)).trans ((hf 0).trans hhh)
  obtain ⟨d,hd,hpass⟩ := WaitNetwork.reading_tail (t := 1+2+2) (sl L) eps K c heps hK new s.caches hh v
    hv.initialized (hv.idle 9 (by decide)) ha
  have hout : z = d • pair g := (state_step L eps c next heps seed bits 2).trans
    ((congrArg (fun u => (CausalNetwork.pass (n := 1+2+2) bs s.caches u).1) hs).trans hpass)
  have hr (i : Fin p) : normalized L z i = g i :=
    RepeatCallerHandoff.coordinate_ratio (h L) i g hd gh z hout
  have small (j : Fin 6) : (DivisionConsumer.slot L j).val ≠ 7 := by
    have ht := LengthCompare.vlen_high (nl L)
    rw [NoPELayout.vlen_index] at ht
    change NoPELayout.analogStart (nl L) + (10+j.val) ≠ 7
    omega
  refine ⟨?_, (hr _).trans ((low _ (NoPELayout.analog_range (nl L) _).2 (small 0)).trans
      (hxt.trans (by rw [hhh,hB,sub_zero]))),
    (hr _).trans ((low _ (NoPELayout.analog_range (nl L) _).2 (small 1)).trans hyt),
    (hr _).trans ((low _ (ReturnSource.reg_before (pl L) 19) (by decide : 19 ≠ 7)).trans ((hf 19).trans hA)),
    (hr _).trans ((low _ (ReturnSource.reg_before (pl L) 20) (by decide : 20 ≠ 7)).trans ((hf 20).trans hB))⟩
  exact RecordEmit.positive (q := h L) hout hd gh

end Coconut.F4SameRunHornerInit.FirstTrial

namespace Coconut.F4SameRunHornerInit

open ReturnSlots F4ReciprocalBitStream
open F4ReturnInitPC (ratioPC rawState)
open DivisionConsumer (h x y obsA obsB)

def readAnchorBits (p n : ℕ) : ℕ :=
  CaptureAnchorPrecision.anchorBits p (DispatchMergeAnchor.prefixLength p n)

/-- Build the F.4 input records from C.7's returned MSB-first total-length
word. Both numerical parameters use the content length decoded from this word. -/
def recordsFromTotal (p : ℕ) (w : List Bool) (totalTail : List Glyph) (tail : Records) :
    C7RecoveredLengthRecords.Saved :=
  let n := valueLE w.reverse - 2
  let b := C7RecoveredLengthRecords.payload (readAnchorBits p n)
  let t := C7RecoveredLengthRecords.payload (DecodePrecisionSchedule.queryBits p n)
  C7RecoveredLengthRecords.saveWord w totalTail (C7RecoveredLengthRecords.budgets b t tail)

/-- The fuel bounds the C.7 interpretation of the real-valued fingerprint. -/
noncomputable def divideFingerprint (p : ℕ) (U : ℝ) (fuel : ℕ)
    (totalTail : List Glyph) (tail : Records) : Option Entry := do
  let w ← C7RecoveredLengthRecords.recoverWord U fuel
  run (recordsFromTotal p w totalTail tail).f4

private theorem quotient_of_fingerprint (p n : ℕ) (hn : 2 ≤ n) (U A : ℝ)
    (hU : U = BosRead.fingerprint (n+1)) (fuel : ℕ) (hfuel : 2*(n+2).log2+3 ≤ fuel)
    (totalTail : List Glyph) (tail : Records) :
    let b := readAnchorBits p n
    let u := digitBudget n b (DecodePrecisionSchedule.queryBits p n)
    ∃ s, divideFingerprint p U fuel totalTail tail = some (.reciprocal s) ∧
      s.precision = precision b (DecodePrecisionSchedule.queryBits p n) ∧ s.budget = u ∧ s.bits.length = u ∧
      valueLE s.bits = 2^u/n ∧ valueLE s.remainder = 2^u%n ∧ s.unread = tail ∧
      (∀ j < u, pop (popPrefix j s.bits).2 =
        some ((2^u/n : ℕ).testBit j, s.bits.drop (j+1))) ∧
      (∀ j, pop (popPrefix j s.bits).2 = none ↔ u ≤ j) ∧
      F4EncodedPopGate.reference A s.bits 0 = A * ((2^u/n : ℕ) : ℝ) / ((2^u : ℕ) : ℝ) := by
  intro b u
  obtain ⟨w, hr, hw⟩ := C7RecoveredLengthRecords.recoverWord_correct
    (n+2) (by omega) fuel (fun _ => hfuel)
  have hw' : valueLE w.reverse = n+2 := hw
  have hr' : C7RecoveredLengthRecords.recoverWord U fuel = some w := by
    rw [hU, show n+1=n+2-1 by omega, hr]
  obtain ⟨s, hs, hL, hu, hl, _, hq, hm, ht, _, hpop, hstop, _⟩ :=
    C7RecoveredLengthRecords.word_run_long w (by omega) totalTail
      (C7RecoveredLengthRecords.payload b) (C7RecoveredLengthRecords.payload (DecodePrecisionSchedule.queryBits p n)) tail
  simp only [C7RecoveredLengthRecords.payload_value,hw',Nat.add_sub_cancel] at hL hu hl hq hm hpop hstop
  refine ⟨s, ?_, hL, hu, hl, hq, hm, ht, hpop, hstop, ?_⟩
  · change (C7RecoveredLengthRecords.recoverWord U fuel).bind _ = _
    rw [hr']
    change run (recordsFromTotal p w totalTail tail).f4 = some (.reciprocal s)
    unfold recordsFromTotal
    rw [hw', Nat.add_sub_cancel]
    exact hs
  · have he := F4EncodedPopGate.amount_consume A s.bits ⟨0,1,0⟩ (by decide)
    rw [F4HornerReplay.consume_spec] at he
    simpa [F4EncodedPopGate.amount, hl, hq] using he.symm

set_option maxHeartbeats 1200000 in
/-- Slot 7 after the physical first write determines the divider's length
and anchor. This specifies its framed-record output and exact Horner value
on that output, prior to placing it in a feedback register. -/
theorem raw_quotient_stream {p n : ℕ} (L : Layout p) (eps c : ℚ) (next : Fin 15)
    (heps : 0 < eps) (hc : -1 ≤ (c : ℝ) ∧ (c : ℝ) ≤ 1) (hn : 2 ≤ n)
    (seed : Phys p) (bits : Fin n → Bool) (fuel : ℕ) (hfuel : 2*(n+2).log2+3 ≤ fuel)
    (totalTail : List Glyph) (tail : Records) :
    let out := (rawState L eps c next heps seed bits (DispatchMergeReadEntry.steps p+3+1)).hidden
    let U := normalized L out (fingerprintPort L)
    let A := normalized L out (obsA L)
    let b := readAnchorBits p n
    let u := digitBudget n b (DecodePrecisionSchedule.queryBits p n)
    ∃ s, divideFingerprint p U fuel totalTail tail = some (.reciprocal s) ∧
      s.precision = precision b (DecodePrecisionSchedule.queryBits p n) ∧ s.budget = u ∧ s.bits.length = u ∧
      valueLE s.bits = 2^u/n ∧ valueLE s.remainder = 2^u%n ∧ s.unread = tail ∧
      (∀ j < u, pop (popPrefix j s.bits).2 =
        some ((2^u/n : ℕ).testBit j, s.bits.drop (j+1))) ∧
      (∀ j, pop (popPrefix j s.bits).2 = none ↔ u ≤ j) ∧
      F4EncodedPopGate.reference A s.bits 0 = A * ((2^u/n : ℕ) : ℝ) / ((2^u : ℕ) : ℝ) := by
  intro out U A
  exact quotient_of_fingerprint p n hn U A (raw_horner_entry L eps c next heps hc hn seed bits).2.1 fuel hfuel totalTail tail

/-- Digital division specification on the shifted operand and captured numerator
of the first-trial network, prior to placing the resulting stack in a register. -/
theorem FirstTrial.raw_division_spec {p n : ℕ} (L : Layout p) (eps c : ℚ) (next : Fin 15)
    (heps : 0 < eps) (hc : -1 ≤ (c : ℝ) ∧ (c : ℝ) ≤ 1) (hn : 2 ≤ n)
    (seed : Phys p) (bits : Fin n → Bool) (fuel : ℕ) (hfuel : 2*(n+2).log2+3 ≤ fuel)
    (totalTail : List Glyph) (tail : Records) :
    let out := (FirstTrial.state L eps c next heps seed bits (DispatchMergeReadEntry.steps p+3+1)).hidden
    let U := normalized L out (fingerprintPort L) - (FirstTrial.shift : ℝ)
    let A := normalized L out (obsA L)
    let b := readAnchorBits p n
    let u := digitBudget n b (DecodePrecisionSchedule.queryBits p n)
    ∃ s, divideFingerprint p U fuel totalTail tail = some (.reciprocal s) ∧
      s.precision = precision b (DecodePrecisionSchedule.queryBits p n) ∧ s.budget = u ∧ s.bits.length = u ∧
      valueLE s.bits = 2^u/n ∧ valueLE s.remainder = 2^u%n ∧ s.unread = tail ∧
      (∀ j < u, pop (popPrefix j s.bits).2 =
        some ((2^u/n : ℕ).testBit j, s.bits.drop (j+1))) ∧
      (∀ j, pop (popPrefix j s.bits).2 = none ↔ u ≤ j) ∧
      F4EncodedPopGate.reference A s.bits 0 = A * ((2^u/n : ℕ) : ℝ) / ((2^u : ℕ) : ℝ) := by
  intro out U A
  have hU : U = BosRead.fingerprint (n+1) := by
    have hr := (FirstTrial.raw_reached L eps c next heps hc hn seed bits).2.2.1
    change normalized L out (fingerprintPort L) = BosRead.fingerprint (n+1) + (FirstTrial.shift : ℝ) at hr
    change normalized L out _ - _ = _
    rw [hr, add_sub_cancel_right]
  exact quotient_of_fingerprint p n hn U A hU fuel hfuel totalTail tail

private theorem clogBracket (m k : ℕ) (lo : 2^k < m) (hi : m ≤ 2^(k+1)) :
    Nat.clog 2 m = k+1 :=
  Nat.le_antisymm ((Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr hi)
    ((Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr lo)

private theorem ceilBracket (m k : ℕ) (lo : 2^k < m) (hi : m ≤ 2^(k+1)) :
    ceilLog2 m = k+1 := by
  apply Nat.le_antisymm ((ceilLog2_le_iff _ _).2 hi)
  by_contra! h
  have hc := (ceilLog2_le_iff m k).1 (by omega)
  omega

private theorem twoSchedule :
    let b := readAnchorBits 400 2
    let t := DecodePrecisionSchedule.queryBits 400 2
    let u := digitBudget 2 b t
    (b,t,u,(2^u/2 : ℕ).testBit 0) = (43,45,150,false) := by
  have h400 : Nat.clog 2 400 = 9 := clogBracket 400 8 (by decide) (by decide)
  have ha : readAnchorBits 400 2 = 43 := by
    unfold readAnchorBits CaptureAnchorPrecision.anchorBits CaptureAnchorPrecision.anchorDenominator
      DispatchMergeAnchor.prefixLength DispatchMergeReadEntry.steps SeedCounter.rounds
    rw [h400]
    apply clogBracket _ 42 <;> decide
  have ht : DecodePrecisionSchedule.queryBits 400 2 = 45 :=
    clogBracket _ 44 (by decide) (by decide)
  dsimp only
  rw [ha,ht]
  have hcn : ceilLog2 2 = 1 := ceilBracket _ 0 (by decide) (by decide)
  have hct : ceilLog2 (45+2) = 6 := ceilBracket _ 5 (by decide) (by decide)
  simp only [digitBudget,precision,hcn,hct]
  norm_num [Nat.testBit_zero]

private theorem threeSchedule :
    let b := readAnchorBits 400 3
    let t := DecodePrecisionSchedule.queryBits 400 3
    let u := digitBudget 3 b t
    (b,t,u,(2^u/3 : ℕ).testBit 0) = (43,80,188,true) := by
  have h400 : Nat.clog 2 400 = 9 := clogBracket 400 8 (by decide) (by decide)
  have ha : readAnchorBits 400 3 = 43 := by
    unfold readAnchorBits CaptureAnchorPrecision.anchorBits CaptureAnchorPrecision.anchorDenominator
      DispatchMergeAnchor.prefixLength DispatchMergeReadEntry.steps SeedCounter.rounds
    rw [h400]
    apply clogBracket _ 42 <;> decide
  have ht : DecodePrecisionSchedule.queryBits 400 3 = 80 :=
    clogBracket _ 79 (by decide) (by decide)
  dsimp only
  rw [ha,ht]
  have hcn : ceilLog2 3 = 2 := ceilBracket _ 1 (by decide) (by decide)
  have hct : ceilLog2 (80+2) = 7 := ceilBracket _ 6 (by decide) (by decide)
  simp only [digitBudget,precision,hcn,hct]
  norm_num [Nat.testBit_zero]

example (L : Layout 400) (eps c : ℚ) (next : Fin 15) (heps : 0 < eps)
    (hc : -1 ≤ (c : ℝ) ∧ (c : ℝ) ≤ 1) (seed : Phys 400) (bits : Fin 2 → Bool) :
    let st := (rawState L eps c next heps seed bits (DispatchMergeReadEntry.steps 400+3+1)).hidden
    let A := normalized L st (obsA L)
    ∃ stream, divideFingerprint 400 (normalized L st (fingerprintPort L)) 7 [] ⟨[],[],[]⟩ =
      some (.reciprocal stream) ∧
      stream.budget = 150 ∧ pop stream.bits = some (false, stream.bits.drop 1) ∧
      pop (popPrefix 150 stream.bits).2 = none ∧
      F4EncodedPopGate.reference A stream.bits 0 = A * ((2^150/2 : ℕ) : ℝ)/((2^150 : ℕ) : ℝ) := by
  intro st A
  let u := digitBudget 2 (readAnchorBits 400 2) (DecodePrecisionSchedule.queryBits 400 2)
  have hu : u = 150 := congrArg (fun q : ℕ × ℕ × ℕ × Bool => q.2.2.1) twoSchedule
  have hbit : (2^u/2 : ℕ).testBit 0 = false :=
    by
      have lowBit := congrArg (fun q : ℕ × ℕ × ℕ × Bool => q.2.2.2) twoSchedule
      with_reducible exact lowBit
  have hf : 2*(2+2).log2+3 ≤ 7 := by
    have hl : (2+2).log2 < 3 := (Nat.log2_lt (by decide : 2+2 ≠ 0)).2 (by decide)
    omega
  obtain ⟨s,hs,_,hb,_,_,_,_,hpop,hstop,hy⟩ := raw_quotient_stream
    L eps c next heps hc (by decide : 2 ≤ 2) seed bits 7 hf [] ⟨[],[],[]⟩
  have h0 : 0 < u := by omega
  have hp := hpop 0 h0
  change pop s.bits = some ((2^u/2 : ℕ).testBit 0, s.bits.drop 1) at hp
  change s.budget = u at hb
  change F4EncodedPopGate.reference A s.bits 0 = A * ((2^u/2 : ℕ) : ℝ)/((2^u : ℕ) : ℝ) at hy
  rw [hbit] at hp
  exact ⟨s, hs, hb.trans hu, hp, (hstop 150).2 (le_of_eq hu), hu ▸ hy⟩

example (L : Layout 400) (eps c : ℚ) (next : Fin 15) (heps : 0 < eps)
    (hc : -1 ≤ (c : ℝ) ∧ (c : ℝ) ≤ 1) (seed : Phys 400) (bits : Fin 3 → Bool) :
    let st := (rawState L eps c next heps seed bits (DispatchMergeReadEntry.steps 400+3+1)).hidden
    let A := normalized L st (obsA L)
    ∃ stream, divideFingerprint 400 (normalized L st (fingerprintPort L)) 7 [] ⟨[],[],[]⟩ =
      some (.reciprocal stream) ∧
      stream.budget = 188 ∧ pop stream.bits = some (true, stream.bits.drop 1) ∧
      pop (popPrefix 188 stream.bits).2 = none ∧
      F4EncodedPopGate.reference A stream.bits 0 = A * ((2^188/3 : ℕ) : ℝ)/((2^188 : ℕ) : ℝ) := by
  intro st A
  let u := digitBudget 3 (readAnchorBits 400 3) (DecodePrecisionSchedule.queryBits 400 3)
  have hu : u = 188 := congrArg (fun q : ℕ × ℕ × ℕ × Bool => q.2.2.1) threeSchedule
  have hbit : (2^u/3 : ℕ).testBit 0 = true :=
    by
      have lowBit := congrArg (fun q : ℕ × ℕ × ℕ × Bool => q.2.2.2) threeSchedule
      with_reducible exact lowBit
  have hf : 2*(3+2).log2+3 ≤ 7 := by
    have hl : (3+2).log2 < 3 := (Nat.log2_lt (by decide : 3+2 ≠ 0)).2 (by decide)
    omega
  obtain ⟨s,hs,_,hb,_,_,_,_,hpop,hstop,hy⟩ := raw_quotient_stream
    L eps c next heps hc (by decide : 2 ≤ 3) seed bits 7 hf [] ⟨[],[],[]⟩
  have h0 : 0 < u := by omega
  have hp := hpop 0 h0
  change pop s.bits = some ((2^u/3 : ℕ).testBit 0, s.bits.drop 1) at hp
  change s.budget = u at hb
  change F4EncodedPopGate.reference A s.bits 0 = A * ((2^u/3 : ℕ) : ℝ)/((2^u : ℕ) : ℝ) at hy
  rw [hbit] at hp
  exact ⟨s, hs, hb.trans hu, hp, (hstop 188).2 (le_of_eq hu), hu ▸ hy⟩

end Coconut.F4SameRunHornerInit

/-! Conditional Horner consumer. The input includes an encoded quotient stack in a separate two-layer network. The caller still needs a physical load and a shared feedback phase. -/
namespace Coconut.F4SameRunHornerInit.LoadedConsumer
open ReturnSlots F4ReciprocalBitStream FiniteCircuit
open F4ReturnInitPC (ratioPC rawState)
open DivisionConsumer (h x y obsA obsB)

private theorem scratch_ne {p : ℕ} (L : Layout p) {i j : Fin 6} (hne : i ≠ j) :
    DivisionConsumer.slot L i ≠ DivisionConsumer.slot L j :=
  fun he => hne ((DivisionConsumer.slot_inj L i j).mp he)

def popLayout {p : ℕ} (L : Layout p) : F4PopWriteGroup.Layout p where
  tags := {
    unit := h L
    stack := DivisionConsumer.slot L 2
    zero := DivisionConsumer.slot L 3
    one := DivisionConsumer.digit L
    distinct := scratch_ne L (by decide)
    unit_zero := DivisionConsumer.public_ne_slot L 0 3
    unit_one := DivisionConsumer.public_ne_slot L 0 5
    unit_stack := DivisionConsumer.public_ne_slot L 0 2
    stack_zero := scratch_ne L (by decide)
    stack_one := scratch_ne L (by decide) }
  source := obsA L
  accum := y L
  source_unit := by
    intro he
    exact (by decide : ¬ (19 : ℕ) = 0) (congrArg Fin.val he)
  source_stack := DivisionConsumer.public_ne_slot L 19 2
  source_zero := DivisionConsumer.public_ne_slot L 19 3
  source_one := DivisionConsumer.public_ne_slot L 19 5
  accum_unit := (DivisionConsumer.public_ne_slot L 0 1).symm
  accum_stack := scratch_ne L (by decide)
  accum_zero := scratch_ne L (by decide)
  accum_one := scratch_ne L (by decide)
  source_accum := DivisionConsumer.public_ne_slot L 19 1

def Protected {p : ℕ} (L : Layout p) (i : Fin p) : Prop :=
  i ≠ (popLayout L).tags.stack ∧ i ≠ (popLayout L).tags.zero ∧
  i ≠ (popLayout L).tags.one ∧ i ≠ (popLayout L).accum

theorem protected_carrier {p : ℕ} (L : Layout p) : Protected L (h L) :=
  ⟨DivisionConsumer.public_ne_slot L 0 2, DivisionConsumer.public_ne_slot L 0 3,
    DivisionConsumer.public_ne_slot L 0 5, DivisionConsumer.public_ne_slot L 0 1⟩

theorem protected_x {p : ℕ} (L : Layout p) : Protected L (x L) :=
  ⟨scratch_ne L (by decide), scratch_ne L (by decide),
    scratch_ne L (by decide), scratch_ne L (by decide)⟩

theorem protected_readings {p : ℕ} (L : Layout p) : Protected L (obsA L) ∧ Protected L (obsB L) :=
  ⟨⟨DivisionConsumer.public_ne_slot L 19 2, DivisionConsumer.public_ne_slot L 19 3,
      DivisionConsumer.public_ne_slot L 19 5, DivisionConsumer.public_ne_slot L 19 1⟩,
    ⟨DivisionConsumer.public_ne_slot L 20 2, DivisionConsumer.public_ne_slot L 20 3,
      DivisionConsumer.public_ne_slot L 20 5, DivisionConsumer.public_ne_slot L 20 1⟩⟩

private def popBlock {p : ℕ} (L : Layout p) (eps K : ℚ) (heps : 0 < eps)
    (g : Groups.Group p 6) : AttentionBlock.Parameters p 2 p 6 where
  physical_pos := (h L).isLt
  head_count_pos := by decide
  eps := eps
  eps_pos := heps
  heads := fun _ => BootNetwork.zeroHead (sl L).base
  WO := 0
  bO := 0
  W1 := firstWeights g.C
  b1 := 0
  W2 := secondWeights K g.A g.D
  b2 := 0

private theorem popBlock_finish {p : ℕ} (L : Layout p) (eps K : ℚ) (heps : 0 < eps)
    (g : Groups.Group p 6) (v : Phys p) (a : Fin 2 → Vec p) :
    AttentionBlock.finish (popBlock L eps K heps g) v a = computationBlock eps K g.A g.C g.D v := by
  have hm : AttentionBlock.mix (popBlock L eps K heps g) a = 0 := by
    funext i
    simp [AttentionBlock.mix, popBlock, qmul]
  have hf (z : Phys p) : AttentionBlock.feedForward (popBlock L eps K heps g) z = ffn K g.A g.C g.D z := by
    simp [AttentionBlock.feedForward, popBlock, ffn]
    rfl
  simp only [AttentionBlock.finish, hm, add_zero, hf, computationBlock]
  rfl

def consumerNetwork {p : ℕ} (L : Layout p) (eps K : ℚ) (heps : 0 < eps) :
    CausalNetwork.Network p 2 p 6 :=
  (F4PopWriteGroup.program (popLayout L)).map (popBlock L eps K heps)

private theorem popBlocks_pass {p t : ℕ} (L : Layout p) (eps K : ℚ) (heps : 0 < eps)
    (gs : List (Groups.Group p 6)) (past : CausalNetwork.Caches (gs.map (popBlock L eps K heps)) t)
    (v : Phys p) :
    (CausalNetwork.pass (gs.map (popBlock L eps K heps)) past v).1 = Groups.runBlocks eps K gs v := by
  induction gs generalizing v with
  | nil => rfl
  | cons g gs ih =>
    change (CausalNetwork.pass (gs.map (popBlock L eps K heps)) past.2
      (AttentionBlock.finish (popBlock L eps K heps g) v _)).1 = _
    rw [popBlock_finish, ih]
    rfl

/-- One actual feedback position of the fixed pop consumer, with its own
past caches and the full paired hidden input. -/
theorem horner_pass_refines {p t : ℕ} (L : Layout p) (eps K : ℚ) (heps : 0 < eps) (hK : 0 < K)
    (s : FeedbackPrefix.State (consumerNetwork L eps K heps) t) (v : Vec p) {a : ℝ}
    (ha : 0 < a) (hs : s.hidden = a • pair v) (hu : v (h L) = 1) :
    let l := popLayout L
    let w := Groups.run (F4PopWriteGroup.program l) v
    let next := Prefill.continueRun (consumerNetwork L eps K heps) s 1
    ∃ b : ℝ, 0 < b ∧ next.hidden = b • pair w ∧
      F4PopWriteGroup.decode l w = F4EncodedPopMargin.run (v l.tags.stack) (v (obsA L)) (v (y L)) ∧
      ∀ i, Protected L i → w i = v i := by
  intro l w next
  let b := Groups.runScale eps K (F4PopWriteGroup.program l) a v
  refine ⟨b, Groups.runScale_pos eps K heps hK _ ha v, ?_, F4PopWriteGroup.program_output l v hu, ?_⟩
  · change (CausalNetwork.pass (consumerNetwork L eps K heps) s.caches s.hidden).1 = b • pair w
    rw [hs]
    exact (popBlocks_pass L eps K heps (F4PopWriteGroup.program l) s.caches (a • pair v)).trans
      (Groups.runBlocks_pair (h L).isLt eps K heps hK _ ha v)
  · intro i hi
    exact F4PopWriteGroup.preserves l v hu i hi.1 hi.2.1 hi.2.2.1 hi.2.2.2

theorem horner_pass_old_cache {p t : ℕ} (L : Layout p) (eps K : ℚ) (heps : 0 < eps)
    (s : FeedbackPrefix.State (consumerNetwork L eps K heps) t)
    (i : Fin (consumerNetwork L eps K heps).length) (a : Fin 2) (j : Fin t) :
    CausalNetwork.cacheAt (consumerNetwork L eps K heps)
        (Prefill.continueRun (consumerNetwork L eps K heps) s 1).caches i a j.castSucc =
      CausalNetwork.cacheAt (consumerNetwork L eps K heps) s.caches i a j :=
  CausalNetwork.pass_old _ s.caches s.hidden i a j

def EncodedPorts {p : ℕ} (L : Layout p) (v : Vec p) (bits : List Bool) (A accum : ℝ) : Prop :=
  v (h L) = 1 ∧ v (obsA L) = A ∧ v (y L) = accum ∧
    v (popLayout L).tags.stack = F4EncodedPopGate.encode bits

theorem pop_cons_ports {p : ℕ} (L : Layout p) (v : Vec p) (digit : Bool) (bits : List Bool)
    {A accum : ℝ} (hA : A ∈ Set.Icc 0 1) (ha : 0 ≤ accum)
    (hv : EncodedPorts L v (digit :: bits) A accum) :
    let l := popLayout L
    let w := Groups.run (F4PopWriteGroup.program l) v
    EncodedPorts L w bits A ((accum + F4EncodedPopGate.bitValue digit A)/2) ∧
      w l.tags.one = (if digit then 1 else 0) ∧ w l.tags.zero = 1 := by
  intro l w
  obtain ⟨hvH,hvA,hvY,hvStack⟩ := hv
  have hp := F4PopWriteGroup.program_output l v hvH
  change F4PopWriteGroup.decode l w =
    F4EncodedPopMargin.run (v l.tags.stack) (v (obsA L)) (v (y L)) at hp
  rw [hvA,hvY,hvStack] at hp
  have hd : F4PopWriteGroup.decode l w =
      ⟨F4EncodedPopGate.encode bits,(if digit then 1 else 0),1,
        (accum + F4EncodedPopGate.bitValue digit A)/2⟩ :=
    hp.trans (by simpa [F4EncodedPopGate.bitValue] using
      (F4EncodedPopMargin.run_cons digit bits hA ha (by norm_num : |(0:ℝ)| ≤ 1/180)))
  have hk := F4PopWriteGroup.preserves l v hvH
  have hwh : w (h L) = 1 := by
    obtain ⟨hs,hz,ho,hy⟩ := protected_carrier L
    exact (hk _ hs hz ho hy).trans hvH
  have hwA : w (obsA L) = A := by
    obtain ⟨hs,hz,ho,hy⟩ := (protected_readings L).1
    exact (hk _ hs hz ho hy).trans hvA
  exact ⟨⟨hwh,hwA,congrArg F4EncodedPopGate.Output.accum hd,congrArg F4EncodedPopGate.Output.stack hd⟩,
    congrArg F4EncodedPopGate.Output.digit hd,congrArg F4EncodedPopGate.Output.active hd⟩

theorem pop_empty_ports {p : ℕ} (L : Layout p) (v : Vec p) {A accum : ℝ} (hA : A ≤ 1) (hay : accum ≤ 1)
    (hv : EncodedPorts L v [] A accum) :
    let l := popLayout L
    let w := Groups.run (F4PopWriteGroup.program l) v
    EncodedPorts L w [] A accum ∧ w l.tags.one = 0 ∧ w l.tags.zero = 0 := by
  intro l w
  obtain ⟨hvH,hvA,hvY,hvStack⟩ := hv
  have hp := F4PopWriteGroup.program_output l v hvH
  change F4PopWriteGroup.decode l w =
    F4EncodedPopMargin.run (v l.tags.stack) (v (obsA L)) (v (y L)) at hp
  rw [hvA,hvY,hvStack] at hp
  have hd : F4PopWriteGroup.decode l w = ⟨F4EncodedPopGate.encode [],0,0,accum⟩ :=
    hp.trans (by simpa [F4EncodedPopGate.encode, Stack.encode] using
      (F4EncodedPopMargin.run_empty hA hay (by norm_num : |(0:ℝ)| ≤ 1/180)))
  have hk := F4PopWriteGroup.preserves l v hvH
  have hwh : w (h L) = 1 := by
    obtain ⟨hs,hz,ho,hy⟩ := protected_carrier L
    exact (hk _ hs hz ho hy).trans hvH
  have hwA : w (obsA L) = A := by
    obtain ⟨hs,hz,ho,hy⟩ := (protected_readings L).1
    exact (hk _ hs hz ho hy).trans hvA
  exact ⟨⟨hwh,hwA,congrArg F4EncodedPopGate.Output.accum hd,congrArg F4EncodedPopGate.Output.stack hd⟩,
    congrArg F4EncodedPopGate.Output.digit hd,congrArg F4EncodedPopGate.Output.active hd⟩

theorem consumer_until_empty {p t : ℕ} (L : Layout p) (eps K : ℚ) (heps : 0 < eps) (hK : 0 < K)
    (s : FeedbackPrefix.State (consumerNetwork L eps K heps) t) (v : Vec p) {a A accum : ℝ}
    (ha : 0 < a) (hs : s.hidden = a • pair v) (bits : List Bool) (hA : A ∈ Set.Icc 0 1)
    (hy : accum ∈ Set.Icc 0 1) (hv : EncodedPorts L v bits A accum) :
    let out := (Prefill.continueRun (consumerNetwork L eps K heps) s bits.length).hidden
    ∃ b : ℝ, ∃ w : Vec p, 0 < b ∧ out = b • pair w ∧
      EncodedPorts L w [] A (F4EncodedPopGate.reference A bits accum) ∧
      ∀ i, Protected L i → w i = v i := by
  let bs := consumerNetwork L eps K heps
  induction bits generalizing t v a accum with
  | nil => exact ⟨a,v,ha,hs,hv,fun _ _ => rfl⟩
  | cons digit bits ih =>
    let w := Groups.run (F4PopWriteGroup.program (popLayout L)) v
    let s' := Prefill.continueRun bs s 1
    let next := (accum + F4EncodedPopGate.bitValue digit A)/2
    obtain ⟨b,hb,hs',_,hkeep⟩ := horner_pass_refines L eps K heps hK s v ha hs hv.1
    have hw := (pop_cons_ports L v digit bits hA hy.1 hv).1
    have hnext : next ∈ Set.Icc 0 1 := by
      rcases digit <;> simp [next,F4EncodedPopGate.bitValue] <;> constructor <;> linarith [hA.1,hA.2,hy.1,hy.2]
    obtain ⟨d,z,hd,he,hz,hframe⟩ := ih (s := s') (v := w) hb hs' hnext hw
    have hCompose : (Prefill.continueRun bs s' bits.length).hidden =
        (Prefill.continueRun bs s (digit::bits).length).hidden := by
      have heq : (Prefill.continueRun bs s' bits.length).hidden =
          (Prefill.continueRun bs s (1+bits.length)).hidden :=
        FeedbackComposition.observe_eq bs (fun _ state => state.hidden) (Nat.add_assoc _ _ _) _ _
          (FeedbackComposition.continue_add bs s 1 bits.length)
      exact heq.trans (congrArg (fun k => (Prefill.continueRun bs s k).hidden) (by simp; omega))
    exact ⟨d,z,hd,hCompose.symm.trans he,hz,fun i hi => (hframe i hi).trans (hkeep i hi)⟩

/-- The first empty probe leaves the accumulated value intact and exports
both status ports at zero. The caller may now consume the normalized result. -/
theorem horner_exit_from_stack {p t : ℕ} (L : Layout p) (eps K : ℚ) (heps : 0 < eps) (hK : 0 < K)
    (s : FeedbackPrefix.State (consumerNetwork L eps K heps) t) (v : Vec p) {a A accum : ℝ}
    (ha : 0 < a) (hs : s.hidden = a • pair v) (bits : List Bool) (hA : A ∈ Set.Icc 0 1)
    (hy : accum ∈ Set.Icc 0 1) (hv : EncodedPorts L v bits A accum) :
    let out := (Prefill.continueRun (consumerNetwork L eps K heps) s (bits.length+1)).hidden
    ∃ b : ℝ, ∃ w : Vec p, 0 < b ∧ out = b • pair w ∧
      EncodedPorts L w [] A (F4EncodedPopGate.reference A bits accum) ∧
      w (popLayout L).tags.one = 0 ∧ w (popLayout L).tags.zero = 0 ∧
      ∀ i, Protected L i → w i = v i := by
  intro out
  let bs := consumerNetwork L eps K heps
  let mid := Prefill.continueRun bs s bits.length
  obtain ⟨d,z,hd,hMid,hz,hframe⟩ := consumer_until_empty L eps K heps hK s v ha hs bits hA hy hv
  have hUpper := (F4EncodedPopGate.repeat_full bits hA hy).2.2
  obtain ⟨b,hb,hOut,_,hkeep⟩ := horner_pass_refines L eps K heps hK mid z hd hMid hz.1
  obtain ⟨hw,hone,hzero⟩ := pop_empty_ports L z hA.2 hUpper hz
  have hCompose : (Prefill.continueRun bs mid 1).hidden = out :=
    FeedbackComposition.observe_eq bs (fun _ state => state.hidden) (Nat.add_assoc _ _ _) _ _
      (FeedbackComposition.continue_add bs s bits.length 1)
  exact ⟨b,_,hb,hCompose.symm.trans hOut,hw,hone,hzero,fun i hi => (hkeep i hi).trans (hframe i hi)⟩

open F4ReciprocalBitStream

theorem raw_captured_A_range {p n : ℕ} (L : Layout p) (eps c : ℚ) (next : Fin 15)
    (heps : 0 < eps) (hc : -1 ≤ (c : ℝ) ∧ (c : ℝ) ≤ 1) (hn : 2 ≤ n)
    (seed : Phys p) (bits : Fin n → Bool) :
    let raw := (F4ReturnInitPC.rawState L eps c next heps seed bits (DispatchMergeReadEntry.steps p+3+1)).hidden
    normalized L raw (obsA L) ∈ Set.Icc 0 1 := by
  intro raw
  let q := F4ReturnInitPC.ratioPC
  let K := DispatchMergeBudget.gain L (23/100) eps q
  let terminal := DispatchMergeReadEntry.terminal L eps K c q heps seed bits
  have hlink := (raw_horner_entry L eps c next heps hc hn seed bits).2.2.2.2.1
  change normalized L raw (obsA L) = normalized L (F4ReturnInitPC.rawRead L eps c next heps seed bits)
    (DispatchMergeMarkers.reg L 15) at hlink
  rw [hlink]
  constructor
  · unfold normalized
    rw [F4ReturnInitPC.raw_read_eq L eps c next heps hc hn seed bits]
    obtain ⟨r,hrlo,_,he,hw⟩ := DispatchMergeQuery.raw_profile L eps c q heps hc hn seed bits
    obtain ⟨d,hd,hpair,_⟩ := DispatchMergeObservation.result_pair L eps K c (23/100) q heps
      (DispatchMergeBudget.gain_pos L (23/100) eps q heps) _ _ hw.ready r he
    rw [hpair]
    change 0 ≤ d * (r * _ + _) / (d * (r * _ + _))
    have hh : DispatchMergeReadEntry.logical L c n (h L) = 1 := hw.carrier
    have ho : DispatchMergeObservation.observed L eps K c (23/100) q heps terminal (h L) = 0 :=
      DispatchMergeAnchor.observations_carrier_zero L eps K c (23/100) q heps terminal
    change 0 ≤ d*(r*DispatchMergeReadEntry.logical L c n (DispatchMergeMarkers.reg L 15) +
      DispatchMergeObservation.observed L eps K c (23/100) q heps terminal (DispatchMergeMarkers.reg L 15)) /
      (d*(r*DispatchMergeReadEntry.logical L c n (h L)+
        DispatchMergeObservation.observed L eps K c (23/100) q heps terminal (h L)))
    rw [hh,ho]
    simp only [DispatchMergeReadEntry.logical,mul_one,add_zero,
      (DispatchMergeObservation.old_observations_zero L (SeedEntry.endpoint L.base c n)
        (SeedCounter.rounds p 0+1)).1,mul_zero,zero_add]
    exact div_nonneg (mul_nonneg hd.le
      (DispatchMergeRange.observed_range L eps c q heps hc hn seed bits).1.1)
      (mul_nonneg hd.le (by linarith))
  · obtain ⟨_,a,v,_,_,hv,_,_,_,_,hA,_⟩ := F4ReturnInitPC.raw_ratio_entry L eps c next heps hc hn seed bits
    unfold normalized
    rw [← hA]
    exact (hv.box (obsA L)).2

/-- Conditional physical consumer. Its input hypotheses name a separate
two-block feedback state, a positive carrier and the three loaded ports.
The word and the multiplicand are computed from the raw caller above. -/
theorem loaded_stream_writeback {p n : ℕ} (L : Layout p) (eps c : ℚ) (next : Fin 15)
    (heps : 0 < eps) (hc : -1 ≤ (c : ℝ) ∧ (c : ℝ) ≤ 1) (hn : 2 ≤ n)
    (seed : Phys p) (bits : Fin n → Bool) (fuel : ℕ) (hfuel : 2*(n+2).log2+3 ≤ fuel)
    (totalTail : List Glyph) (tail : Records) (K : ℚ) (hK : 0 < K) :
    let raw := (F4ReturnInitPC.rawState L eps c next heps seed bits (DispatchMergeReadEntry.steps p+3+1)).hidden
    let A := normalized L raw (obsA L)
    let u := digitBudget n (readAnchorBits p n) (DecodePrecisionSchedule.queryBits p n)
    let net := consumerNetwork L eps K heps
    ∃ s, divideFingerprint p (normalized L raw (fingerprintPort L)) fuel totalTail tail = some (.reciprocal s) ∧
    ∀ {k : ℕ} (entry : FeedbackPrefix.State net k) (v : Vec p) {a : ℝ},
      0 < a → entry.hidden = a • pair v → EncodedPorts L v s.bits A 0 →
      let out := (Prefill.continueRun net entry (u+1)).hidden
      0 < out (.inl (h L)) ∧
      normalized L out (y L) = A * ((2^u/n : ℕ) : ℝ)/((2^u : ℕ) : ℝ) ∧
      normalized L out (popLayout L).tags.stack = 0 ∧
      normalized L out (popLayout L).tags.one = 0 ∧ normalized L out (popLayout L).tags.zero = 0 ∧
      ∀ i, Protected L i → normalized L out i = v i := by
  intro raw A u net
  obtain ⟨s,hs,_,_,hlen,_,_,_,_,_,href⟩ := raw_quotient_stream L eps c next heps hc hn seed bits fuel hfuel totalTail tail
  have hlen' : s.bits.length = u := hlen
  have hA : A ∈ Set.Icc 0 1 := raw_captured_A_range L eps c next heps hc hn seed bits
  refine ⟨s,hs,?_⟩
  intro k entry v a ha hentry hv out
  obtain ⟨b,w,hb,hw,hports,hone,hzero,hframe⟩ :=
    horner_exit_from_stack L eps K heps hK entry v ha hentry s.bits hA (by constructor <;> norm_num) hv
  rw [hlen'] at hw
  change out = b • pair w at hw
  obtain ⟨hwh,_,hwy,hws⟩ := hports
  have ratio (i : Fin p) : normalized L out i = w i :=
    RepeatCallerHandoff.coordinate_ratio (h L) i w hb hwh out hw
  refine ⟨?_, (ratio _).trans (hwy.trans href), (ratio _).trans hws,
    (ratio _).trans hone, (ratio _).trans hzero, fun i hi => (ratio i).trans (hframe i hi)⟩
  rw [hw]
  change 0 < b * w (h L)
  rwa [hwh,mul_one]


end Coconut.F4SameRunHornerInit.LoadedConsumer
