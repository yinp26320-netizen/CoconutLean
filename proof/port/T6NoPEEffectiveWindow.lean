import T5UniformSingleTape

/-! NoPE, §2.2 and Corollary 6. The observation bound is an independent input.
The run and its cache are those of the standard finite-window evaluator. -/
namespace CoconutDecember.T6NoPEEffectiveWindow

open I4 I10 J3 J5 PEJ5KVOnline PEJ5KVRow PEJ5WindowMachineTime
open PEJ6StandardOnlineTrajectory PEJ6QuadraticWindowGain PEJ6CertifiedPositionWindow
open PET1NoDeadlineRE (tokenAt rawAt_eq_tokenAt)
open PET1EffectiveWindow.Arithmetic
open PET1EffectiveWindow (closedScan_computable closedScan_iff Snapshot blank pack unpack
  record cacheAt RowInput rowIndex rowIndex_comp tokenAt_computable pastKV
  past_key_comp past_value_comp)
open T5UniformSingleTape (numerical Observed windowBit Admissible)
open scoped BigOperators
local instance : Primcodable ℚ := rationalPrimcodable

abbrev Word := List Bool
variable {d L : ℕ} {net : Fin L → LayerWeights d} (D : Recognizer net)

/-- Keeping the height of the physical prompt separate from the precision parameter
is essential even on the empty word. -/
theorem precision (hn : D.encoding = .none) (w : Word) (i : ℕ) :
    rowPrecision D.a 1 (Schedule145.lengthArg D.encoding w) i =
      D.a * ((w.length+2)^8+i) := by
  rw [hn]
  exact Schedule145.nope_precision w D.a i

private abbrev arg (w : Word) := Schedule145.lengthArg .none w

private theorem arg_computable : Computable arg := by
  have h : Computable (fun w : Word => rowPrecision 1 8 w.length 0) :=
    (PET1NoDeadlineRE.Effective.rowPrecision_primrec 1 8).to_comp.comp
      Computable.list_length (Computable.const 0)
  apply (Primrec.nat_sub.to_comp.comp h (Computable.const 2)).of_eq
  intro w
  simp [arg, Schedule145.lengthArg, Schedule145.base, Schedule145.exponent, eosRow, rowPrecision]

private def input (w : Word) :=
  PEJ5FramedOnlineEvaluator.referenceInputs .none D.a 1 (arg w) D.embedding (events w)

private theorem run_eq (hn : D.encoding = .none) (w : Word) (k : ℕ) :
    numerical D w k =
      runOnline net (fun _ => noPERadius D.embedding) D.bias D.eps false D.a 1 (arg w)
        D.dmax (input D w) k := by
  simp only [numerical, radii, position, hn]
  rfl

/-- A previous cell is read exactly as it was born, with no new rounding. -/
theorem cache_persists (w : Word) {s t : ℕ} (hst : s ≤ t)
    {u : State net s} {v : State net t}
    (hu : numerical D w s = some u) (hv : numerical D w t = some v)
    (j : Fin L) (h : Fin (net j).headCount) (i : Fin s) :
    v.cache j h (i.castLE hst) = u.cache j h i ∧ v.birth j h (i.castLE hst) = u.birth j h i :=
  PEJ5KVSavedError.runOnline_cache_persists net (radii D w) D.bias D.eps (position D w).pe
    D.a 1 (Schedule145.lengthArg D.encoding w) D.dmax
    (PEJ5FramedOnlineEvaluator.referenceInputs (position D w) D.a 1
      (Schedule145.lengthArg D.encoding w) D.embedding (events w)) hst hu hv j h i

private def rowPlan (w : Word) (k : ℕ) (j : Fin L) : ℕ × ℚ :=
  headWritePlan false (rowPrecision D.a 1 (arg w) (k+1)) D.dmax
    (modelEvalConstant net D.eps (noPERadius D.embedding))
    (modelFactors net D.eps (noPERadius D.embedding)) j

private theorem rowPlan_computable (j : Fin L) : Computable₂ (fun w k => rowPlan D w k j) := by
  let C := modelEvalConstant net D.eps (noPERadius D.embedding)
  let M := modelFactors net D.eps (noPERadius D.embedding)
  have hq : Computable (fun z : Word × ℕ => rowPrecision D.a 1 (arg z.1) (z.2+1)) :=
    (PET1NoDeadlineRE.Effective.rowPrecision_primrec D.a 1).to_comp.comp
      (arg_computable.comp Computable.fst) (Computable.succ.comp Computable.snd)
  have hu : Computable (fun z : Word × ℕ => rowUnit (rowPrecision D.a 1 (arg z.1) (z.2+1))) :=
    rationalDiv_primrec.to_comp.comp (Computable.const 1)
      (rationalPow_primrec.to_comp.comp (Computable.const 2) hq)
  have hbits := Primrec.nat_add.to_comp.comp hq (Computable.const (noPEGuard D.dmax C M))
  have htol := rationalDiv_primrec.to_comp.comp
    (rationalDiv_primrec.to_comp.comp hu (Computable.const C)) (Computable.const (M j))
  exact hbits.pair htol

/-- A sample consists of the whole hidden vector and just the newly written KV cells.
The serialization and arithmetic are shared with the geometric effective-window proof. -/
def sample (w : Word) (k : ℕ) : Snapshot d L :=
  ((numerical D w (k+1)).map record).getD (blank d L)

private theorem sample_record {w : Word} {k : ℕ} {s : State net (k+1)}
    (hr : numerical D w (k+1) = some s) : sample D w k = record s := by simp [sample, hr]

private def history (w : Word) (k : ℕ) := (List.range k).map (sample D w)

private theorem history_get (w : Word) {k i : ℕ} (hi : i < k) :
    (history D w k).getD i (blank d L) = sample D w i := by
  simp [history, hi]

private theorem unpack_pack {q v : ℕ} (x : KV q v) : unpack (pack x) = x := by
  cases x with
  | mk key value =>
    unfold unpack pack
    congr 1 <;> funext i <;> simp

private theorem cacheAt_history (w : Word) {k : ℕ} {s : State net k}
    (hr : numerical D w k = some s) : cacheAt k (history D w k) = s.cache := by
  funext j h i
  obtain ⟨old, _, ho, _⟩ := T5UniformSingleTape.hidden_exists D w i.val
  have hp := cache_persists D w (Nat.succ_le_of_lt i.isLt) ho hr j h (Fin.last i.val)
  change unpack (((history D w k).getD i.val (blank d L)).2 j |>.getD h.val ([],[])) = _
  rw [history_get D w i.isLt, sample_record D ho]
  simp only [record, List.getD_eq_getElem?_getD, List.getElem?_ofFn, dif_pos h.isLt, Fin.eta,
    Option.getD_some, unpack_pack]
  exact hp.1.symm

private def prepared (w : Word) (k : ℕ) (hist : List (Snapshot d L)) : Fin d → ℚ :=
  match tokenAt w k with
  | some t => D.embedding t
  | none => (hist.getD (k-1) (blank d L)).1

private theorem prepare_history (w : Word) (k : ℕ) {s : State net k}
    (hr : numerical D w k = some s) :
    (input D w k).prepare s.hidden = some (prepared D w k (history D w k)) := by
  simp only [input, PEJ5FramedOnlineEvaluator.referenceInputs,
    PEJ5FramedOnlineEvaluator.referenceInput, PEJ5FramedOnlineEvaluator.Position.referenceOffset,
    PEJ5FramedOnlineEvaluator.Position.offset, Option.getD_some, events, rawAt_eq_tokenAt]
  cases ht : tokenAt w k with
  | some tok =>
    simp [prepared, ht, PEJ5FramedOnlineEvaluator.Input.toMode, PEJ6OnlineTrajectoryError.numericInput,
      Input.prepare]
  | none =>
    cases k with
    | zero => simp at ht
    | succ k =>
      obtain ⟨s', x, hs, hx⟩ := T5UniformSingleTape.hidden_exists D w k
      rw [hr] at hs
      cases hs
      have hh := history_get D w (Nat.lt_succ_self k)
      rw [sample_record D hr] at hh
      simp only [prepared, ht, Nat.add_sub_cancel, hh, record, hx, Option.getD_some]
      simp [PEJ5FramedOnlineEvaluator.Input.toMode,
        PEJ6OnlineTrajectoryError.numericInput, Input.prepare]

private def layerPrefix (w : Word) (k : ℕ) (hist : List (Snapshot d L)) (t : ℕ) (ht : t ≤ L) :=
  referencePrefix net (noPERadius D.embedding) D.bias D.eps false D.a 1 (arg w) D.dmax
    (cacheAt k hist) (prepared D w k hist) t ht

private def nextSample (w : Word) (hist : List (Snapshot d L)) : Snapshot d L :=
  let out := layerPrefix D w hist.length hist L le_rfl
  (out.hidden, fun j => List.ofFn (fun h => pack (out.cache j h (Fin.last hist.length))))

private theorem nextSample_history (hn : D.encoding = .none) (w : Word) (k : ℕ) :
    nextSample D w (history D w k) = sample D w k := by
  have hlen : (history D w k).length = k := by simp [history]
  have hprev : ∃ s, numerical D w k = some s := by
    cases k with
    | zero => exact ⟨PEJ5KVOnline.empty net, rfl⟩
    | succ k =>
      obtain ⟨s, _, hs, _⟩ := T5UniformSingleTape.hidden_exists D w k
      exact ⟨s, hs⟩
  obtain ⟨s, hs⟩ := hprev
  have hr := hs
  rw [run_eq D hn] at hr
  have hg := runOnline_onGrid _ _ _ _ _ _ _ _ _ _ k hr
  unfold sample
  rw [run_eq D hn, runOnline, hr]
  simp only [bind, Option.bind]
  rw [step_eq_reference _ _ _ _ _ _ _ _ _ _ hg]
  unfold referenceStep
  rw [prepare_history D w k hs]
  unfold nextSample
  rw [hlen]
  unfold layerPrefix
  rw [cacheAt_history D w hs]
  rfl

/- The snapshot recursion below uses the same finite encodings and component
algorithms as PET1LinearRecognition. NoPE has zero offset, a fixed radius,
and the noPEGuard plan at every layer. -/
private def previousCoordinate (i : Fin d) (z : RowInput d L) : ℚ :=
  (z.2.getD (rowIndex z-1) (blank d L)).1 i

private theorem previous_comp (i : Fin d) : Computable (@previousCoordinate d L i) := by
  have hn : Computable (fun z : RowInput d L => rowIndex z - 1) :=
    Primrec.nat_sub.to_comp.comp rowIndex_comp (Computable.const 1)
  have hs : Computable (fun z : RowInput d L => z.2.getD (rowIndex z-1) (blank d L)) :=
    (Primrec.list_getD (blank d L)).to_comp.comp Computable.snd hn
  exact (Computable.fin_app (n := d) (σ := ℚ)).comp (Computable.fst.comp hs) (Computable.const i)

private def baseCoordinate (i : Fin d) (z : RowInput d L) : ℚ :=
  Option.casesOn (tokenAt z.1 (rowIndex z)) (previousCoordinate i z) (fun t => D.embedding t i)

private theorem embedding_comp (i : Fin d) : Computable (fun t => D.embedding t i) := by
  let tbl : Fin 4 → ℚ := fun t => D.embedding t i
  exact (Computable.fin_app (n := 4) (σ := ℚ)).comp (g := fun _ : Fin 4 => tbl)
    (h := id) (Computable.const tbl) Computable.id

private theorem base_comp (i : Fin d) : Computable (baseCoordinate D i) :=
  Computable.option_casesOn (g := fun (_ : RowInput d L) t => D.embedding t i)
    (tokenAt_computable.comp Computable.fst rowIndex_comp) (previous_comp i)
    ((embedding_comp D i).comp Computable.snd).to₂

private theorem prepared_comp (i : Fin d) :
    Computable (fun z : RowInput d L => prepared D z.1 (rowIndex z) z.2 i) := by
  apply (base_comp D i).of_eq
  intro z
  unfold prepared baseCoordinate
  cases tokenAt z.1 (rowIndex z) <;> rfl

private def planAt (j : Fin L) (z : RowInput d L) := rowPlan D z.1 (rowIndex z) j

private theorem planAt_comp (j : Fin L) : Computable (planAt D j) :=
  (rowPlan_computable D j).comp Computable.fst rowIndex_comp

private def liveKV (j : Fin L) (h : Fin (net j).headCount) (x : RowInput d L → Fin d → ℚ)
    (z : RowInput d L) (i : ℕ) : KV ((net j).heads h).qkDim ((net j).heads h).valueDim :=
  if i = rowIndex z then roundKV (planAt D j z).1 (projectKV ((net j).heads h) (x z)) else pastKV j h z i

private theorem live_eq_write (j : Fin L) (h : Fin (net j).headCount) (x : RowInput d L → Fin d → ℚ)
    (z : RowInput d L) (i : Fin (rowIndex z+1)) :
    liveKV D j h x z i.val = writeCache (planAt D j z).1
      (cacheAt (rowIndex z) z.2 j h) (projectKV ((net j).heads h) (x z)) i := by
  refine Fin.lastCases ?_ (fun ix => ?_) i
  · simp [liveKV]
  · simp [liveKV, Nat.ne_of_lt ix.isLt, pastKV, cacheAt]

private theorem live_key_comp (j : Fin L) (h : Fin (net j).headCount) {x : RowInput d L → Fin d → ℚ}
    (hx : ∀ c, Computable fun z => x z c) (c : Fin ((net j).heads h).qkDim) :
    Computable₂ (fun z i => (liveKV D j h x z i).key c) := by
  let W := (net j).heads h
  have test : Computable (fun p : RowInput d L × ℕ => decide (p.2 = rowIndex p.1)) := Primrec.eq.decide.to_comp.comp Computable.snd (rowIndex_comp.comp Computable.fst)
  have hf := PET1EffectiveWindow.Tail.roundDown_computable.comp (Computable.fst.comp (planAt_comp D j))
    (PET1EffectiveWindow.Tail.rationalAffine_comp W.WK W.bK hx c)
  apply (Computable.cond test (hf.comp Computable.fst) (past_key_comp j h c)).of_eq
  rintro ⟨z,i⟩
  by_cases he : i = rowIndex z <;> simp [liveKV, he, roundKV, projectKV, W]

private theorem live_value_comp (j : Fin L) (h : Fin (net j).headCount) {x : RowInput d L → Fin d → ℚ}
    (hx : ∀ c, Computable fun z => x z c) (c : Fin ((net j).heads h).valueDim) :
    Computable₂ (fun z i => (liveKV D j h x z i).value c) := by
  let W := (net j).heads h
  have test : Computable (fun p : RowInput d L × ℕ => decide (p.2 = rowIndex p.1)) := Primrec.eq.decide.to_comp.comp Computable.snd (rowIndex_comp.comp Computable.fst)
  have hf := PET1EffectiveWindow.Tail.roundDown_computable.comp (Computable.fst.comp (planAt_comp D j))
    (PET1EffectiveWindow.Tail.rationalAffine_comp W.WV W.bV hx c)
  apply (Computable.cond test (hf.comp Computable.fst) (past_value_comp j h c)).of_eq
  rintro ⟨z,i⟩
  by_cases he : i = rowIndex z <;> simp [liveKV, he, roundKV, projectKV, W]

private def projected (j : Fin L) (h : Fin (net j).headCount)
    (x : RowInput d L → Fin d → ℚ) (z : RowInput d L) :=
  let R := noPERadius D.embedding
  certifiedProjectedOnline ((net j).heads h) (R j) (x z)
    false D.a 1 (arg z.1) D.dmax (modelEvalConstant net D.eps R)
    (modelFactors net D.eps R) j (cacheAt (rowIndex z) z.2 j h)

private theorem projected_comp (j : Fin L) (h : Fin (net j).headCount) {x : RowInput d L → Fin d → ℚ}
    (hx : ∀ c, Computable fun z => x z c) (lane : Fin ((net j).heads h).valueDim) :
    Computable (fun z => (projected D j h x z).2 lane) := by
  let W := (net j).heads h
  have hV : Computable (fun _ : RowInput d L => (W.bounds (noPERadius D.embedding j)).V) :=
    Computable.const _
  have hc := PET1EffectiveWindow.Head.certifiedHead_comp rowIndex_comp (Computable.snd.comp (planAt_comp D j)) hV
    (PET1EffectiveWindow.Tail.rationalAffine_comp W.WQ W.bQ hx) (live_key_comp D j h hx) (live_value_comp D j h hx) lane
  apply hc.of_eq
  intro z
  change certifiedHead _ _ _ (fun i : Fin (rowIndex z+1) => liveKV D j h x z i.val) lane = _
  have eqc : (fun i : Fin (rowIndex z+1) => liveKV D j h x z i.val) = _ :=
    funext (live_eq_write D j h x z)
  rw [eqc]
  rfl

private def before (t : ℕ) (ht : t ≤ L) (z : RowInput d L) : Fin d → ℚ :=
  (layerPrefix D z.1 (rowIndex z) z.2 t ht).hidden

private theorem before_comp (t : ℕ) (ht : t ≤ L) (i : Fin d) :
    Computable (fun z => before D t ht z i) := by
  induction t generalizing i with
  | zero => exact prepared_comp D i
  | succ t ih =>
    let j : Fin L := ⟨t, ht⟩
    let x := before D t (Nat.le_of_succ_le ht)
    have hx : ∀ c, Computable fun z => x z c := ih _
    let W := net j
    let heads := fun z h => (projected D j h x z).2
    let cat := fun z => concatHeads W.valueDims (heads z)
    have hcat (c : Fin (∑ h, W.valueDims h)) : Computable (fun z => cat z c) := by
      let u := (finSigmaFinEquiv (n := W.valueDims)).symm c
      exact projected_comp D j u.1 hx u.2
    have hr (c : Fin d) := rationalAdd_primrec.to_comp.comp (hx c)
      (PET1EffectiveWindow.Tail.rationalAffine_comp W.WO (D.bias j).bO hcat c)
    exact PET1EffectiveWindow.Tail.rationalLayerTail_comp W (D.bias j) D.eps (decide (j.val+1=L))
      (planAt_comp D j) hr i

private theorem current_packed_comp (j : Fin L) (h : Fin (net j).headCount) :
    Computable (fun z : RowInput d L =>
      pack ((layerPrefix D z.1 (rowIndex z) z.2 L le_rfl).cache j h (Fin.last (rowIndex z)))) := by
  let x := before D j.val j.isLt.le
  have hx : ∀ c, Computable fun z => x z c := before_comp D j.val j.isLt.le
  have hk c := (live_key_comp D j h hx c).comp Computable.id rowIndex_comp
  have hv c := (live_value_comp D j h hx c).comp Computable.id rowIndex_comp
  apply ((Computable.list_ofFn hk).pair (Computable.list_ofFn hv)).of_eq
  intro z
  unfold layerPrefix
  rw [referencePrefix_cache]
  exact congrArg pack (live_eq_write D j h x z (Fin.last (rowIndex z)))

private theorem nextSample_computable : Computable₂ (nextSample D) :=
  (finComputable (before_comp D L le_rfl)).pair
    (finComputable (fun j => Computable.list_ofFn (current_packed_comp D j)))


/-- Primitive row algorithms are composed by strong recursion over the actual
indexed history. In particular this is uniform in the raw word and row number. -/
theorem sample_computable (hn : D.encoding = .none) : Computable₂ (sample D) :=
  Computable.nat_strong_rec _ (Computable.option_some.comp₂ (nextSample_computable D))
    (fun w k => congrArg some (nextSample_history D hn w k))

def stored (w : Word) (k : ℕ) : Fin d → ℚ := (sample D w k).1

theorem stored_eq {w : Word} {k : ℕ} {s : State net (k+1)} {x : Fin d → ℚ}
    (hs : numerical D w (k+1) = some s) (hx : s.hidden = some x) :
    stored D w k = x := by simp [stored, sample_record D hs, record, hx]

theorem storedCoordinate_computable (hn : D.encoding = .none) (j : Fin d) :
    Computable₂ (fun w k => stored D w k j) :=
  Computable.fin_app.comp (Computable.fst.comp (sample_computable D hn)) (Computable.const j)

/-! ## The inclusive window and the unrestricted search -/

theorem observed_iff (w : Word) (s : ℕ) :
    Observed D w s ↔ D.threshold ≤ stored D w (w.length+1+s) D.coordinate := by
  have hrow : eosRow w + s = w.length+1+s+1 := by unfold eosRow; omega
  unfold Observed
  rw [hrow]
  obtain ⟨u, x, hu, hx⟩ := T5UniformSingleTape.hidden_exists D w (w.length+1+s)
  rw [stored_eq D hu hx]
  simp [hu, hx]

theorem readAt_computable (hn : D.encoding = .none) :
    Computable₂ (T5UniformSingleTape.readAt D) := by
  have hi : Computable (fun x : Word × ℕ => x.1.length + 1 + x.2) :=
    Primrec.nat_add.to_comp.comp (Computable.succ.comp (Computable.list_length.comp Computable.fst))
      Computable.snd
  have hw := storedCoordinate_computable D hn D.coordinate
  apply (rationalLE_primrec.decide.to_comp.comp (Computable.const D.threshold)
    (hw.comp Computable.fst hi)).of_eq
  rintro ⟨w,s⟩
  apply Bool.eq_iff_iff.mpr
  rw [T5UniformSingleTape.readAt_iff, observed_iff, decide_eq_true_iff]

/-- The arguments are independent. There is no constraint relating H to the word length. -/
theorem windowBit_computable (hn : D.encoding = .none) :
    Computable₂ (windowBit D) := by
  apply (closedScan_computable _ (readAt_computable D hn)).of_eq
  rintro ⟨w,H⟩
  apply Bool.eq_iff_iff.mpr
  rw [closedScan_iff, T5UniformSingleTape.windowBit_iff]
  simp only [T5UniformSingleTape.readAt_iff]

/-- The framed evaluator scans the same stored observations in one prefix. -/
theorem answer_eq_windowBit (hn : D.encoding = .none) (w : Word) (H : ℕ) :
    Schedule145.answer D w H = windowBit D w H := by
  have hv : D.Valid := by simp [Recognizer.Valid, hn]
  apply Bool.eq_iff_iff.mpr
  rw [Schedule145.answer_iff D w hv, T5UniformSingleTape.windowBit_iff]
  rfl

theorem answer_computable (hn : D.encoding = .none) :
    Computable₂ (Schedule145.answer D) := by
  apply (windowBit_computable D hn).of_eq
  exact fun ⟨w,H⟩ => (answer_eq_windowBit D hn w H).symm

theorem answer_iff (hn : D.encoding = .none) (w : Word) (H : ℕ) :
    Schedule145.answer D w H = true ↔ ∃ s ≤ H, Observed D w s := by
  rw [answer_eq_windowBit D hn, T5UniformSingleTape.windowBit_iff]

theorem eos_only (hn : D.encoding = .none) (w : Word) :
    Schedule145.answer D w 0 = true ↔ Observed D w 0 := by
  rw [answer_eq_windowBit D hn, T5UniformSingleTape.eos_only]

theorem last_equal (hn : D.encoding = .none) (w : Word) (H : ℕ)
    {u : State net (eosRow w+H)} {x : Fin d → ℚ}
    (hu : numerical D w (eosRow w+H) = some u) (hx : u.hidden = some x)
    (he : x D.coordinate = D.threshold) : Schedule145.answer D w H = true :=
  (answer_iff D hn w H).mpr ⟨H, le_rfl, u, x, hu, hx, he.ge⟩

open PET1NoDeadlineRE.Search

theorem search_partrec (hn : D.encoding = .none) :
    Partrec (runUntilAcceptance (Schedule145.answer D)) :=
  Partrec.rfind (answer_computable D hn).partrec.to₂

/-- The least successful horizon is the first high row, counted from EOS. -/
theorem first_hit (hn : D.encoding = .none) (w : Word) (t : ℕ) :
    t ∈ runUntilAcceptance (Schedule145.answer D) w ↔
      Observed D w t ∧ ∀ j < t, ¬ Observed D w j := by
  rw [finds_first, answer_iff D hn]
  constructor
  · rintro ⟨⟨i,hi,hit⟩,prior⟩
    have miss (j : ℕ) (hj : j < t) (h : Observed D w j) : False := by
      have yes := (answer_iff D hn w j).mpr ⟨j, le_rfl, h⟩
      rw [prior j hj] at yes
      contradiction
    have eq := le_antisymm hi (le_of_not_gt (fun h => miss i h hit))
    exact ⟨eq ▸ hit, miss⟩
  · rintro ⟨ht,hprior⟩
    refine ⟨⟨t,le_rfl,ht⟩,fun j hj => Bool.eq_false_iff.mpr ?_⟩
    intro yes
    obtain ⟨i,hij,hi⟩ := (answer_iff D hn w j).mp yes
    exact hprior i (hij.trans_lt hj) hi

/-- Section 2.2 without a deadline, on exactly the coordinates of the T5 run. -/
def Recognizes (low : ℚ) (language : Word → Prop) : Prop :=
  low < D.threshold ∧
  (∀ w, language w → ∃ s, Observed D w s) ∧
  ∀ w, ¬ language w → ∀ s, ∀ u x,
    numerical D w (eosRow w+s) = some u → u.hidden = some x → x D.coordinate ≤ low

variable {low eps : ℚ} {language : Word → Prop}

theorem negative (hn : D.encoding = .none) (hr : Recognizes D low language)
    (w : Word) (hw : ¬ language w) :
    (∀ H, Schedule145.answer D w H = false) ∧
      ¬ (runUntilAcceptance (Schedule145.answer D) w).Dom := by
  have miss (H : ℕ) : Schedule145.answer D w H = false := by
    apply Bool.eq_false_iff.mpr
    intro yes
    obtain ⟨s, _, u, x, hu, hx, high⟩ := (answer_iff D hn w H).mp yes
    exact (not_le_of_gt hr.1) (high.trans (hr.2.2 w hw s u x hu hx))
  refine ⟨miss, ?_⟩
  rw [accepts_iff_exists_row]
  simp [miss]

theorem search_dom_iff (hn : D.encoding = .none) (hr : Recognizes D low language) (w : Word) :
    (runUntilAcceptance (Schedule145.answer D) w).Dom ↔ language w := by
  constructor
  · intro yes
    by_contra hw
    exact (negative D hn hr w hw).2 yes
  · intro hw
    obtain ⟨s,hit⟩ := hr.2.1 w hw
    exact (accepts_iff_exists_row _ _).mpr ⟨s, (answer_iff D hn w s).mpr ⟨s, le_rfl, hit⟩⟩

theorem language_re (hn : D.encoding = .none) (hr : Recognizes D low language) :
    REPred language :=
  (search_partrec D hn).dom_re.of_eq (search_dom_iff D hn hr)

/-- As in T5UniformSingleTape.NoPE, with a fixed stabilizer and a fixed decoder,
but without an input-dependent horizon. -/
def NoDeadlineNoPE (eps : ℚ) (language : Word → Prop) : Prop :=
  ∃ (d L : ℕ) (net : Fin L → LayerWeights d) (D : Recognizer net) (low : ℚ),
    D.encoding = .none ∧ Admissible D eps ∧ Recognizes D low language

/-- The NoPE upper inclusion in Theorem 3 and Corollary 6. -/
theorem nope_subset_re (h : NoDeadlineNoPE eps language) : REPred language := by
  obtain ⟨_, _, _, cfg, _, hn, _, hr⟩ := h
  exact language_re cfg hn hr

namespace Boundary


-- No layers isolate EOS indexing, independent of the magnitude of (n+2)^8.
-- All earlier raw inputs have a larger readout and must be ignored.
private def rawNet : Fin 0 → LayerWeights 1 := Fin.elim0
private def raw (θ : ℚ) : Recognizer rawNet where
  embedding t _ := if t == 3 then -1/4 else 1
  bias j := Fin.elim0 j
  eps := 3/2
  a := 2
  k0 := 1
  dmax := 1
  encoding := .none
  coordinate := 0
  threshold := θ

#guard rowPrecision 2 1 (Schedule145.lengthArg .none []) 2 == 516
#guard rowPrecision 2 1 (Schedule145.lengthArg .none [false,true]) 5 == 131082
#guard windowBit (raw (-1/4)) [] 0
#guard !windowBit (raw 0) [] 3
#guard windowBit (raw (-1/4)) [false, true] 0
#guard !windowBit (raw 0) [false, true] 2
#guard Schedule145.answer (raw (-1/4)) [] 0
#guard !Schedule145.answer (raw 0) [] 1

end Boundary

end CoconutDecember.T6NoPEEffectiveWindow
