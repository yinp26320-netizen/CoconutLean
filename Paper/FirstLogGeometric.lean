import FirstLogRun

/-!
# L.1 for the shared logarithmic-precision state recursion

Specializes the local comparison from PET7FirstEOS (5252986f).
Uses its actual matrices, exact signal and tail estimates. The support
induction below is carried out on the new state sequence, including
the offset and birth grid at each individual position.
-/
namespace CoconutDecember.FirstLog.Geometric

open I4 I10 J5 PEJ5KVOnline PEJ5KVRow PEJ5KVSavedError
open PEJ6OnlineTrajectoryError PEJ6CertifiedPositionWindow PEJ6StandardOnlineTrajectory
open PET7FirstEOS (net bias embedding tokens FIRST half benchmark firstBit benchmarkScore
  benchmark_after firstBit_iff first_signal firstTail_spec firstTail_shape offset_error
  pairedAtR headSignal exactPrefix_eq key_zero value_zero exactFfnResidual_apply
  first_read_abs_le_two)

set_option maxHeartbeats 1200000

def decoder (ε : ℚ) : Decoder (net ε) :=
  ⟨embedding, bias ε, ε, true, 18, 3, 1/4, 1/2⟩

theorem valid {ε : ℚ} (he : 0 < ε) : (decoder ε).Valid :=
  ⟨he, le_rfl, fun _ _ => by change 0 < 9; decide, fun _ _ => by change 9 ≤ 18; decide,
    fun _ _ => by change 9 ≤ 18; decide⟩

theorem paper {ε : ℚ} (he : 0 < ε) : (decoder ε).Paper ε true :=
  ⟨valid he,rfl,rfl,by decide,rfl,fun _ => by change 0 < 2; decide,
    fun _ _ => rfl,fun _ => rfl⟩

private theorem base_gt : (1 : ℚ) < 4 := by norm_num

def run (ε : ℚ) (w : List Bool) (i : ℕ) := (decoder ε).run w i
def offsetAt (ε : ℚ) (w : List Bool) (i : ℕ) := (decoder ε).offset w i
def event (ε : ℚ) (w : List Bool) (i : ℕ) := (decoder ε).event w i

private theorem raw_sum (t : Fin 4) :
    (∑ j : Fin 18, (embedding t j : ℝ)) = 0 := by
  rw [← Rat.cast_sum]
  by_cases hb : t = 0
  · simp [embedding, hb, Finset.sum_sub_distrib]
  by_cases hf : t = 2 <;> simp [embedding, hb, hf, Finset.sum_sub_distrib]

private theorem raw_bound (t : Fin 4) (j : Fin 18) : |(embedding t j : ℝ)| ≤ 3 := by
  unfold embedding
  split_ifs <;> norm_num

private theorem raw_r (t : Fin 4) : half (fun j => (embedding t j : ℝ)) 2 = 0 := by
  change ((embedding t 2 : ℝ) - embedding t 11) / 2 = 0
  fin_cases t <;> norm_num [embedding, Fin.ext_iff]

private theorem raw_marker (w : List Bool) {i : ℕ} {t : Fin 4} (ht : tokens w i = some t) :
    half (fun j => (embedding t j : ℝ)) 1 - half (fun j => (embedding t j : ℝ)) 0 / 6 =
      benchmark w i := by
  change ((embedding t 1 : ℝ) - embedding t 10) / 2 -
    ((embedding t 0 : ℝ) - embedding t 9) / 2 / 6 = _
  cases i with
  | zero =>
    change some (0 : Fin 4) = some t at ht
    cases ht
    norm_num [Fin.ext_iff, embedding, benchmark]
  | succ i =>
    cases h : w[i]? with
    | some b =>
      cases b <;> simp [tokens, h] at ht <;> subst t <;> norm_num [Fin.ext_iff, embedding, benchmark, h]
    | none =>
      by_cases hi : i = w.length
      · simp [tokens, hi] at ht
        subst t
        norm_num [Fin.ext_iff, embedding, benchmark, h]
      · simp [tokens, h, hi] at ht

/-- The centered part used to compare a prepared row with the benchmark.
Only the previous local exact output is used at a feedback event. -/
private def Base (w : List Bool) (i : ℕ) (u : Fin 18 → ℝ) : Prop :=
  (∑ j, u j) = 0 ∧ (∀ j, |u j| ≤ 3) ∧ half u 2 = 0 ∧
    half u 1 - half u 0 / 6 = benchmark w i

private theorem feedback_base (w : List Bool) {i : ℕ} (ht : tokens w i = none)
    (u : Fin 18 → ℝ) (hs : ∀ j, j ≠ 3 → j ≠ 12 → u j = 0)
    (hp : u 3 + u 12 = 0) (hb : |u 3| ≤ 3) : Base w i u := by
  have hi : w.length + 1 ≤ i := by
    cases i with
    | zero => cases ht
    | succ j =>
      by_contra! hj
      have hl : j < w.length := by omega
      simp [tokens, List.getElem?_eq_getElem hl] at ht
  have hu : u = fun j => (if j = 3 then u 3 else 0) + (if j = 12 then u 12 else 0) := by
    funext j
    by_cases h : j = 3
    · subst j
      norm_num [Fin.ext_iff]
    by_cases hk : j = 12
    · subst j
      norm_num [Fin.ext_iff]
    simp [h, hk, hs j h hk]
  refine ⟨?_, ?_, ?_, ?_⟩
  · conv_lhs => rw [hu]
    simpa [Finset.sum_add_distrib] using hp
  · intro j
    by_cases hj : j = 3
    · rwa [hj]
    by_cases hk : j = 12
    · rw [hk, show u 12 = -u 3 by linarith, abs_neg]
      exact hb
    rw [hs j hj hk]
    norm_num
  · change (u 2 - u 11) / 2 = 0
    rw [hs 2 (by decide) (by decide), hs 11 (by decide) (by decide)]
    norm_num
  · change (u 1 - u 10)/2 - (u 0 - u 9)/2/6 = _
    rw [hs 1 (by decide) (by decide), hs 10 (by decide) (by decide),
      hs 0 (by decide) (by decide), hs 9 (by decide) (by decide), benchmark_after w hi]
    norm_num

private def Prepared (w : List Bool) (i : ℕ) (x : Fin 18 → ℝ) (c : ℝ) : Prop :=
  |(∑ j, x j) / 18 - benchmarkScore i| ≤ 3/8192 ∧
  |half x 1 - half x 0 / 6 - benchmark w i| ≤ 2/4096 ∧
  |half x 2| ≤ 1/4096 ∧ (∀ j, |x j - c| ≤ 4)

private theorem prepared_of_base {w : List Bool} {i : ℕ} (x u : Fin 18 → ℝ) (c : ℝ)
    (hc : |c - benchmarkScore i| ≤ 1/8192) (hu : Base w i u)
    (hx : ∀ j, |x j - (u j + c)| ≤ 1/8192) : Prepared w i x c := by
  obtain ⟨hs, hb, hr, hv⟩ := hu
  have hh (j : Fin 9) : |half x j - half u j| ≤ 1/8192 := by
    obtain ⟨a,b⟩ := abs_le.mp (hx (Fin.castAdd 9 j))
    obtain ⟨d,e⟩ := abs_le.mp (hx (Fin.natAdd 9 j))
    unfold half
    apply abs_le.mpr
    constructor <;> linarith only [a,b,d,e]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := (Finset.abs_sum_le_sum_abs (fun j => x j - (u j + c)) Finset.univ).trans
      (Finset.sum_le_sum (fun j _ => hx j))
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, hs, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
    obtain ⟨a,b⟩ := abs_le.mp h
    obtain ⟨d,e⟩ := abs_le.mp hc
    apply abs_le.mpr
    constructor <;> norm_num at a b <;> linarith only [a,b,d,e]
  · obtain ⟨a,b⟩ := abs_le.mp (hh 1)
    obtain ⟨d,e⟩ := abs_le.mp (hh 0)
    apply abs_le.mpr
    constructor <;> linarith only [a,b,d,e,hv]
  · have h := hh 2
    rw [hr, sub_zero] at h
    exact h.trans (by norm_num)
  · intro j
    obtain ⟨a,b⟩ := abs_le.mp (hx j)
    obtain ⟨d,e⟩ := abs_le.mp (hb j)
    apply abs_le.mpr
    constructor <;> linarith only [a,b,d,e]

private theorem coord_dist {d : ℕ} (x : Fin d → ℚ) (u : EuclideanSpace ℝ (Fin d))
    {a : ℝ} (h : dist (realVector x) u ≤ a) (j : Fin d) : |(x j : ℝ) - u j| ≤ a := by
  rw [← Real.dist_eq]
  exact (PiLp.dist_apply_le (realVector x) u j).trans h


theorem offsetAt_bound (ε : ℚ) (w : List Bool) (i : ℕ) :
    |(offsetAt ε w i : ℝ) - benchmarkScore i| ≤ 1/8192 := by
  have h := offset_error ((decoder ε).model w i) 4 base_gt i
  have he : exactWindow_offset 4 i = benchmarkScore i := by
    norm_num [exactWindow_offset, benchmarkScore, PEGeometricReference.offset, neg_mul]
  rw [he] at h
  have hp : rowPrecision ((decoder ε).model w i).a ((decoder ε).model w i).k0
      ((decoder ε).model w i).len (i+1) = bits w.length (i+1) := precision _ _
  rw [hp] at h
  exact h.trans ((div_le_div_of_nonneg_right (unit_bound w.length (i+1))
    (by norm_num : (0:ℝ) ≤ 2)).trans (by norm_num))

private theorem actual_row {ε : ℚ} (he : 0 < ε) (w : List Bool) {i : ℕ}
    {next : State (net ε) (i+1)} (hn : run ε w (i+1) = some next) :
    ∃ (prev : State (net ε) i) (x z : Fin 18 → ℚ),
      run ε w i = some prev ∧ (event ε w i).prepare prev.hidden = some x ∧
      next.hidden = some z ∧
      dist (realVector z) (exactPrefix (net ε) (bias ε) ε prev.cache (realVector x) 1 le_rfl)
        ≤ 1/8192 ∧
      next.birth 0 0 (Fin.last i) = currentBirth (net := net ε)
        ((decoder ε).radius i) ε true (bits w.length (i+1)) 0 w.length 18 i 0 ∧
      |((next.cache 0 0 (Fin.last i)).key 0 : ℝ) - (∑ j, (x j : ℝ))/18| ≤ 1/8192 ∧
      |((next.cache 0 0 (Fin.last i)).value 0 : ℝ) -
        (half (fun j => (x j : ℝ)) 1 - half (fun j => (x j : ℝ)) 0/6)| ≤ 1/8192 := by
  obtain ⟨prev, x, z, hp, hx, hz, herr, hkv⟩ :=
    (decoder ε).local_update (valid he) (by decide) hn
  have hu : (rowUnit (bits w.length (i+1)) : ℝ) / 2 ≤ 1/8192 :=
    (div_le_div_of_nonneg_right (unit_bound w.length (i+1))
      (by norm_num : (0:ℝ) ≤ 2)).trans (by norm_num)
  obtain ⟨hb,hk,hv⟩ := hkv 0 0
  refine ⟨prev,x,z,hp,hx,hz,herr.trans hu,hb,?_,?_⟩
  · rw [← key_zero (fun j => (x j : ℝ))]
    exact coord_dist _ _ (hk.trans hu) 0
  · rw [← value_zero (fun j => (x j : ℝ))]
    exact coord_dist _ _ (hv.trans hu) 0

/-- For feedback the comparison vector is the preceding *local* exact output.
Its support and pairing are independent of the size or sign of the head read. -/
private theorem prepared_at {ε : ℚ} (he : 0 < ε) (w : List Bool) {i : ℕ}
    {prev : State (net ε) i} {x : Fin 18 → ℚ} (hp : run ε w i = some prev)
    (hx : (event ε w i).prepare prev.hidden = some x) :
    Prepared w i (fun j => (x j : ℝ)) (offsetAt ε w i) := by
  have hc := offsetAt_bound ε w i
  cases ht : tokens w i with
  | some t =>
    have hx' : (fun j => embedding t j + offsetAt ε w i) = x := by
      have hr : event ε w i = .raw (fun j => embedding t j + offsetAt ε w i) := by
        simp only [event, Decoder.event, standardMode, Decoder.model, decoder, ht, numericInput, offsetAt]
      rw [hr] at hx
      exact Option.some.inj hx
    subst x
    apply prepared_of_base _ (fun j => (embedding t j : ℝ)) _ hc
      ⟨raw_sum t, raw_bound t, raw_r t, raw_marker w ht⟩
    intro j
    norm_num
  | none =>
    cases i with
    | zero => cases ht
    | succ k =>
      obtain ⟨before,u,z,_,_,hz,herr,_⟩ := actual_row he w hp
      have hf : event ε w (k+1) = .feedback (offsetAt ε w (k+1)) := by
        simp only [event, Decoder.event, standardMode, Decoder.model, decoder, ht, numericInput, offsetAt]
      rw [hf,hz] at hx
      have heq : (fun j => z j + offsetAt ε w (k+1)) = x := Option.some.inj hx
      subst x
      rw [exactPrefix_eq] at herr
      let a := realVector u + pairedAtR (headSignal ε before.cache (realVector u))
      let y := exactLayerTail (net ε 0) (bias ε 0) ε a
      have hs := firstTail_shape (net ε 0) (bias ε 0) ε (by exact_mod_cast he)
        (exactFfnResidual_apply ε) a
      have hu : Base w (k+1) (WithLp.ofLp y) :=
        feedback_base w ht _ hs.1 hs.2.1 hs.2.2
      apply prepared_of_base _ _ _ hc hu
      intro j
      rw [Rat.cast_add, add_sub_add_right_eq_sub]
      exact coord_dist z y herr j

/-- Read a physical record where it was born, then transport it without
re-rounding to the observation prefix. The record keeps its original grid. -/
theorem saved_lanes {ε : ℚ} (he : 0 < ε) (w : List Bool) {i : ℕ}
    {out : State (net ε) i} (hrun : run ε w i = some out) (j : Fin i) :
    out.birth 0 0 j = currentBirth (net := net ε) ((decoder ε).radius j.val)
      ε true (bits w.length (j.val+1)) 0 w.length 18 j.val 0 ∧
    |((out.cache 0 0 j).key 0 : ℝ) - benchmarkScore j.val| ≤ 2 * (1/4096 : ℝ) ∧
    |((out.cache 0 0 j).value 0 : ℝ) - benchmark w j.val| ≤ 3 * (1/4096 : ℝ) := by
  obtain ⟨born, _, hborn, _⟩ := (decoder ε).exists_hidden w j.val
  obtain ⟨prev, x, _, hprev, hx, _, _, hb, hk, hv⟩ := actual_row he w hborn
  obtain ⟨hmean,hval,_⟩ := prepared_at he w hprev hx
  have hkeep := (decoder ε).persists
    (show j.val + 1 ≤ i from j.isLt) hborn hrun 0 0 (Fin.last j.val)
  have hcache : out.cache 0 0 j = born.cache 0 0 (Fin.last j.val) := hkeep.1
  refine ⟨hkeep.2.trans hb, ?_, ?_⟩
  · rw [hcache]
    exact (abs_sub_le _ _ _).trans ((add_le_add hk hmean).trans (by norm_num))
  · rw [hcache]
    exact (abs_sub_le _ _ _).trans ((add_le_add hv hval).trans (by norm_num))

/-- All the scores and values seen by the exact row on the incoming
record, including the fresh projection of the current position. -/
private theorem head_gap {ε : ℚ} (he : 0 < ε) (w : List Bool) {i : ℕ}
    (hi : w.length + 2 ≤ i + 1) {prev : State (net ε) i} {x : Fin 18 → ℚ}
    (hp : run ε w i = some prev) (hx : (event ε w i).prepare prev.hidden = some x) :
    let z := realVector x + pairedAtR (headSignal ε prev.cache (realVector x))
    (∀ j, |z j - (offsetAt ε w i : ℝ)| ≤ 8) ∧
    (firstBit w = true → 1/32 < (z 2 - z 11)/2) ∧
    (firstBit w = false → (z 2 - z 11)/2 < -(1/32 : ℝ)) := by
  let u := fun j => (x j : ℝ)
  let score : Fin (i+1) → ℝ := Fin.snoc (fun k => ((prev.cache 0 0 k).key 0 : ℝ))
    ((∑ k, u k) / 18)
  let value : Fin (i+1) → ℝ := Fin.snoc (fun k => ((prev.cache 0 0 k).value 0 : ℝ))
    (half u 1 - half u 0 / 6)
  obtain ⟨hm, hv, hr, hu⟩ := prepared_at he w hp hx
  have hs (j : Fin (i+1)) : |score j - benchmarkScore j.val| ≤ 2 * (1/4096 : ℝ) := by
    refine Fin.lastCases ?_ (fun k => ?_) j
    · rw [show score (Fin.last i) = (∑ k, u k) / 18 by simp [score]]
      exact hm.trans (by norm_num)
    · rw [show score k.castSucc = ((prev.cache 0 0 k).key 0 : ℝ) by simp [score]]
      exact (saved_lanes he w hp k).2.1
  have ht (j : Fin (i+1)) : |value j - benchmark w j.val| ≤ 3 * (1/4096 : ℝ) := by
    refine Fin.lastCases ?_ (fun k => ?_) j
    · rw [show value (Fin.last i) = half u 1 - half u 0 / 6 by simp [value]]
      exact hv.trans (by norm_num)
    · rw [show value k.castSucc = ((prev.cache 0 0 k).value 0 : ℝ) by simp [value]]
      exact (saved_lanes he w hp k).2.2
  let a := headSignal ε prev.cache (realVector x)
  have ha : |a| ≤ 2 := first_read_abs_le_two score value ht
  have hw (j : Fin 18) : |pairedAtR a j| ≤ 2 := by
    change |if j = 2 then a else if j = 11 then -a else 0| ≤ 2
    split_ifs
    · exact ha
    · rwa [abs_neg]
    · norm_num
  let z := realVector x + pairedAtR a
  have hz : (z 2 - z 11)/2 = half u 2 + PEGeometricHeadError.laneSum score value := by
    change (u 2 + a - (u 11 + -a))/2 = (u 2 - u 11)/2 + a
    ring
  refine ⟨?_, ?_⟩
  · intro j
    change |u j + pairedAtR a j - (offsetAt ε w i : ℝ)| ≤ 8
    rw [add_sub_right_comm]
    exact (abs_add_le _ _).trans ((add_le_add (hu j) (hw j)).trans (by norm_num))
  · change (firstBit w = true → 1 / 32 < (z 2 - z 11) / 2) ∧
      (firstBit w = false → (z 2 - z 11) / 2 < -(1/32 : ℝ))
    rw [hz]
    exact first_signal hi score value hs ht (half u 2) hr

/-- The *stored* positive-half output at EOS or any later position.
The strict inequalities give slack for the inclusive decision convention. -/
theorem stored_gap {ε : ℚ} (he : 0 < ε) (w : List Bool) {i : ℕ}
    (hi : w.length + 2 ≤ i + 1) {out : State (net ε) (i+1)} {z : Fin 18 → ℚ}
    (hr : run ε w (i+1) = some out) (hz : out.hidden = some z) :
    (firstBit w = true → 1/2 < z 3) ∧ (firstBit w = false → z 3 < 1/4) := by
  obtain ⟨prev,x,z',hp,hx,hz',herr,_⟩ := actual_row he w hr
  have hsame := Option.some.inj (hz'.symm.trans hz)
  subst z'
  obtain ⟨hrange,hpos,hneg⟩ := head_gap he w hi hp hx
  let a := realVector x + pairedAtR (headSignal ε prev.cache (realVector x))
  have htail := firstTail_spec (net ε 0) (bias ε 0) ε (by exact_mod_cast he)
    (exactFfnResidual_apply ε) a (offsetAt ε w i) hrange
  rw [exactPrefix_eq] at herr
  obtain ⟨hl,hu⟩ := abs_le.mp (coord_dist _ _ herr 3)
  constructor
  · intro hb
    have h := htail.2.2.2.1 (hpos hb).le
    have h' : (1:ℝ)/2 < (z 3 : ℝ) := by linarith only [hl,h]
    have hr' : ((1/2 : ℚ) : ℝ) < (z 3 : ℝ) := by push_cast; exact h'
    exact Rat.cast_lt.mp hr'
  · intro hb
    have h := htail.2.2.2.2 (hneg hb).le
    have h' : (z 3 : ℝ) < (1:ℝ)/4 := by linarith only [hu,h]
    have hr' : (z 3 : ℝ) < ((1/4 : ℚ) : ℝ) := by push_cast; exact h'
    exact Rat.cast_lt.mp hr'


theorem stored_all {ε : ℚ} (he : 0 < ε) (w : List Bool) (s : ℕ) :
    (FIRST w → (1:ℚ)/2 < (decoder ε).read w s) ∧
    (¬ FIRST w → (decoder ε).read w s < (1:ℚ)/4) := by
  let i := w.length + 1 + s
  have hi : w.length + 2 + s = i+1 := by dsimp [i]; omega
  obtain ⟨out,z,hr,hz⟩ := (decoder ε).exists_hidden w i
  have eq : (decoder ε).read w s = z 3 := by
    rw [Decoder.read,Decoder.obs,hi,hr,Option.bind_some,hz]
    rfl
  obtain ⟨hp,hn⟩ := stored_gap he w (by omega : w.length+2 ≤ i+1) hr hz
  rw [eq]
  refine ⟨fun h => hp ((firstBit_iff w).mpr h), fun h => hn ?_⟩
  cases hb : firstBit w with
  | false => rfl
  | true => exact (h ((firstBit_iff w).mp hb)).elim

theorem first_geometric {ε : ℚ} (he : 0 < ε) :
    let D := decoder ε
    D.Valid ∧ D.Recognizes none ∧ D.Recognizes (some (fun _ => 0)) ∧
    (∀ w, FIRST w → D.First w 0) ∧
    (∀ w, ¬ FIRST w → ∀ s, D.read w s < D.low) ∧
    (∀ s, D.read [] s < D.low) ∧ (∀ w H, D.window w H = true ↔ FIRST w) := by
  intro D
  have gap : D.low < D.high := by change (1:ℚ)/4 < 1/2; norm_num
  have pos (w) (h : FIRST w) : D.First w 0 :=
    ⟨((stored_all he w 0).1 h).le, fun _ ht => (Nat.not_lt_zero _ ht).elim⟩
  have neg (w) (h : ¬ FIRST w) (s) : D.read w s < D.low := (stored_all he w s).2 h
  have closed (H : ℕ → ℕ) : D.Recognizes (some H) :=
    ⟨gap, fun w hw => ⟨0,Nat.zero_le _,(pos w hw).1⟩,
      fun w hw s _ => (neg w hw s).le⟩
  exact ⟨valid he, ⟨gap,fun w hw => ⟨0,trivial,(pos w hw).1⟩,
    fun w hw s _ => (neg w hw s).le⟩,closed _,pos,neg,neg [] (by simp [FIRST]),
    fun w H => D.decision (closed fun _ => H) w⟩

end CoconutDecember.FirstLog.Geometric
