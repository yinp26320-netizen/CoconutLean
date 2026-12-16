import PEJ5WindowMachineTime

namespace CoconutDecember.PEJ5NativeLayerTail.Shape

open PEJ5WindowMachineTime.PhysicalLayer (Job runHead)
open PEJ3ScoreTape (Cell Cursor encodeWord encodeRows encodeRows_cons)
open PEJ3BirthValueTape (SignedWord)
open PEJ3TapeWrite (writeRight writeCells writeCells_spec)
open PEJ3FixedTape
open PEJ3FramedHeadBitTime
open PEJ3CacheRoundCodes (RationalWord)
open PEJ3PhysicalHorner

private def push (start : Cursor) (xs : List Cell) : Cursor := (writeCells xs start).1

private theorem push_append (start : Cursor) (xs ys : List Cell) :
    push start (xs ++ ys) = push (push start xs) ys := by
  cases start
  simp only [push,writeCells_spec,List.length_append,List.reverse_append,List.append_assoc,List.drop_drop]

private def PartialWord (start now : Cursor) : Prop :=
  ∃ (b : Bool) (xs : List Bool), now = push start (Cell.sign b :: xs.map Cell.bit)

private def FullWord (start now : Cursor) : Prop :=
  ∃ w : SignedWord, now = push start (encodeWord w)

private theorem PartialWord.bit {start now : Cursor} (h : PartialWord start now) (c : Bool) :
    PartialWord start (writeRight (.bit c) now) := by
  obtain ⟨b,xs,rfl⟩ := h
  refine ⟨b,xs ++ [c],?_⟩
  rw [List.map_append,← List.cons_append,push_append]
  rfl

private theorem PartialWord.finish {start now : Cursor} (h : PartialWord start now) :
    FullWord start (writeRight .stop now) := by
  obtain ⟨b,xs,rfl⟩ := h
  refine ⟨(b,xs),?_⟩
  simp only [encodeWord,← List.cons_append,push_append]
  rfl

private def FloorPrefix (start : Cursor) (s : Floor.Config) : Prop :=
  match s.label with
  | .scanRemainder _ _ => s.output = start
  | .ripple _ | .writeStop => PartialWord start s.output
  | .halt => FullWord start s.output
  | .reject => True

private theorem tick_prefix {start : Cursor} {s : Floor.Config} (h : FloorPrefix start s) :
    FloorPrefix start (Floor.tickLeft s).1 := by
  cases e : s.label with
  | scanRemainder negative seen =>
    simp only [FloorPrefix,e] at h
    cases z : s.remainder.left with
    | nil => simp [FloorPrefix,Floor.tickLeft,e,z]
    | cons c rest =>
      cases c <;> simp only [FloorPrefix,Floor.tickLeft,e,z] <;> try trivial
      · exact ⟨negative,[],by rw [h]; rfl⟩
  | ripple carry =>
    simp only [FloorPrefix,e] at h
    cases z : s.quotient.left with
    | nil => simp [FloorPrefix,Floor.tickLeft,e,z]
    | cons c rest =>
      cases c <;> simp only [FloorPrefix,Floor.tickLeft,e,z] <;> try trivial
      · cases carry
        · exact h.finish
        · exact h.bit true
      · exact h.bit _
  | writeStop =>
    simp only [FloorPrefix,e] at h
    simpa only [FloorPrefix,Floor.tickLeft,e] using h.finish
  | halt | reject => simpa only [Floor.tickLeft,e] using h

private theorem floor_word {start : Cursor} {s out : Floor.Config} {paid : Floor.Traffic}
    (p : FloorPrefix start s) (h : Floor.runLeft s = some (out,paid)) :
    FullWord start out.output := by
  induction s using Floor.runLeft.induct generalizing out paid with
  | case1 s done =>
    rw [Floor.runLeft,dif_pos done] at h
    cases Option.some.inj h
    simpa only [FloorPrefix,done] using p
  | case2 s done bad =>
    rw [Floor.runLeft,dif_neg done,dif_pos bad] at h
    contradiction
  | case3 s done bad now =>
    rename_i ih
    rw [Floor.runLeft,dif_neg done,dif_neg bad] at h
    dsimp only at h
    obtain ⟨⟨final,later⟩,tail,eq⟩ := Option.map_eq_some_iff.mp h
    cases eq
    exact ih (tick_prefix p) tail

private theorem division_word {negative : Bool}
    {num mass gMarks sMarks ns ds den wide trial rem quotient output : Cursor}
    {out : PEJ3PhysicalGridDivision.Result}
    (h : PEJ3PhysicalGridDivision.run negative num mass gMarks sMarks ns ds den wide trial rem
      quotient output = some out) : FullWord output out.division.result.floor.output := by
  unfold PEJ3PhysicalGridDivision.run at h
  obtain ⟨op,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨div,hd,h⟩ := Option.bind_eq_some_iff.mp h
  cases Option.some.inj h
  unfold PEJ3PhysicalDivider.runPreparedStopped at hd
  obtain ⟨⟨prepared,work⟩,_,hd⟩ := Option.bind_eq_some_iff.mp hd
  obtain ⟨res,hr,hd⟩ := Option.bind_eq_some_iff.mp hd
  cases Option.some.inj hd
  unfold Floor.runSignedStopped at hr
  obtain ⟨⟨division,dw⟩,_,hr⟩ := Option.bind_eq_some_iff.mp hr
  obtain ⟨⟨rounded,fw⟩,hf,hr⟩ := Option.bind_eq_some_iff.mp hr
  cases Option.some.inj hr
  exact floor_word (s := Floor.initial negative division.quotient division.remainder output) rfl hf

open PEJ3PhysicalLaneDivision (Workspace)
open PEJ3FixedTape.WeightedDot

private theorem complete_word {n k d common : ℕ} {lane : Fin d} {fuel : List Unit}
    {cache weight gMarks sMarks : Cursor} {numLayout massLayout : DotTape.Layout}
    {banks : Product.Banks} {work : Workspace} {out : Complete}
    (h : runComplete n k lane common fuel cache weight numLayout massLayout banks
      gMarks sMarks work = some out) : FullWord work.output out.next.workspace.output := by
  unfold runComplete at h
  obtain ⟨num,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨mass,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨div,hd,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨next,hn,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨nn,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨nm,_,h⟩ := Option.bind_eq_some_iff.mp h
  cases Option.some.inj h
  unfold resetGrid at hn
  dsimp only at hn
  obtain ⟨⟨a,b,c⟩,_,hn⟩ := Option.bind_eq_some_iff.mp hn
  cases Option.some.inj hn
  unfold divideTerms at hd
  obtain ⟨first,_,hd⟩ := Option.bind_eq_some_iff.mp hd
  obtain ⟨second,_,hd⟩ := Option.bind_eq_some_iff.mp hd
  split at hd
  · contradiction
  · exact division_word hd

private theorem schedule_words {n k d common : ℕ} {fuel : List Unit}
    {gMarks sMarks : Cursor} {schedule : List (Fin d)}
    {start : ScheduleState} {out : ScheduleResult}
    (h : runSchedule n k common fuel gMarks sMarks schedule start = some out) :
    ∃ ws : List SignedWord, ws.length = schedule.length ∧
      out.state.grid.output = push start.grid.output (encodeRows ws) := by
  induction schedule generalizing start out with
  | nil =>
    rw [runSchedule] at h
    cases Option.some.inj h
    exact ⟨[],rfl,rfl⟩
  | cons lane rest ih =>
    rw [runSchedule] at h
    obtain ⟨one,ho,h⟩ := Option.bind_eq_some_iff.mp h
    dsimp only at h
    obtain ⟨after,ha,h⟩ := Option.bind_eq_some_iff.mp h
    cases Option.some.inj h
    obtain ⟨w,hw⟩ := complete_word ho
    obtain ⟨ws,hlen,hend⟩ := ih ha
    refine ⟨w :: ws,congrArg Nat.succ hlen,?_⟩
    change after.state.grid.output = _
    change after.state.grid.output = push one.next.workspace.output (encodeRows ws) at hend
    rw [hend,hw,encodeRows_cons,push_append]

private theorem rows_written {n k d common : ℕ} {fuel : List Unit}
    {cache weightEnd : Cursor} {grid : List Unit} {gMarks sMarks : Cursor}
    {numLayout massLayout : DotTape.Layout} {banks : Product.Banks}
    {work : Workspace} {tail : List Cell} {out : RowResult d}
    (h : runRowsFromEnd n k d common fuel cache weightEnd grid gMarks sMarks numLayout massLayout
      banks work ⟨[],tail⟩ = some out) :
    ∃ q : Fin d → SignedWord, out.output = (Output.writeRows grid (List.ofFn q) ⟨[],tail⟩).cursor := by
  unfold runRowsFromEnd at h
  dsimp only at h
  obtain ⟨done,hs,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨read,_,h⟩ := Option.bind_eq_some_iff.mp h
  cases Option.some.inj h
  obtain ⟨ws,len,eq⟩ := schedule_words hs
  rw [List.length_finRange] at len
  let q (i : Fin d) : SignedWord := ws[i.val]'(len.symm ▸ i.isLt)
  have list : List.ofFn q = ws := by
    rw [← List.ofFn_getElem (xs := ws)]
    cases len
    rfl
  refine ⟨q,?_⟩
  change writeRight Cell.endRows done.state.grid.output = _
  change done.state.grid.output = push (Output.writeGrid grid ⟨[],tail⟩).1 (encodeRows ws) at eq
  rw [eq,list,Output.writeGrid_eq,Output.writeRows_spec]
  change writeRight .endRows (push (push ⟨[],tail⟩ _) (encodeRows ws)) = _
  rw [← push_append]
  change push (push ⟨[],tail⟩ _) [Cell.endRows] = _
  rw [← push_append]
  exact congrArg Prod.fst (writeCells_spec _ _ _)

/-- Successful physical division emits precisely one framed signed word for each lane.
The shared grid is the one chosen by this very run, with the original output suffix. -/
theorem runHead_written {n k d : ℕ} {j : Job n k d} {t : RationalWord}
    {out : TapeHead.Physical.Result d} (h : runHead j t = some out) :
    ∃ q : Fin d → SignedWord, out.tail.lanes.output =
      (Output.writeRows out.chosen.gridRead.markers (List.ofFn q) ⟨[],j.outputTail⟩).cursor := by
  unfold runHead at h
  dsimp only at h
  exact rows_written (TapeHead.Physical.seams_of_run h).2.2.lanes

theorem runHead_shape {n k d : ℕ} {j : Job n k d} {t : RationalWord}
    {out : TapeHead.Physical.Result d} (h : runHead j t = some out) :
    ∃ (g : List Unit) (q : Fin d → SignedWord), out.tail.lanes.output =
      (Output.writeRows g (List.ofFn q) ⟨[],j.outputTail⟩).cursor :=
  ⟨_,runHead_written h⟩

end CoconutDecember.PEJ5NativeLayerTail.Shape

namespace CoconutDecember.PEJ5NativeLayerTail.Width

open I4 I10 J4 J5 PEJ5WindowMachineTime
open PEJ5WindowMachineTime.ScaleRoot PEJ5WindowMachineTime.RationalRoot
open PEJ5WindowMachineTime.LayerOutputResidual (Fits maxWidth affine_scan_bound scanStep)
open PEJ5WindowMachineTime.LayerFrames (Tail Frame wordMoments wordMoments_spec momentsWidth
  moments_scan_bound normalizeLane ffnFrame ffnWords ffnWords_spec ffn_scan_bound ffnScratchWidth)
open PEJ3BitSubtract (value)
open PEJ3BitMultiply (mul mul_length_le)
open PEJ3BitAdd (add add_length_le)
open PEJ3FramedHeadBitTime.Precision
open PEJ3CacheRoundCodes (RationalWord wordCells roundData roundData_correct)
open PEJ3AffineToBirthCache (Arithmetic affineCoordinate affineCoordinate_spec readHidden readHidden_framed)
open PEJ5FramedRowAndCache (HiddenAt emit emit_framed fractionOf fractionOf_positive fractionOf_value)
open PEJ3ScoreTape (Cursor Cell)

private theorem widen {w : RationalWord} {M B : ℕ} (h : Fits w M) (le : M ≤ B) :
    Fits w B := ⟨h.1.trans le,h.2.trans le⟩

private theorem search_length (x y : Word) (k : ℕ) :
    ((search x 1 k y).getD ⟨[],[],0⟩).markers.length ≤ k := by
  induction k generalizing y with
  | zero => simp only [search]; split <;> exact Nat.le_refl 0
  | succ k ih =>
    rw [search]
    split
    · exact Nat.zero_le _
    · specialize ih (shift 1 y)
      cases he : search x 1 k (shift 1 y) with
      | none => exact Nat.zero_le _
      | some out =>
        rw [he] at ih
        exact Nat.succ_le_succ ih

theorem count_length (x y : Word) : (count x y).markers.length ≤ x.length :=
  search_length x y _

theorem raised_length {e b : RationalWord} {B : ℕ} (he : Fits e B) (hb : Fits b B) :
    (raised e b).1.length ≤ 7*B+1 ∧ (raised e b).2.1.length ≤ 7*B := by
  let d := mul b.denominator b.denominator
  let n := mul b.numerator.2 b.numerator.2
  let p := mul e.numerator.2 d
  let q := mul n e.denominator
  have wd : d.length ≤ 3*B := (mul_length_le _ _).trans (by have := hb.2; omega)
  have wn : n.length ≤ 3*B := (mul_length_le _ _).trans (by have := hb.1; omega)
  have wp : p.length ≤ 7*B := (mul_length_le _ _).trans (by have := he.1; omega)
  have wq : q.length ≤ 7*B := (mul_length_le _ _).trans (by have := he.2; omega)
  have dd : (mul e.denominator d).length ≤ 7*B := (mul_length_le _ _).trans (by have := he.2; omega)
  refine ⟨?_,dd⟩
  dsimp only [raised]
  split
  · exact (add_length_le p q).trans (Nat.succ_le_succ (max_le wp wq))
  · exact Nat.succ_le_succ dd

theorem tolerance_length {b t : RationalWord} {B l : ℕ} (hb : Fits b B) (ht : Fits t B)
    (hl : l ≤ B) : (toleranceCount l b t).markers.length ≤ 5*B+1 := by
  refine (count_length _ _).trans ?_
  rw [shift_length]
  have := (rangeTop_width b).trans (max_le hb.1 hb.2)
  have := mul_length_le (rangeTop b) t.denominator
  have := ht.2
  omega

theorem grid_length {d storage B : ℕ} {t : RationalWord} (last : Bool)
    (hd : (PEJ3WeightEncode.encode d).length ≤ B) (ht : Fits t B) (hs : storage ≤ B) :
    grid last d storage t ≤ 7*B+3 := by
  unfold grid
  split
  · omega
  have hb : (laneBits d t).markers.length ≤ 7*B+2 := by
    refine (count_length _ _).trans ?_
    rw [shift_length]
    have := mul_length_le (PEJ3WeightEncode.encode d) (mul t.denominator t.denominator)
    have := mul_length_le t.denominator t.denominator
    have := ht.2
    omega
  omega

theorem setup_length {e b t a : RationalWord} {B : ℕ}
    (he : Fits e B) (hb : Fits b B) (ht : Fits t B) (ha : Fits a B) :
    (setup e b t a).width ≤ 9*B+1 ∧ (setup e b t a).fuel.length ≤ 13*B+2 := by
  let l := (level e).markers.length
  let u := (upperCount e b).markers.length
  let z := (toleranceCount l b t).markers.length
  have hl : l ≤ B := (count_length _ _).trans he.2
  have hu : u ≤ 7*B+1 := (count_length _ _).trans (raised_length he hb).1
  have hz : z ≤ 5*B+1 := tolerance_length hb ht hl
  change (seed l u z a).width ≤ _ ∧ (stops l u z).markers.length ≤ _
  constructor
  · dsimp only [Seed.width,seed]
    rw [shift_length,shift_length,shift_length]
    have := mul_length_le a.numerator.2 a.denominator
    have := ha.1
    have := ha.2
    omega
  · refine (count_length _ _).trans ?_
    rw [shift_length,List.length_replicate]
    omega

theorem midpoint_exact (f : List Unit) (l u g r : Word)
    (h : value (mul (add l u) (add l u)) = value (twice (twice r))) :
    bisect (() :: f) l u g r = ⟨add l u,twice g⟩ := by
  simp only [bisect,order_eq _ _ h]

theorem bisect_length (f : List Unit) (l u g r : Word) (W : ℕ)
    (hl : l.length ≤ W) (hu : u.length ≤ W) (hg : g.length ≤ W) :
    let z := bisect f l u g r
    z.top.length ≤ W+f.length ∧ z.grid.length ≤ W+f.length := by
  induction f generalizing l u g r W with
  | nil => exact ⟨hu,hg⟩
  | cons tick f ih =>
    have wm := (add_length_le l u).trans (Nat.succ_le_succ (max_le hl hu))
    have w : (twice g).length ≤ W+1 := Nat.succ_le_succ hg
    cases h : order (mul (add l u) (add l u)) (twice (twice r)) with
    | eq =>
      simp only [bisect,h,List.length_cons]
      exact ⟨wm.trans (by omega),w.trans (by omega)⟩
    | lt =>
      simp only [bisect,h,List.length_cons,show W+(f.length+1) = W+1+f.length by omega]
      exact ih _ _ _ _ (W+1) wm (Nat.succ_le_succ hu) w
    | gt =>
      simp only [bisect,h,List.length_cons,show W+(f.length+1) = W+1+f.length by omega]
      exact ih _ _ _ _ (W+1) (Nat.succ_le_succ hl) wm w

theorem inverse_fit (s : Seed) : Fits s.inverse (s.width+s.fuel.length) := by
  have h : max (max s.lo.length s.hi.length) (max s.grid.length s.target.length) ≤ s.width :=
    le_rfl
  obtain ⟨top,g⟩ := bisect_length s.fuel s.lo s.hi s.grid s.target s.width (by omega)
    (by omega) (by omega)
  exact ⟨g,top⟩

theorem execute_width {e b t a : RationalWord} {B : ℕ} {o : Readback}
    (he : Fits e B) (hb : Fits b B) (ht : Fits t B) (ha : Fits a B)
    (pa : 0 < value a.denominator) (h : execute (setup e b t a) = some o) :
    Fits o.word (22*B+4) ∧ o.used ≤ 13*B+2 ∧ o.charge ≤ 2048*(22*B+4)^3 := by
  let s := setup e b t a
  have pos : s.Positive := seed_positive _ _ _ _ pa
  obtain ⟨out,run,eq,ticks,cost⟩ := execute_spec s pos
  have id : out = o := Option.some.inj (run.symm.trans h)
  subst out
  have hw : s.width ≤ 9*B+1 := (setup_length he hb ht ha).1
  have hf : s.fuel.length ≤ 13*B+2 := (setup_length he hb ht ha).2
  rw [eq]
  refine ⟨widen (inverse_fit s) (by omega),ticks.trans hf,?_⟩
  exact (cost.trans (work_cubic _ _)).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))

theorem round_length (s : ℕ) (w : RationalWord) (pd : 0 < value w.denominator) :
    (roundData (List.replicate s ()) w).1.2.length ≤ w.numerator.2.length+s+1 := by
  let q := PEJ3BitDivision.divideGrid w.numerator.1 w.numerator.2 w.denominator (List.replicate s ()) []
  change (PEJ3WeightBitCost.trimBits q.magnitude).length ≤ _
  refine (PEJ3WeightBitCost.trimBits_spec q.magnitude).2.2.1.trans ?_
  obtain ⟨h,k⟩ := PEJ3BitDivision.gridScans_spec w.numerator.1 w.numerator.2 w.denominator
    (List.replicate s ()) [] pd
  rw [h] at k
  simp only [PEJ3BitDivision.scanBound,List.length_nil,List.length_replicate] at k
  unfold q
  omega

theorem normalizeLane_fit {s B : ℕ} {v w : RationalWord} (pd : 0 < value v.denominator)
    (hp : 0 < value w.denominator) (hv : Fits v B) (hw : Fits w B) (hs : s ≤ B) (hB : 1 ≤ B) :
    Fits (normalizeLane s v w).word (maxWidth B 1+B+1) := by
  let scaled := affineCoordinate (d := 1) (fun _ => v) (fun _ => w) (fractionOf 0)
  have a := affineCoordinate_spec (d := 1) (fun _ => v) (fun _ => w)
    (fractionOf 0) (fun _ => pd) (fun _ => hp) (fractionOf_positive _)
  have ws : Fits scaled.word (maxWidth B 1) :=
    (affine_scan_bound (n := 1) _ _ _ B (fun _ => hv) (fun _ => hw)
      (widen (by unfold Fits; decide : Fits (fractionOf 0) 1) hB)).1
  constructor
  · exact (round_length s scaled.word a.1).trans (Nat.succ_le_succ (Nat.add_le_add ws.1 hs))
  · change (List.replicate s false ++ [true]).length ≤ _
    simp only [List.length_append,List.length_replicate,List.length_singleton]
    omega

/-- Same cursor and exact unreduced words as the hidden-frame predicate. -/
def Bounded {d : ℕ} (src : Cursor) (x : Fin d → ℚ) (B : ℕ) : Prop :=
  ∃ (ws : Fin d → RationalWord) (past tail : List Cell),
    src = ⟨past,wordCells ws ++ Cell.endRows :: tail⟩ ∧ (∀ i,0 < value (ws i).denominator) ∧
    (∀ i,(ws i).getValue = x i) ∧ ∀ i,Fits (ws i) B

theorem Bounded.hidden {d B : ℕ} {src : Cursor} {x : Fin d → ℚ} (h : Bounded src x B) :
    HiddenAt src x := by
  obtain ⟨ws,past,tail,rfl,pw,vals,_⟩ := h
  exact ⟨ws,past,tail,rfl,pw,vals⟩

structure Params (d storage : ℕ) (eps : ℚ) (t : RationalWord) (B : ℕ) : Prop where
  dimension : (PEJ3WeightEncode.encode d).length ≤ B
  storage_le : storage ≤ B
  epsilon : Fits (fractionOf eps) B
  tolerance : Fits t B
  invDim : Fits (fractionOf (d : ℚ)⁻¹) B

theorem Params.mono {d storage B C : ℕ} {eps : ℚ} {t : RationalWord}
    (p : Params d storage eps t B) (l : B ≤ C) : Params d storage eps t C :=
  ⟨p.dimension.trans l,p.storage_le.trans l,widen p.epsilon l,widen p.tolerance l,widen p.invDim l⟩

def rootWidth (d B : ℕ) := 22*max B (momentsWidth d B 4)+4
def normWidth (d B : ℕ) := maxWidth (rootWidth d B) 1 + rootWidth d B + 1

theorem normWidth_ge (d B : ℕ) : B ≤ normWidth d B := by
  unfold normWidth rootWidth
  omega

set_option maxHeartbeats 1400000 in
theorem normalizeTape_width {d storage B : ℕ} {eps : ℚ} {t : RationalWord}
    (last : Bool) (he : 0 < eps) (pt : 0 < value t.denominator) (ht : 0 < t.getValue)
    (p : Params d storage eps t B) {src : Cursor} {x : Fin d → ℚ} (h : Bounded src x B) :
    ∃ o, normalizeTape d storage last eps t src = some o ∧
      Bounded o.tape.input (normalizeWithPlan (storage,t.getValue) last eps x) (normWidth d B) := by
  obtain ⟨ws,past,tail,rfl,pw,vals,fw⟩ := h
  let m := wordMoments eps ws
  obtain ⟨_,hc,hb,ha⟩ := wordMoments_spec eps ws pw
  rw [funext vals] at hc hb ha
  have pn : 0 ≤ m.radicand.word.getValue := by
    rw [ha.2]
    unfold radicand
    exact add_nonneg (div_nonneg (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (Nat.cast_nonneg _)) he.le
  obtain ⟨recip,run,den,iv,_,_,_⟩ := setup_spec (fractionOf eps) m.bound.word t m.radicand.word
    (fractionOf_positive _) hb.1 pt ha.1 (by rwa [fractionOf_value]) ht pn
  rw [fractionOf_value,hb.2,ha.2] at iv
  let s := grid last d storage t
  have gs : s = layerGrid last d t.getValue storage := by
    unfold s grid layerGrid
    rw [laneBits_eq d t (by unfold number; exact_mod_cast pt) ht]
  let lanes := Vector.ofFn (fun i : Fin d => normalizeLane s recip.word m.centered[i.val].word)
  have spec (i : Fin d) :
      0 < value lanes[i.val].word.denominator ∧
      lanes[i.val].word.getValue = normalizeWithPlan (storage,t.getValue) last eps x i := by
    have h₁ := lane_spec s recip.word m.centered[i.val].word _ den iv (hc i).1
    simpa only [lanes,Vector.getElem_ofFn,gs,m,(hc i).2,normalizeWithPlan,normalizeOnGrid,
      J4.normalize,sharedDenominator] using h₁
  obtain ⟨_,center,bound,rad,_⟩ := moments_scan_bound eps ws B fw p.epsilon p.invDim
  have l : B ≤ max B (momentsWidth d B 4) := le_max_left _ _
  have r : momentsWidth d B 4 ≤ max B (momentsWidth d B 4) := le_max_right _ _
  have wr : Fits recip.word (rootWidth d B) :=
    (execute_width (widen p.epsilon l) (widen bound r) (widen p.tolerance l)
      (widen rad r) ha.1 run).1
  have ws' : s ≤ rootWidth d B := (grid_length last p.dimension p.tolerance p.storage_le).trans
    (by unfold rootWidth; omega)
  have widths (i : Fin d) : Fits lanes[i.val].word (normWidth d B) := by
    simp only [lanes,Vector.getElem_ofFn]
    exact normalizeLane_fit den (hc i).1 wr (widen (center i) (by unfold rootWidth; omega))
      ws' (by unfold rootWidth; omega)
  unfold normalizeTape
  rw [readHidden_framed ws pw]
  simp only [bind,Option.bind]
  rw [run]
  simp only [pure,emit_framed]
  exact ⟨_,rfl,(fun i : Fin d => lanes[i.val].word),[],[],rfl,fun i => (spec i).1,
    fun i => (spec i).2,widths⟩

structure Weights {d : ℕ} (W : LayerWeights d) (b : LayerBiases W) (B : ℕ) : Prop where
  inMatrix : ∀ j i, Fits (fractionOf (W.W1 j i)) B
  inBias : ∀ j, Fits (fractionOf (b.b1 j)) B
  outMatrix : ∀ i j, Fits (fractionOf (W.W2 i j)) B
  outBias : ∀ i, Fits (fractionOf (b.b2 i)) B

theorem Weights.mono {d B C : ℕ} {W : LayerWeights d} {b : LayerBiases W}
    (w : Weights W b B) (l : B ≤ C) : Weights W b C :=
  ⟨fun j i => widen (w.inMatrix j i) l,fun j => widen (w.inBias j) l,
    fun i j => widen (w.outMatrix i j) l,fun i => widen (w.outBias i) l⟩

def ffnWidth (d n B : ℕ) := max B (maxWidth (ffnScratchWidth d B) (n+1))
def tailWidth (d n B : ℕ) := normWidth d (ffnWidth d n (normWidth d B))

theorem ffnFrame_width {d B : ℕ} {W : LayerWeights d} {b : LayerBiases W}
    (w : Weights W b B) {src : Cursor} {x : Fin d → ℚ} (h : Bounded src x B) :
    ∃ out, ffnFrame W b src = some out ∧
      Bounded out.tape.input (ffnResidual W b x) (ffnWidth d W.ffnDim B) ∧
      out.dataScans ≤ LayerFrames.ffnScanBound d W.ffnDim B := by
  obtain ⟨input,past,tail,rfl,pw,vals,fw⟩ := h
  obtain ⟨fits,scans⟩ := ffn_scan_bound W b input B fw w.inMatrix w.inBias w.outMatrix w.outBias
  have out := ffnWords_spec W b input pw
  simp only [funext vals] at out
  exact ⟨_,LayerFrames.runFrame_spec (ffnWords W b) input pw past tail,
    ⟨(fun i : Fin d => (ffnWords W b input).1[i.val]),[],[],rfl,
      fun i => (out i).1,fun i => (out i).2,fun i => widen (fits i) (le_max_right _ _)⟩,scans⟩

/-- All three intermediate frames retain their literal word bounds, including when
the second normalization emits the final stored row. This is a fact about the
framed evaluator, independent of the finite-control implementation. -/
theorem runTail_width {d storage B : ℕ} {W : LayerWeights d} {b : LayerBiases W}
    {eps : ℚ} {t : RationalWord} (last : Bool)
    (he : 0 < eps) (pt : 0 < value t.denominator) (ht : 0 < t.getValue)
    (p : Params d storage eps t B) (w : Weights W b B) {src : Cursor} {x : Fin d → ℚ}
    (h : Bounded src x B) :
    let x₁ := normalizeWithPlan (storage,t.getValue) false eps x
    let x₂ := ffnResidual W b x₁
    let y := rationalLayerTail W b eps (storage,t.getValue) last x
    ∃ out, runTail W b eps storage t last src = some out ∧
      Bounded out.firstNorm.tape.input x₁ (normWidth d B) ∧
      Bounded out.ffn.tape.input x₂ (ffnWidth d W.ffnDim (normWidth d B)) ∧
      Bounded out.lastNorm.tape.input y (tailWidth d W.ffnDim B) ∧
      HiddenAt out.lastNorm.tape.input y ∧
      out.ffn.dataScans ≤ LayerFrames.ffnScanBound d W.ffnDim (normWidth d B) := by
  obtain ⟨f,hf,vf⟩ := normalizeTape_width false he pt ht p h
  obtain ⟨r,hr,vr,cost⟩ := ffnFrame_width (w.mono (normWidth_ge d B)) vf
  have le : B ≤ ffnWidth d W.ffnDim (normWidth d B) :=
    (normWidth_ge d B).trans (le_max_left _ _)
  obtain ⟨z,hz,vz⟩ := normalizeTape_width last he pt ht (p.mono le) vr
  exact ⟨⟨f,r,z⟩,by simp [runTail,hf,hr,hz],vf,vr,vz,vz.hidden,cost⟩

end CoconutDecember.PEJ5NativeLayerTail.Width

namespace CoconutDecember.PEJ5NativeLayerTail.Width

open PEJ5WindowMachineTime.GeometricClock (bits localWork)
open PEJ5WindowMachineTime.LayerOutputResidual (maxWidth)
open PEJ5WindowMachineTime.LayerFrames (momentsWidth ffnScratchWidth)

private theorem scale_const {r : ℕ} (hr : 1 ≤ r) (a : ℕ) : a ≤ a*r := by
  simpa only [Nat.mul_one] using Nat.mul_le_mul_left a hr

private theorem scale_add {r a b c d : ℕ} (ha : a ≤ c*r) (hb : b ≤ d*r) :
    a+b ≤ (c+d)*r := by
  rw [Nat.add_mul]
  exact Nat.add_le_add ha hb

private theorem scale_mul {r a b : ℕ} (k : ℕ) (ha : a ≤ b*r) :
    k*a ≤ k*b*r := by
  rw [Nat.mul_assoc]
  exact Nat.mul_le_mul_left k ha

private theorem scale_max {r a b c d : ℕ} (ha : a ≤ c*r) (hb : b ≤ d*r) :
    max a b ≤ max c d*r :=
  max_le (ha.trans (Nat.mul_le_mul_right _ (le_max_left _ _)))
    (hb.trans (Nat.mul_le_mul_right _ (le_max_right _ _)))

theorem maxWidth_scale (n : ℕ) {r B C : ℕ} (hr : 1 ≤ r) (h : B ≤ C*r) :
    maxWidth B n ≤ maxWidth C n*r :=
  scale_mul (4^n) (scale_mul 3 (scale_add h (scale_const hr 1)))

theorem momentsWidth_scale (d k : ℕ) {r B C : ℕ} (hr : 1 ≤ r) (h : B ≤ C*r) :
    momentsWidth d B k ≤ momentsWidth d C k*r := by
  induction k with
  | zero => exact scale_add h (scale_const hr 1)
  | succ k ih => exact maxWidth_scale (d+1) hr ih

theorem rootWidth_scale (d : ℕ) {r B C : ℕ} (hr : 1 ≤ r) (h : B ≤ C*r) :
    rootWidth d B ≤ rootWidth d C*r :=
  scale_add (scale_mul 22 (scale_max h (momentsWidth_scale d 4 hr h))) (scale_const hr 4)

theorem normWidth_scale (d : ℕ) {r B C : ℕ} (hr : 1 ≤ r) (h : B ≤ C*r) :
    normWidth d B ≤ normWidth d C*r := by
  have hw := rootWidth_scale d hr h
  exact scale_add (scale_add (maxWidth_scale 1 hr hw) hw) (scale_const hr 1)

theorem ffnWidth_scale (d n : ℕ) {r B C : ℕ} (hr : 1 ≤ r) (h : B ≤ C*r) :
    ffnWidth d n B ≤ ffnWidth d n C*r := by
  have hw : ffnScratchWidth d B ≤ ffnScratchWidth d C*r :=
    scale_max (maxWidth_scale d hr h) (scale_add h (scale_const hr 1))
  exact scale_max h (maxWidth_scale (n+1) hr hw)

theorem tailWidth_scale (d n : ℕ) {r B C : ℕ} (hr : 1 ≤ r) (h : B ≤ C*r) :
    tailWidth d n B ≤ tailWidth d n C*r :=
  normWidth_scale d hr (ffnWidth_scale d n hr (normWidth_scale d hr h))

/-- Evaluating the same dimension-dependent width expression at the constant
input multiplier gives a uniform multiplier for the complete layer tail. -/
theorem tailWidth_bits (d n : ℕ) {J Q B C : ℕ} (h : B ≤ C * bits J Q) :
    tailWidth d n B ≤ tailWidth d n C * bits J Q :=
  tailWidth_scale d n (by unfold bits; omega) h

theorem cubic_localWork (k : ℕ) {J Q B C : ℕ} (hj : 0 < J) (h : B ≤ C * bits J Q) :
    k * (B+1)^3 ≤ k * (C+1)^3 * localWork J Q := by
  have hr : 1 ≤ bits J Q := by unfold bits; omega
  have hb := scale_add h (scale_const hr 1)
  have h₃ : bits J Q ^ 3 ≤ localWork J Q := by
    unfold localWork
    calc
      _ ≤ bits J Q ^ 5 := Nat.pow_le_pow_right hr (by decide)
      _ ≤ J * bits J Q ^ 5 := by simpa only [Nat.one_mul] using Nat.mul_le_mul_right (bits J Q ^ 5) hj
      _ ≤ _ := Nat.le_add_right _ _
  calc
    _ ≤ k * ((C+1) * bits J Q)^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hb _)
    _ = k * (C+1)^3 * bits J Q ^ 3 := by rw [mul_pow, Nat.mul_assoc]
    _ ≤ _ := Nat.mul_le_mul_left _ h₃

theorem tailWidth_localWork (d n k : ℕ) {J Q B C : ℕ} (hj : 0 < J) (h : B ≤ C * bits J Q) :
    k * (tailWidth d n B + 1)^3 ≤ k * (tailWidth d n C + 1)^3 * localWork J Q :=
  cubic_localWork k hj (tailWidth_bits d n h)

end CoconutDecember.PEJ5NativeLayerTail.Width

namespace CoconutDecember.PEJ5NativeLayerTail.Width

open I4 I10 J4 J5 PEJ5WindowMachineTime
open PEJ5WindowMachineTime.LayerOutputResidual (Fits maxWidth scanStep affine_scan_bound
  coordinate coordinate_spec residual write write_spec)
open PEJ5WindowMachineTime.GeometricClock (bits localWork)
open PEJ3BitSubtract (value)
open PEJ3CacheRoundCodes (RationalWord)
open PEJ3FramedHeadBitTime
open PEJ3AffineToBirthCache (Arithmetic)
open PEJ5FramedRowAndCache (HiddenAt fractionOf)

/-- Literal received bits, including all high padding. The sign cell and
the high 1 in the unreduced dyadic denominator are not magnitude bits. -/
structure HeadFits {v : ℕ} (head : Output.Consumed v) (B : ℕ) : Prop where
  grid : head.frame.grid ≤ B
  magnitude : ∀ i : Fin v,
    (head.frame.words[i.val]'(by rw [head.laneCount]; exact i.isLt)).2.length ≤ B

/-- One extra input coordinate is the residual. One extra bit allows the
denominator of a lane on grid B, even at grid zero. -/
def woWidth {d : ℕ} (W : LayerWeights d) (B : ℕ) :=
  maxWidth (B+1) ((∑ h, W.valueDims h)+1)

def woScans {d : ℕ} (W : LayerWeights d) (B : ℕ) :=
  d * (((∑ h, W.valueDims h)+1) * scanStep (woWidth W B))

def wholeWidth {d : ℕ} (W : LayerWeights d) (B : ℕ) :=
  tailWidth d W.ffnDim (woWidth W B)

private theorem allowBit {u : RationalWord} {B : ℕ} (h : Fits u B) : Fits u (B+1) :=
  ⟨Nat.le_succ_of_le h.1,Nat.le_succ_of_le h.2⟩

theorem woWidth_ge {d : ℕ} (W : LayerWeights d) (B : ℕ) : B ≤ woWidth W B := by
  have hn : 1 ≤ 4^((∑ h, W.valueDims h)+1) := Nat.one_le_pow _ _ (by decide)
  have := Nat.mul_le_mul_right (3*(B+1+1)) hn
  unfold woWidth maxWidth
  omega

theorem coordinate_width {d B : ℕ} {W : LayerWeights d} {b : LayerBiases W}
    {hidden : Fin d → RationalWord}
    {received : (h : Fin W.headCount) → Output.Consumed (W.valueDims h)}
    (hx : ∀ i, Fits (hidden i) B) (hr : ∀ h, HeadFits (received h) B)
    (ho : ∀ i j, Fits (fractionOf (W.WO i j)) B) (hb : ∀ i, Fits (fractionOf (b.bO i)) B)
    (i : Fin d) :
    let term := coordinate W b hidden received i
    Fits term.word (woWidth W B) ∧ term.scans ≤ ((∑ h, W.valueDims h)+1)*scanStep (woWidth W B) := by
  let lanes (h : Fin W.headCount) (j : Fin (W.valueDims h)) : RationalWord :=
    ⟨(received h).frame.words[j.val]'(by rw [(received h).laneCount]; exact j.isLt),
      List.replicate (received h).frame.grid false ++ [true]⟩
  have good (h : Fin W.headCount) (j : Fin (W.valueDims h)) : Fits (lanes h j) (B+1) := by
    refine ⟨Nat.le_succ_of_le ((hr h).magnitude j),?_⟩
    simp only [lanes,List.length_append,List.length_replicate,List.length_singleton]
    exact Nat.succ_le_succ (hr h).grid
  let coeff := Fin.cons (α := fun _ => RationalWord) (fractionOf 1) (fun j => fractionOf (W.WO i j))
  let joined := concatHeads W.valueDims lanes
  let input := Fin.cons (α := fun _ => RationalWord) (hidden i) joined
  have unit : Fits (fractionOf 1) (B+1) := by
    have a : Fits (fractionOf 1) 1 := by unfold Fits; decide
    exact ⟨a.1.trans (by omega),a.2.trans (by omega)⟩
  have hc (j) : Fits (coeff j) (B+1) :=
    Fin.cases unit (fun k => allowBit (ho i k)) j
  have hi (j) : Fits (input j) (B+1) := by
    refine Fin.cases (allowBit (hx i)) (fun k => ?_) j
    exact good _ _
  exact affine_scan_bound coeff input (fractionOf (b.bO i)) (B+1) hc hi (allowBit (hb i))

private theorem woSum {d : ℕ} (f : Fin d → Arithmetic) (k : ℕ)
    (h : ∀ i, (f i).scans ≤ k) :
    ((List.ofFn f).map Arithmetic.scans).sum ≤ d*k := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [List.ofFn_succ,List.map_cons,List.sum_cons,Nat.succ_mul,Nat.add_comm (d*k)]
    exact Nat.add_le_add (h 0) (ih (fun i => f i.succ) (fun i => h i.succ))

theorem write_bounded {d B : ℕ} {W : LayerWeights d} {b : LayerBiases W}
    {hidden : Fin d → RationalWord}
    {received : (h : Fin W.headCount) → Output.Consumed (W.valueDims h)}
    (hp : ∀ i, 0 < value (hidden i).denominator)
    (hx : ∀ i, Fits (hidden i) B) (hr : ∀ h, HeadFits (received h) B)
    (ho : ∀ i j, Fits (fractionOf (W.WO i j)) B) (hb : ∀ i, Fits (fractionOf (b.bO i)) B) :
    let out := write W b hidden received
    Bounded out.tape.input (residual W b hidden received) (woWidth W B) ∧
      out.booleanScans ≤ woScans W B := by
  obtain ⟨_,tape,_,_,scans⟩ := write_spec W b hidden hp received
  have fit := coordinate_width hx hr ho hb
  have spec := coordinate_spec W b hidden hp received
  constructor
  · refine ⟨(fun i : Fin d => (write W b hidden received).coordinates[i.val].word),
      [],[],tape,?_,?_,?_⟩
    · intro i
      simpa only [write,Vector.getElem_ofFn] using (spec i).1
    · intro i
      simpa only [write,Vector.getElem_ofFn] using (spec i).2
    · intro i
      simpa only [write,Vector.getElem_ofFn] using (fit i).1
  · rw [scans]
    exact woSum _ _ (fun i => (fit i).2)

/-- Connect the actual projection and skip write to the two normalizations.
Only the original hidden words and the received grid and magnitude widths
are input bounds. The projection width is derived inside the proof. -/
theorem write_runTail_width {d storage B : ℕ} {W : LayerWeights d} {b : LayerBiases W}
    {eps : ℚ} {t : RationalWord} (last : Bool)
    (he : 0 < eps) (pt : 0 < value t.denominator) (ht : 0 < t.getValue)
    (p : Params d storage eps t B) (w : Weights W b B)
    {hidden : Fin d → RationalWord}
    {received : (h : Fin W.headCount) → Output.Consumed (W.valueDims h)}
    (hp : ∀ i, 0 < value (hidden i).denominator)
    (hx : ∀ i, Fits (hidden i) B) (hr : ∀ h, HeadFits (received h) B)
    (ho : ∀ i j, Fits (fractionOf (W.WO i j)) B) (hb : ∀ i, Fits (fractionOf (b.bO i)) B) :
    let proj := write W b hidden received
    let x := residual W b hidden received
    let x₁ := normalizeWithPlan (storage,t.getValue) false eps x
    let x₂ := ffnResidual W b x₁
    let y := rationalLayerTail W b eps (storage,t.getValue) last x
    let N := normWidth d (woWidth W B)
    Bounded proj.tape.input x (woWidth W B) ∧ proj.booleanScans ≤ woScans W B ∧
      ∃ out, RationalRoot.runTail W b eps storage t last proj.tape.input = some out ∧
        Bounded out.firstNorm.tape.input x₁ N ∧
        Bounded out.ffn.tape.input x₂ (ffnWidth d W.ffnDim N) ∧
        Bounded out.lastNorm.tape.input y (wholeWidth W B) ∧
        HiddenAt out.lastNorm.tape.input y ∧
        out.ffn.dataScans ≤ LayerFrames.ffnScanBound d W.ffnDim N := by
  obtain ⟨frame,cost⟩ := write_bounded hp hx hr ho hb
  have le := woWidth_ge W B
  exact ⟨frame,cost,runTail_width last he pt ht (p.mono le) (w.mono le) frame⟩

theorem woWidth_scale {d r B C : ℕ} (W : LayerWeights d) (hr : 1 ≤ r) (h : B ≤ C*r) :
    woWidth W B ≤ woWidth W C * r := by
  have le : B+1 ≤ (C+1)*r := by rw [Nat.add_mul,Nat.one_mul]; omega
  exact maxWidth_scale _ hr le

theorem wholeWidth_bits {d J Q B C : ℕ} (W : LayerWeights d) (h : B ≤ C * bits J Q) :
    wholeWidth W B ≤ wholeWidth W C * bits J Q :=
  tailWidth_bits d W.ffnDim (woWidth_scale W (by unfold bits; omega) h)

theorem wholeWidth_localWork {d J Q B C : ℕ} (W : LayerWeights d) (k : ℕ)
    (hj : 0 < J) (h : B ≤ C * bits J Q) :
    k * (wholeWidth W B + 1)^3 ≤ k * (wholeWidth W C + 1)^3 * localWork J Q :=
  cubic_localWork k hj (wholeWidth_bits W h)

/-- The measured projection scan count can be charged directly against J.5. -/
theorem woScans_localWork {d J Q B C : ℕ} (W : LayerWeights d) (hj : 0 < J)
    (h : B ≤ C * bits J Q) :
    woScans W B ≤ (d * ((∑ i, W.valueDims i)+1) * 40) *
      (woWidth W C + 1)^3 * localWork J Q := by
  have le (r : ℕ) : scanStep r ≤ 40*(r+1)^3 := by
    unfold scanStep
    ring_nf
    omega
  let k := d * ((∑ i, W.valueDims i)+1) * 40
  refine le_trans (b := k * (woWidth W B + 1)^3) ?_
    (cubic_localWork k hj (woWidth_scale W (by unfold bits; omega) h))
  unfold woScans k
  simp only [Nat.mul_assoc]
  exact Nat.mul_le_mul_left d (Nat.mul_le_mul_left _ (le _))

end CoconutDecember.PEJ5NativeLayerTail.Width

namespace CoconutDecember.PEJ5NativeLayerTail.Width

open I4 I10
open PEJ5WindowMachineTime.LayerOutputResidual (Fits)
open PEJ5WindowMachineTime.GeometricClock (bits)
open PEJ5FramedRowAndCache (emitHidden emit_framed fractionOf fractionOf_positive fractionOf_value)
open PEJ3BirthValueTape (decodeSigned)
open PEJ3ScoreTape (Cell Cursor encodeWord_length)
open PEJ3BitSubtract (value value_lt_pow)
open PEJ3CacheRoundCodes (RationalWord encodeRational wordCells)

/-- Reduction divides both integer coordinates by a common nonzero factor.
No positivity or nonzero hypothesis is required on the signed numerator. -/
theorem reduced_magnitudes (w : RationalWord) (hd : 0 < value w.denominator) :
    w.getValue.num.natAbs ≤ value w.numerator.2 ∧ w.getValue.den ≤ value w.denominator := by
  let q := w.getValue
  let n := decodeSigned w.numerator
  let d := value w.denominator
  have pos : (d : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hd.ne'
  have eq : Rat.divInt n (d : ℤ) = ⟨q.num,q.den,q.den_nz,q.reduced⟩ := by
    rw [Rat.divInt_eq_div,Int.cast_natCast]
    rfl
  obtain ⟨m,hm,hn,hd'⟩ := Rat.divInt_num_den pos eq
  have hp : 1 ≤ m.natAbs := by omega
  have num : n.natAbs = value w.numerator.2 := by
    unfold n decodeSigned PEJ3BitDivision.signedWord
    split <;> simp
  have p := congrArg Int.natAbs hn
  have t := congrArg Int.natAbs hd'
  rw [num,Int.natAbs_mul] at p
  simp only [Int.natAbs_mul,Int.natAbs_natCast] at t
  change q.num.natAbs ≤ _ ∧ q.den ≤ d
  exact ⟨(Nat.le_mul_of_pos_right _ hp).trans p.ge,(Nat.le_mul_of_pos_right _ hp).trans t.ge⟩

private theorem encode_no_growth {n B : ℕ} {xs : List Bool} (hn : n ≤ value xs)
    (hx : xs.length ≤ B) : (PEJ3WeightEncode.encode n).length ≤ B := by
  have h : value (PEJ3WeightEncode.encode n) < 2^B := by
    rw [PEJ3WeightEncode.encode_value]
    exact (hn.trans_lt (value_lt_pow xs)).trans_le (Nat.pow_le_pow_right (by decide) hx)
  rcases PEJ3WeightEncode.encode_canonical n with he | ⟨low,he⟩
  · rw [he]
    exact Nat.zero_le _
  rw [he,PEJ3BinaryWidths.value_append] at h
  simp only [value,PEJ3BitSubtract.digit,Nat.mul_zero,Nat.add_zero,Nat.mul_one] at h
  rw [he,List.length_append,List.length_singleton]
  by_contra! bad
  have := Nat.pow_le_pow_right (by decide : 0 < 2) (show B ≤ low.length by omega)
  omega

theorem fractionOf_fit {B : ℕ} {w : RationalWord}
    (hd : 0 < value w.denominator) (hw : Fits w B) :
    Fits (fractionOf w.getValue) B := by
  obtain ⟨hn,hd'⟩ := reduced_magnitudes w hd
  exact ⟨encode_no_growth hn hw.1,encode_no_growth hd' hw.2⟩

theorem Bounded.reduced {d B : ℕ} {c : Cursor} {x : Fin d → ℚ}
    (h : Bounded c x B) (i : Fin d) : Fits (fractionOf (x i)) B := by
  obtain ⟨ws,_,_,_,pos,vals,fit⟩ := h
  rw [← vals i]
  exact fractionOf_fit (pos i) (fit i)

theorem Bounded.emit {d B : ℕ} {c : Cursor} {x : Fin d → ℚ} (h : Bounded c x B) :
    Bounded (emitHidden x).input x B := by
  refine ⟨fun i => fractionOf (x i),[],[],?_,fun i => fractionOf_positive _,
    fun i => fractionOf_value _,h.reduced⟩
  simp only [emitHidden,emit_framed]

theorem wordCells_length_le {d B : ℕ} (ws : Fin d → RationalWord) (hw : ∀ i, Fits (ws i) B) :
    (wordCells ws).length ≤ d*(2*B+4) := by
  unfold wordCells
  induction d with
  | zero => simp
  | succ d ih =>
    rw [List.ofFn_succ,List.flatMap_cons,List.length_append,Nat.succ_mul,
      Nat.add_comm (d*(2*B+4))]
    refine Nat.add_le_add ?_ (ih (fun i => ws i.succ) (fun i => hw i.succ))
    simp only [encodeRational,List.length_append,encodeWord_length]
    have := (hw 0).1
    have := (hw 0).2
    omega

private theorem take_before_end (xs : List Cell) :
    ((xs ++ [Cell.endRows]).takeWhile (fun a => a != Cell.endRows)).length ≤ xs.length := by
  induction xs with
  | nil => decide
  | cons a xs ih =>
    rw [List.cons_append,List.takeWhile_cons,List.length_cons]
    split
    · exact Nat.succ_le_succ ih
    · exact Nat.zero_le _

/-- The marker itself is excluded. Each signed numerator and denominator
has exactly two control cells, regardless of sign, padding and zero. -/
theorem Bounded.frameWidth {d B : ℕ} {c : Cursor} {x : Fin d → ℚ} (h : Bounded c x B) :
    ((emitHidden x).input.right.takeWhile (fun a => a != Cell.endRows)).length ≤ d*(2*B+4) := by
  simp only [emitHidden,emit_framed]
  exact (take_before_end _).trans (wordCells_length_le _ h.reduced)

theorem Bounded.frameWidth_bits {d B C J Q : ℕ} {c : Cursor} {x : Fin d → ℚ} (h : Bounded c x B)
    (le : B ≤ C * bits J Q) :
    ((emitHidden x).input.right.takeWhile (fun a => a != Cell.endRows)).length ≤
      d * (2*C+4) * bits J Q := by
  have hr : 1 ≤ bits J Q := by unfold bits; omega
  rw [Nat.mul_assoc]
  refine h.frameWidth.trans (Nat.mul_le_mul_left d ?_)
  rw [Nat.add_mul,Nat.mul_assoc]
  omega

theorem whole_frameWidth_bits {d B C J Q : ℕ} {c : Cursor} {x : Fin d → ℚ} (W : LayerWeights d)
    (h : Bounded c x (wholeWidth W B)) (le : B ≤ C * bits J Q) :
    ((emitHidden x).input.right.takeWhile (fun a => a != Cell.endRows)).length ≤
      d * (2*wholeWidth W C+4) * bits J Q :=
  h.frameWidth_bits (wholeWidth_bits W le)

end CoconutDecember.PEJ5NativeLayerTail.Width

/-!
# Native layer tail for (J.9)

Work ports use the scheduler's own tagged bit stacks. In particular, the
separator is one cell, and both zero magnitudes and leading zero bits
remain distinguishable. Code size is independent of every tape length.
-/

namespace CoconutDecember.PEJ5NativeLayerTail

open PEJ5WindowMachineTime EntryMachine MachineCost Turing
open Function (update)

abbrev Cell := Option Bool
abbrev Tape := List Cell
abbrev Mem (K : Type) := K → Tape

def field (xs : List Bool) : Tape := xs.map some ++ [none]

inductive Cmd (K : Type)
  | skip
  | push (k : K) (c : Cell)
  | pop (k : K)
  | seq (p q : Cmd K)
  | test (k : K) (pred : Option Cell → Bool) (yes no : Cmd K)
  | loop (k : K) (pred : Option Cell → Bool) (body : Cmd K)

variable {K : Type}

inductive Exec [DecidableEq K] : Cmd K → Mem K → Mem K → ℕ → Prop
  | skip (m : Mem K) : Exec .skip m m 1
  | push (m : Mem K) (k : K) (c : Cell) :
      Exec (.push k c) m (update m k (c :: m k)) 1
  | pop (m : Mem K) (k : K) :
      Exec (.pop k) m (update m k (m k).tail) 1
  | seq {p q : Cmd K} {m n r : Mem K} {s t : ℕ} :
      Exec p m n s → Exec q n r t → Exec (.seq p q) m r (s+t)
  | yes {k : K} {pred : Option Cell → Bool} {p q : Cmd K} {m n : Mem K} {s : ℕ} :
      pred (m k).head? = true → Exec p m n s → Exec (.test k pred p q) m n (1+s)
  | no {k : K} {pred : Option Cell → Bool} {p q : Cmd K} {m n : Mem K} {s : ℕ} :
      pred (m k).head? = false → Exec q m n s → Exec (.test k pred p q) m n (1+s)
  | stop {k : K} {pred : Option Cell → Bool} {p : Cmd K} {m : Mem K} :
      pred (m k).head? = false → Exec (.loop k pred p) m m 1
  | more {k : K} {pred : Option Cell → Bool} {p : Cmd K} {m n r : Mem K} {s t : ℕ} :
      pred (m k).head? = true → Exec p m n s → Exec (.loop k pred p) n r t →
      Exec (.loop k pred p) m r (1+s+t)

end CoconutDecember.PEJ5NativeLayerTail

namespace CoconutDecember.PEJ5NativeLayerTail

open Turing PEJ5WindowMachineTime MachineCost EntryMachine
open Function (update)

variable {K I A L S : Type}

/-- Insert a private bank without touching even one symbol of any other
port. A caller may use arbitrary nonempty stacks off the image. -/
noncomputable def overlay (p : K ↪ I) (other : Mem I) (m : Mem K) (i : I) : Tape := by
  classical
  exact if h : ∃ k, p k = i then m h.choose else other i

@[simp] theorem overlay_at (p : K ↪ I) (other : Mem I) (m : Mem K) (k : K) :
    overlay p other m (p k) = m k := by
  classical
  unfold overlay
  split
  next h => rw [p.injective h.choose_spec]
  next h => exact (h ⟨k,rfl⟩).elim

theorem overlay_away (p : K ↪ I) (other : Mem I) (m : Mem K) {i : I} (hi : ∀ k, p k ≠ i) :
    overlay p other m i = other i := by
  classical
  exact dif_neg (by rintro ⟨k,hk⟩; exact hi k hk)

theorem overlay_self (p : K ↪ I) (m : Mem I) : overlay p m (m ∘ p) = m := by
  funext i
  by_cases h : ∃ k, p k = i
  · obtain ⟨k,rfl⟩ := h
    exact overlay_at ..
  · exact overlay_away p m _ fun k e => h ⟨k,e⟩

@[simp] theorem overlay_write [DecidableEq K] [DecidableEq I] (p : K ↪ I)
    (other : Mem I) (m : Mem K) (k : K) (xs : Tape) :
    update (overlay p other m) (p k) xs = overlay p other (update m k xs) := by
  classical
  funext i
  by_cases h : ∃ j, p j = i
  · obtain ⟨j,rfl⟩ := h
    by_cases e : j = k
    · subst j; simp
    · simp [e]
  · have a : ∀ j, p j ≠ i := fun j e => h ⟨j,e⟩
    rw [Function.update_of_ne (a k).symm, overlay_away _ _ _ a, overlay_away _ _ _ a]

def Cmd.rename (p : K ↪ I) : Cmd K → Cmd I
  | .skip => .skip
  | .push k c => .push (p k) c
  | .pop k => .pop (p k)
  | .seq x y => .seq (x.rename p) (y.rename p)
  | .test k f x y => .test (p k) f (x.rename p) (y.rename p)
  | .loop k f x => .loop (p k) f (x.rename p)

theorem Exec.rename [DecidableEq K] [DecidableEq I] {c : Cmd K} {m n : Mem K} {t : ℕ}
    (proof : Exec c m n t) (p : K ↪ I) (other : Mem I) :
    Exec (c.rename p) (overlay p other m) (overlay p other n) t := by
  induction proof with
  | skip => exact .skip _
  | push m k c => simpa only [Cmd.rename,overlay_at,overlay_write] using Exec.push (overlay p other m) (p k) c
  | pop m k => simpa only [Cmd.rename,overlay_at,overlay_write] using Exec.pop (overlay p other m) (p k)
  | seq _ _ ih jh => exact .seq ih jh
  | yes h _ ih => exact .yes (by simpa only [overlay_at] using h) ih
  | no h _ ih => exact .no (by simpa only [overlay_at] using h) ih
  | stop h => exact .stop (by simpa only [overlay_at] using h)
  | more h _ _ ih jh => exact .more (by simpa only [overlay_at] using h) ih jh

namespace Cmd

/-- The number of addresses is a syntactic constant, even for a loop. -/
def span : Cmd K → ℕ
  | .skip | .push .. | .pop .. => 1
  | .seq x y => x.span + y.span
  | .test _ _ x y => 1 + x.span + y.span
  | .loop _ _ x => 1 + x.span

theorem span_pos (x : Cmd K) : 0 < x.span := by
  induction x <;> simp only [span] <;> omega

variable (port : K ↪ Ports A) (pc : ℕ → Labels L)

def goto (l : Labels L) : Stmt A L S :=
  .load (fun r => (none,r.2)) (.goto (fun _ => l))

def branch (k : Ports A) (f : Option Cell → Bool) (yes no : Labels L) : Stmt A L S :=
  .peek k (fun r a => (a,r.2)) (.branch (fun r => f r.1) (goto yes) (goto no))

/-- Both arms are compiled once. The last instruction of a loop body
returns directly to its test. -/
def code : Cmd K → ℕ → Labels L → ℕ → Stmt A L S
  | .skip, _, ret, _ => goto ret
  | .push k c, _, ret, _ => .push (port k) (fun _ => c) (goto ret)
  | .pop k, _, ret, _ => .pop (port k) (fun r _ => r) (goto ret)
  | .seq x y, a, ret, i =>
    if i < a+x.span then x.code a (pc (a+x.span)) i else y.code (a+x.span) ret i
  | .test k f x y, a, ret, i =>
    if i = a then branch (port k) f (pc (a+1)) (pc (a+1+x.span))
    else if i < a+1+x.span then x.code (a+1) ret i else y.code (a+1+x.span) ret i
  | .loop k f x, a, ret, i =>
    if i = a then branch (port k) f (pc (a+1)) ret else x.code (a+1) (pc a) i

def Installed (table : Labels L → Stmt A L S) (cmd : Cmd K) (a : ℕ) (ret : Labels L) : Prop :=
  ∀ i, a ≤ i → i < a+cmd.span → table (pc i) = code port pc cmd a ret i

variable (table : Labels L → Stmt A L S) (other : Mem (Ports A)) (saved : S)

noncomputable def atPC (l : Labels L) (m : Mem K) : Config A L S :=
  ⟨some l,(none,saved),overlay port other m⟩

variable [DecidableEq A] [DecidableEq K]

omit [DecidableEq K] in
theorem test_one {m : Mem K} {k : K} {f : Option Cell → Bool} {u v l : Labels L}
    (inst : table l = branch (port k) f u v) :
    Runs (TM2.step table) (atPC port other saved l m)
      (atPC port other saved (if f (m k).head? then u else v) m) 1 := by
  simp only [Runs, Function.iterate_one, Option.bind_some]
  cases h : f (m k).head? <;> simp [atPC,inst,branch,goto,h]

theorem runs {c : Cmd K} {m n : Mem K} {ticks : ℕ} (exec : Exec c m n ticks)
    (a : ℕ) (ret : Labels L) (inst : Installed port pc table c a ret) :
    Runs (TM2.step table) (atPC port other saved (pc a) m) (atPC port other saved ret n) ticks := by
  induction exec generalizing a ret with
  | skip m =>
    have h := inst a le_rfl (by simp [span])
    simp only [Runs, Function.iterate_one, Option.bind_some]
    simp [atPC,h,code,goto]
  | push m k c =>
    have h := inst a le_rfl (by simp [span])
    simp only [Runs, Function.iterate_one, Option.bind_some]
    simp [atPC,h,code,goto]
  | pop m k =>
    have h := inst a le_rfl (by simp [span])
    simp only [Runs, Function.iterate_one, Option.bind_some]
    simp [atPC,h,code,goto]
  | @seq x y m n r s t _ _ ih jh =>
    refine (ih a (pc (a+x.span)) ?_).thenRun (jh (a+x.span) ret ?_)
    · intro i hi hj
      rw [inst i hi (by simp only [span]; omega), code, if_pos hj]
    · intro i hi hj
      rw [inst i (by omega) (by simp only [span]; omega), code, if_neg (by omega)]
  | @yes k f x y m n s h _ ih =>
    have g := inst a le_rfl (by simp only [span]; omega)
    rw [code, if_pos rfl] at g
    have step := test_one port table other saved (m := m) g
    rw [if_pos h] at step
    refine step.thenRun (ih (a+1) ret ?_)
    intro i hi hj
    rw [inst i (by omega) (by simp only [span]; omega),code,if_neg (by omega),if_pos hj]
  | @no k f x y m n s h _ ih =>
    have g := inst a le_rfl (by simp only [span]; omega)
    rw [code, if_pos rfl] at g
    have step := test_one port table other saved (m := m) g
    rw [if_neg (by simp [h])] at step
    refine step.thenRun (ih (a+1+x.span) ret ?_)
    intro i hi hj
    rw [inst i (by omega) (by simp only [span]; omega),code,if_neg (by omega),if_neg (by omega)]
  | @stop k f x m h =>
    have g := inst a le_rfl (by simp only [span]; omega)
    rw [code, if_pos rfl] at g
    have step := test_one port table other saved (m := m) g
    rw [if_neg (by simp [h])] at step
    exact step
  | @more k f x m n r s t h _ _ ih jh =>
    have g := inst a le_rfl (by simp only [span]; omega)
    rw [code, if_pos rfl] at g
    have step := test_one port table other saved (m := m) g
    rw [if_pos h] at step
    refine (step.thenRun (ih (a+1) (pc a) ?_)).thenRun (jh a ret inst)
    intro i hi hj
    rw [inst i (by omega) (by simp only [span]; omega),code,if_neg (by omega)]

def address {n : ℕ} (loc : Fin n → Labels L) (ret : Labels L) (i : ℕ) : Labels L :=
  if h : i < n then loc ⟨i,h⟩ else ret

/-- A fixed-size block with a caller-selected return address and register type. -/
def block (c : Cmd K) (loc : Fin c.span → Labels L) (ret : Labels L) (j : Fin c.span) :
    Stmt A L S := code port (address loc ret) c 0 ret j.val

theorem block_runs {c : Cmd K} {m n : Mem K} {ticks : ℕ} (exec : Exec c m n ticks)
    (loc : Fin c.span → Labels L) (ret : Labels L)
    (inst : ∀ j, table (loc j) = block port c loc ret j) :
    Runs (TM2.step table) (atPC port other saved (loc ⟨0,c.span_pos⟩) m)
      (atPC port other saved ret n) ticks := by
  have h : Installed port (address loc ret) table c 0 ret := by
    intro i _ hi
    rw [zero_add] at hi
    rw [address,dif_pos hi]
    exact inst ⟨i,hi⟩
  have a := runs port (address loc ret) table other saved exec 0 ret h
  simpa only [address,dif_pos c.span_pos] using a

end Cmd

end CoconutDecember.PEJ5NativeLayerTail

namespace CoconutDecember.PEJ5NativeLayerTail.Native

set_option synthInstance.maxSize 512
set_option maxHeartbeats 1000000

open Turing PEJ5WindowMachineTime MachineCost EntryMachine Schedule145
open FixedWindow (HeadIndex)
variable {d D : ℕ} {net : Fin D → I4.LayerWeights d}
variable {I K W R Y C : Type}

def ports (p : K ↪ W) : K ↪ Ports (Bank.Aux net I W) := p.trans Bank.work

/-- K/V right stacks never belong to the scratch partition. The caller
places K/V left stacks in the complement of p. -/
theorem cache_preserved (p : K ↪ W) (other : Mem (Ports (Bank.Aux net I W))) (m : Mem K) (h : HeadIndex net) :
    overlay (ports p) other m (.inr (Bank.cache h)) = other (.inr (Bank.cache h)) := by
  exact overlay_away _ _ _ (fun _ eq => by cases eq)

theorem complement_preserved (p : K ↪ W) (other : Mem (Ports (Bank.Aux net I W))) (m : Mem K) (w : W)
    (ha : ∀ k, p k ≠ w) :
    overlay (ports p) other m (Bank.work w) = other (Bank.work w) :=
  overlay_away _ _ _ (fun k eq => ha k (Bank.work.injective eq))

def instructions (p : K ↪ W) (c : Cmd K) (tags : Fin c.span ↪ Y) (ret : Driver.Addr (Driver.Loop (Plan.Stage D (R ⊕ Y)))) :
    Fin c.span → Driver.Code (Bank.Aux net I W) (Driver.Loop (Plan.Stage D (R ⊕ Y))) (Driver.CellStore C) :=
  Cmd.block (ports p) c (fun j => Bank.layer (tags j)) ret

variable [Fintype I] [Fintype W] [DecidableEq I] [DecidableEq W]
    [Fintype R] [Fintype Y] [Fintype C] [DecidableEq K]

variable (cfg : Recognizer net) (entry : R) (resume : Option (Fin D) → Y)
    (init : Driver.CellStore C) (test : Driver.CellStore C → Bool)
    (pos : R → Driver.Code (Bank.Aux net I W) (Driver.Loop (Plan.Stage D (R ⊕ Y))) (Driver.CellStore C))
    (layer : Y → Driver.Code (Bank.Aux net I W) (Driver.Loop (Plan.Stage D (R ⊕ Y))) (Driver.CellStore C))

/-- An exact number of transitions in the scheduler's own table.
The residual host registers and arbitrary unused stacks agree at return. -/
theorem installed_runs (p : K ↪ W) (c : Cmd K) (tags : Fin c.span ↪ Y) (ret : Driver.Addr (Driver.Loop (Plan.Stage D (R ⊕ Y))))
    (hcode : ∀ j, layer (tags j) = instructions p c tags ret j)
    (other : Mem (Ports (Bank.Aux net I W))) (saved : Driver.CellStore C) {m n : Mem K} {ticks : ℕ}
    (hexec : Exec c m n ticks) :
    Runs (Driver.machine cfg (Plan.layout cfg (Bank.assemble entry resume init test pos layer))).step
      (Cmd.atPC (A := Bank.Aux net I W) (ports p) other saved (Bank.layer (D := D) (R := R) (tags ⟨0,c.span_pos⟩)) m)
      (Cmd.atPC (A := Bank.Aux net I W) (ports p) other saved ret n) ticks :=
  Cmd.block_runs (A := Bank.Aux net I W) (ports p) (Driver.machine cfg (Plan.layout cfg (Bank.assemble entry resume init test pos layer))).m other saved hexec
    (fun j => Bank.layer (tags j)) ret (fun j =>
      (Bank.layer_code cfg entry resume init test pos layer (tags j)).trans (hcode j))

end CoconutDecember.PEJ5NativeLayerTail.Native

namespace CoconutDecember.PEJ5NativeLayerTail.Arithmetic

open PEJ3BitAdd (add addWithCarry add_length_le)
open PEJ3BitMultiply (mul mul_length_le)

inductive Port | x | y | z | rx | ry | rz | carry
  deriving DecidableEq

instance : Fintype Port :=
  ⟨{.x, .y, .z, .rx, .ry, .rz, .carry}, by intro a; cases a <;> decide⟩

private def bank (x y z rx ry rz c : Tape) : Mem Port
  | .x => x
  | .y => y
  | .z => z
  | .rx => rx
  | .ry => ry
  | .rz => rz
  | .carry => c

private def bit : Option Cell → Bool
  | some (some _) => true
  | _ => false

private def high : Option Cell → Bool
  | some (some b) => b
  | _ => false

private def read (k : Port) (f : Bool → Cmd Port) : Cmd Port :=
  .test k high (f true) (f false)

private theorem read_run {m n : Mem Port} {k : Port} {f : Bool → Cmd Port}
    {b : Bool} {t : ℕ} (h : high (m k).head? = b)
    (run : Exec (f b) m n t) : Exec (read k f) m n (1+t) := by
  cases b
  · exact .no h run
  · exact .yes h run

private theorem push_to {m n : Mem Port} {k : Port} {c : Cell}
    (h : Function.update m k (c :: m k) = n) : Exec (.push k c) m n 1 := by
  subst n
  exact .push _ _ _

private theorem pop_to {m n : Mem Port} {k : Port}
    (h : Function.update m k (m k).tail = n) : Exec (.pop k) m n 1 := by
  subst n
  exact .pop _ _

local infixr:55 " ;;ₘ " => Cmd.seq

private def flipCmd (src dst : Port) : Cmd Port :=
  .loop src bit (read src fun a => .pop src ;;ₘ .push dst (some a))

private theorem flip_run (src dst : Port) (m : Tape → Tape → Mem Port)
    (src_get : ∀ u v, m u v src = u)
    (src_set : ∀ u v w, Function.update (m u v) src w = m w v)
    (dst_get : ∀ u v, m u v dst = v)
    (dst_set : ∀ u v w, Function.update (m u v) dst w = m u w)
    (xs : List Bool) (tail v : Tape) (e : bit tail.head? = false) :
    Exec (flipCmd src dst) (m (xs.map some ++ tail) v)
      (m tail (xs.reverse.map some ++ v)) (4 * xs.length + 1) := by
  induction xs generalizing v with
  | nil =>
    simp only [List.map_nil, List.nil_append, List.reverse_nil, List.length_nil,
      Nat.mul_zero, Nat.zero_add]
    exact .stop (by rw [src_get, e])
  | cons a xs ih =>
    rw [List.reverse_cons, List.map_append, List.append_assoc, List.length_cons,
      show 4 * (xs.length+1) + 1 = 1 + (1 + (1+1)) + (4 * xs.length + 1) by omega]
    refine .more (by rw [src_get]; rfl) ?_ (ih (some a :: v))
    refine read_run (b := a) (by rw [src_get]; rfl) ?_
    refine .seq (.pop _ _) (push_to ?_)
    simp only [src_get, src_set, dst_get, dst_set]
    rfl

private def sumBit (a b c : Bool) : Bool := xor (xor a b) c

private def carryBit (a b c : Bool) : Bool := (a && b) || ((a || b) && c)

private def emit (a b : Bool) : Cmd Port :=
  read .carry fun c =>
    .pop .carry ;;ₘ .push .carry (some (carryBit a b c)) ;;ₘ .push .rz (some (sumBit a b c))

private def rippleBody : Cmd Port :=
  .test .x bit
    (read .x fun a =>
      .pop .x ;;ₘ .push .rx (some a) ;;ₘ
      .test .z bit (read .z fun b => .pop .z ;;ₘ emit a b) (emit a false))
    (.test .z bit (read .z fun b => .pop .z ;;ₘ emit false b)
      (.test .carry high (.push .rz (some true)) .skip ;;ₘ .pop .carry))

private def ripple : Cmd Port := .loop .carry bit rippleBody

private def during (xs zs : List Bool) (y rx ry rz : Tape) (c : Bool) : Mem Port :=
  bank (field xs) y (field zs) rx ry rz [some c]

private theorem both (xs zs : List Bool) (y rx ry rz : Tape) (a b c : Bool) :
    Exec rippleBody (during (a::xs) (b::zs) y rx ry rz c)
      (during xs zs y (some a::rx) ry (some (sumBit a b c)::rz) (carryBit a b c)) 11 := by
  refine .yes (s := 10) (by rfl) ?_
  refine read_run (b := a) (t := 9) (by rfl) ?_
  refine .seq (t := 8) (.pop _ _) ?_
  refine .seq (t := 7) (.push _ _ _) ?_
  refine .yes (s := 6) (by rfl) ?_
  refine read_run (b := b) (t := 5) (by rfl) ?_
  refine .seq (t := 4) (.pop _ _) ?_
  unfold emit
  refine read_run (b := c) (t := 3) (by rfl) ?_
  refine .seq (.pop _ _) (.seq (.push _ _ _) (push_to ?_))
  funext i
  cases i <;> rfl

private theorem left (xs : List Bool) (y rx ry rz : Tape) (a c : Bool) :
    Exec rippleBody (during (a::xs) [] y rx ry rz c)
      (during xs [] y (some a::rx) ry (some (sumBit a false c)::rz) (carryBit a false c)) 9 := by
  refine .yes (s := 8) (by rfl) ?_
  refine read_run (b := a) (t := 7) (by rfl) ?_
  refine .seq (t := 6) (.pop _ _) ?_
  refine .seq (t := 5) (.push _ _ _) ?_
  refine .no (s := 4) (by rfl) ?_
  unfold emit
  refine read_run (b := c) (t := 3) (by rfl) ?_
  refine .seq (.pop _ _) (.seq (.push _ _ _) (push_to ?_))
  funext i
  cases i <;> rfl

private theorem right (zs : List Bool) (y rx ry rz : Tape) (b c : Bool) :
    Exec rippleBody (during [] (b::zs) y rx ry rz c)
      (during [] zs y rx ry (some (sumBit false b c)::rz) (carryBit false b c)) 8 := by
  refine .no (s := 7) (by rfl) ?_
  refine .yes (s := 6) (by rfl) ?_
  refine read_run (b := b) (t := 5) (by rfl) ?_
  refine .seq (t := 4) (.pop _ _) ?_
  unfold emit
  refine read_run (b := c) (t := 3) (by rfl) ?_
  refine .seq (.pop _ _) (.seq (.push _ _ _) (push_to ?_))
  funext i
  cases i <;> rfl

private theorem finish (y rx ry rz : Tape) (c : Bool) :
    Exec rippleBody (during [] [] y rx ry rz c)
      (bank (field []) y (field []) rx ry (if c then some true::rz else rz) []) 5 := by
  refine .no (s := 4) (by rfl) ?_
  refine .no (s := 3) (by rfl) ?_
  cases c
  · refine .seq (.no (by rfl) (.skip _)) (pop_to ?_)
    funext i
    cases i <;> rfl
  · refine .seq (.yes (by rfl) (.push _ _ _)) (pop_to ?_)
    funext i
    cases i <;> rfl

private def rippleTicks (n m : ℕ) : ℕ := 3*n + 2*m + 7*max n m + 7

private theorem ripple_run (xs zs : List Bool) (y rx ry rz : Tape) (c : Bool) :
    Exec ripple (during xs zs y rx ry rz c)
      (bank (field []) y (field []) (xs.reverse.map some ++ rx) ry
        ((addWithCarry xs zs c).1.reverse.map some ++ rz) [])
      (rippleTicks xs.length zs.length) := by
  induction xs generalizing zs rx rz c with
  | nil =>
    induction zs generalizing rz c with
    | nil =>
      cases c
      · exact .more (by rfl) (finish y rx ry rz false) (.stop (by rfl))
      · exact .more (by rfl) (finish y rx ry rz true) (.stop (by rfl))
    | cons b zs ih =>
      have eq : (addWithCarry [] (b::zs) c).1 =
          sumBit false b c :: (addWithCarry [] zs (carryBit false b c)).1 := by
        cases b <;> cases c <;> rfl
      rw [eq, List.reverse_cons, List.map_append, List.append_assoc, List.length_cons, List.length_nil,
        show rippleTicks 0 (zs.length+1) = 1+8+rippleTicks 0 zs.length by
          unfold rippleTicks; omega]
      exact .more (by rfl) (right zs y rx ry rz b c)
        (ih (some (sumBit false b c)::rz) (carryBit false b c))
  | cons a xs ih =>
    cases zs with
    | nil =>
      have eq : (addWithCarry (a::xs) [] c).1 =
          sumBit a false c :: (addWithCarry xs [] (carryBit a false c)).1 := by
        cases xs <;> rfl
      simp only [eq, List.reverse_cons, List.map_append, List.append_assoc, List.length_cons,
        List.length_nil]
      rw [show rippleTicks (xs.length+1) 0 = 1+9+rippleTicks xs.length 0 by
        unfold rippleTicks; omega]
      exact .more (by rfl) (left xs y rx ry rz a c)
        (ih [] (some a::rx) (some (sumBit a false c)::rz) (carryBit a false c))
    | cons b zs =>
      have eq : (addWithCarry (a::xs) (b::zs) c).1 =
          sumBit a b c :: (addWithCarry xs zs (carryBit a b c)).1 := rfl
      simp only [eq, List.reverse_cons, List.map_append, List.append_assoc, List.length_cons]
      rw [show rippleTicks (xs.length+1) (zs.length+1) =
          1+11+rippleTicks xs.length zs.length by unfold rippleTicks; omega]
      exact .more (by rfl) (both xs zs y rx ry rz a b c)
        (ih zs (some a::rx) (some (sumBit a b c)::rz) (carryBit a b c))

private def addTo : Cmd Port :=
  .push .carry (some false) ;;ₘ ripple ;;ₘ flipCmd .rx .x ;;ₘ flipCmd .rz .z

private def addTicks (xs zs : List Bool) : ℕ :=
  1 + (rippleTicks xs.length zs.length +
    ((4 * xs.length + 1) + (4 * (add xs zs).length + 1)))

private theorem add_bound (xs zs : List Bool) :
    addTicks xs zs ≤ 20 * max xs.length zs.length + 14 := by
  have := add_length_le xs zs
  unfold addTicks rippleTicks
  omega

private theorem add_run (xs zs : List Bool) (y ry : Tape) :
    Exec addTo (bank (field xs) y (field zs) [] ry [] [])
      (bank (field xs) y (field (add xs zs)) [] ry [] []) (addTicks xs zs) := by
  have ha := ripple_run xs zs y [] ry [] false
  simp only [List.append_nil] at ha
  let out := add xs zs
  have hx : Exec (flipCmd .rx .x)
      (bank (field []) y (field []) (xs.reverse.map some) ry (out.reverse.map some) [])
      (bank (field xs) y (field []) [] ry (out.reverse.map some) []) (4 * xs.length + 1) := by
    simpa only [List.append_nil, List.length_reverse, List.reverse_reverse, field,
      List.map_nil, List.nil_append] using
      flip_run .rx .x (fun u v => bank v y (field []) u ry (out.reverse.map some) [])
        (by intros; rfl) (by intros; funext i; cases i <;> rfl)
        (by intros; rfl) (by intros; funext i; cases i <;> rfl)
        xs.reverse [] (field []) rfl
  have hz : Exec (flipCmd .rz .z)
      (bank (field xs) y (field []) [] ry (out.reverse.map some) [])
      (bank (field xs) y (field out) [] ry [] []) (4 * out.length + 1) := by
    simpa only [List.append_nil, List.length_reverse, List.reverse_reverse, field,
      List.map_nil, List.nil_append] using
      flip_run .rz .z (fun u v => bank (field xs) y v [] ry u [])
        (by intros; rfl) (by intros; funext i; cases i <;> rfl)
        (by intros; rfl) (by intros; funext i; cases i <;> rfl)
        out.reverse [] (field []) rfl
  refine .seq (push_to ?_) (.seq ha (.seq hx hz))
  funext i
  cases i <;> rfl

private def productBody : Cmd Port :=
  read .ry fun b =>
    .pop .ry ;;ₘ .push .y (some b) ;;ₘ .push .z (some false) ;;ₘ
    if b then addTo else .skip

private def productLoop : Cmd Port := .loop .ry bit productBody

private def stepTicks (xs ys : List Bool) (b : Bool) : ℕ :=
  1 + (1 + (1 + (1 + if b then addTicks xs (false :: mul xs ys) else 1)))

private theorem product_step (xs ys : List Bool) (b : Bool) (rest : Tape) :
    Exec productBody (bank (field xs) (field ys) (field (mul xs ys)) [] (some b::rest) [] [])
      (bank (field xs) (field (b::ys)) (field (mul xs (b::ys))) [] rest [] [])
      (stepTicks xs ys b) := by
  have last : Exec (if b then addTo else .skip)
      (bank (field xs) (field (b::ys)) (field (false :: mul xs ys)) [] rest [] [])
      (bank (field xs) (field (b::ys)) (field (mul xs (b::ys))) [] rest [] [])
      (if b then addTicks xs (false :: mul xs ys) else 1) := by
    cases b
    · exact .skip _
    · exact add_run xs (false :: mul xs ys) (field (true::ys)) rest
  unfold productBody stepTicks
  refine read_run (b := b) (by rfl) ?_
  refine .seq (.pop _ _) (.seq (.push _ _ _) (.seq (push_to ?_) last))
  funext i
  cases i <;> rfl

private theorem step_bound (xs ys : List Bool) (b : Bool) (cap : ℕ)
    (h : ys.length ≤ cap) :
    1 + stepTicks xs ys b ≤ 20 * (xs.length + 2*cap) + 39 := by
  have hm := mul_length_le xs ys
  have ha := add_bound xs (false :: mul xs ys)
  rw [List.length_cons] at ha
  cases b <;> simp only [stepTicks, Bool.false_eq_true, if_false, if_true] <;> omega

private theorem product_run (xs pending done : List Bool) (cap : ℕ)
    (h : pending.length + done.length ≤ cap) :
    ∃ t, t ≤ pending.length * (20 * (xs.length + 2*cap) + 39) + 1 ∧
      Exec productLoop
        (bank (field xs) (field done) (field (mul xs done)) [] (pending.map some) [] [])
        (bank (field xs) (field (pending.reverse ++ done))
          (field (mul xs (pending.reverse ++ done))) [] [] [] []) t := by
  induction pending generalizing done with
  | nil => exact ⟨1, by simp, .stop (by rfl)⟩
  | cons b pending ih =>
    have h' : pending.length + (b::done).length ≤ cap := by
      simp only [List.length_cons] at h ⊢
      omega
    obtain ⟨t, ht, hr⟩ := ih (b::done) h'
    refine ⟨1 + stepTicks xs done b + t, ?_, ?_⟩
    · rw [List.length_cons, Nat.add_mul, Nat.one_mul]
      have hstep := step_bound xs done b cap (by omega)
      omega
    · rw [List.reverse_cons, List.append_assoc, List.singleton_append]
      exact .more (by rfl) (product_step xs done b (pending.map some)) hr

private def magnitude : Cmd Port := .push .z none ;;ₘ flipCmd .y .ry ;;ₘ productLoop

/-- The clock counts native commands, including all loop and branch tests. -/
def mulClock (m n : ℕ) : ℕ := n * (20 * (m + 2*n) + 43) + 10

private theorem magnitude_run (xs ys : List Bool) :
    ∃ t, t + 7 ≤ mulClock xs.length ys.length ∧
      Exec magnitude (bank (field xs) (field ys) [] [] [] [] [])
        (bank (field xs) (field ys) (field (mul xs ys)) [] [] [] []) t := by
  have prepare : Exec (flipCmd .y .ry) (bank (field xs) (field ys) (field []) [] [] [] [])
      (bank (field xs) (field []) (field []) [] (ys.reverse.map some) [] [])
      (4 * ys.length + 1) := by
    simpa only [List.append_nil, field, List.map_nil, List.nil_append] using
      flip_run .y .ry (fun u v => bank (field xs) u (field []) [] v [] [])
        (by intros; rfl) (by intros; funext i; cases i <;> rfl)
        (by intros; rfl) (by intros; funext i; cases i <;> rfl)
        ys [none] [] rfl
  obtain ⟨t, ht, run⟩ := product_run xs ys.reverse [] ys.length (by simp)
  simp only [List.length_reverse, List.reverse_reverse, List.append_nil, mul] at ht run
  refine ⟨1 + ((4 * ys.length + 1) + t), ?_, .seq (push_to ?_) (.seq prepare run)⟩
  · unfold mulClock
    rw [Nat.mul_add ys.length _ 39] at ht
    rw [Nat.mul_add ys.length _ 43]
    omega
  · funext i
    cases i <;> rfl

/-- Inputs are two signed, low-bit-first fields. The third port may hold
the result field. The reverse stacks and the carry stack are empty. -/
def frames (x y : Bool × List Bool) (z : Tape) : Mem Port :=
  bank (field (x.1::x.2)) (field (y.1::y.2)) z [] [] [] []

/-- The sign branches are finite code. Only the bits read on the current
invocation decide which return path restores the two source signs. -/
def signedMul : Cmd Port :=
  read .x fun s => read .y fun t =>
    .pop .x ;;ₘ .pop .y ;;ₘ magnitude ;;ₘ
    .push .z (some (xor s t)) ;;ₘ .push .x (some s) ;;ₘ .push .y (some t)

theorem signedMul_run (x y : Bool × List Bool) :
    ∃ t, t ≤ mulClock x.2.length y.2.length ∧
      Exec signedMul (frames x y [])
        (frames x y (field (xor x.1 y.1 :: mul x.2 y.2))) t := by
  obtain ⟨t, ht, hr⟩ := magnitude_run x.2 y.2
  refine ⟨1 + (1 + (1 + (1 + (t + (1+(1+1)))))), by omega, ?_⟩
  unfold signedMul
  refine read_run (b := x.1) (by rfl) ?_
  refine read_run (b := y.1) (by rfl) ?_
  refine .seq (.pop _ _) (.seq (pop_to ?_) (.seq hr ?_))
  · funext i
    cases i <;> rfl
  · refine .seq (.push _ _ _) (.seq (.push _ _ _) (push_to ?_))
    funext i
    cases i <;> rfl

/-- Simultaneous numerical, width, and command-time guarantee, also for
empty magnitudes, padding and either spelling of zero. -/
theorem signedMul_spec (x y : Bool × List Bool) (B : ℕ)
    (hx : x.2.length ≤ B) (hy : y.2.length ≤ B) :
    let z := (xor x.1 y.1, mul x.2 y.2)
    PEJ3BirthValueTape.decodeSigned z =
        PEJ3BirthValueTape.decodeSigned x * PEJ3BirthValueTape.decodeSigned y ∧
      z.2.length ≤ 3*B ∧
      ∃ t, t ≤ 60*(B+1)^2 ∧ Exec signedMul (frames x y []) (frames x y (field (z.1::z.2))) t := by
  refine ⟨?_, ?_, ?_⟩
  · rcases x with ⟨s, a⟩
    rcases y with ⟨t, b⟩
    cases s <;> cases t <;>
      simp [PEJ3BirthValueTape.decodeSigned, PEJ3BitDivision.signedWord, PEJ3BitMultiply.mul_value]
  · exact (mul_length_le x.2 y.2).trans (by omega)
  · obtain ⟨t, ht, hr⟩ := signedMul_run x y
    refine ⟨t, ht.trans ?_, hr⟩
    unfold mulClock
    calc
      _ ≤ B * (20 * (B + 2*B) + 43) + 10 :=
        Nat.add_le_add_right (Nat.mul_le_mul hy (by omega)) _
      _ ≤ 60*(B+1)^2 := by nlinarith

end CoconutDecember.PEJ5NativeLayerTail.Arithmetic

namespace CoconutDecember.PEJ5NativeLayerTail.Arithmetic

open private zeros align align_spec diff from PEJ3SignedSubtract
open private plusSigned plusSigned_spec from PEJ3AffineToBirthCache
open PEJ3BitAdd (add addWithCarry add_length_le)
open PEJ3BitSubtract (subtractBits)

local infixr:55 " ;;ₘ " => Cmd.seq

/- The three passes available to finite control are addition, X minus Y,
and Y minus X. Exhausted inputs contribute high zeros, without pushing
padding onto either source. The output sign is chosen after the borrow. -/
private def packed (r : Option Bool) (x y : List Bool) (c : Bool) : List Bool × Bool :=
  match r with
  | none => addWithCarry x y c
  | some rev =>
    let p := align x y
    if rev then subtractBits p.2 p.1 c else subtractBits p.1 p.2 c

private def borrow (a b c : Bool) : Bool := (!a && (b || c)) || (b && c)

private def nextBit (r : Option Bool) (a b c : Bool) : Bool :=
  match r with
  | none => carryBit a b c
  | some false => borrow a b c
  | some true => borrow b a c

private def takeCell (r : Option Bool) (a b c : Bool) (x y : List Bool) : List Bool × Bool :=
  let next := packed r x y (nextBit r a b c)
  (sumBit a b c :: next.1, next.2)

private theorem takeBoth (r : Option Bool) (a b c : Bool) (x y : List Bool) :
    packed r (a::x) (b::y) c = takeCell r a b c x y := by
  rcases r with _ | (_|_) <;> cases a <;> cases b <;> rfl

private theorem takeLeft (r : Option Bool) (a c : Bool) (x : List Bool) :
    packed r (a::x) [] c = takeCell r a false c x [] := by
  rcases r with _ | (_|_) <;> cases x <;> cases a <;> rfl

private theorem takeRight (r : Option Bool) (b c : Bool) (y : List Bool) :
    packed r [] (b::y) c = takeCell r false b c [] y := by
  rcases r with _ | (_|_) <;> cases b <;> cases c <;> rfl

private def putCell (r : Option Bool) (a b : Bool) : Cmd Port :=
  read .carry fun c =>
    .pop .carry ;;ₘ .push .carry (some (nextBit r a b c)) ;;ₘ .push .rz (some (sumBit a b c))

private def putLast (r : Option Bool) : Cmd Port :=
  read .carry fun c =>
    .pop .carry ;;ₘ .push .z (some c) ;;ₘ
      if r.isNone && c then .push .rz (some true) else .skip

private def addBody (r : Option Bool) : Cmd Port :=
  .test .x bit
    (read .x fun a =>
      .pop .x ;;ₘ .push .rx (some a) ;;ₘ
      .test .y bit (read .y fun b =>
        .pop .y ;;ₘ .push .ry (some b) ;;ₘ putCell r a b) (putCell r a false))
    (.test .y bit (read .y fun b =>
      .pop .y ;;ₘ .push .ry (some b) ;;ₘ putCell r false b) (putLast r))

private def addLoop (r : Option Bool) : Cmd Port := .loop .carry bit (addBody r)

private def working (x y : List Bool) (rx ry rz : Tape) (c : Bool) : Mem Port :=
  bank (field x) (field y) [] rx ry rz [some c]

private def recorded (rx ry rz : Tape) (out : List Bool × Bool) : Mem Port :=
  bank (field []) (field []) [some out.2] rx ry (out.1.reverse.map some ++ rz) []

private theorem stepBoth (r : Option Bool) (x y : List Bool) (rx ry rz : Tape) (a b c : Bool) :
    Exec (addBody r) (working (a::x) (b::y) rx ry rz c)
      (working x y (some a::rx) (some b::ry) (some (sumBit a b c)::rz) (nextBit r a b c)) 12 := by
  refine .yes (s := 11) (by rfl) ?_
  refine read_run (b := a) (t := 10) (by rfl) ?_
  refine .seq (t := 9) (.pop _ _) ?_
  refine .seq (t := 8) (.push _ _ _) ?_
  refine .yes (s := 7) (by rfl) ?_
  refine read_run (b := b) (t := 6) (by rfl) ?_
  refine .seq (t := 5) (.pop _ _) ?_
  refine .seq (t := 4) (.push _ _ _) ?_
  unfold putCell
  refine read_run (b := c) (t := 3) (by rfl) ?_
  refine .seq (.pop _ _) (.seq (.push _ _ _) (push_to ?_))
  funext i
  cases i <;> rfl

private theorem stepLeft (r : Option Bool) (x : List Bool) (rx ry rz : Tape) (a c : Bool) :
    Exec (addBody r) (working (a::x) [] rx ry rz c)
      (working x [] (some a::rx) ry (some (sumBit a false c)::rz) (nextBit r a false c)) 9 := by
  refine .yes (s := 8) (by rfl) ?_
  refine read_run (b := a) (t := 7) (by rfl) ?_
  refine .seq (t := 6) (.pop _ _) ?_
  refine .seq (t := 5) (.push _ _ _) ?_
  refine .no (s := 4) (by rfl) ?_
  unfold putCell
  refine read_run (b := c) (t := 3) (by rfl) ?_
  refine .seq (.pop _ _) (.seq (.push _ _ _) (push_to ?_))
  funext i
  cases i <;> rfl

private theorem stepRight (r : Option Bool) (y : List Bool) (rx ry rz : Tape) (b c : Bool) :
    Exec (addBody r) (working [] (b::y) rx ry rz c)
      (working [] y rx (some b::ry) (some (sumBit false b c)::rz) (nextBit r false b c)) 9 := by
  refine .no (s := 8) (by rfl) ?_
  refine .yes (s := 7) (by rfl) ?_
  refine read_run (b := b) (t := 6) (by rfl) ?_
  refine .seq (t := 5) (.pop _ _) ?_
  refine .seq (t := 4) (.push _ _ _) ?_
  unfold putCell
  refine read_run (b := c) (t := 3) (by rfl) ?_
  refine .seq (.pop _ _) (.seq (.push _ _ _) (push_to ?_))
  funext i
  cases i <;> rfl

private theorem stepLast (r : Option Bool) (rx ry rz : Tape) (c : Bool) :
    Exec (addBody r) (working [] [] rx ry rz c)
      (recorded rx ry rz (packed r [] [] c)) 6 := by
  refine .no (s := 5) (by rfl) ?_
  refine .no (s := 4) (by rfl) ?_
  unfold putLast
  refine read_run (b := c) (t := 3) (by rfl) ?_
  rcases r with _ | (_|_) <;> cases c
  all_goals first
    | refine .seq (.pop _ _) (.seq (.push _ _ _) (push_to ?_))
      funext i
      cases i <;> rfl
    | refine .seq (.pop _ _) (.seq (push_to ?_) (.skip _))
      funext i
      cases i <;> rfl

private def scanClock (m n : ℕ) : ℕ := 3*m + 3*n + 7*max m n + 8

private theorem scan_run (r : Option Bool) (x y : List Bool) (rx ry rz : Tape) (c : Bool) :
    Exec (addLoop r) (working x y rx ry rz c)
      (recorded (x.reverse.map some ++ rx) (y.reverse.map some ++ ry) rz (packed r x y c))
      (scanClock x.length y.length) := by
  induction x generalizing y rx ry rz c with
  | nil =>
    induction y generalizing ry rz c with
    | nil => exact .more (by rfl) (stepLast r rx ry rz c) (.stop (by rfl))
    | cons b y ih =>
      simp only [takeRight, takeCell, recorded, List.reverse_cons, List.map_append,
        List.append_assoc, List.length_cons, List.length_nil]
      rw [show scanClock 0 (y.length+1) = 1+9+scanClock 0 y.length by unfold scanClock; omega]
      exact .more (by rfl) (stepRight r y rx ry rz b c)
        (ih (some b::ry) (some (sumBit false b c)::rz) (nextBit r false b c))
  | cons a x ih =>
    cases y with
    | nil =>
      simp only [takeLeft, takeCell, recorded, List.reverse_cons, List.map_append,
        List.append_assoc, List.length_cons, List.length_nil]
      rw [show scanClock (x.length+1) 0 = 1+9+scanClock x.length 0 by unfold scanClock; omega]
      exact .more (by rfl) (stepLeft r x rx ry rz a c)
        (ih [] (some a::rx) ry (some (sumBit a false c)::rz) (nextBit r a false c))
    | cons b y =>
      simp only [takeBoth, takeCell, recorded, List.reverse_cons, List.map_append,
        List.append_assoc, List.length_cons]
      rw [show scanClock (x.length+1) (y.length+1) =
          1+12+scanClock x.length y.length by unfold scanClock; omega]
      exact .more (by rfl) (stepBoth r x y rx ry rz a b c)
        (ih y (some a::rx) (some b::ry) (some (sumBit a b c)::rz) (nextBit r a b c))

private def beginAdd (x y : List Bool) : Mem Port := bank (field x) (field y) [] [] [] [] []

private def scanned (x y : List Bool) (p : List Bool × Bool) : Mem Port :=
  bank (field x) (field y) [some p.2] [] [] (p.1.reverse.map some) []

private def result (x y : List Bool) (z : Bool × List Bool) : Mem Port :=
  bank (field x) (field y) (field (z.1::z.2)) [] [] [] []

private def pass (r : Option Bool) : Cmd Port :=
  .push .carry (some false) ;;ₘ addLoop r ;;ₘ flipCmd .rx .x ;;ₘ flipCmd .ry .y

private def passClock (m n : ℕ) : ℕ :=
  1 + (scanClock m n + ((4*m+1) + (4*n+1)))

private theorem pass_run (r : Option Bool) (x y : List Bool) :
    Exec (pass r) (beginAdd x y) (scanned x y (packed r x y false)) (passClock x.length y.length) := by
  have ha := scan_run r x y [] [] [] false
  simp only [recorded, List.append_nil] at ha
  let p := packed r x y false
  let z := [some p.2]
  let rz := p.1.reverse.map some
  have hx : Exec (flipCmd .rx .x)
      (bank (field []) (field []) z (x.reverse.map some) (y.reverse.map some) rz [])
      (bank (field x) (field []) z [] (y.reverse.map some) rz []) (4*x.length+1) := by
    simpa only [List.append_nil, List.length_reverse, List.reverse_reverse, field,
      List.map_nil, List.nil_append] using
      flip_run .rx .x (fun u v => bank v (field []) z u (y.reverse.map some) rz [])
        (by intros; rfl) (by intros; funext i; cases i <;> rfl)
        (by intros; rfl) (by intros; funext i; cases i <;> rfl)
        x.reverse [] (field []) rfl
  have hy : Exec (flipCmd .ry .y)
      (bank (field x) (field []) z [] (y.reverse.map some) rz [])
      (bank (field x) (field y) z [] [] rz []) (4*y.length+1) := by
    simpa only [List.append_nil, List.length_reverse, List.reverse_reverse, field,
      List.map_nil, List.nil_append] using
      flip_run .ry .y (fun u v => bank (field x) v z [] u rz [])
        (by intros; rfl) (by intros; funext i; cases i <;> rfl)
        (by intros; rfl) (by intros; funext i; cases i <;> rfl)
        y.reverse [] (field []) rfl
  refine .seq (push_to ?_) (.seq ha (.seq hx hy))
  funext i
  cases i <;> rfl

private def deliver (s : Bool) : Cmd Port :=
  .pop .z ;;ₘ .push .z none ;;ₘ flipCmd .rz .z ;;ₘ .push .z (some s)

private def finishClock (n : ℕ) : ℕ := 1 + (1 + ((4*n+1) + 1))

private theorem deliver_run (s : Bool) (x y : List Bool) (p : List Bool × Bool) :
    Exec (deliver s) (scanned x y p) (result x y (s, p.1)) (finishClock p.1.length) := by
  have hz : Exec (flipCmd .rz .z)
      (bank (field x) (field y) (field []) [] [] (p.1.reverse.map some) [])
      (bank (field x) (field y) (field p.1) [] [] [] []) (4*p.1.length+1) := by
    simpa only [List.append_nil, List.length_reverse, List.reverse_reverse, field,
      List.map_nil, List.nil_append] using
      flip_run .rz .z (fun u v => bank (field x) (field y) v [] [] u [])
        (by intros; rfl) (by intros; funext i; cases i <;> rfl)
        (by intros; rfl) (by intros; funext i; cases i <;> rfl)
        p.1.reverse [] (field []) rfl
  refine .seq (.pop _ _) (.seq (push_to ?_) (.seq hz (push_to ?_)))
  all_goals funext i; cases i <;> rfl

private def discard : Cmd Port := .pop .z ;;ₘ .loop .rz bit (.pop .rz)

private theorem discard_run (x y : List Bool) (p : List Bool × Bool) :
    Exec discard (scanned x y p) (beginAdd x y) (1 + (2*p.1.length+1)) := by
  have h (l : List Bool) : Exec (.loop .rz bit (.pop .rz))
      (bank (field x) (field y) [] [] [] (l.map some) []) (beginAdd x y) (2*l.length+1) := by
    induction l with
    | nil => exact .stop (by rfl)
    | cons a l ih =>
      rw [List.length_cons, show 2*(l.length+1)+1 = 1+1+(2*l.length+1) by omega]
      refine .more (by rfl) (pop_to ?_) ih
      funext i
      cases i <;> rfl
  have hr := h p.1.reverse
  rw [List.length_reverse] at hr
  refine .seq (pop_to ?_) hr
  funext i
  cases i <;> rfl

private theorem opposite (x y : List Bool) : align y x = (align x y).swap := by
  induction x generalizing y with
  | nil => cases y <;> rfl
  | cons a x ih =>
    cases y with
    | nil => rfl
    | cons b y => simp only [align, ih, Prod.swap]

private theorem packed_size (r : Option Bool) (x y : List Bool) :
    (packed r x y false).1.length ≤ max x.length y.length + 1 := by
  obtain ⟨hx, hy, _⟩ := align_spec x y
  rcases r with _ | (_|_)
  · exact add_length_le x y
  · exact (PEJ3BitSubtract.subtract_spec _ _ false (hx.trans hy.symm)).1.le.trans (by omega)
  · exact (PEJ3BitSubtract.subtract_spec _ _ false (hy.trans hx.symm)).1.le.trans (by omega)

private def combine (s t : Bool) : Cmd Port :=
  if s = t then pass none ;;ₘ deliver s
  else
    pass (some s) ;;ₘ .test .z high
      (discard ;;ₘ pass (some (!s)) ;;ₘ deliver true) (deliver false)

private theorem exact_diff (s : Bool) (x y : List Bool) :
    plusSigned (s,x) (!s,y) =
      let p := packed (some s) x y false
      if p.2 then (true, (packed (some (!s)) x y false).1) else (false, p.1) := by
  cases s
  · rfl
  · simp only [plusSigned, PEJ3SignedSubtract.sub, diff, packed, opposite x y, Prod.swap,
      Bool.not_true, Bool.not_false, if_true, Bool.false_eq_true, if_false]

private theorem combine_run (s t : Bool) (x y : List Bool) :
    ∃ n, n ≤ 48 * max x.length y.length + 39 ∧
      Exec (combine s t) (beginAdd x y) (result x y (plusSigned (s,x) (t,y))) n := by
  by_cases he : s = t
  · subst t
    have bound := packed_size none x y
    have eq : plusSigned (s,x) (s,y) = (s, (packed none x y false).1) := by cases s <;> rfl
    rw [combine, if_pos rfl, eq]
    refine ⟨_, ?_, .seq (pass_run none x y) (deliver_run s x y (packed none x y false))⟩
    unfold passClock scanClock finishClock
    omega
  have nt : t = !s := by cases s <;> cases t <;> simp_all
  subst t
  rw [combine, if_neg he, exact_diff]
  let p := packed (some s) x y false
  let q := packed (some (!s)) x y false
  have bp : p.1.length ≤ max x.length y.length + 1 := packed_size _ _ _
  have bq : q.1.length ≤ max x.length y.length + 1 := packed_size _ _ _
  dsimp only
  change ∃ n, _ ∧ Exec _ _ (result x y (if p.2 then (true,q.1) else (false,p.1))) n
  cases e : p.2
  · refine ⟨_, ?_, .seq (pass_run (some s) x y) (.no ?_ (deliver_run false x y p))⟩
    · unfold passClock scanClock finishClock
      omega
    · exact e
  · refine ⟨_, ?_, .seq (pass_run (some s) x y)
        (.yes ?_ (.seq (discard_run x y p)
          (.seq (pass_run (some (!s)) x y) (deliver_run true x y q))))⟩
    · unfold passClock scanClock finishClock
      omega
    · exact e

/-- Both signs are read first. Each return path restores them, including
when the borrow test forces one complete rescan in the opposite order. -/
def signedAdd : Cmd Port :=
  read .x fun s => read .y fun t =>
    .pop .x ;;ₘ .pop .y ;;ₘ combine s t ;;ₘ
    .push .x (some s) ;;ₘ .push .y (some t)

def addClock (m n : ℕ) : ℕ := 48 * max m n + 45

theorem signedAdd_run (x y : Bool × List Bool) :
    ∃ t, t ≤ addClock x.2.length y.2.length ∧
      Exec signedAdd (frames x y [])
        (frames x y (field ((plusSigned x y).1 :: (plusSigned x y).2))) t := by
  obtain ⟨t, ht, hr⟩ := combine_run x.1 y.1 x.2 y.2
  refine ⟨1 + (1 + (1 + (1 + (t + (1+1))))), by unfold addClock; omega, ?_⟩
  unfold signedAdd
  refine read_run (b := x.1) (by rfl) ?_
  refine read_run (b := y.1) (by rfl) ?_
  refine .seq (.pop _ _) (.seq (pop_to ?_) (.seq hr ?_))
  · funext i
    cases i <;> rfl
  · refine .seq (.push _ _ _) (push_to ?_)
    funext i
    cases i <;> rfl

theorem signedAdd_spec (x y : Bool × List Bool) (B : ℕ)
    (hx : x.2.length ≤ B) (hy : y.2.length ≤ B) :
    let z := plusSigned x y
    PEJ3BirthValueTape.decodeSigned z =
        PEJ3BirthValueTape.decodeSigned x + PEJ3BirthValueTape.decodeSigned y ∧
      z.2.length ≤ B+1 ∧
      ∃ t, t ≤ 48*B+45 ∧ Exec signedAdd (frames x y []) (frames x y (field (z.1::z.2))) t := by
  obtain ⟨t, ht, hr⟩ := signedAdd_run x y
  refine ⟨plusSigned_spec x y, ?_, t, ?_, hr⟩
  · exact (PEJ3SignedSubtract.sub_spec x.1 x.2 (!y.1) y.2).2.1.trans (by omega)
  · unfold addClock at ht
    omega

end CoconutDecember.PEJ5NativeLayerTail.Arithmetic

namespace CoconutDecember.PEJ5NativeLayerTail.Active

open Function (update)
open PEJ5WindowMachineTime StoredFrames LayerFrames LayerOutputResidual
open PEJ3CacheRoundCodes (RationalWord encodeRational)
open PEJ5FramedRowAndCache (fractionOf)
open PEJ3BitSubtract (value)
variable {K : Type} [DecidableEq K]

def word (w : RationalWord) := wire (encodeRational w)

theorem word_eq (w : RationalWord) :
    word w = field (w.numerator.1 :: w.numerator.2) ++ field (false :: w.denominator) := by
  rw [word,wire_rational]
  simp [signedBody,field,List.append_assoc]

def literal (k : K) : Tape → Cmd K
  | [] => .skip
  | c::xs => .seq (literal k xs) (.push k c)

theorem literal_exec (k : K) (xs : Tape) (m : Mem K) :
    Exec (literal k xs) m (update m k (xs ++ m k)) (xs.length + 1) := by
  induction xs with
  | nil => simpa [literal] using (Exec.skip m)
  | cons c xs ih =>
    simpa only [literal, Function.update_self, Function.update_idem, List.length_cons,
      List.cons_append] using Exec.seq ih (Exec.push _ k c)

def discard (k : K) : Cmd K :=
  .seq (.loop k (fun x => x.join.isSome) (.pop k)) (.pop k)

theorem discard_exec (k : K) (xs : List Bool) (m : Mem K) (tail : Tape) :
    Exec (discard k) (update m k (field xs ++ tail)) (update m k tail) (2*xs.length+2) := by
  have loop : Exec (.loop k (fun x => x.join.isSome) (.pop k))
      (update m k (field xs ++ tail)) (update m k (none :: tail)) (2*xs.length+1) := by
    induction xs with
    | nil => exact .stop (by simp [field])
    | cons x xs ih =>
      rw [show 2*(x::xs).length+1 = 1+1+(2*xs.length+1) by simp; omega]
      apply Exec.more (by simp [field]) _ ih
      simpa [field] using Exec.pop (update m k (field (x::xs) ++ tail)) k
  simpa only [discard, Function.update_self,List.tail_cons,Function.update_idem] using
    Exec.seq loop (Exec.pop (update m k (none :: tail)) k)

def relu (k : K) : Cmd K :=
  .test k (fun x => x == some (some true))
    (.seq (.seq (discard k) (discard k)) (literal k (word (fractionOf 0)))) .skip

def ticks (w : RationalWord) : ℕ :=
  if w.numerator.1 then 1 + (2*(w.numerator.2.length+1)+2 + (2*(w.denominator.length+1)+2) +
    ((word (fractionOf 0)).length+1)) else 2

theorem relu_exec (k : K) (w : RationalWord) (m : Mem K) (tail : Tape) :
    Exec (relu k) (update m k (word w ++ tail)) (update m k (word (rectify w) ++ tail))
      (ticks w) := by
  cases h : w.numerator.1 with
  | false =>
    simp only [ticks,rectify,h,Bool.false_eq_true,if_false]
    exact .no (by simp [word_eq,field,h]) (.skip _)
  | true =>
    simp only [ticks,rectify,h,if_true]
    apply Exec.yes (by simp [word_eq,field,h])
    rw [word_eq w,List.append_assoc]
    refine .seq (.seq (discard_exec k _ m _) (discard_exec k _ m tail)) ?_
    simpa only [Function.update_self,Function.update_idem] using
      literal_exec k (word (fractionOf 0)) (update m k tail)

theorem ticks_le (w : RationalWord) (B : ℕ) (hw : Fits w B) :
    ticks w ≤ 4*B+20 := by
  have len : (word (fractionOf 0)).length ≤ 10 := by decide
  unfold ticks
  obtain ⟨na,da⟩ := hw
  split <;> omega

end CoconutDecember.PEJ5NativeLayerTail.Active

namespace CoconutDecember.PEJ5NativeLayerTail.Read

open Function (update)
open PEJ5WindowMachineTime StoredFrames
open PEJ3BirthValueTape (SignedWord encodeBirth)
open PEJ3FramedHeadBitTime.Output (frameCells)
open PEJ3ScoreTape (encodeRows encodeWord)
variable {K : Type} [DecidableEq K]

/-- In reversed frames every signed word starts with its stop cell.
The next stop (or the bottom of the grid stack) bounds the loop. -/
def flip (a b : K) : Cmd K :=
  .loop a (fun x => x.join.isSome)
    (.seq (.test a (fun x => x == some (some true))
      (.push b (some true)) (.push b (some false))) (.pop a))

def peel (a b : K) : Cmd K := .seq (.pop a) (flip a b)

theorem flip_exec (a b : K) (ab : a ≠ b) (xs : List Bool)
    (m : Mem K) (tail : Tape) (ht : tail.head?.join.isSome = false)
    (ha : m a = xs.map some ++ tail) :
    Exec (flip a b) m (update (update m a tail) b (xs.reverse.map some ++ m b))
      (4*xs.length+1) := by
  induction xs generalizing m with
  | nil =>
    have h : update (update m a tail) b (m b) = m := by
      simp [← show m a = tail from ha]
    rw [List.reverse_nil,List.map_nil,List.nil_append,h]
    exact .stop (by simpa only [ha,List.map_nil,List.nil_append] using ht)
  | cons x xs ih =>
    let n := update m b (some x :: m b)
    have put : Exec (.test a (fun c => c == some (some true))
        (.push b (some true)) (.push b (some false))) m n (1+1) := by
      cases x
      · exact .no (by simp [ha]) (.push _ _ _)
      · exact .yes (by simp [ha]) (.push _ _ _)
    have rest := ih (update n a (n a).tail) (by simp [n,ab,ha])
    have more := Exec.more (pred := fun c => c.join.isSome) (k := a) (by simp [ha])
      (.seq put (.pop _ a)) rest
    have e : update (update (update n a (n a).tail) a tail) b
        (xs.reverse.map some ++ update n a (n a).tail b) =
        update (update m a tail) b ((x :: xs).reverse.map some ++ m b) := by
      funext k
      by_cases h : k = b
      · subst k; simp [n,ab.symm]
      by_cases g : k = a
      · subst k; simp [ab]
      simp [n,h,g]
    rw [e] at more
    rw [show 4*(x::xs).length+1 = 1+(1+1+1)+(4*xs.length+1) by simp; omega]
    exact more

theorem peel_exec (a b : K) (ab : a ≠ b) (xs : List Bool)
    (m : Mem K) (tail : Tape) (ht : tail.head?.join.isSome = false)
    (ha : m a = (field xs).reverse ++ tail) :
    Exec (peel a b) m (update (update m a tail) b (xs.map some ++ m b))
      (4*xs.length+2) := by
  have rest := flip_exec a b ab xs.reverse (update m a (m a).tail) tail ht
    (by simp [ha,field])
  rw [show 4*xs.length+2 = 1+(4*xs.reverse.length+1) by simp; omega]
  simpa only [peel,Function.update_idem,Function.update_of_ne ab.symm,
    List.reverse_reverse] using Exec.seq (Exec.pop m a) rest

def scan (src : K) : List K → Cmd K
  | [] => .skip
  | k::ks => .seq (peel src k) (scan src ks)

def stream (w : K → List Bool) (ks : List K) : Tape :=
  ks.flatMap fun k => (field (w k)).reverse

def scans (w : K → List Bool) (ks : List K) : ℕ :=
  (ks.map (fun k => 4*(w k).length+2)).sum + 1

theorem scan_exec (src : K) (ks : List K) (w : K → List Bool)
    (nodup : ks.Nodup) (away : src ∉ ks) (m n : Mem K)
    (hs : m src = stream w ks) (he : n src = [])
    (hn : ∀ k ∈ ks, n k = (w k).map some ++ m k)
    (rest : ∀ k, k ≠ src → k ∉ ks → n k = m k) :
    Exec (scan src ks) m n (scans w ks) := by
  induction ks generalizing m with
  | nil =>
    have eq : n = m := by
      funext k
      by_cases h : k = src
      · subst k; rw [he,hs]; rfl
      exact rest _ h (by simp)
    subst n
    exact .skip m
  | cons k ks ih =>
    obtain ⟨hk,nd⟩ := List.nodup_cons.mp nodup
    simp only [List.mem_cons,not_or] at away
    have ht : (stream w ks).head?.join.isSome = false := by
      cases ks <;> simp [stream,field]
    let z := update (update m src (stream w ks)) k ((w k).map some ++ m k)
    have a : Exec (peel src k) m z (4*(w k).length+2) :=
      peel_exec src k away.1 (w k) m (stream w ks) ht hs
    have b : Exec (scan src ks) z n (scans w ks) := by
      refine ih nd away.2 z (by simp [z,away.1]) ?_ ?_
      · intro j hj
        have ne : j ≠ k := by rintro rfl; contradiction
        have ns : j ≠ src := by rintro rfl; exact away.2 hj
        simp [z,ne,ns,hn j (List.mem_cons_of_mem _ hj)]
      · intro j ns nj
        by_cases e : j = k
        · subst j; simp [z,hn k (by simp)]
        · simp [z,e,ns,rest j ns (by simp [e,nj])]
    simpa only [scan,scans,List.map_cons,List.sum_cons,add_assoc] using Exec.seq a b

end CoconutDecember.PEJ5NativeLayerTail.Read

namespace CoconutDecember.PEJ5NativeLayerTail.Out

open Function (update)
open PEJ5WindowMachineTime StoredFrames
open PEJ3CacheRoundCodes (RationalWord wordCells encodeRational)
open PEJ3BirthValueTape (SignedWord decodeSigned)
open PEJ3ScoreTape (Cursor)
open PEJ3BitSubtract (value)
open PEJ5FramedRowAndCache (HiddenAt)

variable {K : Type} {d : ℕ}

inductive Key (d : ℕ)
  | lane (i : Fin d)
  | scale
  | spare
  | left
  | right
  deriving DecidableEq, Fintype

def flipBits (src dst : K) : Cmd K :=
  .loop src Option.isSome
    (.seq (.test src (fun c => c == some (some true))
      (.push dst (some true)) (.push dst (some false))) (.pop src))

variable [DecidableEq K]

private theorem flipBits_exec (a b : K) (ab : a ≠ b) (xs : List Bool)
    (m : Mem K) (ha : m a = xs.map some) :
    Exec (flipBits a b) m (update (update m a []) b (xs.reverse.map some ++ m b))
      (4*xs.length+1) := by
  induction xs generalizing m with
  | nil =>
    have h : update (update m a []) b (m b) = m := by
      simp [← show m a = [] from ha]
    rw [List.reverse_nil, List.map_nil, List.nil_append, h]
    exact Exec.stop (by simp [ha])
  | cons x xs ih =>
    let n := update m b (some x :: m b)
    have step : Exec (.test a (fun c => c == some (some true))
        (.push b (some true)) (.push b (some false))) m n (1+1) := by
      cases x
      · exact Exec.no (by simp [ha]) (.push _ _ _)
      · exact Exec.yes (by simp [ha]) (.push _ _ _)
    have rest := ih (update n a (n a).tail) (by simp [n,ab,ha])
    have run := Exec.more (pred := Option.isSome) (k := a) (by simp [ha])
      (.seq step (.pop _ a)) rest
    have e : update (update (update n a (n a).tail) a []) b
        (xs.reverse.map some ++ update n a (n a).tail b) =
        update (update m a []) b ((x :: xs).reverse.map some ++ m b) := by
      funext k
      by_cases h : k = b
      · subst k; simp [n,ab.symm]
      by_cases g : k = a
      · subst k; simp [ab]
      simp [n,h,g]
    rw [e] at run
    rw [show 4*(x::xs).length+1 = 1+(1+1+1)+(4*xs.length+1) by simp; omega]
    exact run

def emitZeros (a b o : K) (mark : Cell) : Cmd K :=
  .loop a Option.isSome (.seq (.pop a) (.seq (.push b mark) (.push o (some false))))

def returnMarks (a b : K) (mark : Cell) : Cmd K :=
  .loop a Option.isSome (.seq (.pop a) (.push b mark))

private theorem returnMarks_exec (a b : K) (ab : a ≠ b) (mark : Cell) (s : ℕ)
    (m : Mem K) (ha : m a = List.replicate s mark) :
    Exec (returnMarks a b mark) m
      (update (update m a []) b (List.replicate s mark ++ m b)) (3*s+1) := by
  induction s generalizing m with
  | zero =>
    have h : update (update m a []) b (m b) = m := by
      simp [← show m a = [] from ha]
    rw [List.replicate_zero, List.nil_append, h]
    exact Exec.stop (by simp [ha])
  | succ s ih =>
    let n := update m a (m a).tail
    let z := update n b (mark :: n b)
    have rest := ih z (by simp [z,n,ab,ha,List.replicate_succ])
    have run := Exec.more (pred := Option.isSome) (k := a)
      (by simp [ha,List.replicate_succ]) (.seq (.pop m a) (.push n b mark)) rest
    have e : update (update z a []) b (List.replicate s mark ++ z b) =
        update (update m a []) b (List.replicate (s+1) mark ++ m b) := by
      funext k
      by_cases h : k = b
      · subst k; simp [z,n,ab.symm,List.replicate_add,List.append_assoc]
      by_cases g : k = a
      · subst k; simp [ab]
      simp [z,n,h,g]
    change Exec _ _ (update (update z a []) b (List.replicate s mark ++ z b)) _ at run
    rw [e] at run
    rw [show 3*(s+1)+1 = 1+(1+1)+(3*s+1) by omega]
    exact run

private theorem emitZeros_exec (a b o : K) (ab : a ≠ b) (ao : a ≠ o) (bo : b ≠ o)
    (mark : Cell) (s : ℕ) (m : Mem K) (ha : m a = List.replicate s mark) :
    Exec (emitZeros a b o mark) m
      (update (update (update m a []) b (List.replicate s mark ++ m b)) o
        (List.replicate s (some false) ++ m o)) (4*s+1) := by
  induction s generalizing m with
  | zero =>
    have h : update (update (update m a []) b (m b)) o (m o) = m := by
      simp [← show m a = [] from ha]
    rw [List.replicate_zero, List.nil_append,List.replicate_zero,List.nil_append,h]
    exact Exec.stop (by simp [ha])
  | succ s ih =>
    let n := update m a (m a).tail
    let z := update n b (mark :: n b)
    let y := update z o (some false :: z o)
    have rest := ih y (by simp [y,z,n,ab,ao,ha,List.replicate_succ])
    have run := Exec.more (pred := Option.isSome) (k := a)
      (by simp [ha,List.replicate_succ])
      (.seq (.pop m a) (.seq (.push n b mark) (.push z o (some false)))) rest
    have e : update (update (update y a []) b (List.replicate s mark ++ y b)) o
          (List.replicate s (some false) ++ y o) =
        update (update (update m a []) b (List.replicate (s+1) mark ++ m b)) o
          (List.replicate (s+1) (some false) ++ m o) := by
      funext k
      by_cases f : k = o
      · subst k; simp [y,z,n,ao.symm,bo.symm,List.replicate_add,List.append_assoc]
      by_cases h : k = b
      · subst k; simp [y,z,n,ab.symm,bo,List.replicate_add,List.append_assoc]
      by_cases g : k = a
      · subst k; simp [ab,ao]
      simp [y,z,n,f,h,g]
    rw [e] at run
    rw [show 4*(s+1)+1 = 1+(1+(1+1))+(4*s+1) by omega]
    exact run

def sendQ (a b o : K) : Cmd K := .seq (flipBits a b) (flipBits b o)

private theorem sendQ_exec (a b o : K) (ab : a ≠ b) (ao : a ≠ o) (bo : b ≠ o)
    (xs : List Bool) (m : Mem K) (ha : m a = xs.map some) (hb : m b = []) :
    Exec (sendQ a b o) m (update (update m a []) o (xs.map some ++ m o))
      (8 * xs.length + 2) := by
  let z := update (update m a []) b (xs.reverse.map some ++ m b)
  have q := Exec.seq (flipBits_exec a b ab xs m ha)
    (flipBits_exec b o bo xs.reverse z (by simp [z,hb]))
  have e : update (update z b []) o (xs.reverse.reverse.map some ++ z o) =
      update (update m a []) o (xs.map some ++ m o) := by
    funext k
    by_cases h : k = o
    · subst k; simp [z,ao.symm,bo.symm]
    by_cases g : k = b
    · subst k; simp [bo,ab.symm,hb]
    simp [z,h,g]
  rw [e,List.length_reverse] at q
  rw [show 8*xs.length+2 = (4*xs.length+1)+(4*xs.length+1) by omega]
  exact q

def zeros (a b o : K) (mark : Cell) : Cmd K :=
  .seq (emitZeros a b o mark) (returnMarks b a mark)

private theorem zeros_exec (a b o : K) (ab : a ≠ b) (ao : a ≠ o) (bo : b ≠ o)
    (mark : Cell) (s : ℕ) (m : Mem K) (ha : m a = List.replicate s mark)
    (hb : m b = []) :
    Exec (zeros a b o mark) m (update m o (List.replicate s (some false) ++ m o))
      (7*s+2) := by
  let z := update (update (update m a []) b (List.replicate s mark ++ m b)) o
    (List.replicate s (some false) ++ m o)
  have q := Exec.seq (emitZeros_exec a b o ab ao bo mark s m ha)
    (returnMarks_exec b a ab.symm mark s z (by simp [z,bo,hb]))
  have e : update (update z b []) a (List.replicate s mark ++ z a) =
      update m o (List.replicate s (some false) ++ m o) := by
    funext k
    by_cases h : k = a
    · subst k; simp [z,ab,ao,ha]
    by_cases g : k = b
    · subst k; simp [bo,ab.symm,hb]
    by_cases f : k = o
    · subst k; simp [z,ao.symm,bo.symm]
    simp [z,h,g,f]
  rw [e] at q
  rw [show 7*s+2 = (4*s+1)+(3*s+1) by omega]
  exact q

def dyadic (s : ℕ) (q : SignedWord) : RationalWord :=
  ⟨q,List.replicate s false ++ [true]⟩

def lowPart (s : ℕ) : Tape :=
  none :: some false :: (List.replicate s (some false) ++ [some true, none])

def denominator (a b o : K) (mark : Cell) : Cmd K :=
  .seq (.push o none) (.seq (.push o (some true))
    (.seq (zeros a b o mark) (.seq (.push o (some false)) (.push o none))))

private theorem denominator_exec (a b o : K) (ab : a ≠ b) (ao : a ≠ o) (bo : b ≠ o)
    (mark : Cell) (s : ℕ) (m : Mem K) (ha : m a = List.replicate s mark)
    (hb : m b = []) :
    Exec (denominator a b o mark) m (update m o (lowPart s ++ m o)) (7*s+6) := by
  let n := update m o (none :: m o)
  let z := update n o (some true :: n o)
  have work := zeros_exec a b o ab ao bo mark s z (by simp [z,n,ao,ha]) (by simp [z,n,bo,hb])
  have q := Exec.seq (.push m o none) (.seq (.push n o (some true))
    (.seq work (.seq (.push _ o (some false)) (.push _ o none))))
  rw [show 7*s+6 = 1+(1+(7*s+2+(1+1))) by omega]
  simpa [denominator,z,n,lowPart,List.append_assoc] using q

def lane (p : Key d ↪ K) (mark : Cell) (i : Fin d) : Cmd K :=
  .seq (denominator (p .scale) (p .spare) (p .right) mark)
    (sendQ (p (.lane i)) (p .spare) (p .right))

def laneTicks (s : ℕ) (q : SignedWord) := 7*s+8*q.2.length+16

theorem lane_exec (p : Key d ↪ K) (mark : Cell) (i : Fin d) (s : ℕ) (q : SignedWord)
    (m : Mem K) (ha : m (p .scale) = List.replicate s mark)
    (hb : m (p .spare) = []) (hq : m (p (.lane i)) = (signedBody q).map some) :
    Exec (lane p mark i) m (update (update m (p (.lane i)) []) (p .right)
      (wire (encodeRational (dyadic s q)) ++ m (p .right))) (laneTicks s q) := by
  let n := update m (p .right) (lowPart s ++ m (p .right))
  have den := denominator_exec (p .scale) (p .spare) (p .right)
    (by simp) (by simp) (by simp) mark s m ha hb
  have num := sendQ_exec (p (.lane i)) (p .spare) (p .right)
    (by simp) (by simp) (by simp) (signedBody q) n (by simp [n,hq]) (by simp [n,hb])
  have run := Exec.seq den num
  have e : update (update n (p (.lane i)) []) (p .right)
      ((signedBody q).map some ++ n (p .right)) =
      update (update m (p (.lane i)) []) (p .right)
        (wire (encodeRational (dyadic s q)) ++ m (p .right)) := by
    funext k
    by_cases h : k = p .right
    · subst k; simp [n,lowPart,wire_rational,dyadic,signedBody,List.append_assoc]
    by_cases g : k = p (.lane i)
    · subst k; simp
    simp [h,g,n]
  rw [e] at run
  rw [show laneTicks s q = 7*s+6+(8*(signedBody q).length+2) by
    simp only [laneTicks,signedBody,List.length_cons]; omega]
  exact run

/-- Prepend the last coordinate first.  The single base-case push is endRows. -/
def emitList (p : Key d ↪ K) (mark : Cell) : List (Fin d) → Cmd K
  | [] => .push (p .right) none
  | i :: is => .seq (emitList p mark is) (lane p mark i)

def emit (p : Key d ↪ K) (mark : Cell) : Cmd K := emitList p mark (List.finRange d)

def clock (s : ℕ) (q : Fin d → SignedWord) : List (Fin d) → ℕ
  | [] => 1
  | i :: is => clock s q is + laneTicks s (q i)

def ticks (s : ℕ) (q : Fin d → SignedWord) := clock s q (List.finRange d)

def payload (s : ℕ) (q : Fin d → SignedWord) (is : List (Fin d)) : Tape :=
  wire (is.flatMap (fun i => encodeRational (dyadic s (q i))) ++ [.endRows])

def after (p : Key d ↪ K) (s : ℕ) (q : Fin d → SignedWord) (m : Mem K)
    (is : List (Fin d)) : Mem K := fun k =>
  if k = p .right then payload s q is ++ m (p .right)
  else if k ∈ is.map (fun i => p (.lane i)) then [] else m k

def finish (p : Key d ↪ K) (s : ℕ) (q : Fin d → SignedWord) (m : Mem K) : Mem K :=
  after p s q m (List.finRange d)

private theorem after_cons (p : Key d ↪ K) (s : ℕ) (q : Fin d → SignedWord) (m : Mem K)
    (i : Fin d) (is : List (Fin d)) :
    update (update (after p s q m is) (p (.lane i)) []) (p .right)
      (wire (encodeRational (dyadic s (q i))) ++ after p s q m is (p .right)) =
      after p s q m (i :: is) := by
  funext k
  by_cases h : k = p .right
  · subst k; simp [after,payload,wire,List.append_assoc]
  by_cases g : k = p (.lane i)
  · subst k; simp [after]
  simp [after,h,g]

private theorem emitList_exec (p : Key d ↪ K) (mark : Cell) (s : ℕ)
    (q : Fin d → SignedWord) (m : Mem K) (ha : m (p .scale) = List.replicate s mark)
    (hb : m (p .spare) = []) (hq : ∀ i, m (p (.lane i)) = (signedBody (q i)).map some)
    (is : List (Fin d)) (nd : is.Nodup) :
    Exec (emitList p mark is) m (after p s q m is) (clock s q is) := by
  induction is with
  | nil =>
    have e : update m (p .right) (none :: m (p .right)) = after p s q m [] := by
      funext k
      by_cases h : k = p .right
      · subst k; simp [after,payload,wire]
      simp [after,h]
    rw [← e]
    exact Exec.push _ _ _
  | cons i is ih =>
    obtain ⟨fresh,rest⟩ := List.nodup_cons.mp nd
    have step := lane_exec p mark i s (q i) (after p s q m is)
      (by simp [after,ha]) (by simp [after,hb]) (by simp [after,fresh,hq])
    rw [after_cons] at step
    exact Exec.seq (ih rest) step

theorem emit_exec (p : Key d ↪ K) (mark : Cell) (s : ℕ) (q : Fin d → SignedWord)
    (m : Mem K) (ha : m (p .scale) = List.replicate s mark)
    (hb : m (p .spare) = []) (hq : ∀ i, m (p (.lane i)) = (signedBody (q i)).map some) :
    Exec (emit p mark) m (finish p s q m) (ticks s q) :=
  emitList_exec p mark s q m ha hb hq (List.finRange d) (List.nodup_finRange _)

theorem payload_all (s : ℕ) (q : Fin d → SignedWord) :
    payload s q (List.finRange d) = storage (fun i => dyadic s (q i)) := by
  have h : List.ofFn (fun i => dyadic s (q i)) =
      (List.finRange d).map (fun i => dyadic s (q i)) := by
    rw [List.finRange,List.map_ofFn]
    rfl
  rw [storage,wordCells,h,List.flatMap_map]
  rfl

theorem finish_right (p : Key d ↪ K) (s : ℕ) (q : Fin d → SignedWord) (m : Mem K) :
    finish p s q m (p .right) = storage (fun i => dyadic s (q i)) ++ m (p .right) := by
  simp [finish,after,payload_all]

theorem finish_lane (p : Key d ↪ K) (s : ℕ) (q : Fin d → SignedWord) (m : Mem K) (i : Fin d) :
    finish p s q m (p (.lane i)) = [] := by
  simp [finish,after]

theorem finish_away (p : Key d ↪ K) (s : ℕ) (q : Fin d → SignedWord) (m : Mem K)
    (k : K) (ho : k ≠ p .right) (hl : ∀ i, k ≠ p (.lane i)) :
    finish p s q m k = m k := by
  have hn : k ∉ (List.finRange d).map (fun i => p (.lane i)) := by
    intro h
    obtain ⟨i,_,e⟩ := List.mem_map.mp h
    exact hl i e.symm
  simp only [finish,after,if_neg ho,if_neg hn]

theorem dyadic_den (s : ℕ) (q : SignedWord) : value (dyadic s q).denominator = 2^s := by
  change value (List.replicate s false ++ [true]) = 2^s
  induction s with
  | zero => rfl
  | succ s ih =>
    simp only [List.replicate_succ,List.cons_append,value,PEJ3BitSubtract.digit,Nat.zero_add,
      ih,pow_succ]
    omega

theorem dyadic_value (s : ℕ) (q : SignedWord) :
    (dyadic s q).getValue = (decodeSigned q : ℚ) / 2^s := by
  rw [RationalWord.getValue,dyadic_den]
  simp [dyadic]

def cursor (s : ℕ) (q : Fin d → SignedWord) (past rest : List PEJ3ScoreTape.Cell) : Cursor :=
  ⟨past,wordCells (fun i => dyadic s (q i)) ++ .endRows :: rest⟩

theorem hidden (s : ℕ) (q : Fin d → SignedWord) (past rest : List PEJ3ScoreTape.Cell) :
    HiddenAt (cursor s q past rest) (fun i => (decodeSigned (q i) : ℚ) / 2^s) := by
  refine ⟨fun i => dyadic s (q i),past,rest,rfl,?_,fun i => dyadic_value s (q i)⟩
  intro i
  rw [dyadic_den]
  positivity

theorem emit_hidden (p : Key d ↪ K) (mark : Cell) (s : ℕ) (q : Fin d → SignedWord)
    (m : Mem K) (ha : m (p .scale) = List.replicate s mark)
    (hb : m (p .spare) = []) (hq : ∀ i, m (p (.lane i)) = (signedBody (q i)).map some)
    (past rest : List PEJ3ScoreTape.Cell) (hl : m (p .left) = wire past)
    (hr : m (p .right) = wire rest) :
    let n := finish p s q m
    let c := cursor s q past rest
    Exec (emit p mark) m n (ticks s q) ∧
      n (p .left) = wire c.left ∧ n (p .right) = wire c.right ∧
      HiddenAt c (fun i => (decodeSigned (q i) : ℚ) / 2^s) ∧
      n (p .scale) = List.replicate s mark ∧ n (p .spare) = [] ∧
      (∀ i, n (p (.lane i)) = []) ∧
      (∀ k, (∀ j, k ≠ p j) → n k = m k) := by
  refine ⟨emit_exec p mark s q m ha hb hq,?_,?_,hidden s q past rest,?_,?_,
    finish_lane p s q m,fun k h => finish_away p s q m k (h _) (fun _ => h _)⟩
  · exact (finish_away p s q m (p .left) (by simp) (by simp)).trans hl
  · rw [finish_right,hr]
    simp [cursor,storage,wire,List.append_assoc]
  · exact (finish_away p s q m (p .scale) (by simp) (by simp)).trans ha
  · exact (finish_away p s q m (p .spare) (by simp) (by simp)).trans hb

theorem ticks_le (s : ℕ) (q : Fin d → SignedWord) (M : ℕ) (hm : ∀ i, (q i).2.length ≤ M) :
    ticks s q ≤ 1 + d * (7*s + 8*M + 16) := by
  have h (is : List (Fin d)) :
      clock s q is ≤ 1 + is.length * (7*s + 8*M + 16) := by
    induction is with
    | nil => simp [clock]
    | cons i is ih =>
      rw [clock,List.length_cons,Nat.succ_mul,laneTicks]
      have hi := hm i
      omega
  simpa only [ticks,List.length_finRange] using h (List.finRange d)

theorem width (s : ℕ) (q : SignedWord) (M : ℕ) (hm : q.2.length ≤ M) :
    LayerOutputResidual.Fits (dyadic s q) (max M (s+1)) := by
  constructor
  · exact hm.trans (le_max_left _ _)
  · simp [dyadic]

theorem storage_le (s : ℕ) (q : Fin d → SignedWord) (M : ℕ) (hm : ∀ i, (q i).2.length ≤ M) :
    (storage (fun i => dyadic s (q i))).length ≤ 1 + d * (M+s+5) := by
  have h (is : List (Fin d)) : (payload s q is).length ≤ 1 + is.length * (M+s+5) := by
    induction is with
    | nil => simp [payload,wire]
    | cons i is ih =>
      have step : payload s q (i :: is) =
          wire (encodeRational (dyadic s (q i))) ++ payload s q is := by
        simp [payload,wire,List.append_assoc]
      rw [step,List.length_append,wire_rational,List.length_cons,Nat.succ_mul]
      simp only [signedBody,dyadic,List.length_append,List.length_map,List.length_cons,
        List.length_replicate,List.length_nil]
      have hi := hm i
      omega
  simpa only [payload_all,List.length_finRange] using h (List.finRange d)

/-- No instruction can inspect or pop the destination. Every push to this
stack persists at its final location, including the end-of-frame cell. -/
def pushOnly (out : K) : Cmd K → Prop
  | .skip | .push _ _ => True
  | .pop k => k ≠ out
  | .seq a b => pushOnly out a ∧ pushOnly out b
  | .test k _ a b => k ≠ out ∧ pushOnly out a ∧ pushOnly out b
  | .loop k _ a => k ≠ out ∧ pushOnly out a

omit [DecidableEq K] in
theorem emit_pushOnly (p : Key d ↪ K) (mark : Cell) :
    pushOnly (p .right) (emit p mark) := by
  have h (is : List (Fin d)) : pushOnly (p .right) (emitList p mark is) := by
    induction is with
    | nil => trivial
    | cons i is ih =>
      refine ⟨ih,?_⟩
      simp [lane,denominator,zeros,sendQ,flipBits,returnMarks,emitZeros,pushOnly]
  exact h _

end CoconutDecember.PEJ5NativeLayerTail.Out

namespace CoconutDecember.PEJ5NativeLayerTail.Read

open PEJ5WindowMachineTime StoredFrames
open PEJ3BirthValueTape (SignedWord encodeBirth)
open PEJ3FramedHeadBitTime.Output (frameCells)
open PEJ3ScoreTape (encodeRows encodeWord)
open Out (Key)

variable {d : ℕ}

/-- The last quotient is the first one encountered, followed by the
other lanes in decreasing order, then the shared grid. -/
def order (d : ℕ) : List (Key d) :=
  ((List.finRange d).map Key.lane).reverse ++ [.scale]

def fields (s : ℕ) (q : Fin d → SignedWord) : Key d → List Bool
  | .lane i => signedBody (q i)
  | .scale => List.replicate s true
  | _ => []

theorem order_nodup (d : ℕ) : (order d).Nodup := by
  have a : Function.Injective (Key.lane (d := d)) := fun _ _ e => by simpa using e
  rw [order,List.nodup_append]
  refine ⟨List.nodup_reverse.mpr ((List.nodup_finRange d).map a),by simp,?_⟩
  simp

theorem stream_words (s : ℕ) (q : Fin d → SignedWord) (ks : List (Fin d)) :
    stream (fields s q) (ks.map Key.lane).reverse =
      wire (encodeRows (ks.map q)).reverse := by
  induction ks with
  | nil => rfl
  | cons i is ih =>
    have u : wire (encodeWord (q i)).reverse = (field (signedBody (q i))).reverse := by
      rw [wire,List.map_reverse]
      exact congrArg List.reverse (wire_word _)
    rw [List.map_cons,List.reverse_cons,List.map_cons,PEJ3ScoreTape.encodeRows_cons,
      List.reverse_append]
    rw [show wire ((encodeRows (is.map q)).reverse ++ (encodeWord (q i)).reverse) =
      wire (encodeRows (is.map q)).reverse ++ wire (encodeWord (q i)).reverse from List.map_append]
    rw [← ih,u]
    simp [stream,fields]

theorem frame_wire (g : List Unit) (q : Fin d → SignedWord) :
    wire (frameCells g (List.ofFn q)).reverse =
      none :: stream (fields g.length q) (order d) := by
  have h := stream_words g.length q (List.finRange d)
  rw [← List.ofFn_eq_map (f := q)] at h
  rw [frameCells,List.reverse_append,List.reverse_append,order,stream,List.flatMap_append]
  unfold stream at h
  rw [h]
  simp [fields,wire,encodeBirth,field]

def source (g : List Unit) (q : Fin d → SignedWord) (tail : Tape) : Mem (Key d)
  | .left => wire (frameCells g (List.ofFn q)).reverse
  | .right => tail
  | _ => []

def loaded (s : ℕ) (q : Fin d → SignedWord) (tail : Tape) : Mem (Key d)
  | .lane i => (signedBody (q i)).map some
  | .scale => List.replicate s (some true)
  | .right => tail
  | _ => []

def ingest (d : ℕ) : Cmd (Key d) := .seq (.pop .left) (scan .left (order d))

def cost (s : ℕ) (q : Fin d → SignedWord) := 1 + scans (fields s q) (order d)

theorem ingest_exec (g : List Unit) (q : Fin d → SignedWord) (tail : Tape) :
    Exec (ingest d) (source g q tail) (loaded g.length q tail) (cost g.length q) := by
  refine Exec.seq (.pop _ _) (scan_exec .left _ _ (order_nodup d) (by simp [order]) _ _ ?_ rfl ?_ ?_)
  · simp [source,frame_wire]
  · intro k hk
    cases k <;> simp [order,loaded,fields,source] at *
  · intro k h hk
    cases k <;> simp [order,loaded,source] at *

theorem cost_bound (s : ℕ) (q : Fin d → SignedWord) (B : ℕ)
    (hg : s ≤ B) (hq : ∀ i, (q i).2.length ≤ B) :
    cost s q ≤ 2 + (d+1)*(4*B+6) := by
  have a : ((order d).map (fun k => 4*(fields s q k).length+2)).sum ≤
      (order d).length * (4*B+6) := by
    induction (order d) with
    | nil => simp
    | cons k ks ih =>
      have c : (fields s q k).length ≤ B+1 := by
        cases k <;> simp [fields,signedBody,hq]
        omega
      rw [List.map_cons,List.sum_cons,List.length_cons,add_mul,one_mul]
      omega
  have e : (order d).length = d+1 := by simp [order]
  unfold cost scans
  rw [e] at a
  omega

end CoconutDecember.PEJ5NativeLayerTail.Read

namespace CoconutDecember.PEJ5NativeLayerTail.Scatter

open Function (update)
open PEJ5WindowMachineTime StoredFrames
open PEJ3CacheRoundCodes (RationalWord wordCells encodeRational)
open Read (flip flip_exec)

variable {K : Type} {d : ℕ}

inductive Key (d : ℕ)
  | num (i : Fin d)
  | den (i : Fin d)
  | spare
  | left
  | right
  deriving DecidableEq, Fintype

/-- The source delimiter is consumed.  The destination has its own
delimiter beneath the signed body, including when the magnitude is empty. -/
def splitField (a b o : K) : Cmd K :=
  .seq (flip a b) (.seq (.pop a) (.seq (.push o none) (flip b o)))

section
variable [DecidableEq K]

theorem splitField_exec (a b o : K) (ab : a ≠ b) (ao : a ≠ o) (bo : b ≠ o)
    (xs : List Bool) (m : Mem K) (tail : Tape) (ha : m a = field xs ++ tail)
    (hb : m b = []) (ho : m o = []) :
    Exec (splitField a b o) m (update (update m a tail) o (field xs))
      (8*xs.length+4) := by
  let n := update (update m a (none :: tail)) b (xs.reverse.map some ++ m b)
  let z := update n a (n a).tail
  let y := update z o (none :: z o)
  have f : Exec (flip a b) m n (4*xs.length+1) :=
    flip_exec a b ab xs m (none :: tail) rfl (by simp [ha,field])
  have r := flip_exec b o bo xs.reverse y [] rfl (by simp [y,z,n,bo,ab.symm,hb])
  have q := Exec.seq f (.seq (.pop n a) (.seq (.push z o none) r))
  have e : update (update y b []) o (xs.reverse.reverse.map some ++ y o) =
      update (update m a tail) o (field xs) := by
    funext k
    by_cases h : k = o
    · subst k; simp [y,z,n,ao.symm,bo.symm,ho,field]
    by_cases g : k = b
    · subst k; simp [bo,ab.symm,hb]
    by_cases u : k = a
    · subst k; simp [y,z,n,ao,ab]
    simp [y,z,n,h,g,u]
  rw [e,List.length_reverse] at q
  rw [show 8*xs.length+4 = 4*xs.length+1+(1+(1+(4*xs.length+1))) by omega]
  exact q

def scan (a b : K) : List K → Cmd K
  | [] => .pop a
  | k :: ks => .seq (splitField a b k) (scan a b ks)

def stream (w : K → List Bool) (ks : List K) : Tape :=
  ks.flatMap (fun k => field (w k)) ++ [none]

def scans (w : K → List Bool) (ks : List K) : ℕ :=
  (ks.map (fun k => 8*(w k).length+4)).sum + 1

theorem scan_exec (a b : K) (ab : a ≠ b) (ks : List K) (w : K → List Bool)
    (nd : ks.Nodup) (away : a ∉ ks) (privateB : b ∉ ks)
    (m n : Mem K) (tail : Tape) (ha : m a = stream w ks ++ tail) (hb : m b = [])
    (clean : ∀ k ∈ ks, m k = []) (he : n a = tail)
    (written : ∀ k ∈ ks, n k = field (w k))
    (keep : ∀ k, k ≠ a → k ∉ ks → n k = m k) :
    Exec (scan a b ks) m n (scans w ks) := by
  induction ks generalizing m with
  | nil =>
    have eq : update m a (m a).tail = n := by
      funext k
      by_cases h : k = a
      · subst k; simp [ha,he,stream]
      simp [h,keep k h (by simp)]
    rw [← eq]
    exact Exec.pop _ _
  | cons k ks ih =>
    obtain ⟨fresh,nodup⟩ := List.nodup_cons.mp nd
    simp only [List.mem_cons,not_or] at away privateB
    let z := update (update m a (stream w ks ++ tail)) k (field (w k))
    have f : Exec (splitField a b k) m z (8*(w k).length+4) :=
      splitField_exec a b k ab away.1 privateB.1 (w k) m (stream w ks ++ tail)
        (by simp [ha,stream,List.append_assoc]) hb (clean k (by simp))
    have r : Exec (scan a b ks) z n (scans w ks) := by
      refine ih nodup away.2 privateB.2 z (by simp [z,away.1])
        (by simp [z,privateB.1,ab.symm,hb]) ?_ (fun j hj => written j (by simp [hj])) ?_
      · intro j hj
        have ja : j ≠ a := by rintro rfl; exact away.2 hj
        have jk : j ≠ k := by rintro rfl; contradiction
        simp [z,ja,jk,clean j (by simp [hj])]
      · intro j ja nj
        by_cases e : j = k
        · subst j; simp [z,written k (by simp)]
        · simp [z,e,ja,keep j ja (by simp [e,nj])]
    simpa only [scan,scans,List.map_cons,List.sum_cons,add_assoc] using Exec.seq f r

end

def ports (is : List (Fin d)) : List (Key d) :=
  is.flatMap fun i => [.num i,.den i]

def order (d : ℕ) := ports (List.finRange d)

def fields (w : Fin d → RationalWord) : Key d → List Bool
  | .num i => signedBody (w i).numerator
  | .den i => signedBody (false,(w i).denominator)
  | _ => []

theorem order_nodup (d : ℕ) : (order d).Nodup := by
  have h (is : List (Fin d)) (nd : is.Nodup) : (ports is).Nodup := by
    induction is with
    | nil => simp [ports]
    | cons i is ih =>
      obtain ⟨hi,ht⟩ := List.nodup_cons.mp nd
      have rest := ih ht
      change (Key.num i :: Key.den i :: ports is).Nodup
      simp [List.nodup_cons,rest]
      simp [ports,hi]
  exact h _ (List.nodup_finRange _)

theorem stream_storage (w : Fin d → RationalWord) :
    stream (fields w) (order d) = storage w := by
  have h (is : List (Fin d)) :
      stream (fields w) (ports is) =
        wire ((is.map w).flatMap encodeRational ++ [.endRows]) := by
    induction is with
    | nil => rfl
    | cons i is ih =>
      have lhs : stream (fields w) (ports (i::is)) =
          field (signedBody (w i).numerator) ++ field (signedBody (false,(w i).denominator)) ++
            stream (fields w) (ports is) := by
        simp [stream,ports,fields,List.append_assoc]
      have rhs : wire (((i::is).map w).flatMap encodeRational ++ [.endRows]) =
          wire (encodeRational (w i)) ++ wire ((is.map w).flatMap encodeRational ++ [.endRows]) := by
        simp [wire,List.append_assoc]
      rw [lhs,rhs,ih,wire_rational]
      simp [field,List.append_assoc]
  rw [storage,wordCells,List.ofFn_eq_map]
  exact h _

def source (w : Fin d → RationalWord) (past tail : Tape) : Mem (Key d)
  | .left => past
  | .right => storage w ++ tail
  | _ => []

def loaded (w : Fin d → RationalWord) (past tail : Tape) : Mem (Key d)
  | .left => past
  | .right => tail
  | .num i => field (signedBody (w i).numerator)
  | .den i => field (signedBody (false,(w i).denominator))
  | .spare => []

def ingest (d : ℕ) : Cmd (Key d) := scan .right .spare (order d)

def cost (w : Fin d → RationalWord) := scans (fields w) (order d)

theorem ingest_exec (w : Fin d → RationalWord) (past tail : Tape) :
    Exec (ingest d) (source w past tail) (loaded w past tail) (cost w) := by
  refine scan_exec .right .spare (by simp) (order d) (fields w) (order_nodup d)
    (by simp [order,ports]) (by simp [order,ports]) (source w past tail)
    (loaded w past tail) tail ?_ rfl ?_ rfl ?_ ?_
  · rw [stream_storage]; rfl
  · intro k hk
    cases k <;> simp [order,ports,source] at *
  · intro k hk
    cases k <;> simp [order,ports,loaded,fields] at *
  · intro k h hk
    cases k <;> simp [order,ports,loaded,source] at *

theorem cost_bound (w : Fin d → RationalWord) (B : ℕ)
    (hw : ∀ i, LayerOutputResidual.Fits (w i) B) :
    cost w ≤ d * (16*B+24) + 1 := by
  have h (is : List (Fin d)) :
      ((ports is).map (fun k => 8*(fields w k).length+4)).sum ≤
        is.length * (16*B+24) := by
    induction is with
    | nil => simp [ports]
    | cons i is ih =>
      have eq : ports (i :: is) = Key.num i :: Key.den i :: ports is := rfl
      have en : (fields w (.num i)).length = (w i).numerator.2.length + 1 := rfl
      have ed : (fields w (.den i)).length = (w i).denominator.length + 1 := rfl
      rw [eq,List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,en,ed,
        List.length_cons,Nat.succ_mul is.length (16*B+24)]
      obtain ⟨hn,hd⟩ := hw i
      omega
  simpa only [cost,scans,order,List.length_finRange] using
    Nat.add_le_add_right (h (List.finRange d)) 1

end CoconutDecember.PEJ5NativeLayerTail.Scatter

namespace CoconutDecember.PEJ5NativeLayerTail.Static

open PEJ3BirthValueTape (SignedWord)
open Function (update)
variable {X K : Type}

def signed (x : SignedWord) := field (x.1 :: x.2)

/-- All tapes here contain the complete field including its stop cell. -/
def Program (f : (X → SignedWord) → SignedWord) : Prop :=
  ∃ (T : Type) (_ : Fintype T) (dst : T) (C : ℕ),
    ∀ (K : Type) [DecidableEq K] (src : X → K) (p : T ↪ K),
    (∀ i k, src i ≠ p k) →
    ∃ code : Cmd K, ∀ (x : X → SignedWord) (m : Mem K) (B : ℕ),
      (∀ i, (x i).2.length ≤ B) → (∀ i, m (src i) = signed (x i)) →
      (∀ k, m (p k) = []) →
        (f x).2.length ≤ C*(B+1) ∧
        ∃ t, t ≤ C*(B+1)^2 ∧ Exec code m (update m (p dst) (signed (f x))) t

theorem constant (y : SignedWord) : Program (X := X) (fun _ => y) := by
  refine ⟨Unit,inferInstance,(),y.2.length+3,?_⟩
  intro K inst src p _
  refine ⟨Active.literal (p ()) (signed y),?_⟩
  intro x m B _ _ empty
  dsimp only
  have h : 1 ≤ (B+1)^2 := by exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  have a := Nat.mul_le_mul_left (y.2.length+3) h
  have b := Nat.mul_le_mul_left (y.2.length+3) (show 1 ≤ B+1 by omega)
  refine ⟨by omega,(signed y).length+1,?_,?_⟩
  · simp only [signed,field,List.length_append,List.length_map,List.length_cons,List.length_nil]
    omega
  simpa only [empty,List.append_nil] using Active.literal_exec (p ()) (signed y) m

def restore (a b c : K) : Cmd K :=
  .loop a Option.isSome (.seq (.test a (fun z => z == some (some true))
    (.seq (.push b (some true)) (.push c (some true)))
    (.seq (.push b (some false)) (.push c (some false)))) (.pop a))

variable [DecidableEq K]

theorem restore_exec {a b c : K} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (m : Mem K) (xs : List Bool) (h : m a = xs.map some) :
    Exec (restore a b c) m
      (update (update (update m a []) b (xs.reverse.map some ++ m b)) c
        (xs.reverse.map some ++ m c)) (5*xs.length+1) := by
  induction xs generalizing m with
  | nil =>
    have e : update m a [] = m := by rw [← show m a = [] from h,Function.update_eq_self]
    rw [e]
    simp only [List.reverse_nil,List.map_nil,List.nil_append,Function.update_eq_self]
    exact .stop (by simp [h])
  | cons x xs ih =>
    let n := update m b (some x :: m b)
    let v := update n c (some x :: n c)
    have first : Exec (.test a (fun z => z == some (some true))
        (.seq (.push b (some true)) (.push c (some true)))
        (.seq (.push b (some false)) (.push c (some false)))) m v (1+(1+1)) := by
      cases x
      · exact .no (by simp [h]) (.seq (.push _ _ _) (.push _ _ _))
      · exact .yes (by simp [h]) (.seq (.push _ _ _) (.push _ _ _))
    have rest := ih (update v a (v a).tail) (by simp [v,n,ab,ac,h])
    have step := Exec.more (k := a) (pred := Option.isSome) (by simp [h])
      (.seq first (.pop _ a)) rest
    rw [show 5*(x::xs).length+1 = 1+(1+(1+1)+1)+(5*xs.length+1) by simp; omega]
    apply Eq.mp (congrArg (fun z => Exec (restore a b c) m z (1+(1+(1+1)+1)+(5*xs.length+1))) ?_) step
    funext i
    by_cases ic : i = c
    · subst i; simp [v,n,bc.symm,ac.symm]
    by_cases ib : i = b
    · subst i; simp [v,n,bc,ab.symm]
    by_cases ia : i = a
    · subst i; simp [ac,ab]
    simp [ia,ib,ic,v,n]

def copy (src tmp dst : K) :=
  Cmd.seq (Read.flip src tmp) (.seq (.push dst none) (restore tmp src dst))

theorem copy_exec (src tmp dst : K) (st : src ≠ tmp) (sd : src ≠ dst) (td : tmp ≠ dst)
    (x : SignedWord) (m : Mem K) (hs : m src = signed x) (ht : m tmp = []) (hd : m dst = []) :
    Exec (copy src tmp dst) m (update m dst (signed x)) (9*x.2.length+12) := by
  let xs := x.1 :: x.2
  let n := update (update m src [none]) tmp (xs.reverse.map some ++ m tmp)
  let z := update n dst (none :: n dst)
  have first := Read.flip_exec src tmp st xs m [none] rfl hs
  have rest := restore_exec st.symm td sd z xs.reverse (by simp [z,n,td,ht])
  have run := Exec.seq first (Exec.seq (Exec.push n dst none) rest)
  rw [show 9*x.2.length+12 = 4*xs.length+1+(1+(5*xs.reverse.length+1)) by
    simp only [List.length_reverse,xs,List.length_cons]; omega]
  apply Eq.mp (congrArg (fun out =>
    Exec (copy src tmp dst) m out (4*xs.length+1+(1+(5*xs.reverse.length+1)))) ?_) run
  funext i
  by_cases i₁ : i = dst
  · subst i; simp [z,n,sd.symm,td.symm,hd,signed,field,xs]
  by_cases i₂ : i = src
  · subst i; simp [z,n,sd,st,hs,signed,field,xs]
  by_cases i₃ : i = tmp
  · subst i; simp [td,ht,st.symm]
  simp [z,n,i₁,i₂,i₃]

theorem input (j : X) : Program (fun x => x j) := by
  refine ⟨Bool,inferInstance,true,12,?_⟩
  intro K inst src p apart
  refine ⟨copy (src j) (p false) (p true),?_⟩
  intro x m B hx read clean
  dsimp only
  have w := hx j
  have e : B+1 ≤ (B+1)^2 := Nat.le_self_pow (by decide) _
  exact ⟨by omega,_,by omega,
    copy_exec _ _ _ (apart _ _) (apart _ _) (by simp) _ m (read j) (clean _) (clean _)⟩

end CoconutDecember.PEJ5NativeLayerTail.Static

namespace CoconutDecember.PEJ5NativeLayerTail.Static

open Function (update)
open PEJ3BirthValueTape (SignedWord)
open Arithmetic (Port frames)
variable {K X L R : Type}

/-- Physical two-argument gates read both inputs, restore both, and
deposit one signed result. The other four stacks return empty. -/
def Gate (f : SignedWord → SignedWord → SignedWord) : Prop :=
  ∃ (code : Cmd Port) (D : ℕ), ∀ (x y : SignedWord) (B : ℕ),
    x.2.length ≤ B → y.2.length ≤ B →
    (f x y).2.length ≤ D*(B+1) ∧
    ∃ t, t ≤ D*(B+1)^2 ∧ Exec code (frames x y []) (frames x y (signed (f x y))) t

abbrev PairKeys (L R : Type) := Port ⊕ L ⊕ R

def left (p : PairKeys L R ↪ K) : L ↪ K :=
  ⟨fun l => p (.inr (.inl l)),by intro x y h; simpa using h⟩
def right (p : PairKeys L R ↪ K) : R ↪ K :=
  ⟨fun r => p (.inr (.inr r)),by intro x y h; simpa using h⟩
def place (l : L) (r : R) : Port ↪ PairKeys L R :=
  ⟨fun
      | .x => .inr (.inl l)
      | .y => .inr (.inr r)
      | i => .inl i,
    by intro i j; cases i <;> cases j <;> simp⟩

theorem lport (p : PairKeys L R ↪ K) (l : L) : left p l = p (.inr (.inl l)) := rfl
theorem rport (p : PairKeys L R ↪ K) (r : R) : right p r = p (.inr (.inr r)) := rfl
theorem place_eq (l : L) (r : R) (k : Port) : place l r k =
    match k with
    | .x => .inr (.inl l)
    | .y => .inr (.inr r)
    | i => .inl i := rfl

def erase (k : K) : Cmd K := .loop k Option.isSome (.pop k)
def invoke (p : PairKeys L R ↪ K) (l : L) (r : R) (code : Cmd Port) : Cmd K :=
  .seq (code.rename ((place l r).trans p)) (.seq (erase (left p l)) (erase (right p r)))

variable [DecidableEq K]

theorem erase_exec (m : Mem K) (k : K) :
    Exec (erase k) m (update m k []) (2*(m k).length+1) := by
  generalize h : m k = xs
  induction xs generalizing m with
  | nil =>
    have hm : update m k [] = m := by rw [← h,Function.update_eq_self]
    rw [hm]
    exact .stop (by simp [h])
  | cons x xs ih =>
    have u := ih (update m k (m k).tail) (by simp [h])
    rw [Function.update_idem] at u
    rw [show 2*(x::xs).length+1 = 1+1+(2*xs.length+1) by simp; omega]
    exact .more (by simp [h]) (.pop _ _) u

theorem invoke_exec (p : PairKeys L R ↪ K) (l : L) (r : R) (code : Cmd Port)
    (m : Mem K) (clean : ∀ k, m (p k) = []) (x y z : SignedWord) {t : ℕ}
    (run : Exec code (frames x y []) (frames x y (signed z)) t) :
    Exec (invoke p l r code)
      (update (update m (left p l) (signed x)) (right p r) (signed y))
      (update m (p (.inl .z)) (signed z))
      (t + (2*x.2.length+5+(2*y.2.length+5))) := by
  let a := (place l r).trans p
  let n := update (update m (left p l) (signed x)) (right p r) (signed y)
  let v := update n (p (.inl .z)) (signed z)
  have proj : n ∘ a = frames x y [] := by
    funext k
    change n (p (place l r k)) = _
    cases k <;> simp [n,place_eq,lport,rport,clean] <;> rfl
  have e : overlay a n (frames x y []) = n := by rw [← proj,overlay_self]
  have f : overlay a n (frames x y (signed z)) = v := by
    have h : frames x y (signed z) = update (frames x y []) .z (signed z) := by
      funext k; cases k <;> rfl
    rw [h,← overlay_write,e]
    rfl
  have gate := run.rename a n
  rw [e,f] at gate
  let w := update v (left p l) []
  have q := erase_exec v (left p l)
  have u := erase_exec w (right p r)
  have lval : v (left p l) = signed x := by simp [v,n,lport,rport]
  have rval : w (right p r) = signed y := by simp [w,v,n,lport,rport]
  rw [lval] at q
  rw [rval] at u
  have last : update w (right p r) [] = update m (p (.inl .z)) (signed z) := by
    funext k
    by_cases hl : k = left p l
    · subst k; simp [w,lport,rport,clean]
    by_cases hr : k = right p r
    · subst k; simp [rport,clean]
    by_cases hz : k = p (.inl .z)
    · subst k; simp [w,v,lport,rport]
    simp [hl,hr,hz,w,v,n]
  rw [last] at u
  have len (w : SignedWord) : 2*(signed w).length+1 = 2*w.2.length+5 := by
    simp [signed,field]; omega
  rw [len] at q u
  exact .seq gate (.seq q u)

theorem both {f g : (X → SignedWord) → SignedWord} {op : SignedWord → SignedWord → SignedWord}
    (a : Program f) (b : Program g) (c : Gate op) :
    Program (fun x => op (f x) (g x)) := by
  obtain ⟨L,iL,l,A,leftProg⟩ := a
  obtain ⟨R,iR,r,B,rightProg⟩ := b
  obtain ⟨code,D,h⟩ := c
  let E := A+B+1
  let F := A+B+D*E^2+4*E+10
  refine ⟨PairKeys L R,inferInstance,.inl .z,F,?_⟩
  intro K inst src p dis
  obtain ⟨a,ha⟩ := leftProg K src (left p) (fun i j => dis i (.inr (.inl j)))
  obtain ⟨b,hb⟩ := rightProg K src (right p) (fun i j => dis i (.inr (.inr j)))
  refine ⟨.seq a (.seq b (invoke p l r code)),?_⟩
  intro x m W hw read clean
  dsimp only
  obtain ⟨uf,t₁,c₁,r₁⟩ := ha x m W hw read (fun j => clean (.inr (.inl j)))
  let n := update m (left p l) (signed (f x))
  have same : ∀ i, n (src i) = signed (x i) :=
    fun i => (Function.update_of_ne (dis i (.inr (.inl l))) _ _).trans (read i)
  obtain ⟨ug,t₂,c₂,r₂⟩ := hb x n W hw same (fun j => by simp [n,lport,rport,clean])
  let Z := E*(W+1)
  have lf : (f x).2.length + 1 ≤ Z := by unfold Z E; rw [add_mul,add_mul,one_mul]; omega
  have lg : (g x).2.length + 1 ≤ Z := by unfold Z E; rw [add_mul,add_mul,one_mul]; omega
  obtain ⟨wv,t₃,c₃,r₃⟩ := h (f x) (g x) (Z-1) (by omega) (by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ Z)] at wv c₃
  have e : E ≤ E^2 := Nat.le_self_pow (by decide) _
  have step := Nat.mul_le_mul_right (W+1) (Nat.mul_le_mul_left D e)
  have wt : W+1 ≤ (W+1)^2 := Nat.le_self_pow (by decide) _
  have mul := Nat.mul_le_mul_left E wt
  have one : 1 ≤ (W+1)^2 := by omega
  change (op (f x) (g x)).2.length ≤ D * (E*(W+1)) at wv
  rw [← Nat.mul_assoc] at wv
  have out := invoke_exec p l r code m clean (f x) (g x) (op (f x) (g x)) r₃
  refine ⟨?_,_,?_,.seq r₁ (.seq r₂ out)⟩
  · unfold F
    rw [add_mul,add_mul,add_mul]
    omega
  · unfold Z at c₃ lf lg
    rw [mul_pow,← Nat.mul_assoc] at c₃
    unfold F
    simp only [add_mul,mul_assoc 4 E]
    omega

end CoconutDecember.PEJ5NativeLayerTail.Static

namespace CoconutDecember.PEJ5NativeLayerTail.Static

open PEJ3BirthValueTape (SignedWord)
open PEJ3CacheRoundCodes (RationalWord)
open PEJ3AffineToBirthCache (affineCoordinate)
open PEJ5WindowMachineTime LayerFrames
open PEJ5FramedRowAndCache (fractionOf)
open private wordProduct wordSum timesSigned plusSigned from PEJ3AffineToBirthCache
open Function (update)
variable {X : Type}

theorem mul_gate : Gate timesSigned := by
  refine ⟨Arithmetic.signedMul,60,?_⟩
  intro x y B hx hy
  obtain ⟨_,width,run⟩ := Arithmetic.signedMul_spec x y B hx hy
  exact ⟨width.trans (by omega),run⟩

theorem add_gate : Gate plusSigned := by
  refine ⟨Arithmetic.signedAdd,48,?_⟩
  intro x y B hx hy
  obtain ⟨_,width,t,h,run⟩ := Arithmetic.signedAdd_spec x y B hx hy
  have le : B+1 ≤ (B+1)^2 := Nat.le_self_pow (by decide) _
  exact ⟨width.trans (by omega),t,by omega,run⟩

theorem clearSign {f : (X → SignedWord) → SignedWord} (a : Program f) :
    Program (fun x => (false,(f x).2)) := by
  obtain ⟨T,iT,d,C,pr⟩ := a
  refine ⟨T,iT,d,C+2,?_⟩
  intro K inst src p dis
  obtain ⟨c,h⟩ := pr K src p dis
  refine ⟨.seq c (.seq (.pop (p d)) (.push (p d) (some false))),?_⟩
  intro x m B width read clean
  dsimp only
  obtain ⟨w,t,cost,run⟩ := h x m B width read clean
  have one : 1 ≤ (B+1)^2 := Nat.one_le_iff_ne_zero.mpr (by positivity)
  refine ⟨by rw [add_mul]; omega,t+(1+1),by rw [add_mul]; omega,.seq run ?_⟩
  simpa [signed,field] using Exec.seq (Exec.pop (update m (p d) (signed (f x))) (p d))
    (Exec.push _ (p d) (some false))

def WordProgram (f : (X → SignedWord) → RationalWord) : Prop :=
  Program (fun x => (f x).numerator) ∧ Program (fun x => (false,(f x).denominator))

theorem fixed (w : RationalWord) : WordProgram (X := X) (fun _ => w) :=
  ⟨constant _,constant _⟩

def readWord (n d : X) (x : X → SignedWord) : RationalWord := ⟨x n,(x d).2⟩

theorem read_word (n d : X) : WordProgram (readWord n d) :=
  ⟨input n,clearSign (input d)⟩

theorem product {f g : (X → SignedWord) → RationalWord} (a : WordProgram f) (b : WordProgram g) :
    WordProgram (fun x => (wordProduct (f x) (g x)).word) :=
  ⟨both a.1 b.1 mul_gate,both a.2 b.2 mul_gate⟩

theorem sum {f g : (X → SignedWord) → RationalWord} (a : WordProgram f) (b : WordProgram g) :
    WordProgram (fun x => (wordSum (f x) (g x)).word) := by
  refine ⟨?_,both a.2 b.2 mul_gate⟩
  simpa only [wordSum,timesSigned,Bool.xor_false] using
    both (both a.1 b.2 mul_gate) (both b.1 a.2 mul_gate) add_gate

theorem affine {n : ℕ} (ws xs : (X → SignedWord) → Fin n → RationalWord)
    (b : (X → SignedWord) → RationalWord)
    (hw : ∀ j, WordProgram (fun x => ws x j))
    (hx : ∀ j, WordProgram (fun x => xs x j)) (hb : WordProgram b) :
    WordProgram (fun x => (affineCoordinate (ws x) (xs x) (b x)).word) := by
  induction n with
  | zero => exact hb
  | succ n ih =>
    exact sum (product (hw 0) (hx 0))
      (ih (fun x j => ws x j.succ) (fun x j => xs x j.succ)
        (fun j => hw j.succ) (fun j => hx j.succ))

theorem moments {d : ℕ} (eps : ℚ) (xs : (X → SignedWord) → Fin d → RationalWord)
    (hx : ∀ i, WordProgram (fun x => xs x i)) :
    let m := fun x => wordMoments eps (xs x)
    WordProgram (fun x => (m x).mean.word) ∧
    (∀ i : Fin d, WordProgram (fun x => (m x).centered[i.val].word)) ∧
    WordProgram (fun x => (m x).bound.word) ∧ WordProgram (fun x => (m x).radicand.word) := by
  let avg := fun x => (wordMoments eps (xs x)).mean.word
  have ha : WordProgram avg :=
    affine (fun _ _ => fractionOf (d : ℚ)⁻¹) xs (fun _ => fractionOf 0)
      (fun _ => fixed _) hx (fixed _)
  let center := fun x (i : Fin d) => (wordMoments eps (xs x)).centered[i.val].word
  have hc (i : Fin d) : WordProgram (fun x => center x i) := by
    have e : ∀ x, center x i = (affineCoordinate (d := 1) (fun _ => fractionOf (-1))
        (fun _ => avg x) (xs x i)).word := by
      intro x
      simp only [center,avg,wordMoments,Vector.getElem_ofFn]
    simp only [e]
    exact affine (n := 1) (fun _ _ => fractionOf (-1)) (fun x _ => avg x) (fun x => xs x i)
      (fun _ => fixed _) (fun _ => ha) (hx i)
  have hab (i : Fin d) : WordProgram (fun x => absoluteWord (center x i)) :=
    ⟨clearSign (hc i).1,(hc i).2⟩
  have square := affine center center (fun _ => fractionOf 0) hc hc (fixed _)
  exact ⟨ha,hc,affine (fun _ _ => fractionOf 1) (fun x i => absoluteWord (center x i))
    (fun _ => fractionOf 0) (fun _ => fixed _) hab (fixed _),
    affine (n := 1) (fun _ _ => fractionOf (d : ℚ)⁻¹)
      (fun x _ => (affineCoordinate (center x) (center x) (fractionOf 0)).word)
      (fun _ => fractionOf eps) (fun _ => fixed _) (fun _ => square) (fixed _)⟩

end CoconutDecember.PEJ5NativeLayerTail.Static

namespace CoconutDecember.PEJ5NativeLayerTail.Static

open PEJ3BirthValueTape (SignedWord)
open Function (update)

variable {K X : Type}

/-- The decision is already in the control path when this loop starts.
It consumes the entire temporary field, including the stop symbol. -/
private theorem unwrite [DecidableEq K] (m : Mem K) (k : K) (empty : m k = [])
    (xs : Tape) :
    Exec (.loop k Option.isSome (.pop k)) (update m k xs) m (2*xs.length+1) := by
  induction xs with
  | nil =>
    have e : update m k [] = m := by rw [← empty, Function.update_eq_self]
    rw [e]
    exact .stop (by simp [empty])
  | cons a xs ih =>
    have step := Exec.pop (update m k (a::xs)) k
    simp only [Function.update_self, List.tail_cons, Function.update_idem] at step
    rw [show 2*(a::xs).length+1 = 1+1+(2*xs.length+1) by simp; omega]
    exact .more (by simp) step ih

/-- Evaluate a signed test once and run just one of two finite blocks.
Each chosen branch starts in the original memory. Renaming the second
branch's destination gives both blocks the same physical output port. -/
theorem selectSign {f g h : (X → SignedWord) → SignedWord}
    (a : Program f) (b : Program g) (c : Program h) :
    Program (fun x => if (f x).1 then g x else h x) := by
  classical
  obtain ⟨F, iF, df, A, hf⟩ := a
  obtain ⟨G, iG, dg, B, hg⟩ := b
  obtain ⟨H, iH, dh, C, hh⟩ := c
  let ef : F ↪ F ⊕ G ⊕ H := ⟨Sum.inl, Sum.inl_injective⟩
  let eg : G ↪ F ⊕ G ⊕ H :=
    ⟨fun j => .inr (.inl j), by intro i j e; simpa using e⟩
  let eh₀ : H ↪ F ⊕ G ⊕ H :=
    ⟨fun j => .inr (.inr j), by intro i j e; simpa using e⟩
  let eh := eh₀.trans (Equiv.swap (eh₀ dh) (eg dg)).toEmbedding
  have same : eh dh = eg dg := Equiv.swap_apply_left _ _
  let D := 3*A+B+C+6
  refine ⟨F ⊕ G ⊕ H, inferInstance, eg dg, D, ?_⟩
  intro K inst src p dis
  obtain ⟨test, ht⟩ := hf K src (ef.trans p) (fun i j => dis i (ef j))
  obtain ⟨yes, hy⟩ := hg K src (eg.trans p) (fun i j => dis i (eg j))
  obtain ⟨no, hn⟩ := hh K src (eh.trans p) (fun i j => dis i (eh j))
  let k := p (ef df)
  let sign : Option Cell → Bool := fun z => z == some (some true)
  let wipe : Cmd K := .loop k Option.isSome (.pop k)
  refine ⟨.seq test (.test k sign (.seq wipe yes) (.seq wipe no)), ?_⟩
  intro x m W hw read clean
  obtain ⟨uf, t, ct, rt⟩ := ht x m W hw read (fun j => clean (ef j))
  let u := update m k (signed (f x))
  have chk : sign (u k).head? = (f x).1 := by
    dsimp only [u]
    rw [Function.update_self]
    simp only [signed, field, List.map_cons, List.cons_append, List.head?_cons]
    cases (f x).1 <;> rfl
  have undo : Exec wipe u m (2*(f x).2.length+5) := by
    have e : 2*(signed (f x)).length+1 = 2*(f x).2.length+5 := by
      simp [signed, field]; omega
    rw [← e]
    exact unwrite m k (clean _) _
  have len : (f x).2.length ≤ A*(W+1)^2 :=
    uf.trans (Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide) _))
  have pos : 1 ≤ (W+1)^2 := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have cost : D*(W+1)^2 =
      3*(A*(W+1)^2) + B*(W+1)^2 + C*(W+1)^2 + 6*(W+1)^2 := by
    unfold D
    rw [Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.mul_assoc]
  dsimp only
  cases e : (f x).1
  · obtain ⟨w, n, cn, rn⟩ := hn x m W hw read (fun j => clean (eh j))
    have dst : (eh.trans p) dh = p (eg dg) := congrArg p same
    rw [dst] at rn
    refine ⟨w.trans (Nat.mul_le_mul_right _ (by unfold D; omega)), _, ?_,
      .seq rt (.no (chk.trans e) (.seq undo rn))⟩
    rw [cost]
    omega
  · obtain ⟨w, n, cn, rn⟩ := hy x m W hw read (fun j => clean (eg j))
    refine ⟨w.trans (Nat.mul_le_mul_right _ (by unfold D; omega)), _, ?_,
      .seq rt (.yes (chk.trans e) (.seq undo rn))⟩
    rw [cost]
    omega

end CoconutDecember.PEJ5NativeLayerTail.Static

namespace CoconutDecember.PEJ5NativeLayerTail.Static

open Function (update)
open PEJ3BirthValueTape (SignedWord)

variable {X Z K : Type}

/-- A fixed command returns the whole vector in distinct registers.  The
overlay preserves inputs, the emptied private workspace and all other tapes. -/
def VectorProgram (f : Z → (X → SignedWord) → SignedWord) : Prop :=
  ∃ (T : Type) (_ : Fintype T) (dst : Z ↪ T) (C : ℕ),
    ∀ (K : Type) [DecidableEq K] (src : X → K) (p : T ↪ K),
    (∀ i k, src i ≠ p k) →
    ∃ code : Cmd K, ∀ (x : X → SignedWord) (m : Mem K) (B : ℕ),
      (∀ i, (x i).2.length ≤ B) → (∀ i, m (src i) = signed (x i)) →
      (∀ k, m (p k) = []) →
        (∀ j, (f j x).2.length ≤ C*(B+1)) ∧
        ∃ t, t ≤ C*(B+1)^2 ∧
          Exec code m (overlay (dst.trans p) m (fun j => signed (f j x))) t

namespace VectorProgram

def batch (code : Z → Cmd K) : List Z → Cmd K
  | [] => .skip
  | i :: is => .seq (batch code is) (code i)

private def block {T : Z → Type} (i : Z) : T i ↪ Sigma T :=
  ⟨fun k => ⟨i,k⟩,by intro a b h; simpa using h⟩

private def targets {T : Z → Type} (dst : ∀ i, T i) : Z ↪ Sigma T :=
  ⟨fun i => ⟨i,dst i⟩,fun _ _ h => congrArg Sigma.fst h⟩

private theorem coeff_le (c : Z → ℕ) (i : Z) (is : List Z) (hi : i ∈ is) :
    c i ≤ (is.map c).sum := by
  induction is with
  | nil => simp at hi
  | cons j is ih =>
    rw [List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp hi with e | h
    · subst j; omega
    · exact (ih h).trans (Nat.le_add_left _ _)

private noncomputable def state [DecidableEq Z] (out : Z ↪ K) (m : Mem K) (result : Mem Z)
    (is : List Z) : Mem K :=
  overlay out m (fun i => if i ∈ is then result i else m (out i))

private theorem state_write [DecidableEq Z] [DecidableEq K] (out : Z ↪ K) (m : Mem K)
    (result : Mem Z) (i : Z) (is : List Z) :
    update (state out m result is) (out i) (result i) = state out m result (i :: is) := by
  unfold state
  rw [overlay_write]
  congr 1
  funext j
  by_cases e : j = i
  · subst j; simp
  simp [e]

private theorem state_fresh [DecidableEq Z] {T : Z → Type} (p : Sigma T ↪ K)
    (dst : ∀ i, T i) (m : Mem K) (result : Mem Z) (is : List Z) {i : Z} (hi : i ∉ is)
    (k : T i) :
    state ((targets dst).trans p) m result is (p ⟨i,k⟩) = m (p ⟨i,k⟩) := by
  let out := (targets dst).trans p
  by_cases h : ∃ j, out j = p ⟨i,k⟩
  · obtain ⟨j,hj⟩ := h
    have e : j = i := congrArg Sigma.fst (p.injective hj)
    subst j
    change state out m result is (p ⟨i,k⟩) = _
    rw [← hj,state,overlay_at,if_neg hi]
  exact overlay_away out m _ (fun j e => h ⟨j,e⟩)

theorem of_forall [Fintype Z] {f : Z → (X → SignedWord) → SignedWord}
    (hf : ∀ i, Program (f i)) : VectorProgram f := by
  classical
  unfold Program at hf
  choose T ft dst c build using hf
  let _ : ∀ i, Fintype (T i) := ft
  let all := (Finset.univ : Finset Z).toList
  have member (i : Z) : i ∈ all := by simp [all]
  let C := (all.map c).sum + 1
  refine ⟨Sigma T,inferInstance,targets dst,C,?_⟩
  intro K inst src p dis
  let slot (i : Z) := (block (T := T) i).trans p
  let out := (targets dst).trans p
  choose code run using fun i => build i K src (slot i) (fun j k => dis j ⟨i,k⟩)
  refine ⟨batch code all,?_⟩
  intro x m B hx read clean
  let result : Mem Z := fun i => signed (f i x)
  have width (i : Z) : (f i x).2.length ≤ C * (B+1) := by
    have a := (run i x m B hx read (fun k => clean ⟨i,k⟩)).1
    exact a.trans (Nat.mul_le_mul_right _ ((coeff_le c i all (member i)).trans
      (Nat.le_succ _)))
  have trace (is : List Z) (nd : is.Nodup) :
      ∃ t, t ≤ ((is.map c).sum+1)*(B+1)^2 ∧
        Exec (batch code is) m (state out m result is) t := by
    induction is with
    | nil =>
      have eq : state out m result [] = m := by
        simpa only [state,List.not_mem_nil,if_false,Function.comp_def] using overlay_self out m
      rw [eq]
      refine ⟨1,?_,.skip m⟩
      exact Nat.one_le_iff_ne_zero.mpr (by positivity)
    | cons i is ih =>
      obtain ⟨fresh,nodup⟩ := List.nodup_cons.mp nd
      obtain ⟨t,ht,prev⟩ := ih nodup
      have source (j : X) : state out m result is (src j) = signed (x j) := by
        unfold state
        rw [overlay_away _ _ _ (fun u => (dis j (targets dst u)).symm),read]
      have empty (k : T i) : state out m result is (slot i k) = [] :=
        (state_fresh p dst m result is fresh k).trans (clean _)
      obtain ⟨_,u,hu,next⟩ := run i x _ B hx source empty
      change Exec (code i) _ (update (state out m result is) (out i) (result i)) u at next
      rw [state_write] at next
      refine ⟨t+u,?_,.seq prev next⟩
      rw [List.map_cons,List.sum_cons,add_assoc,add_comm (c i),add_mul]
      exact Nat.add_le_add ht hu
  obtain ⟨t,ht,runAll⟩ := trace all (Finset.nodup_toList Finset.univ)
  have done : state out m result all = overlay out m result := by simp [state,member]
  rw [done] at runAll
  exact ⟨width,t,ht,runAll⟩

theorem post {T : Type} (src : X → K) (p : T ↪ K) (dst : Z ↪ T)
    (dis : ∀ i k, src i ≠ p k) (m : Mem K) (clean : ∀ k, m (p k) = [])
    (y : Z → SignedWord) :
    let n := overlay (dst.trans p) m (fun j => signed (y j))
    (∀ j, n (p (dst j)) = signed (y j)) ∧
    (∀ i, n (src i) = m (src i)) ∧
    (∀ k, (∀ j, dst j ≠ k) → n (p k) = []) ∧
    (∀ k, (∀ b, p b ≠ k) → n k = m k) := by
  refine ⟨fun j => overlay_at (dst.trans p) m _ j,?_,?_,?_⟩
  · exact fun i => overlay_away (dst.trans p) m _ (fun j => (dis i (dst j)).symm)
  · intro k h
    exact (overlay_away (dst.trans p) m (fun j => signed (y j))
      (fun j e => h j (p.injective e))).trans (clean k)
  · exact fun k h => overlay_away (dst.trans p) m _ (fun j => h (dst j))

end VectorProgram

theorem vector [Fintype Z] {f : Z → (X → SignedWord) → SignedWord}
    (hf : ∀ i, Program (f i)) : VectorProgram f :=
  VectorProgram.of_forall hf

theorem vector_fin {d : ℕ} {f : Fin d → (X → SignedWord) → SignedWord}
    (hf : ∀ i, Program (f i)) : VectorProgram f :=
  vector hf

end CoconutDecember.PEJ5NativeLayerTail.Static

namespace CoconutDecember.PEJ5NativeLayerTail.Static

open I4 I10
open PEJ3BirthValueTape (SignedWord)
open PEJ3CacheRoundCodes (RationalWord)
open PEJ3AffineToBirthCache (affineCoordinate)
open PEJ5WindowMachineTime LayerFrames
open PEJ5FramedRowAndCache (fractionOf)

variable {X Z : Type} {d : ℕ}

theorem rectify_word {f : (X → SignedWord) → RationalWord} (a : WordProgram f) :
    WordProgram (fun x => rectify (f x)) := by
  constructor
  · simpa only [rectify,apply_ite RationalWord.numerator] using
      selectSign a.1 (constant (fractionOf 0).numerator) a.1
  · have h := selectSign a.1 (constant (false,(fractionOf 0).denominator)) a.2
    convert h using 1
    funext x
    cases hsign : (f x).numerator.1 <;> simp [rectify,hsign]

def splitWord (w : RationalWord) (den : Bool) : SignedWord :=
  if den then (false,w.denominator) else w.numerator

def raw (x : X → RationalWord) (j : X × Bool) : SignedWord := splitWord (x j.1) j.2
def unpack (x : X × Bool → SignedWord) (i : X) := readWord (i,false) (i,true) x

theorem unpack_raw (x : X → RationalWord) : unpack (raw x) = x := rfl

theorem unpack_word (i : X) : WordProgram (fun x => unpack x i) :=
  read_word (i,false) (i,true)

def ArrayProgram (f : (X → RationalWord) → Z → RationalWord) : Prop :=
  ∀ i, WordProgram (fun x => f (unpack x) i)

theorem ArrayProgram.vectorize [Fintype Z] {f : (X → RationalWord) → Z → RationalWord}
    (h : ArrayProgram f) :
    VectorProgram (fun i x => raw (f (unpack x)) i) := by
  apply vector
  rintro ⟨i,b⟩
  cases b
  · exact (h i).1
  · exact (h i).2

def ffn (W : LayerWeights d) (bias : LayerBiases W) (xs : Fin d → RationalWord)
    (i : Fin d) : RationalWord := (ffnWords W bias xs).1[i.val]

/-- A single vector program computes both affine maps, the intervening
sign tests and the skip from the same normalized row. -/
theorem ffn_program (W : LayerWeights d) (bias : LayerBiases W) :
    ArrayProgram (ffn W bias) := by
  let u := fun x (j : Fin W.ffnDim) => rectify (linearLane W.W1 bias.b1 (unpack x) j).word
  have hu (j : Fin W.ffnDim) : WordProgram (fun x => u x j) :=
    rectify_word (affine (fun _ k => fractionOf (W.W1 j k)) unpack (fun _ => fractionOf (bias.b1 j))
      (fun _ => fixed _) unpack_word (fixed _))
  intro i
  let w := Fin.cons (α := fun _ => RationalWord) (fractionOf 1) (fun j => fractionOf (W.W2 i j))
  let v := fun x => Fin.cons (α := fun _ => RationalWord) (unpack x i) (u x)
  have hv (k) : WordProgram (fun x => v x k) := by
    refine Fin.cases (unpack_word i) (fun j => hu j) k
  have out := affine (fun _ => w) v (fun _ => fractionOf (bias.b2 i))
    (fun j => fixed (w j)) hv (fixed _)
  simpa only [ffn,ffnWords,Vector.getElem_map,Vector.getElem_ofFn,skipLane,u,w,v] using out

abbrev Axis (W : LayerWeights d) := Fin d ⊕ ((h : Fin W.headCount) × Fin (W.valueDims h))

def projection (W : LayerWeights d) (bias : LayerBiases W) (x : Axis W → RationalWord)
    (i : Fin d) : RationalWord :=
  let heads := concatHeads W.valueDims (fun h k => x (.inr ⟨h,k⟩))
  (affineCoordinate (Fin.cons (fractionOf 1) (fun j => fractionOf (W.WO i j)))
    (Fin.cons (x (.inl i)) heads) (fractionOf (bias.bO i))).word

theorem projection_program (W : LayerWeights d) (bias : LayerBiases W) :
    ArrayProgram (projection W bias) := by
  intro i
  let w := Fin.cons (α := fun _ => RationalWord) (fractionOf 1) (fun j => fractionOf (W.WO i j))
  let v := fun (x : Axis W × Bool → SignedWord) =>
    Fin.cons (α := fun _ => RationalWord) (unpack x (.inl i))
      (concatHeads W.valueDims (fun h k => unpack x (.inr ⟨h,k⟩)))
  have hv (k) : WordProgram (fun x => v x k) := by
    refine Fin.cases (unpack_word (X := Axis W) (.inl i)) (fun j => ?_) k
    exact unpack_word _
  exact affine (fun _ => w) v (fun _ => fractionOf (bias.bO i))
    (fun j => fixed (w j)) hv (fixed _)

/-- The first normalization begins from the actual output projection
and the second from the second affine map and its own skip. -/
def momentsOf (eps : ℚ) (f : (X → RationalWord) → Fin d → RationalWord)
    (x : X → RationalWord) : (Fin d ⊕ Bool) → RationalWord
  | .inl i => (wordMoments eps (f x)).centered[i.val].word
  | .inr false => (wordMoments eps (f x)).bound.word
  | .inr true => (wordMoments eps (f x)).radicand.word

theorem ArrayProgram.momentsOf_program {f : (X → RationalWord) → Fin d → RationalWord}
    (h : ArrayProgram f) (eps : ℚ) : ArrayProgram (momentsOf eps f) := by
  obtain ⟨_,hc,hb,hr⟩ := moments eps (fun x => f (unpack x)) h
  rintro (i | (_|_))
  · exact hc i
  · exact hb
  · exact hr

end CoconutDecember.PEJ5NativeLayerTail.Static

namespace CoconutDecember.PEJ5NativeLayerTail.Bundle

variable {Z : Type} {T : Z → Type}

/-- Each block retains its own type of tape addresses. -/
def port (i : Z) : T i ↪ Sigma T :=
  ⟨fun k => ⟨i,k⟩,by intro a b h; simpa using h⟩

def bank (m : ∀ i, Mem (T i)) : Mem (Sigma T) := fun k => m k.1 k.2

def unroll (cmd : ∀ i, Cmd (T i)) : List Z → Cmd (Sigma T)
  | [] => .skip
  | i :: is => .seq (unroll cmd is) ((cmd i).rename (port i))

noncomputable def program [Fintype Z] (cmd : ∀ i, Cmd (T i)) : Cmd (Sigma T) :=
  unroll cmd Finset.univ.toList

private noncomputable def state (m n : ∀ i, Mem (T i)) (is : List Z) : Mem (Sigma T) := by
  classical
  exact fun k => if k.1 ∈ is then n k.1 k.2 else m k.1 k.2

private theorem state_cons (m n : ∀ i, Mem (T i)) (i : Z) (is : List Z) :
    overlay (port i) (state m n is) (n i) = state m n (i :: is) := by
  funext k
  obtain ⟨j,k⟩ := k
  by_cases e : i = j
  · subst j
    change overlay (port i) (state m n is) (n i) (port i k) = _
    rw [overlay_at]
    simp [state]
  have h (x : T i) : port i x ≠ (⟨j,k⟩ : Sigma T) := fun f => e (congrArg Sigma.fst f)
  rw [overlay_away _ _ _ h]
  by_cases hj : j ∈ is
  · have yes : j ∈ i :: is := List.mem_cons_of_mem i hj
    simp only [state,if_pos hj,if_pos yes]
  · have no : j ∉ i :: is := by simp [Ne.symm e,hj]
    simp only [state,if_neg hj,if_neg no]

section
variable [∀ i, DecidableEq (T i)] [DecidableEq (Sigma T)]
variable {cmd : ∀ i, Cmd (T i)} {m n : ∀ i, Mem (T i)} {ticks : Z → ℕ}

/-- The only extra instruction is the initial skip, including when
there are no blocks.  Unvisited blocks keep their entire input tape. -/
theorem independent_list (runs : ∀ i, Exec (cmd i) (m i) (n i) (ticks i))
    (is : List Z) (nd : is.Nodup) (all : ∀ i, i ∈ is) :
    Exec (unroll cmd is) (bank m) (bank n) ((is.map ticks).sum + 1) := by
  have h (js : List Z) (nodup : js.Nodup) :
      Exec (unroll cmd js) (bank m) (state m n js) ((js.map ticks).sum + 1) := by
    induction js with
    | nil =>
      have init : state m n [] = bank m := by funext k; simp [state,bank]
      rw [init]
      exact .skip _
    | cons i js ih =>
      obtain ⟨fresh,rest⟩ := List.nodup_cons.mp nodup
      have eq : m i = state m n js ∘ port i := by
        funext k
        change m i k = state m n js ⟨i,k⟩
        simp [state,fresh]
      have start : overlay (port i) (state m n js) (m i) = state m n js := by
        exact (congrArg (overlay (port i) (state m n js)) eq).trans (overlay_self _ _)
      have next := (runs i).rename (port i) (state m n js)
      rw [start,state_cons] at next
      rw [List.map_cons,List.sum_cons,add_assoc,add_comm (ticks i)]
      exact .seq (ih rest) next
  have done : state m n is = bank n := by funext k; simp [state,bank,all]
  rw [← done]
  exact h is nd

theorem independent [Fintype Z] (runs : ∀ i, Exec (cmd i) (m i) (n i) (ticks i)) :
    Exec (program cmd) (bank m) (bank n) ((Finset.univ.toList.map ticks).sum + 1) :=
  independent_list runs _ (Finset.nodup_toList _) (by simp)

end

theorem cost_bound [Fintype Z] (ticks k : Z → ℕ) (B : ℕ)
    (hb : 1 ≤ B) (ht : ∀ i, ticks i ≤ k i * B) :
    (Finset.univ.toList.map ticks).sum + 1 ≤ (1 + (Finset.univ.toList.map k).sum) * B := by
  have h (is : List Z) : (is.map ticks).sum ≤ (is.map k).sum * B := by
    induction is with
    | nil => simp
    | cons i is ih =>
      rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,add_mul]
      exact Nat.add_le_add (ht i) ih
  rw [add_mul,one_mul,add_comm _ 1]
  exact Nat.add_le_add hb (h _)

end CoconutDecember.PEJ5NativeLayerTail.Bundle

namespace CoconutDecember.PEJ5NativeLayerTail.Out

open PEJ3BirthValueTape (SignedWord decodeSigned)
open PEJ3BitSubtract (value digit)
open PEJ3BinaryWidths (Canonical)
open PEJ3WeightBitCost (trimBits trimBits_spec)
open PEJ3WeightEncode (encode)
open PEJ3PhysicalTableBuild (encode_value_canonical)
open PEJ5FramedRowAndCache (fractionOf)

/-- Cancel exactly one scale mark for each low zero consumed. -/
def stripLow : ℕ → List Bool → ℕ × List Bool
  | g+1, false::bs => stripLow g bs
  | g, bs => (g,bs)

/-- High zeros are discarded first. An empty magnitude has the unique
standard representation of zero, even for a negative input sign. -/
def reduce (g : ℕ) (q : SignedWord) : ℕ × SignedWord :=
  match trimBits q.2 with
  | [] => (0, (false, []))
  | b::bs =>
    let p := stripLow g (b::bs)
    (p.1, (q.1,p.2))

theorem stripLow_shape (g : ℕ) (xs : List Bool) :
    let p := stripLow g xs
    p.1 ≤ g ∧ p.2.length ≤ xs.length ∧ xs = List.replicate (g-p.1) false ++ p.2 := by
  induction g generalizing xs with
  | zero => exact ⟨le_rfl, le_rfl, rfl⟩
  | succ g ih =>
    cases xs with
    | nil => simp [stripLow]
    | cons b bs =>
      cases b
      · obtain ⟨h, l, e⟩ := ih bs
        change (stripLow g bs).1 ≤ g+1 ∧ (stripLow g bs).2.length ≤ (false::bs).length ∧
          false::bs = List.replicate (g+1-(stripLow g bs).1) false ++ (stripLow g bs).2
        refine ⟨by omega, by simp; omega, ?_⟩
        rw [show g+1-(stripLow g bs).1 = g-(stripLow g bs).1+1 by omega,
          List.replicate_succ, List.cons_append]
        exact congrArg (List.cons false) e
      · simp [stripLow]

private theorem powerEncode (g : ℕ) :
    encode (2^g) = List.replicate g false ++ [true] := by
  have e : value (List.replicate g false ++ [true]) = 2^g := by
    induction g with
    | zero => decide
    | succ g ih =>
      rw [List.replicate_succ, List.cons_append, value, ih, pow_succ']
      simp [digit]
  rw [← e]
  exact encode_value_canonical _ (Or.inr ⟨_, rfl⟩)

private theorem tailCanonical {xs : List Bool} (h : Canonical (false::xs)) : Canonical xs := by
  rcases h with h | ⟨w, hw⟩
  · contradiction
  cases w with
  | nil => simp at hw
  | cons b w => exact Or.inr ⟨w, (List.cons.inj hw).2⟩

private theorem dyadic_standard (g : ℕ) (s : Bool) (xs : List Bool)
    (hc : Canonical xs) (hp : 0 < value xs) (co : (value xs).Coprime (2^g)) :
    dyadic g (s,xs) = fractionOf ((decodeSigned (s,xs) : ℚ) / 2^g) := by
  let a := decodeSigned (s,xs)
  let b : ℤ := ↑(2^g : ℕ)
  have habs : a.natAbs = value xs := by
    cases s <;> simp [a, decodeSigned, PEJ3BitDivision.signedWord]
  have hb : 0 < b := Int.natCast_pos.mpr (Nat.two_pow_pos _)
  have hco : a.natAbs.Coprime b.natAbs := by simpa only [b, habs, Int.natAbs_natCast] using co
  have hn := Rat.num_div_eq_of_coprime hb hco
  have hd := Rat.den_div_eq_of_coprime hb hco
  have be : (b : ℚ) = 2^g := by simp [b]
  rw [be] at hn hd
  have he : ((a : ℚ) / 2^g).den = 2^g := Int.ofNat_inj.mp hd
  have hs : decide (a < 0) = s := by
    cases s <;> simp [a, decodeSigned, PEJ3BitDivision.signedWord, hp]
  change dyadic g (s,xs) = fractionOf ((a : ℚ) / 2^g)
  rw [fractionOf, hn, he, PEJ3ScoreBitInput.encodeSigned, hs, habs,
    encode_value_canonical _ hc, powerEncode]
  rfl

private theorem stripLow_exact (g : ℕ) (s : Bool) (xs : List Bool)
    (hc : Canonical xs) (hp : 0 < value xs) :
    let p := stripLow g xs
    dyadic p.1 (s,p.2) = fractionOf ((decodeSigned (s,xs) : ℚ) / 2^g) := by
  induction g generalizing xs with
  | zero =>
    exact dyadic_standard 0 s xs hc hp (by rw [pow_zero]; exact Nat.coprime_one_right _)
  | succ g ih =>
    cases xs with
    | nil => exact False.elim (Nat.lt_irrefl _ hp)
    | cons b bs =>
      cases b
      · have pos : 0 < value bs := by simp [value, digit] at hp; omega
        have e : (decodeSigned (s,false::bs) : ℚ) / 2^(g+1) =
            (decodeSigned (s,bs) : ℚ) / 2^g := by
          cases s <;> simp [decodeSigned, PEJ3BitDivision.signedWord, value, digit, pow_succ] <;> ring
        rw [e]
        exact ih bs (tailCanonical hc) pos
      · apply dyadic_standard (g+1) s (true::bs) hc hp
        exact Nat.Coprime.pow_right _ (Nat.coprime_two_right.mpr ⟨value bs, by
          simp [value, digit]; omega⟩)

theorem reduce_spec (g : ℕ) (q : SignedWord) :
    let p := reduce g q
    dyadic p.1 p.2 = fractionOf ((decodeSigned q : ℚ) / 2^g) ∧
      p.1 ≤ g ∧ p.2.2.length ≤ q.2.length := by
  obtain ⟨hv, hc, hl, _⟩ := trimBits_spec q.2
  have eq : decodeSigned q = decodeSigned (q.1, trimBits q.2) := by
    simp only [decodeSigned, PEJ3BitDivision.signedWord, hv]
  rw [eq]
  unfold reduce
  cases e : trimBits q.2 with
  | nil =>
    refine ⟨?_, Nat.zero_le _, Nat.zero_le _⟩
    have zero : decodeSigned (q.1,[]) = 0 := by
      simp [decodeSigned, PEJ3BitDivision.signedWord, value]
    rw [zero, Int.cast_zero, zero_div]
    rfl
  | cons b bs =>
    rw [e] at hc hl
    have pos : 0 < value (b::bs) := by
      by_contra! neg
      have h := encode_value_canonical _ hc
      rw [show value (b::bs) = 0 by omega, PEJ3WeightEncode.encode_zero] at h
      contradiction
    obtain ⟨hs, le, _⟩ := stripLow_shape g (b::bs)
    exact ⟨stripLow_exact g q.1 (b::bs) hc pos, hs, le.trans hl⟩

#guard reduce 5 (true, []) == (0, (false, []))
#guard reduce 7 (true, [false,false]) == (0, (false, []))
#guard reduce 0 (true, [false,true,false]) == (0, (true, [false,true]))
#guard reduce 1 (false, [false,false,true,false]) == (0, (false, [false,true]))
#guard reduce 3 (true, [false,false,true,true,false]) == (1, (true, [true,true]))

end CoconutDecember.PEJ5NativeLayerTail.Out

namespace CoconutDecember.PEJ5NativeLayerTail.Read

open Function (update)
open PEJ5WindowMachineTime StoredFrames GeometricClock
open PEJ3BirthValueTape (SignedWord decodeSigned)
open PEJ3FramedHeadBitTime.Output (Consumed writeRows consumeFromEnd consumeFromEnd_written frameCells writeRows_spec)
open PEJ3ScoreTape (Cursor)
open PEJ5FramedRowAndCache (HiddenAt)
open Out (Key)
variable {d : ℕ}

def sweep (k : Key d) : Cmd (Key d) := .loop k Option.isSome (.pop k)

theorem sweep_exec (m : Mem (Key d)) (k : Key d) :
    Exec (sweep k) m (update m k []) (2*(m k).length+1) := by
  generalize h : m k = xs
  induction xs generalizing m with
  | nil =>
    have hm : update m k [] = m := by rw [← h,Function.update_eq_self]
    rw [hm]
    exact .stop (by simp [h])
  | cons x xs ih =>
    have r := ih (update m k (m k).tail) (by simp [h])
    rw [Function.update_idem] at r
    rw [show 2*(x::xs).length+1 = 1+1+(2*xs.length+1) by simp; omega]
    exact .more (by simp [h]) (.pop _ _) r

def entry (d : ℕ) (c : Cursor) : Mem (Key d)
  | .left => wire c.left
  | .right => wire c.right
  | _ => []

def materialize (d : ℕ) : Cmd (Key d) :=
  .seq (ingest d) (.seq (Out.emit (Function.Embedding.refl (Key d)) (some true)) (sweep .scale))

def time (s : ℕ) (q : Fin d → SignedWord) := cost s q + (Out.ticks s q + (2*s+1))

theorem materialize_exec (g : List Unit) (q : Fin d → SignedWord) (tail : List PEJ3ScoreTape.Cell) :
    Exec (materialize d) (source g q (wire tail)) (entry d (Out.cursor g.length q [] tail))
      (time g.length q) := by
  let p := Function.Embedding.refl (Key d)
  let m := loaded g.length q (wire tail)
  let n := Out.finish p g.length q m
  obtain ⟨run,left,right,_,scale,spare,lanes,_⟩ :=
    Out.emit_hidden p (some true) g.length q m rfl rfl (fun i => rfl) [] tail rfl rfl
  have clean : update n Key.scale [] = entry d (Out.cursor g.length q [] tail) := by
    funext k
    cases k with
    | lane i => exact lanes i
    | left => exact left
    | right => exact right
    | scale => rfl
    | spare => exact spare
  have e : n .scale = List.replicate g.length (some true) := scale
  have finish := sweep_exec n .scale
  rw [clean,e,List.length_replicate] at finish
  exact .seq (ingest_exec g q (wire tail)) (.seq run finish)

theorem time_le (s : ℕ) (q : Fin d → SignedWord) (B : ℕ)
    (hg : s ≤ B) (hq : ∀ i, (q i).2.length ≤ B) :
    time s q ≤ (22*d+10)*(B+1) := by
  have h := cost_bound s q B hg hq
  have e := Out.ticks_le s q B hq
  have a := Nat.mul_le_mul_left d (show 7*s+8*B+16 ≤ 15*B+16 by omega)
  unfold time
  nlinarith

theorem time_localWork (s : ℕ) (q : Fin d → SignedWord) {J Q B C : ℕ}
    (hg : s ≤ B) (hq : ∀ i, (q i).2.length ≤ B)
    (hj : 0 < J) (hb : B ≤ C * bits J Q) :
    time s q ≤ (22*d+10)*(C+1)^3 * localWork J Q :=
  (time_le s q B hg hq).trans
    ((Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide : 3 ≠ 0) _)).trans
      (Width.cubic_localWork _ hj hb))

/-- Both cursor stacks are taken from the writer's actual return. The
unwritten suffix becomes the suffix of the rational vector. -/
theorem written_exec (g : List Unit) (q : Fin d → SignedWord)
    (stale : List PEJ3ScoreTape.Cell) (c : Cursor) (got : Consumed d)
    (hw : c = (writeRows g (List.ofFn q) ⟨[],stale⟩).cursor)
    (hc : consumeFromEnd d c = some got) :
    let dst := Out.cursor g.length q [] c.right
    Exec (materialize d) (entry d c) (entry d dst) (time g.length q) ∧
    HiddenAt dst got.readout ∧ got.frame.grid = g.length ∧ got.frame.words = List.ofFn q := by
  obtain ⟨r,read,grid,words,_,_,_,_,values⟩ := consumeFromEnd_written g q stale c hw
  have eq := Option.some.inj (read.symm.trans hc)
  subst r
  have left : c.left = (frameCells g (List.ofFn q)).reverse := by
    rw [hw,writeRows_spec]
    simp
  have e : entry d c = source g q (wire c.right) := by
    funext k
    cases k <;> simp [entry,source,left]
  dsimp only
  refine ⟨e.symm ▸ materialize_exec g q c.right,?_,grid,words⟩
  rw [show got.readout = fun i => (decodeSigned (q i) : ℚ)/2^g.length from funext values]
  exact Out.hidden _ _ _ _

end CoconutDecember.PEJ5NativeLayerTail.Read

namespace CoconutDecember.PEJ5NativeLayerTail.Head

open PEJ5WindowMachineTime StoredFrames
open PEJ3BirthValueTape (SignedWord)
open PEJ3CacheRoundCodes (RationalWord)
open PEJ3ScoreTape (Cursor)
open PEJ3FramedHeadBitTime
open PEJ3FramedHeadBitTime.Output (Consumed)
open PEJ5WindowMachineTime.PhysicalLayer (Job runHead)
open PEJ5WindowMachineTime.LayerOutputResidual (Fits)

variable {d : ℕ}

/-- The materializer's lane workspace is free when the signed fields are
split. Each old lane becomes the destination for its own numerator. -/
inductive Key (d : ℕ)
  | num (i : Fin d)
  | den (i : Fin d)
  | left
  | right
  | spare
  | scale
  deriving DecidableEq, Fintype

private def readKey : Out.Key d → Key d
  | .lane i => .num i
  | .left => .left
  | .right => .right
  | .spare => .spare
  | .scale => .scale

private def splitKey : Scatter.Key d → Key d
  | .num i => .num i
  | .den i => .den i
  | .left => .left
  | .right => .right
  | .spare => .spare

def readPort (d : ℕ) : Out.Key d ↪ Key d :=
  ⟨readKey,by intro a b; cases a <;> cases b <;> simp [readKey]⟩

def splitPort (d : ℕ) : Scatter.Key d ↪ Key d :=
  ⟨splitKey,by intro a b; cases a <;> cases b <;> simp [splitKey]⟩

def cmd (d : ℕ) : Cmd (Key d) :=
  .seq ((Read.materialize d).rename (readPort d)) ((Scatter.ingest d).rename (splitPort d))

def lane (o : Consumed d) (i : Fin d) : SignedWord :=
  o.frame.words[i.val]'(by rw [o.laneCount]; exact i.isLt)

def words (o : Consumed d) (i : Fin d) : RationalWord :=
  Out.dyadic o.frame.grid (lane o i)

def entry (d : ℕ) (c : Cursor) : Mem (Key d)
  | .left => wire c.left
  | .right => wire c.right
  | _ => []

def exit (o : Consumed d) (tail : List PEJ3ScoreTape.Cell) : Mem (Key d)
  | .right => wire tail
  | .num i => field (signedBody (words o i).numerator)
  | .den i => field (signedBody (false,(words o i).denominator))
  | _ => []

def time (o : Consumed d) := Read.time o.frame.grid (lane o) + Scatter.cost (words o)
def k (d : ℕ) := 62*d+11

theorem words_spec (o : Consumed d) (i : Fin d) :
    0 < PEJ3BitSubtract.value (words o i).denominator ∧
    (words o i).getValue = o.readout i :=
  LayerOutputResidual.laneWord_spec o i

theorem words_fit {o : Consumed d} {B : ℕ} (h : Width.HeadFits o B) (i : Fin d) :
    Fits (words o i) (B+1) := by
  refine ⟨Nat.le_succ_of_le (h.magnitude i),?_⟩
  change (List.replicate o.frame.grid false ++ [true]).length ≤ _
  simp only [List.length_append,List.length_replicate,List.length_singleton]
  exact Nat.succ_le_succ h.grid

theorem time_le {o : Consumed d} {B : ℕ} (h : Width.HeadFits o B) :
    time o ≤ k d * (B+1) := by
  have a := Read.time_le o.frame.grid (lane o) B h.grid h.magnitude
  have b := Scatter.cost_bound (words o) (B+1) (words_fit h)
  unfold time k
  nlinarith

private theorem plug {K : Type} (p : K ↪ Key d) (m : Mem K) (n : Mem (Key d))
    (onPort : ∀ i, m i = n (p i)) (offPort : ∀ j, (∀ i, p i ≠ j) → n j = []) :
    overlay p (fun _ => []) m = n := by
  funext j
  by_cases e : ∃ i, p i = j
  · obtain ⟨i,rfl⟩ := e
    exact (overlay_at _ _ _ _).trans (onPort i)
  · have h : ∀ i, p i ≠ j := fun i hi => e ⟨i,hi⟩
    exact (overlay_away _ _ _ h).trans (offPort j h).symm

private theorem read_entry (c : Cursor) :
    overlay (readPort d) (fun _ => []) (Read.entry d c) = entry d c := by
  apply plug
  · intro i; cases i <;> rfl
  · intro j h
    cases j with
    | left => exact (h .left rfl).elim
    | right => exact (h .right rfl).elim
    | _ => rfl

private theorem split_entry (o : Consumed d) (tail : List PEJ3ScoreTape.Cell) :
    overlay (splitPort d) (fun _ => []) (Scatter.source (words o) [] (wire tail)) =
      entry d (Out.cursor o.frame.grid (lane o) [] tail) := by
  apply plug
  · intro i
    cases i with
    | right =>
      change storage (words o) ++ wire tail =
        wire (PEJ3CacheRoundCodes.wordCells (words o) ++ PEJ3ScoreTape.Cell.endRows :: tail)
      simp [storage,wire]
    | _ => rfl
  · intro j h
    cases j with
    | right => exact (h .right rfl).elim
    | _ => rfl

private theorem split_exit (o : Consumed d) (tail : List PEJ3ScoreTape.Cell) :
    overlay (splitPort d) (fun _ => []) (Scatter.loaded (words o) [] (wire tail)) =
      exit o tail := by
  apply plug
  · intro i; cases i <;> rfl
  · intro j h
    cases j with
    | num i => exact (h (.num i) rfl).elim
    | den i => exact (h (.den i) rfl).elim
    | right => exact (h .right rfl).elim
    | _ => rfl

theorem written_exec (g : List Unit) (q : Fin d → SignedWord)
    (stale : List PEJ3ScoreTape.Cell) (c : Cursor) (o : Consumed d)
    (hw : c = (Output.writeRows g (List.ofFn q) ⟨[],stale⟩).cursor)
    (hc : Output.consumeFromEnd d c = some o) :
    Exec (cmd d) (entry d c) (exit o c.right) (time o) := by
  obtain ⟨first,_,grid,frame⟩ := Read.written_exec g q stale c o hw hc
  have eq : lane o = q := by
    funext i
    simp only [lane,frame,List.getElem_ofFn]
  rw [← grid,← eq] at first
  have a := first.rename (readPort d) (fun _ => [])
  rw [read_entry,read_entry] at a
  have b := (Scatter.ingest_exec (words o) [] (wire c.right)).rename (splitPort d) (fun _ => [])
  rw [split_entry,split_exit] at b
  exact .seq a b

/-- Both cursor stacks are the actual physical head return. The output
suffix is untouched and all private ports other than the fields are empty. -/
theorem run_exact {n v : ℕ} {j : Job n v d} {t : RationalWord}
    {o : TapeHead.Physical.Result d} (h : runHead j t = some o) :
    Exec (cmd d) (entry d o.tail.lanes.output)
      (exit o.tail.lanes.consumed o.tail.lanes.output.right) (time o.tail.lanes.consumed) := by
  obtain ⟨q,hw⟩ := Shape.runHead_written h
  unfold runHead at h
  dsimp only at h
  exact written_exec _ q _ _ _ hw (TapeHead.Physical.consumed_of_run h)

theorem run {n v B : ℕ} {j : Job n v d} {t : RationalWord}
    {o : TapeHead.Physical.Result d} (h : runHead j t = some o)
    (bound : Width.HeadFits o.tail.lanes.consumed B) :
    ∃ ticks, Exec (cmd d) (entry d o.tail.lanes.output)
        (exit o.tail.lanes.consumed o.tail.lanes.output.right) ticks ∧
      ticks ≤ k d * (B+1) :=
  ⟨_,run_exact h,time_le bound⟩

end CoconutDecember.PEJ5NativeLayerTail.Head

namespace CoconutDecember.PEJ5NativeLayerTail.Front

open I4 I10
open PEJ5WindowMachineTime StoredFrames
open PEJ5WindowMachineTime.PhysicalLayer (Job runHead)
open PEJ5WindowMachineTime.LayerOutputResidual (Fits)
open PEJ3FramedHeadBitTime
open PEJ3CacheRoundCodes (RationalWord wordCells)
open PEJ3ScoreTape (Cursor)

variable {d : ℕ}

abbrev Index (W : LayerWeights d) := Option (Fin W.headCount)

def T (W : LayerWeights d) : Index W → Type
  | none => Scatter.Key d
  | some h => Head.Key (W.valueDims h)

instance (W : LayerWeights d) (i : Index W) : Fintype (T W i) := by
  cases i with
  | none => exact inferInstanceAs (Fintype (Scatter.Key d))
  | some h => exact inferInstanceAs (Fintype (Head.Key (W.valueDims h)))

instance (W : LayerWeights d) (i : Index W) : DecidableEq (T W i) := by
  cases i with
  | none => exact inferInstanceAs (DecidableEq (Scatter.Key d))
  | some h => exact inferInstanceAs (DecidableEq (Head.Key (W.valueDims h)))

abbrev K (W : LayerWeights d) := Sigma (T W)
abbrev Received (W : LayerWeights d) := (h : Fin W.headCount) → Output.Consumed (W.valueDims h)
abbrev Outputs (W : LayerWeights d) := (h : Fin W.headCount) → TapeHead.Physical.Result (W.valueDims h)
abbrev Jobs (W : LayerWeights d) (n : ℕ) :=
  (h : Fin W.headCount) → Job n (W.heads h).qkDim (W.valueDims h)
abbrev Tails (W : LayerWeights d) := Fin W.headCount → List PEJ3ScoreTape.Cell

def cursors (W : LayerWeights d) (out : Outputs W) (h : Fin W.headCount) :=
  (out h).tail.lanes.output
def got (W : LayerWeights d) (out : Outputs W) : Received W :=
  fun h => (out h).tail.lanes.consumed
def tails (W : LayerWeights d) (out : Outputs W) : Tails W :=
  fun h => (cursors W out h).right

def block (W : LayerWeights d) : (i : Index W) → Cmd (T W i)
  | none => Scatter.ingest d
  | some h => Head.cmd (W.valueDims h)

noncomputable def cmd (W : LayerWeights d) : Cmd (K W) := Bundle.program (block W)

def before (W : LayerWeights d) (hidden : Fin d → RationalWord) (past tail : Tape)
    (heads : Fin W.headCount → Cursor) : (i : Index W) → Mem (T W i)
  | none => Scatter.source hidden past tail
  | some h => Head.entry (W.valueDims h) (heads h)

def after (W : LayerWeights d) (hidden : Fin d → RationalWord) (o : Received W)
    (past tail : Tape) (suffix : Tails W) : (i : Index W) → Mem (T W i)
  | none => Scatter.loaded hidden past tail
  | some h => Head.exit (o h) (suffix h)

def entry (W : LayerWeights d) (hidden : Fin d → RationalWord) (past tail : Tape)
    (heads : Fin W.headCount → Cursor) : Mem (K W) :=
  Bundle.bank (before W hidden past tail heads)

def exit (W : LayerWeights d) (hidden : Fin d → RationalWord) (o : Received W)
    (past tail : Tape) (suffix : Tails W) : Mem (K W) :=
  Bundle.bank (after W hidden o past tail suffix)

def slots (W : LayerWeights d) : Static.Axis W × Bool → K W
  | (.inl i,false) => ⟨none,Scatter.Key.num i⟩
  | (.inl i,true) => ⟨none,Scatter.Key.den i⟩
  | (.inr ⟨h,i⟩,false) => ⟨some h,Head.Key.num i⟩
  | (.inr ⟨h,i⟩,true) => ⟨some h,Head.Key.den i⟩

def values (W : LayerWeights d) (hidden : Fin d → RationalWord) (o : Received W) :
    Static.Axis W → RationalWord
  | .inl i => hidden i
  | .inr ⟨h,i⟩ => Head.words (o h) i

theorem exit_slots (W : LayerWeights d) (hidden : Fin d → RationalWord) (o : Received W)
    (past tail : Tape) (suffix : Tails W) (i : Static.Axis W × Bool) :
    exit W hidden o past tail suffix (slots W i) = Static.signed (Static.raw (values W hidden o) i) := by
  rcases i with ⟨i | ⟨h,i⟩,b⟩ <;> cases b <;> rfl

theorem values_fit (W : LayerWeights d) {hidden : Fin d → RationalWord} {o : Received W} {B : ℕ}
    (hx : ∀ i, Fits (hidden i) B) (ho : ∀ h, Width.HeadFits (o h) B) (i : Static.Axis W) :
    Fits (values W hidden o i) (B+1) := by
  rcases i with i | ⟨h,i⟩
  · exact ⟨Nat.le_succ_of_le (hx i).1,Nat.le_succ_of_le (hx i).2⟩
  · exact Head.words_fit (ho h) i

theorem slots_width (W : LayerWeights d) {hidden : Fin d → RationalWord} {o : Received W} {B : ℕ}
    (hx : ∀ i, Fits (hidden i) B) (ho : ∀ h, Width.HeadFits (o h) B) (i : Static.Axis W × Bool) :
    (Static.raw (values W hidden o) i).2.length ≤ B+1 := by
  rcases i with ⟨i,_|_⟩
  · exact (values_fit W hx ho i).1
  · exact (values_fit W hx ho i).2

theorem projection_eq (W : LayerWeights d) (b : LayerBiases W) (hidden : Fin d → RationalWord)
    (o : Received W) (i : Fin d) :
    Static.projection W b (values W hidden o) i =
      (LayerOutputResidual.coordinate W b hidden o i).word := rfl

def ticks (W : LayerWeights d) (hidden : Fin d → RationalWord) (o : Received W) :
    Index W → ℕ
  | none => Scatter.cost hidden
  | some h => Head.time (o h)

def coeff (W : LayerWeights d) : Index W → ℕ
  | none => 24*d+1
  | some h => Head.k (W.valueDims h)

noncomputable def time (W : LayerWeights d) (hidden : Fin d → RationalWord) (o : Received W) :=
  (Finset.univ.toList.map (ticks W hidden o)).sum + 1

noncomputable def K₀ (W : LayerWeights d) := 1 + (Finset.univ.toList.map (coeff W)).sum

theorem time_le (W : LayerWeights d) {hidden : Fin d → RationalWord} {o : Received W} {B : ℕ}
    (hx : ∀ i, Fits (hidden i) B) (ho : ∀ h, Width.HeadFits (o h) B) :
    time W hidden o ≤ K₀ W * (B+1) := by
  refine Bundle.cost_bound (ticks W hidden o) (coeff W) (B+1) (by omega) ?_
  rintro (_|h)
  · change Scatter.cost hidden ≤ (24*d+1)*(B+1)
    have := Scatter.cost_bound hidden B hx
    nlinarith
  · exact Head.time_le (ho h)

theorem run_exact (W : LayerWeights d) {n : ℕ} {t : RationalWord}
    {jobs : Jobs W n} {out : Outputs W} (hidden : Fin d → RationalWord) (past tail : Tape)
    (runs : ∀ h, runHead (jobs h) t = some (out h)) :
    Exec (cmd W) (entry W hidden past tail (cursors W out))
      (exit W hidden (got W out) past tail (tails W out)) (time W hidden (got W out)) := by
  refine Bundle.independent (cmd := block W) (m := before W hidden past tail (cursors W out))
    (n := after W hidden (got W out) past tail (tails W out)) (ticks := ticks W hidden (got W out)) ?_
  rintro (_|h)
  · exact Scatter.ingest_exec hidden past tail
  · exact Head.run_exact (runs h)

theorem run (W : LayerWeights d) {n B : ℕ} {t : RationalWord}
    {jobs : Jobs W n} {out : Outputs W} {hidden : Fin d → RationalWord} (past tail : Tape)
    (runs : ∀ h, runHead (jobs h) t = some (out h))
    (hx : ∀ i, Fits (hidden i) B) (ho : ∀ h, Width.HeadFits (got W out h) B) :
    ∃ s, Exec (cmd W) (entry W hidden past tail (cursors W out))
        (exit W hidden (got W out) past tail (tails W out)) s ∧
      s ≤ K₀ W * (B+1) :=
  ⟨_,run_exact W hidden past tail runs,time_le W hx ho⟩

end CoconutDecember.PEJ5NativeLayerTail.Front

namespace CoconutDecember.PEJ5NativeLayerTail.Storage

open Function (update)

variable {K : Type}

/-- The keep mask is resolved while building the finite command. No
instruction of a retained stack is needed, even to test emptiness. -/
def wipeList (keep : K → Bool) : List K → Cmd K
  | [] => .skip
  | k :: ks => if keep k then wipeList keep ks else .seq (wipeList keep ks) (Static.erase k)

noncomputable def wipe [Fintype K] (keep : K → Bool) : Cmd K :=
  wipeList keep Finset.univ.toList

theorem wipe_pushOnly [Fintype K] (keep : K → Bool) (k : K) (hk : keep k = true) :
    Out.pushOnly k (wipe keep) := by
  have h (ks : List K) : Out.pushOnly k (wipeList keep ks) := by
    induction ks with
    | nil => trivial
    | cons j js ih =>
      cases e : keep j
      · have ne : j ≠ k := by rintro rfl; simp [hk] at e
        rw [wipeList, if_neg (by simp [e])]
        exact ⟨ih, ne, ne⟩
      · rw [wipeList, if_pos e]
        exact ih
  exact h _

variable [DecidableEq K]

private def wiped (keep : K → Bool) (m : Mem K) (ks : List K) : Mem K :=
  fun k => if keep k then m k else if k ∈ ks then [] else m k

private theorem wipeList_exec (keep : K → Bool) (m : Mem K) (B : ℕ)
    (bound : ∀ k, keep k = false → (m k).length ≤ B) (ks : List K) :
    ∃ t, t ≤ 1 + ks.length * (2*B+1) ∧
      Exec (wipeList keep ks) m (wiped keep m ks) t := by
  induction ks with
  | nil =>
    have e : wiped keep m [] = m := by funext k; simp [wiped]
    rw [e]
    exact ⟨1, by simp, .skip _⟩
  | cons j js ih =>
    obtain ⟨t, ht, hr⟩ := ih
    rw [List.length_cons, Nat.succ_mul, wipeList]
    cases e : keep j
    · have len : (wiped keep m js j).length ≤ B := by
        by_cases mem : j ∈ js
        · simp [wiped, e, mem]
        · simpa only [wiped, e, Bool.false_eq_true, if_false, mem] using bound j e
      have endState : update (wiped keep m js) j [] = wiped keep m (j::js) := by
        funext k
        by_cases eq : k = j
        · subst k; simp [wiped, e]
        · simp [eq, wiped]
      have last := Static.erase_exec (wiped keep m js) j
      rw [endState] at last
      exact ⟨t + (2*(wiped keep m js j).length+1), by omega, .seq hr last⟩
    · have same : wiped keep m (j::js) = wiped keep m js := by
        funext k
        by_cases eq : k = j
        · subst k; simp [wiped, e]
        · simp [wiped, eq]
      rw [same]
      exact ⟨t, by omega, hr⟩

/-- The bound applies only to the stacks to be discarded. In particular,
an arbitrarily long output or saved cache imposes no cleanup cost. -/
theorem wipe_exec [Fintype K] (keep : K → Bool) (m : Mem K) (B : ℕ)
    (bound : ∀ k, keep k = false → (m k).length ≤ B) :
    ∃ t, t ≤ (1 + Fintype.card K * 3) * (B+1) ∧
      Exec (wipe keep) m (fun k => if keep k then m k else []) t := by
  obtain ⟨t, ht, hr⟩ := wipeList_exec keep m B bound Finset.univ.toList
  have endState : wiped keep m Finset.univ.toList = (fun k => if keep k then m k else []) := by
    funext k
    simp [wiped]
  rw [endState] at hr
  rw [Finset.length_toList, Finset.card_univ] at ht
  refine ⟨t, ?_, hr⟩
  have h := Nat.mul_le_mul_left (Fintype.card K) (show 2*B+1 ≤ 3*(B+1) by omega)
  rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
  omega

end CoconutDecember.PEJ5NativeLayerTail.Storage

namespace CoconutDecember.PEJ5NativeLayerTail.Project

open I4 I10
open PEJ3CacheRoundCodes (RationalWord)
open PEJ5WindowMachineTime
open PEJ5WindowMachineTime.PhysicalLayer (runHead)
open PEJ5WindowMachineTime.LayerOutputResidual (Fits coordinate)
open PEJ5WindowMachineTime.LayerFrames (wordMoments)
open PEJ5WindowMachineTime.GeometricClock (bits localWork)

variable {d : ℕ}

abbrev Axis (d : ℕ) := Fin d ⊕ Bool
abbrev Field (d : ℕ) := Axis d × Bool

/-- The literal words before the first reciprocal and rounding. The two
extra indices are the bound and radicand of this very projection. -/
def values (W : LayerWeights d) (b : LayerBiases W) (eps : ℚ) (hidden : Fin d → RationalWord)
    (o : Front.Received W) : Axis d → RationalWord :=
  let m := wordMoments eps (fun i => (coordinate W b hidden o i).word)
  fun
    | .inl i => m.centered[i.val].word
    | .inr false => m.bound.word
    | .inr true => m.radicand.word

theorem values_eq (W : LayerWeights d) (b : LayerBiases W) (eps : ℚ)
    (hidden : Fin d → RationalWord) (o : Front.Received W) :
    Static.momentsOf eps (Static.projection W b) (Front.values W hidden o) =
      values W b eps hidden o := by
  funext i
  rcases i with i | (_|_) <;> rfl

private def left (X T : Type) : X ↪ X ⊕ T := ⟨Sum.inl,fun _ _ h => Sum.inl.inj h⟩
private def right (X T : Type) : T ↪ X ⊕ T := ⟨Sum.inr,fun _ _ h => Sum.inr.inj h⟩

private theorem place_left {X T : Type} (m : Mem X) :
    overlay (left X T) (fun _ => []) m = Sum.elim m (fun _ => []) := by
  funext i
  cases i with
  | inl a => exact overlay_at (left X T) _ m a
  | inr b => exact overlay_away (left X T) _ m (fun _ h => by cases h)

private theorem place_right {X T Z : Type} (dst : Z ↪ T) (m : Mem X) (data : Mem Z) :
    overlay (dst.trans (right X T)) (Sum.elim m (fun _ => [])) data =
      Sum.elim m (overlay dst (fun _ => []) data) := by
  funext i
  cases i with
  | inl a => exact overlay_away (dst.trans (right X T)) _ data (fun _ h => by cases h)
  | inr b =>
    by_cases hb : ∃ z, dst z = b
    · obtain ⟨z,rfl⟩ := hb
      exact (overlay_at (dst.trans (right X T)) _ data z).trans (overlay_at dst (fun _ => []) data z).symm
    · have off : ∀ z, dst z ≠ b := fun z h => hb ⟨z,h⟩
      exact (overlay_away (dst.trans (right X T)) _ data
        (fun z e => off z (Sum.inr.inj e))).trans (overlay_away dst (fun _ => []) data off).symm

private theorem charge {s u B a b : ℕ} (hs : s ≤ a*(B+1)) (hu : u ≤ b*(B+1+1)^2) :
    s+u ≤ (a+4*b)*(B+1)^2 := by
  have l : B+1 ≤ (B+1)^2 := Nat.le_self_pow (by decide) _
  have r : (B+1+1)^2 ≤ 4*(B+1)^2 := by nlinarith
  rw [Nat.add_mul]
  apply Nat.add_le_add (hs.trans (Nat.mul_le_mul_left _ l))
  exact hu.trans ((Nat.mul_le_mul_left _ r).trans (by rw [← Nat.mul_assoc,Nat.mul_comm b]))

/-- One program for the fixed layer and epsilon. Both halves use the
same left bank. The right bank starts blank and only the declared
destination registers survive the projection and moment calculation. -/
theorem run (W : LayerWeights d) (b : LayerBiases W) (eps : ℚ) :
    ∃ (T : Type) (_ : Fintype T) (de : DecidableEq T) (dst : Field d ↪ T)
        (C : ℕ) (code : Cmd (Front.K W ⊕ T)),
      letI : DecidableEq T := de
      ∀ {n B : ℕ} {t : RationalWord} {jobs : Front.Jobs W n} {out : Front.Outputs W}
        {hidden : Fin d → RationalWord} (past tail : Tape),
        (∀ h, runHead (jobs h) t = some (out h)) →
        (∀ i, Fits (hidden i) B) → (∀ h, Width.HeadFits (Front.got W out h) B) →
        ∃ steps, steps ≤ C*(B+1)^2 ∧
          Exec code (Sum.elim (Front.entry W hidden past tail (Front.cursors W out)) (fun _ => []))
            (Sum.elim (Front.exit W hidden (Front.got W out) past tail (Front.tails W out))
              (overlay dst (fun _ => []) (fun i =>
                Static.signed (Static.raw (values W b eps hidden (Front.got W out)) i)))) steps := by
  obtain ⟨T,ft,dst,c,build⟩ := ((Static.projection_program W b).momentsOf_program eps).vectorize
  let _ : DecidableEq T := Classical.typeDecidableEq T
  let src (i : Static.Axis W × Bool) : Front.K W ⊕ T := .inl (Front.slots W i)
  obtain ⟨code,exec⟩ := build (Front.K W ⊕ T) src (right (Front.K W) T) (by intro i k h; cases h)
  refine ⟨T,ft,inferInstance,dst,Front.K₀ W + 4*c,
    .seq ((Front.cmd W).rename (left (Front.K W) T)) code,?_⟩
  intro n B t jobs out hidden past tail runs hx ho
  obtain ⟨s,run₁,bound₁⟩ := Front.run W past tail runs hx ho
  have first := run₁.rename (left (Front.K W) T) (fun _ => [])
  rw [place_left,place_left] at first
  let o := Front.got W out
  let x := Static.raw (Front.values W hidden o)
  let m := Front.exit W hidden o past tail (Front.tails W out)
  obtain ⟨_,u,bound₂,second⟩ := exec x (Sum.elim m (fun _ => [])) (B+1)
    (Front.slots_width W hx ho) (Front.exit_slots W hidden o past tail (Front.tails W out))
    (fun _ => rfl)
  rw [place_right] at second
  simp only [x,Static.unpack_raw,values_eq] at second
  exact ⟨s+u,charge bound₁ bound₂,.seq first second⟩

theorem clock_localWork {steps B C J Q A : ℕ} (clock : steps ≤ C*(B+1)^2)
    (hj : 0 < J) (h : B ≤ A * bits J Q) :
    steps ≤ C * (A+1)^3 * localWork J Q :=
  clock.trans ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega : 0 < B+1)
    (by decide : 2 ≤ 3))).trans (Width.cubic_localWork C hj h))

end CoconutDecember.PEJ5NativeLayerTail.Project

namespace CoconutDecember.PEJ5NativeLayerTail.Project

open I4 I10
open PEJ3CacheRoundCodes (RationalWord)
open PEJ5WindowMachineTime.StoredFrames (wire)
open PEJ5WindowMachineTime.PhysicalLayer (runHead)
open PEJ5WindowMachineTime.LayerOutputResidual (Fits)

variable {d : ℕ}

private def saveHidden : Scatter.Key d → Bool
  | .left | .right => true
  | _ => false

private def saveHead : Head.Key d → Bool
  | .right => true
  | _ => false

private def save (W : LayerWeights d) : (i : Front.Index W) → Front.T W i → Bool
  | none => saveHidden
  | some _ => saveHead

def keep (W : LayerWeights d) (k : Front.K W) : Bool := save W k.1 k.2

private def savedHidden (past tail : Tape) : Mem (Scatter.Key d)
  | .left => past
  | .right => tail
  | _ => []

private def savedHead (suffix : List PEJ3ScoreTape.Cell) : Mem (Head.Key d)
  | .right => wire suffix
  | _ => []

private def saved (W : LayerWeights d) (past tail : Tape) (suffix : Front.Tails W) :
    (i : Front.Index W) → Mem (Front.T W i)
  | none => savedHidden past tail
  | some h => savedHead (suffix h)

/-- The preserved cursor fragments are unrestricted. In particular no
width hypothesis is needed on the unused suffix of a head output. -/
def cleared (W : LayerWeights d) (past tail : Tape) (suffix : Front.Tails W) : Mem (Front.K W) :=
  Bundle.bank (saved W past tail suffix)

theorem cleared_hidden (W : LayerWeights d) (past tail : Tape) (suffix : Front.Tails W) :
    cleared W past tail suffix ⟨none,Scatter.Key.left⟩ = past ∧
    cleared W past tail suffix ⟨none,Scatter.Key.right⟩ = tail := ⟨rfl,rfl⟩

theorem cleared_head (W : LayerWeights d) (past tail : Tape) (suffix : Front.Tails W)
    (h : Fin W.headCount) :
    cleared W past tail suffix ⟨some h,Head.Key.right⟩ = wire (suffix h) := rfl

theorem cleared_slots (W : LayerWeights d) (past tail : Tape) (suffix : Front.Tails W)
    (i : Static.Axis W × Bool) : cleared W past tail suffix (Front.slots W i) = [] := by
  rcases i with ⟨i | ⟨h,i⟩,b⟩ <;> cases b <;> rfl

private theorem saved_eq (W : LayerWeights d) (hidden : Fin d → RationalWord)
    (o : Front.Received W) (past tail : Tape) (suffix : Front.Tails W) :
    (fun k => if keep W k then Front.exit W hidden o past tail suffix k else []) =
      cleared W past tail suffix := by
  funext k
  rcases k with ⟨_|h,k⟩
  · change Scatter.Key d at k
    cases k <;> rfl
  · change Head.Key (W.valueDims h) at k
    cases k <;> rfl

private theorem erase_width (W : LayerWeights d) {B : ℕ} {hidden : Fin d → RationalWord}
    {o : Front.Received W} (past tail : Tape) (suffix : Front.Tails W)
    (hx : ∀ i, Fits (hidden i) B) (ho : ∀ h, Width.HeadFits (o h) B) :
    ∀ k, keep W k = false → (Front.exit W hidden o past tail suffix k).length ≤ B+3 := by
  have a (i : Static.Axis W × Bool) :
      (Front.exit W hidden o past tail suffix (Front.slots W i)).length ≤ B+3 := by
    rw [Front.exit_slots]
    simp only [Static.signed,field,List.length_append,List.length_map,List.length_cons,List.length_nil]
    have := Front.slots_width W hx ho i
    omega
  rintro ⟨_|h,k⟩ hk
  · change Scatter.Key d at k
    cases k with
    | num i => exact a (.inl i,false)
    | den i => exact a (.inl i,true)
    | spare => exact Nat.zero_le _
    | left | right => contradiction
  · change Head.Key (W.valueDims h) at k
    cases k with
    | num i => exact a (.inr ⟨h,i⟩,false)
    | den i => exact a (.inr ⟨h,i⟩,true)
    | spare | scale | left => exact Nat.zero_le _
    | right => contradiction

private def frontPort (X T : Type) : X ↪ X ⊕ T := ⟨Sum.inl,fun _ _ h => Sum.inl.inj h⟩

private theorem front_overlay {X T : Type} (m : Mem X) (other : Mem T) :
    overlay (frontPort X T) (Sum.elim (fun _ => []) other) m = Sum.elim m other := by
  funext i
  cases i with
  | inl a => exact overlay_at (frontPort X T) _ m a
  | inr b => exact overlay_away (frontPort X T) _ m (fun _ h => by cases h)

noncomputable def clearCmd (W : LayerWeights d) (T : Type) : Cmd (Front.K W ⊕ T) :=
  (Storage.wipe (keep W)).rename (frontPort _ _)

noncomputable def clearCoeff (W : LayerWeights d) := 1 + Fintype.card (Front.K W)*3

theorem clear_exec (W : LayerWeights d) {T : Type} [DecidableEq T]
    {B : ℕ} {hidden : Fin d → RationalWord} {o : Front.Received W}
    (past tail : Tape) (suffix : Front.Tails W) (other : Mem T)
    (hx : ∀ i, Fits (hidden i) B) (ho : ∀ h, Width.HeadFits (o h) B) :
    ∃ s, s ≤ clearCoeff W * (B+3+1) ∧
      Exec (clearCmd W T) (Sum.elim (Front.exit W hidden o past tail suffix) other)
        (Sum.elim (cleared W past tail suffix) other) s := by
  obtain ⟨s,hs,run⟩ := Storage.wipe_exec (keep W) _ (B+3) (erase_width W past tail suffix hx ho)
  rw [saved_eq] at run
  have e := run.rename (frontPort _ T) (Sum.elim (fun _ => []) other)
  rw [front_overlay,front_overlay] at e
  exact ⟨s,hs,e⟩

private theorem clear_charge {s u B a b : ℕ} (hs : s ≤ a*(B+1)^2) (hu : u ≤ b*(B+3+1)) :
    s+u ≤ (a+4*b)*(B+1)^2 := by
  have r : B+3+1 ≤ 4*(B+1)^2 := by nlinarith
  rw [Nat.add_mul]
  exact Nat.add_le_add hs (hu.trans ((Nat.mul_le_mul_left _ r).trans
    (by rw [← Nat.mul_assoc,Nat.mul_comm b])))

theorem clean_run (W : LayerWeights d) (b : LayerBiases W) (eps : ℚ) :
    ∃ (T : Type) (_ : Fintype T) (de : DecidableEq T) (dst : Field d ↪ T)
        (C : ℕ) (code : Cmd (Front.K W ⊕ T)),
      letI : DecidableEq T := de
      ∀ {n B : ℕ} {t : RationalWord} {jobs : Front.Jobs W n} {out : Front.Outputs W}
        {hidden : Fin d → RationalWord} (past tail : Tape),
        (∀ h, runHead (jobs h) t = some (out h)) →
        (∀ i, Fits (hidden i) B) → (∀ h, Width.HeadFits (Front.got W out h) B) →
        ∃ steps, steps ≤ C*(B+1)^2 ∧
          Exec code (Sum.elim (Front.entry W hidden past tail (Front.cursors W out)) (fun _ => []))
            (Sum.elim (cleared W past tail (Front.tails W out))
              (overlay dst (fun _ => []) (fun i =>
                Static.signed (Static.raw (values W b eps hidden (Front.got W out)) i)))) steps := by
  obtain ⟨T,ft,de,dst,C,code,exec⟩ := run W b eps
  let _ : DecidableEq T := de
  refine ⟨T,ft,de,dst,C+4*clearCoeff W,.seq code (clearCmd W T),?_⟩
  intro n B t jobs out hidden past tail runs hx ho
  obtain ⟨s,hs,first⟩ := exec past tail runs hx ho
  let output := overlay dst (fun _ => []) (fun i =>
    Static.signed (Static.raw (values W b eps hidden (Front.got W out)) i))
  obtain ⟨u,hu,last⟩ := clear_exec W past tail (Front.tails W out) output hx ho
  exact ⟨s+u,clear_charge hs hu,.seq first last⟩

/-- A fixed private bank and program, chosen once per layer. -/
structure Block (W : LayerWeights d) (b : LayerBiases W) (eps : ℚ) where
  T : Type
  ft : Fintype T
  de : DecidableEq T
  dst : Field d ↪ T
  C : ℕ
  code : Cmd (Front.K W ⊕ T)
  run :
    letI : DecidableEq T := de
    ∀ {n B : ℕ} {t : RationalWord} {jobs : Front.Jobs W n} {out : Front.Outputs W}
      {hidden : Fin d → RationalWord} (past tail : Tape),
      (∀ h, runHead (jobs h) t = some (out h)) →
      (∀ i, Fits (hidden i) B) → (∀ h, Width.HeadFits (Front.got W out h) B) →
      ∃ steps, steps ≤ C*(B+1)^2 ∧
        Exec code (Sum.elim (Front.entry W hidden past tail (Front.cursors W out)) (fun _ => []))
          (Sum.elim (cleared W past tail (Front.tails W out))
            (overlay dst (fun _ => []) (fun i =>
              Static.signed (Static.raw (values W b eps hidden (Front.got W out)) i)))) steps

attribute [instance] Block.ft Block.de

theorem block_nonempty (W : LayerWeights d) (b : LayerBiases W) (eps : ℚ) :
    Nonempty (Block W b eps) := by
  obtain ⟨T,ft,de,dst,C,code,proof⟩ := clean_run W b eps
  exact ⟨⟨T,ft,de,dst,C,code,proof⟩⟩

end CoconutDecember.PEJ5NativeLayerTail.Project

namespace CoconutDecember.PEJ5NativeLayerTail.Static

open PEJ3CacheRoundCodes (RationalWord)
open PEJ5WindowMachineTime.LayerOutputResidual (Fits)

variable {X Z : Type}

private theorem panel_overlay {A T : Type} (dst : Z ↪ T) (a : Mem A) (b : Mem T) (y : Mem Z) :
    overlay (dst.trans (⟨Sum.inr,Sum.inr_injective⟩ : T ↪ A ⊕ T)) (Sum.elim a b) y =
      Sum.elim a (overlay dst b y) := by
  let p : T ↪ A ⊕ T := ⟨Sum.inr,Sum.inr_injective⟩
  funext k
  cases k with
  | inl i =>
    exact overlay_away (dst.trans p) (Sum.elim a b) y (fun j => by simp [p])
  | inr k =>
    change overlay (dst.trans p) (Sum.elim a b) y (.inr k) = overlay dst b y k
    by_cases h : ∃ j, dst j = k
    · obtain ⟨j,rfl⟩ := h
      exact (overlay_at (dst.trans p) _ y j).trans (overlay_at dst b y j).symm
    · have hf : ∀ j, dst j ≠ k := fun j e => h ⟨j,e⟩
      rw [overlay_away dst b y hf]
      exact overlay_away (dst.trans p) (Sum.elim a b) y (fun j e => hf j (Sum.inr.inj e))

/-- Both fields of every result occupy distinct private ports. The entire
input stays in the left bank and all unused right-hand ports remain empty. -/
theorem ArrayProgram.panel [Fintype X] [DecidableEq X] [Fintype Z]
    {f : (X → RationalWord) → Z → RationalWord} (h : ArrayProgram f) :
    ∃ (T : Type) (_ : Fintype T) (_ : DecidableEq T) (dst : Z × Bool ↪ T)
      (C : ℕ) (code : Cmd ((X × Bool) ⊕ T)),
    ∀ (x : X → RationalWord) (B : ℕ), (∀ i, Fits (x i) B) →
      (∀ i, Fits (f x i) (C*(B+1))) ∧
      ∃ t ≤ C*(B+1)^2, Exec code
        (Sum.elim (fun i => signed (raw x i)) (fun _ => []))
        (Sum.elim (fun i => signed (raw x i))
          (overlay dst (fun _ => []) (fun i => signed (raw (f x) i)))) t := by
  classical
  obtain ⟨T,ft,dst,C,build⟩ := h.vectorize
  let _ : DecidableEq T := Classical.typeDecidableEq T
  let p : T ↪ (X × Bool) ⊕ T := ⟨Sum.inr,Sum.inr_injective⟩
  obtain ⟨code,run⟩ := build ((X × Bool) ⊕ T) Sum.inl p (by simp [p])
  refine ⟨T,ft,inferInstance,dst,C,code,?_⟩
  intro x B hx
  let a : Mem (X × Bool) := fun i => signed (raw x i)
  let b : Mem T := fun _ => []
  have width (i : X × Bool) : (raw x i).2.length ≤ B := by
    rcases i with ⟨i,_|_⟩
    · exact (hx i).1
    · exact (hx i).2
  obtain ⟨w,t,ht,r⟩ := run (raw x) (Sum.elim a b) B width (fun _ => rfl) (fun _ => rfl)
  refine ⟨fun i => ⟨w (i,false),w (i,true)⟩,t,ht,?_⟩
  rw [← panel_overlay dst a b (fun i => signed (raw (f x) i))]
  exact r

end CoconutDecember.PEJ5NativeLayerTail.Static

namespace CoconutDecember.PEJ5NativeLayerTail.Static

open I4 I10
open PEJ3CacheRoundCodes (RationalWord)
open PEJ3AffineToBirthCache (affineCoordinate)
open PEJ5WindowMachineTime LayerFrames
open PEJ5FramedRowAndCache (fractionOf)
open LayerOutputResidual (Fits)
open EntryMachine Schedule145 MachineCost GeometricClock

variable {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z]

def fields (x : X → RationalWord) : Mem (X × Bool) := fun i => signed (raw x i)

structure Panel (f : (X → RationalWord) → Z → RationalWord) where
  T : Type
  [ft : Fintype T]
  [de : DecidableEq T]
  dst : Z × Bool ↪ T
  C : ℕ
  code : Cmd ((X × Bool) ⊕ T)
  run : ∀ (x : X → RationalWord) (B : ℕ), (∀ i, Fits (x i) B) →
      (∀ i, Fits (f x i) (C*(B+1))) ∧
      ∃ t ≤ C*(B+1)^2, Exec code
        (Sum.elim (fields x) (fun _ => []))
        (Sum.elim (fields x) (overlay dst (fun _ => []) (fields (f x)))) t

attribute [instance] Panel.ft Panel.de

theorem makePanel {f : (X → RationalWord) → Z → RationalWord} (h : ArrayProgram f) :
    Nonempty (Panel f) := by
  obtain ⟨T,ft,de,dst,C,code,run⟩ := h.panel
  exact ⟨⟨T,dst,C,code,run⟩⟩

variable {d D : ℕ}

def scale (x : Option (Fin d) → RationalWord) (i : Fin d) : RationalWord :=
  (affineCoordinate (d := 1) (fun _ => x none) (fun _ => x (some i)) (fractionOf 0)).word

theorem scale_program : ArrayProgram (scale (d := d)) := by
  intro i
  exact affine (n := 1) (fun x _ => unpack x none) (fun x _ => unpack x (some i))
    (fun _ => fractionOf 0) (fun _ => unpack_word _) (fun _ => unpack_word _) (fixed _)

theorem scale_panel (d : ℕ) : Nonempty (Panel (scale (d := d))) :=
  makePanel scale_program

theorem ffn_panel (W : LayerWeights d) (b : LayerBiases W) (eps : ℚ) :
    Nonempty (Panel (momentsOf eps (ffn W b))) :=
  makePanel ((ffn_program W b).momentsOf_program eps)

variable {net : Fin D → LayerWeights d} {I W R Y C : Type}
    [Fintype I] [Fintype W] [DecidableEq I] [DecidableEq W]
    [Fintype R] [Fintype Y] [Fintype C]
    (cfg : Recognizer net) (entry : R) (resume : Option (Fin D) → Y)
    (init : Driver.CellStore C) (test : Driver.CellStore C → Bool)
    (pos : R → Driver.Code (Bank.Aux net I W) (Driver.Loop (Plan.Stage D (R ⊕ Y))) (Driver.CellStore C))
    (layer : Y → Driver.Code (Bank.Aux net I W) (Driver.Loop (Plan.Stage D (R ⊕ Y))) (Driver.CellStore C))

set_option synthInstance.maxSize 512
set_option maxHeartbeats 1000000

omit [Fintype X] [Fintype Z] in
/-- Shared installation rule for both multiplications by the reciprocal
and the full feed-forward block with its second moment computation. -/
theorem Panel.runs {f : (X → RationalWord) → Z → RationalWord} (P : Panel f)
    (p : ((X × Bool) ⊕ P.T) ↪ W) (tags : Fin P.code.span ↪ Y)
    (ret : Driver.Addr (Driver.Loop (Plan.Stage D (R ⊕ Y))))
    (installed : ∀ j, layer (tags j) = Native.instructions p P.code tags ret j)
    (other : Mem (Ports (Bank.Aux net I W))) (saved : Driver.CellStore C)
    (x : X → RationalWord) {B H J Q : ℕ} (hw : ∀ i, Fits (x i) B)
    (hj : 0 < J) (hb : B ≤ H * bits J Q) :
    (∀ i, Fits (f x i) (P.C*(H+1)*bits J Q)) ∧
    ∃ t ≤ P.C*(H+1)^3 * localWork J Q,
      Runs (Driver.machine cfg (Plan.layout cfg (Bank.assemble entry resume init test pos layer))).step
        (Cmd.atPC (A := Bank.Aux net I W) (Native.ports p) other saved
          (Bank.layer (D := D) (R := R) (tags ⟨0,P.code.span_pos⟩))
          (Sum.elim (fields x) (fun _ => [])))
        (Cmd.atPC (A := Bank.Aux net I W) (Native.ports p) other saved ret
          (Sum.elim (fields x) (overlay P.dst (fun _ => []) (fields (f x))))) t := by
  obtain ⟨fit,t,clock,h⟩ := P.run x B hw
  have positive : 1 ≤ bits J Q := by unfold bits; omega
  have grow : P.C*(B+1) ≤ P.C*(H+1)*bits J Q := by
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (by rw [add_mul,one_mul]; omega)
  refine ⟨fun i => ⟨(fit i).1.trans grow,(fit i).2.trans grow⟩,t,?_,
    Native.installed_runs cfg entry resume init test pos layer p P.code tags ret installed other saved h⟩
  exact clock.trans ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega : 0 < B+1)
    (by decide : 2 ≤ 3))).trans (Width.cubic_localWork _ hj hb))

end CoconutDecember.PEJ5NativeLayerTail.Static

namespace CoconutDecember.PEJ5NativeLayerTail.Project

open I4 I10 J3
open PEJ5WindowMachineTime MachineCost EntryMachine Schedule145 StoredFrames GeometricClock
open PEJ5WindowMachineTime.PhysicalLayer (Job runHead sources resources)
open PEJ3CacheRoundCodes (RationalWord)
open PEJ3BitSubtract (value)
open PEJ5FramedRowAndCache (HiddenAt)
open LayerOutputResidual (Fits)
open PEJ3FramedHeadBitTime.Output (consumeFromEnd)

set_option synthInstance.maxSize 512
set_option maxHeartbeats 1500000

variable {d D n : ℕ} {net : Fin D → LayerWeights d}
variable {I W R Y C : Type} [Fintype I] [Fintype W] [DecidableEq I] [DecidableEq W]
    [Fintype R] [Fintype Y] [Fintype C]

variable (cfg : Recognizer net) (entry : R) (resume : Option (Fin D) → Y)
    (init : Driver.CellStore C) (test : Driver.CellStore C → Bool)
    (pos : R → Driver.Code (Bank.Aux net I W) (Driver.Loop (Plan.Stage D (R ⊕ Y))) (Driver.CellStore C))
    (layer : Y → Driver.Code (Bank.Aux net I W) (Driver.Loop (Plan.Stage D (R ⊕ Y))) (Driver.CellStore C))

variable {L : LayerWeights d} {b : LayerBiases L} {eps : ℚ}

noncomputable def Block.result (P : Block L b eps) (hidden : Fin d → RationalWord)
    (out : Front.Outputs L) (past tail : Tape) : Mem (Front.K L ⊕ P.T) :=
  Sum.elim (cleared L past tail (Front.tails L out))
    (overlay P.dst (fun _ => []) (Static.fields (values L b eps hidden (Front.got L out))))

/-- The first root has its bound, radicand, and every centered coordinate
on the actual tapes. This projection uses only arithmetic results read
from the supplied head cursors. -/
theorem Block.result_at (P : Block L b eps) (hidden : Fin d → RationalWord)
    (out : Front.Outputs L) (past tail : Tape) (j : Field d) :
    P.result hidden out past tail (.inr (P.dst j)) =
      Static.signed (Static.raw (values L b eps hidden (Front.got L out)) j) :=
  overlay_at P.dst (fun _ => []) (Static.fields (values L b eps hidden (Front.got L out))) j

/-- The input contains the exact two stacks returned by each physical
head and the hidden row before the projection. The row, cache and root
views all use the same receipts. -/
theorem Block.installed_runs (P : Block L b eps) (p : (Front.K L ⊕ P.T) ↪ W)
    (tags : Fin P.code.span ↪ Y) (ret : Driver.Addr (Driver.Loop (Plan.Stage D (R ⊕ Y))))
    (hcode : ∀ j, layer (tags j) = Native.instructions p P.code tags ret j)
    (other : Mem (Ports (Bank.Aux net I W))) (saved : Driver.CellStore C)
    (he : 0 < eps) (s : ℕ) (t : RationalWord) (pt : 0 < value t.denominator)
    (ht : 0 < t.getValue) (last : Bool) (hidden : Fin d → RationalWord)
    (hp : ∀ i, 0 < value (hidden i).denominator) (past suffix : Tape)
    (jobs : Front.Jobs L n)
    (old : (h : Fin L.headCount) → Fin n → KV (L.heads h).qkDim (L.valueDims h))
    (fresh : (h : Fin L.headCount) → KV (L.heads h).qkDim (L.valueDims h))
    (birth : Fin n → ℕ)
    (src : ∀ h, sources (jobs h) s t (old h) (fresh h) birth)
    (space : ∀ h, resources (jobs h) t) :
    let ref := fun h => certifiedHeadStep s t.getValue (jobs h).range.getValue
      (jobs h).input.query (old h) (fresh h)
    ∃ (out : Front.Outputs L) (framed : LayerFrames.Tail),
      (∀ h, runHead (jobs h) t = some (out h) ∧
        (out h).tail.lanes.schedule.state.cache = (jobs h).input.cacheFront ∧
        consumeFromEnd (L.valueDims h) (Front.cursors L out h) = some (Front.got L out h) ∧
        ((jobs h).input.stored,(Front.got L out h).readout) = ref h) ∧
      RationalRoot.runTail L b eps s t last
        (LayerOutputResidual.write L b hidden (Front.got L out)).tape.input = some framed ∧
      HiddenAt framed.lastNorm.tape.input
        (rationalLayerTail L b eps (s,t.getValue) last
          ((fun i => (hidden i).getValue) +
           rationalAffine L.WO b.bO (concatHeads L.valueDims (fun h => (ref h).2)))) ∧
      ∀ {B H J Q : ℕ}, (∀ i, Fits (hidden i) B) → (∀ h, Width.HeadFits (Front.got L out h) B) →
        0 < J → B ≤ H*bits J Q →
        ∃ steps ≤ P.C*(H+1)^3*localWork J Q,
          Runs (Driver.machine cfg (Plan.layout cfg (Bank.assemble entry resume init test pos layer))).step
            (Cmd.atPC (A := Bank.Aux net I W) (Native.ports p) other saved
              (Bank.layer (D := D) (R := R) (tags ⟨0,P.code.span_pos⟩))
              (Sum.elim (Front.entry L hidden past suffix (Front.cursors L out)) (fun _ => [])))
            (Cmd.atPC (A := Bank.Aux net I W) (Native.ports p) other saved ret
              (P.result hidden out past suffix)) steps := by
  obtain ⟨out,framed,heads,hf,hh⟩ :=
    PhysicalLayer.tail L b eps he s t pt ht last hidden hp jobs old fresh birth src space
  refine ⟨out,framed,heads,hf,hh,?_⟩
  intro B H J Q hx ho hj hb
  obtain ⟨steps,time,run⟩ := P.run past suffix (fun h => (heads h).1) hx ho
  exact ⟨steps,clock_localWork time hj hb,Native.installed_runs cfg entry resume init test pos
    layer p P.code tags ret hcode other saved run⟩

end CoconutDecember.PEJ5NativeLayerTail.Project

namespace CoconutDecember.PEJ5NativeLayerTail.Out

open Function (update)
open PEJ3WeightBitCost (trimBits trimBits_suffix trimBits_spec)

variable {K : Type}

def dropHigh (k : K) : Cmd K :=
  .loop k (fun x => x == some (some false)) (.pop k)

/-- Expose the high end on the scratch stack, remove just its initial
zero run, then return the surviving bits in little-endian order. -/
def trim (src tmp : K) : Cmd K :=
  .seq (flipBits src tmp) (.seq (dropHigh tmp) (flipBits tmp src))

def trimTicks (xs : List Bool) := 6*xs.length + 2*(trimBits xs).length + 3

theorem trimTicks_le (xs : List Bool) : trimTicks xs ≤ 8*xs.length+3 := by
  have le := (trimBits_spec xs).2.2.1
  unfold trimTicks
  omega

variable [DecidableEq K]

private theorem dropHigh_exec (k : K) (r : ℕ) (m : Mem K) (tail : Tape)
    (stop : (tail.head? == some (some false)) = false)
    (h : m k = List.replicate r (some false) ++ tail) :
    Exec (dropHigh k) m (update m k tail) (2*r+1) := by
  induction r generalizing m with
  | zero =>
    have e : update m k tail = m := by
      simp only [List.replicate_zero,List.nil_append] at h
      rw [← h,Function.update_eq_self]
    rw [e]
    exact Exec.stop (by simpa only [h,List.replicate_zero,List.nil_append] using stop)
  | succ r ih =>
    have rest := ih (update m k (m k).tail) (by simp [h,List.replicate_succ])
    have run := Exec.more (k := k) (pred := fun x => x == some (some false))
      (by simp [h,List.replicate_succ]) (.pop m k) rest
    rw [Function.update_idem] at run
    rw [show 2*(r+1)+1 = 1+1+(2*r+1) by omega]
    exact run

theorem trim_exec (src tmp : K) (apart : src ≠ tmp) (xs : List Bool)
    (m : Mem K) (hs : m src = xs.map some) (ht : m tmp = []) :
    Exec (trim src tmp) m (update m src ((trimBits xs).map some)) (trimTicks xs) := by
  obtain ⟨r,shape⟩ := trimBits_suffix xs
  have len : xs.length = (trimBits xs).length + r := by
    simpa only [List.length_append,List.length_replicate] using congrArg List.length shape
  let tail : Tape := (trimBits xs).reverse.map some
  have stop : (tail.head? == some (some false)) = false := by
    rcases (trimBits_spec xs).2.1 with e | ⟨low,e⟩ <;> simp [tail,e]
  let n := update (update m src []) tmp (xs.reverse.map some ++ m tmp)
  let z := update n tmp tail
  have full : n tmp = List.replicate r (some false) ++ tail := by
    simp only [n,Function.update_self,ht,List.append_nil]
    conv => lhs; rw [shape]
    simp [tail]
  have first := flipBits_exec src tmp apart xs m hs
  have middle := dropHigh_exec tmp r n tail stop full
  have last := flipBits_exec tmp src apart.symm (trimBits xs).reverse z
    (by simp [z,tail])
  have run := Exec.seq first (.seq middle last)
  have done : update (update z tmp []) src ((trimBits xs).reverse.reverse.map some ++ z src) =
      update m src ((trimBits xs).map some) := by
    funext k
    by_cases h : k = src
    · subst k; simp [z,n,apart]
    by_cases g : k = tmp
    · subst k; simp [apart.symm,ht]
    simp [z,n,h,g]
  rw [done,List.length_reverse] at run
  rw [show trimTicks xs = 4*xs.length+1+(2*r+1+(4*(trimBits xs).length+1)) by
    unfold trimTicks; omega]
  exact run

end CoconutDecember.PEJ5NativeLayerTail.Out

namespace CoconutDecember.PEJ5NativeLayerTail.Out

open Function (update)
variable {K : Type}

private def hasMark (z : Option Cell) : Bool := z == some (some true)

private def lowZero (z : Option Cell) : Bool := z == some (some false)

private def cancelStep (src a b : K) : Cmd K :=
  .test src lowZero
    (.seq (.pop src) (.seq (.pop a) (.push b (some true))))
    (.push a none)

/-- Move one mark from a to b per cancelled zero. A temporary stop cell
on a ends the loop when the magnitude ends or reaches its first one.
An exhausted scale exits without touching the magnitude. -/
def cancel (src a b : K) : Cmd K :=
  .seq (.loop a hasMark (cancelStep src a b))
    (.test a Option.isSome (.pop a) .skip)

def cancelTicks (g : ℕ) (xs : List Bool) : ℕ :=
  let r := (stripLow g xs).1
  5*(g-r) + if r = 0 then 3 else 6

theorem cancelTicks_le (g : ℕ) (xs : List Bool) : cancelTicks g xs ≤ 5*(g+1) := by
  have le := (stripLow_shape g xs).1
  unfold cancelTicks
  dsimp only
  split <;> omega

variable [DecidableEq K]

private theorem cancelMore {src a b : K} {m n r : Mem K} {t : ℕ}
    (go : hasMark (m a).head? = true) (step : Exec (cancelStep src a b) m n 4)
    (rest : Exec (cancel src a b) n r t) : Exec (cancel src a b) m r (5+t) := by
  unfold cancel at rest ⊢
  cases rest with
  | seq hl endTest =>
    rw [← Nat.add_assoc]
    exact .seq (.more go step hl) endTest

private theorem cancelHere (src a b : K) (g : ℕ) (xs : List Bool) (m : Mem K)
    (hs : m src = xs.map some) (ha : m a = List.replicate g (some true))
    (unchanged : stripLow g xs = (g, xs))
    (stop : g = 0 ∨ lowZero (m src).head? = false) :
    let p := stripLow g xs
    Exec (cancel src a b) m
      (update (update (update m src (p.2.map some)) a (List.replicate p.1 (some true)))
        b (List.replicate (g-p.1) (some true) ++ m b)) (cancelTicks g xs) := by
  simp only [cancelTicks, unchanged, Nat.sub_self, List.replicate_zero, List.nil_append,
    ← hs, ← ha, Function.update_eq_self, Nat.mul_zero, Nat.zero_add]
  cases g with
  | zero =>
    exact .seq (.stop (by simp [ha, hasMark])) (.no (by simp [ha]) (.skip _))
  | succ g =>
    have h := stop.resolve_left (Nat.succ_ne_zero g)
    let n := update m a (none :: m a)
    have step : Exec (cancelStep src a b) m n 2 := .no h (.push _ _ _)
    have undo : Exec (.pop a) n m 1 := by
      simpa only [n, Function.update_self, List.tail_cons, Function.update_idem,
        Function.update_eq_self] using Exec.pop n a
    exact .seq (.more (by simp [hasMark, ha, List.replicate_succ]) step
      (.stop (by simp [n, hasMark]))) (.yes (by simp [n]) undo)

private theorem cancelAcc (src a b : K) (sa : src ≠ a) (sb : src ≠ b) (ab : a ≠ b)
    (g : ℕ) (xs : List Bool) (m : Mem K)
    (hs : m src = xs.map some) (ha : m a = List.replicate g (some true)) :
    let p := stripLow g xs
    Exec (cancel src a b) m
      (update (update (update m src (p.2.map some)) a (List.replicate p.1 (some true)))
        b (List.replicate (g-p.1) (some true) ++ m b)) (cancelTicks g xs) := by
  induction g generalizing xs m with
  | zero => exact cancelHere src a b 0 xs m hs ha rfl (.inl rfl)
  | succ g ih =>
    cases xs with
    | nil => exact cancelHere src a b (g+1) [] m hs ha rfl (.inr (by simp [lowZero, hs]))
    | cons bit xs =>
      cases bit
      · let n := update m src (m src).tail
        let v := update n a (n a).tail
        let w := update v b (some true :: v b)
        have step : Exec (cancelStep src a b) m w 4 :=
          .yes (by simp [lowZero,hs]) (.seq (.pop m src) (.seq (.pop n a) (.push v b _)))
        have rest := ih xs w (by simp [w,v,n,sa,sb,hs])
          (by simp [w,v,n,ab,sa.symm,ha,List.replicate_succ])
        have go : hasMark (m a).head? = true := by simp [hasMark,ha,List.replicate_succ]
        have run := cancelMore go step rest
        let p := stripLow g xs
        have le : p.1 ≤ g := (stripLow_shape g xs).1
        have sub : g+1-p.1 = g-p.1+1 := by omega
        have clk : cancelTicks (g+1) (false::xs) = 5 + cancelTicks g xs := by
          simp only [cancelTicks, stripLow]
          change 5*(g+1-p.1) + _ = 5 + (5*(g-p.1) + _)
          rw [sub, Nat.mul_add, Nat.mul_one]
          ac_rfl
        have eq :
            update (update (update w src (p.2.map some)) a (List.replicate p.1 (some true)))
              b (List.replicate (g-p.1) (some true) ++ w b) =
            update (update (update m src (p.2.map some)) a (List.replicate p.1 (some true)))
              b (List.replicate (g+1-p.1) (some true) ++ m b) := by
          funext i
          by_cases ib : i = b
          · subst i
            simp only [Function.update_self, sub, List.replicate_succ', List.append_assoc,
              List.singleton_append]
            simp [w,v,n,ab.symm,sb.symm]
          by_cases ia : i = a
          · subst i; simp [ab]
          by_cases isrc : i = src
          · subst i; simp [sa,sb]
          simp [w,v,n,ib,ia,isrc]
        rw [eq] at run
        rw [clk]
        exact run
      · exact cancelHere src a b (g+1) (true::xs) m hs ha rfl (.inr (by simp [lowZero,hs]))

theorem cancel_exec (src a b : K) (sa : src ≠ a) (sb : src ≠ b) (ab : a ≠ b)
    (g : ℕ) (xs : List Bool) (m : Mem K)
    (hs : m src = xs.map some) (ha : m a = List.replicate g (some true)) (hb : m b = []) :
    let p := stripLow g xs
    Exec (cancel src a b) m
      (update (update (update m src (p.2.map some)) a (List.replicate p.1 (some true)))
        b (List.replicate (g-p.1) (some true))) (cancelTicks g xs) := by
  simpa only [hb, List.append_nil] using cancelAcc src a b sa sb ab g xs m hs ha

end CoconutDecember.PEJ5NativeLayerTail.Out

namespace CoconutDecember.PEJ5NativeLayerTail.Out

open Function (update)
open PEJ5WindowMachineTime.StoredFrames (signedBody wire)
open PEJ3BirthValueTape (SignedWord decodeSigned)
open PEJ3CacheRoundCodes (encodeRational)
open PEJ3WeightBitCost (trimBits)
open PEJ5FramedRowAndCache (fractionOf)

variable {K : Type} {d : ℕ}

def lanePorts : Key d ↪ Key d ⊕ Unit := ⟨Sum.inl, Sum.inl_injective⟩

/-- A nonzero magnitude keeps its sign and cancels low zero bits against
the scale. Zero moves every mark aside and receives a positive sign. -/
private def compact (src a b : K) (sign : Bool) : Cmd K :=
  .test src Option.isSome
    (.seq (cancel src a b) (.push src (some sign)))
    (.seq (returnMarks a b (some true)) (.push src (some false)))

private def signedTrim (src tmp a b : K) : Cmd K :=
  .test src (fun z => z == some (some true))
    (.seq (.pop src) (.seq (trim src tmp) (compact src a b true)))
    (.seq (.pop src) (.seq (trim src tmp) (compact src a b false)))

/-- The spare unit port saves only removed scale marks. Every bit that
reaches the right stack is already part of the canonical output frame. -/
def canonicalLane (i : Fin d) : Cmd (Key d ⊕ Unit) :=
  .seq (signedTrim (.inl (.lane i)) (.inl .spare) (.inl .scale) (.inr ()))
    (.seq (lane lanePorts (some true) i) (returnMarks (.inr ()) (.inl .scale) (some true)))

private def compactTicks (g : ℕ) (xs : List Bool) : ℕ :=
  match trimBits xs with
  | [] => 3*g+1
  | a::as => cancelTicks g (a::as)

private def signedTrimTicks (s : ℕ) (q : SignedWord) : ℕ :=
  1 + (1 + (trimTicks q.2 + (1 + (compactTicks s q.2 + 1))))

def canonicalLaneTicks (s : ℕ) (q : SignedWord) : ℕ :=
  let p := reduce s q
  signedTrimTicks s q + (laneTicks p.1 p.2 + (3*(s-p.1)+1))

theorem canonicalLaneTicks_le (s : ℕ) (q : SignedWord) (B : ℕ)
    (hs : s ≤ B) (hq : q.2.length ≤ B) :
    canonicalLaneTicks s q ≤ 29*(B+1) := by
  have hc : compactTicks s q.2 ≤ 5*(s+1) := by
    unfold compactTicks
    cases trimBits q.2 with
    | nil => dsimp only; omega
    | cons a as => exact cancelTicks_le s (a::as)
  have ht := trimTicks_le q.2
  obtain ⟨_, g, w⟩ := reduce_spec s q
  simp only [canonicalLaneTicks, signedTrimTicks, laneTicks]
  omega

theorem canonicalLane_pushOnly (i : Fin d) :
    pushOnly (lanePorts .right) (canonicalLane i) := by
  simp [canonicalLane, signedTrim, trim, dropHigh, compact, cancel, cancelStep, lane,
    denominator, zeros, emitZeros, returnMarks, sendQ, flipBits, pushOnly, lanePorts]

variable [DecidableEq K]

private def staged (m : Mem K) (src a b : K) (s : ℕ) (p : ℕ × SignedWord) : Mem K :=
  update (update (update m src ((signedBody p.2).map some))
    a (List.replicate p.1 (some true))) b (List.replicate (s-p.1) (some true))

private theorem compact_exec (src a b : K) (sa : src ≠ a) (sb : src ≠ b) (ab : a ≠ b)
    (s : ℕ) (q : SignedWord) (m : Mem K) (hs : m src = (trimBits q.2).map some)
    (ha : m a = List.replicate s (some true)) (hb : m b = []) :
    Exec (compact src a b q.1) m (staged m src a b s (reduce s q))
      (1 + (compactTicks s q.2 + 1)) := by
  unfold reduce compactTicks
  cases e : trimBits q.2 with
  | nil =>
    rw [e, List.map_nil] at hs
    have run := returnMarks_exec a b ab (some true) s m ha
    let n := update (update m a []) b (List.replicate s (some true) ++ m b)
    have out : update n src (some false :: n src) = staged m src a b s (0, (false, [])) := by
      funext k
      by_cases ks : k = src
      · subst k; simp [n, staged, sa, sb, hs, signedBody]
      by_cases kb : k = b
      · subst k; simp [n, staged, sb.symm, hb]
      by_cases ka : k = a
      · subst k; simp [n, staged, sa.symm, ab]
      simp [n, staged, ks, kb, ka]
    have finalBit := Exec.push n src (some false)
    rw [out] at finalBit
    exact .no (by simp [hs]) (.seq run finalBit)
  | cons bit xs =>
    rw [e] at hs
    let p := stripLow s (bit::xs)
    let n := update (update (update m src (p.2.map some)) a
      (List.replicate p.1 (some true))) b (List.replicate (s-p.1) (some true))
    have run := cancel_exec src a b sa sb ab s (bit::xs) m hs ha hb
    have out : update n src (some q.1 :: n src) = staged m src a b s (p.1, (q.1, p.2)) := by
      funext k
      by_cases ks : k = src
      · subst k; simp [n, staged, sa, sb, signedBody]
      by_cases kb : k = b
      · subst k; simp [n, staged, sb.symm]
      by_cases ka : k = a
      · subst k; simp [n, staged, sa.symm, ab]
      simp [n, staged, ks, kb, ka]
    have finalBit := Exec.push n src (some q.1)
    rw [out] at finalBit
    exact .yes (by simp [hs]) (.seq run finalBit)

private theorem signedTrim_exec (src tmp a b : K) (st : src ≠ tmp) (sa : src ≠ a)
    (sb : src ≠ b) (ab : a ≠ b) (s : ℕ) (q : SignedWord) (m : Mem K)
    (hq : m src = (signedBody q).map some) (ht : m tmp = [])
    (ha : m a = List.replicate s (some true)) (hb : m b = []) :
    Exec (signedTrim src tmp a b) m (staged m src a b s (reduce s q))
      (signedTrimTicks s q) := by
  let n := update m src (m src).tail
  let v := update n src ((trimBits q.2).map some)
  have hi := trim_exec src tmp st q.2 n (by simp [n,hq,signedBody])
    (by simp [n,st.symm,ht])
  have hc := compact_exec src a b sa sb ab s q v (by simp [v])
    (by simp [v,n,sa.symm,ha]) (by simp [v,n,sb.symm,hb])
  have e : staged v src a b s (reduce s q) = staged m src a b s (reduce s q) := by
    simp only [staged, v, n, Function.update_idem]
  rw [e] at hc
  have run := Exec.seq (Exec.pop m src) (Exec.seq hi hc)
  rcases q with ⟨sign,xs⟩
  cases sign
  · exact .no (by simp [hq,signedBody]) run
  · exact .yes (by simp [hq,signedBody]) run

theorem canonicalLane_exec (i : Fin d) (s : ℕ) (q : SignedWord) (m : Mem (Key d ⊕ Unit))
    (ha : m (lanePorts .scale) = List.replicate s (some true))
    (hb : m (lanePorts .spare) = []) (he : m (.inr ()) = [])
    (hq : m (lanePorts (.lane i)) = (signedBody q).map some) :
    Exec (canonicalLane i) m
      (update (update m (lanePorts (.lane i)) []) (lanePorts .right)
        (wire (encodeRational (fractionOf ((decodeSigned q : ℚ) / 2^s))) ++ m (lanePorts .right)))
      (canonicalLaneTicks s q) := by
  let p : Key d ↪ Key d ⊕ Unit := lanePorts
  let e : Key d ⊕ Unit := .inr ()
  let a := p .scale
  let t := p (.lane i)
  let o := p .right
  let r := reduce s q
  let n := staged m t a e s r
  let payload := wire (encodeRational (dyadic r.1 r.2))
  let v := update (update n t []) o (payload ++ n o)
  have first := signedTrim_exec t (p .spare) a e (by simp [t]) (by simp [t,a])
    (by simp [t,p,lanePorts,e]) (by simp [a,p,lanePorts,e]) s q m hq hb ha he
  have middle := lane_exec p (some true) i r.1 r.2 n
    (by simp [n,staged,a,e,p,lanePorts])
    (by simp [n,staged,t,a,e,p,lanePorts]; exact hb)
    (by simp [n,staged,t,a,e,p,lanePorts])
  have last := returnMarks_exec e a (by simp [e,a,p,lanePorts]) (some true) (s-r.1) v
    (by simp [v,n,staged,t,o,e,p,lanePorts])
  have run := Exec.seq first (Exec.seq middle last)
  have restored : List.replicate (s-r.1) (some true) ++ v a = m a := by
    have le : r.1 ≤ s := (reduce_spec s q).2.1
    have va : v a = List.replicate r.1 (some true) := by
      simp [v,n,staged,t,a,o,e,p,lanePorts]
    rw [va, ← List.replicate_add, Nat.sub_add_cancel le]
    exact ha.symm
  have out : update (update v e []) a (List.replicate (s-r.1) (some true) ++ v a) =
      update (update m t []) o (payload ++ m o) := by
    rw [restored]
    funext k
    by_cases ka : k = a
    · subst k; simp [a,t,o]
    by_cases ke : k = e
    · subst k; simp [ka,e,t,o,p,lanePorts]; exact he
    by_cases ko : k = o
    · subst k; simp [v,n,staged,t,o,a,e,p,lanePorts]
    by_cases kt : k = t
    · subst k; simp [ka,ke,ko,v]
    simp [ka,ke,ko,kt,v,n,staged]
  rw [out] at run
  have eq : dyadic r.1 r.2 = fractionOf ((decodeSigned q : ℚ) / 2^s) := (reduce_spec s q).1
  rw [← eq]
  exact run

end CoconutDecember.PEJ5NativeLayerTail.Out

namespace CoconutDecember.PEJ5NativeLayerTail.CanonicalVector

open Function (update)
open PEJ5WindowMachineTime.StoredFrames (wire signedBody storage)
open PEJ3BirthValueTape (SignedWord decodeSigned)
open PEJ3CacheRoundCodes (wordCells encodeRational)
open PEJ5FramedRowAndCache (fractionOf emitHidden emit_framed)
open Out (Key pushOnly)

variable {d : ℕ}

abbrev Port (d : ℕ) := Key d ⊕ Unit

/-- The local theorem may be instantiated with any fixed lane routine.  The
second scratch stack is reusable, as is the unchanged unary precision. -/
def Lane (cmd : Fin d → Cmd (Port d)) (time : Fin d → ℕ → SignedWord → ℕ) : Prop :=
  ∀ (i : Fin d) (s : ℕ) (q : SignedWord) (m : Mem (Port d)),
    m (.inl .scale) = List.replicate s (some true) →
    m (.inl .spare) = [] → m (.inr ()) = [] →
    m (.inl (.lane i)) = (signedBody q).map some →
    Exec (cmd i) m (update (update m (.inl (.lane i)) []) (.inl .right)
      (wire (encodeRational (fractionOf ((decodeSigned q : ℚ)/2^s))) ++ m (.inl .right)))
      (time i s q)

def emitList (cmd : Fin d → Cmd (Port d)) : List (Fin d) → Cmd (Port d)
  | [] => .push (.inl .right) none
  | i :: is => .seq (emitList cmd is) (cmd i)

def emit (cmd : Fin d → Cmd (Port d)) := emitList cmd (List.finRange d)

def ticks (time : Fin d → ℕ → SignedWord → ℕ) (s : ℕ) (q : Fin d → SignedWord) :=
  1 + ((List.finRange d).map (fun i => time i s (q i))).sum

def values (s : ℕ) (q : Fin d → SignedWord) (i : Fin d) : ℚ :=
  (decodeSigned (q i) : ℚ)/2^s

private def payload (x : Fin d → ℚ) (is : List (Fin d)) : Tape :=
  wire (is.flatMap (fun i => encodeRational (fractionOf (x i))) ++ [.endRows])

private def after (x : Fin d → ℚ) (m : Mem (Port d)) (is : List (Fin d)) :
    Mem (Port d)
  | .inl .right => payload x is ++ m (.inl .right)
  | .inl (.lane i) => if i ∈ is then [] else m (.inl (.lane i))
  | k => m k

def finish (x : Fin d → ℚ) (m : Mem (Port d)) : Mem (Port d)
  | .inl .right => wire (emitHidden x).input.right ++ m (.inl .right)
  | .inl (.lane _) => []
  | k => m k

theorem emitHidden_wire (x : Fin d → ℚ) :
    wire (emitHidden x).input.right = storage (fun i => fractionOf (x i)) := by
  rw [emitHidden,emit_framed]
  rfl

private theorem after_all (x : Fin d → ℚ) (m : Mem (Port d)) :
    after x m (List.finRange d) = finish x m := by
  have all : payload x (List.finRange d) = wire (emitHidden x).input.right := by
    rw [emitHidden_wire,storage,wordCells,List.ofFn_eq_map,List.flatMap_map]
    rfl
  funext k
  cases k with
  | inr => rfl
  | inl k => cases k <;> simp [after,finish,all]

private theorem after_cons (x : Fin d → ℚ) (m : Mem (Port d)) (i : Fin d)
    (is : List (Fin d)) :
    update (update (after x m is) (.inl (.lane i)) []) (.inl .right)
      (wire (encodeRational (fractionOf (x i))) ++ after x m is (.inl .right)) =
      after x m (i :: is) := by
  funext k
  cases k with
  | inr => rfl
  | inl k =>
    cases k with
    | lane j =>
      by_cases h : j = i
      · subst j; simp [after]
      simp [after,h]
    | right => simp [after,payload,wire,List.append_assoc]
    | _ => rfl

theorem emit_exec (cmd : Fin d → Cmd (Port d)) (time : Fin d → ℕ → SignedWord → ℕ)
    (lane : Lane cmd time) (s : ℕ) (q : Fin d → SignedWord) (m : Mem (Port d))
    (ha : m (.inl .scale) = List.replicate s (some true))
    (hb : m (.inl .spare) = []) (ht : m (.inr ()) = [])
    (hq : ∀ i, m (.inl (.lane i)) = (signedBody (q i)).map some) :
    Exec (emit cmd) m (finish (values s q) m) (ticks time s q) := by
  let x := values s q
  have go (is : List (Fin d)) (nd : is.Nodup) :
      Exec (emitList cmd is) m (after x m is) (1 + (is.map (fun i => time i s (q i))).sum) := by
    induction is with
    | nil =>
      have eq : update m (.inl .right) (none :: m (.inl .right)) = after x m [] := by
        funext k
        cases k with
        | inr => rfl
        | inl k => cases k <;> simp [after,payload,wire]
      rw [← eq]
      exact .push _ _ _
    | cons i is ih =>
      obtain ⟨fresh,nodup⟩ := List.nodup_cons.mp nd
      have step := lane i s (q i) (after x m is) ha hb ht (by simp [after,fresh,hq])
      change Exec (cmd i) _ (update (update (after x m is) (.inl (.lane i)) []) (.inl .right)
        (wire (encodeRational (fractionOf (x i))) ++ after x m is (.inl .right))) _ at step
      rw [after_cons] at step
      rw [List.map_cons,List.sum_cons,add_comm (time i s (q i)),← add_assoc]
      exact .seq (ih nodup) step
  rw [← after_all]
  exact go _ (List.nodup_finRange _)

theorem emit_pushOnly (cmd : Fin d → Cmd (Port d))
    (h : ∀ i, pushOnly (.inl .right) (cmd i)) :
    pushOnly (.inl .right) (emit cmd) := by
  have go (is : List (Fin d)) : pushOnly (.inl .right) (emitList cmd is) := by
    induction is with
    | nil => trivial
    | cons i is ih => exact ⟨ih,h i⟩
  exact go _

theorem ticks_le (time : Fin d → ℕ → SignedWord → ℕ) (s : ℕ) (q : Fin d → SignedWord)
    (B : ℕ) (bound : ∀ i, time i s (q i) ≤ B) :
    ticks time s q ≤ 1 + d*B := by
  have h (is : List (Fin d)) :
      (is.map (fun i => time i s (q i))).sum ≤ is.length * B := by
    induction is with
    | nil => simp
    | cons i is ih =>
      rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,add_comm _ B]
      exact Nat.add_le_add (bound i) ih
  simpa only [ticks,List.length_finRange] using Nat.add_le_add_left (h (List.finRange d)) 1

/-- The right-hand tape is exactly the canonical hidden frame followed by
the caller's tail. The scale remains available and both scratch stacks
and all quotient stacks are empty. No lane observes the destination. -/
theorem emit_spec (cmd : Fin d → Cmd (Port d)) (time : Fin d → ℕ → SignedWord → ℕ)
    (lane : Lane cmd time) (push : ∀ i, pushOnly (.inl .right) (cmd i))
    (s : ℕ) (q : Fin d → SignedWord) (m : Mem (Port d))
    (ha : m (.inl .scale) = List.replicate s (some true))
    (hb : m (.inl .spare) = []) (ht : m (.inr ()) = [])
    (hq : ∀ i, m (.inl (.lane i)) = (signedBody (q i)).map some)
    (x : Fin d → ℚ) (value : ∀ i, (decodeSigned (q i) : ℚ)/2^s = x i)
    (B : ℕ) (bound : ∀ i, time i s (q i) ≤ B) :
    let n := finish x m
    Exec (emit cmd) m n (ticks time s q) ∧
    n (.inl .right) = wire (emitHidden x).input.right ++ m (.inl .right) ∧
    n (.inl .left) = m (.inl .left) ∧
    n (.inl .scale) = List.replicate s (some true) ∧
    n (.inl .spare) = [] ∧ n (.inr ()) = [] ∧ (∀ i, n (.inl (.lane i)) = []) ∧
    pushOnly (.inl .right) (emit cmd) ∧ ticks time s q ≤ 1 + d*B := by
  have run := emit_exec cmd time lane s q m ha hb ht hq
  rw [show values s q = x from funext value] at run
  exact ⟨run,rfl,rfl,ha,hb,ht,fun _ => rfl,emit_pushOnly cmd push,ticks_le time s q B bound⟩

end CoconutDecember.PEJ5NativeLayerTail.CanonicalVector

namespace CoconutDecember.PEJ5NativeLayerTail.Return

open PEJ5WindowMachineTime StoredFrames GeometricClock
open PEJ3BirthValueTape (SignedWord decodeSigned)
open PEJ5FramedRowAndCache (emitHidden)
open PEJ3CacheRoundCodes (RationalWord roundData)
open LayerOutputResidual (Fits)
open CanonicalVector (Port values)
open Function (update)

variable {d : ℕ}

def ready (s : ℕ) (q : Fin d → SignedWord) : Mem (Port d)
  | .inl (.lane i) => (signedBody (q i)).map some
  | .inl .scale => List.replicate s (some true)
  | _ => []

def done (x : Fin d → ℚ) : Mem (Port d)
  | .inl .right => wire (emitHidden x).input.right
  | _ => []

def code (d : ℕ) : Cmd (Port d) :=
  .seq (CanonicalVector.emit Out.canonicalLane) (Static.erase (.inl .scale))

def duration (s : ℕ) (q : Fin d → SignedWord) :=
  CanonicalVector.ticks (fun _ => Out.canonicalLaneTicks) s q + (2*s+1)

theorem writeOnce (d : ℕ) : Out.pushOnly (.inl .right) (code d) :=
  ⟨CanonicalVector.emit_pushOnly _ Out.canonicalLane_pushOnly,by simp [Static.erase,Out.pushOnly]⟩

/-- A direct program on the quotient stacks. Even when all magnitude
bits are zero, normalization of the sign precedes the first destination
write for the lane. The remaining grid is cleared at return. -/
theorem write_exec (s : ℕ) (q : Fin d → SignedWord) :
    Exec (code d) (ready s q) (done (values s q)) (duration s q) := by
  have run := CanonicalVector.emit_exec (d := d) Out.canonicalLane
    (fun _ => Out.canonicalLaneTicks) Out.canonicalLane_exec s q (ready s q)
    rfl rfl rfl (fun _ => rfl)
  let m := CanonicalVector.finish (values s q) (ready s q)
  have e : update m (.inl .scale) [] = done (values s q) := by
    funext k
    rcases k with k | k
    · cases k <;> simp [m,CanonicalVector.finish,ready,done]
    · rfl
  have len : (m (.inl .scale)).length = s := List.length_replicate ..
  have clean := Static.erase_exec m (.inl .scale)
  rw [e,len] at clean
  exact .seq run clean

theorem duration_le (s : ℕ) (q : Fin d → SignedWord) (B : ℕ)
    (hs : s ≤ B) (hq : ∀ i, (q i).2.length ≤ B) :
    duration s q ≤ (29*d+2)*(B+1) := by
  have h := CanonicalVector.ticks_le (fun _ => Out.canonicalLaneTicks) s q
    (29*(B+1)) (fun i => Out.canonicalLaneTicks_le s (q i) B hs (hq i))
  unfold duration
  nlinarith

theorem bounded (s : ℕ) (q : Fin d → SignedWord) (B : ℕ)
    (hs : s ≤ B) (hq : ∀ i, (q i).2.length ≤ B) :
    Width.Bounded (Out.cursor s q [] []) (values s q) (B+1) := by
  refine ⟨fun i => Out.dyadic s (q i),[],[],rfl,?_,fun i => Out.dyadic_value s (q i),?_⟩
  · intro i
    rw [Out.dyadic_den]
    positivity
  · intro i
    have h := Out.width s (q i) B (hq i)
    exact ⟨h.1.trans (by omega),h.2.trans (by omega)⟩

def frameWidth (x : Fin d → ℚ) :=
  ((emitHidden x).input.right.takeWhile (fun c => c != PEJ3ScoreTape.Cell.endRows)).length

theorem paid (s : ℕ) (q : Fin d → SignedWord) {B H J Q : ℕ}
    (hs : s ≤ B) (hq : ∀ i, (q i).2.length ≤ B) (hj : 0 < J) (hb : B ≤ H * bits J Q) :
    frameWidth (values s q) ≤ d*(2*(H+1)+4)*bits J Q ∧
    duration s q ≤ (29*d+2)*(H+1)^3*localWork J Q := by
  have hi : 1 ≤ bits J Q := by unfold bits; omega
  have lift : B+1 ≤ (H+1)*bits J Q := by rw [add_mul,one_mul]; omega
  have le : B+1 ≤ (B+1)^3 := Nat.le_self_pow (by decide) _
  exact ⟨(bounded s q B hs hq).frameWidth_bits lift,
    (duration_le s q B hs hq).trans ((Nat.mul_le_mul_left _ le).trans
      (Width.cubic_localWork _ hj hb))⟩

def quotients (s : ℕ) (w : Fin d → RationalWord) (i : Fin d) : SignedWord :=
  (roundData (List.replicate s ()) (w i)).1

theorem quotients_length (s : ℕ) (w : Fin d → RationalWord) {B : ℕ} (hs : s ≤ B)
    (hw : ∀ i, Fits (w i) B) (pd : ∀ i, 0 < PEJ3BitSubtract.value (w i).denominator)
    (i : Fin d) : (quotients s w i).2.length ≤ 2*B+1 :=
  (Width.round_length s (w i) (pd i)).trans (by have := (hw i).1; omega)

theorem quotients_value (s : ℕ) (w : Fin d → RationalWord)
    (pd : ∀ i, 0 < PEJ3BitSubtract.value (w i).denominator) :
    values s (quotients s w) = fun i => J1.roundDown s (w i).getValue := by
  funext i
  have h := (PEJ3CacheRoundCodes.roundData_correct (List.replicate s ()) (w i) (pd i)).1
  simp [values,quotients,h,PEJ3BornWords.birthNum,J1.roundDown]

end CoconutDecember.PEJ5NativeLayerTail.Return

namespace CoconutDecember.PEJ5NativeLayerTail.Stored

set_option synthInstance.maxSize 512
set_option maxHeartbeats 1000000

open PEJ5WindowMachineTime MachineCost EntryMachine Schedule145 StoredFrames GeometricClock
open PEJ3CacheRoundCodes (RationalWord)
open PEJ3BitSubtract (value)
open PEJ5FramedRowAndCache (emitHidden)
open LayerOutputResidual (Fits)
open CanonicalVector (Port)
open Return (ready done duration quotients frameWidth)

variable {d D : ℕ}

/-- The input quotient fields are exactly the signed output of roundData.
The frame width refers to the canonical words on the destination. -/
theorem rounded_exec (s : ℕ) (w : Fin d → RationalWord) {B H J Q : ℕ}
    (pd : ∀ i, 0 < value (w i).denominator) (hw : ∀ i, Fits (w i) B)
    (hs : s ≤ B) (hb : B ≤ H * bits J Q) (hj : 0 < J) :
    let x := fun i => J1.roundDown s (w i).getValue
    Exec (Return.code d) (ready s (quotients s w)) (done x) (duration s (quotients s w)) ∧
    duration s (quotients s w) ≤ (29*d+2)*(2*H+2)^3*localWork J Q ∧
    frameWidth x ≤ d*(2*(2*H+2)+4)*bits J Q := by
  have bit : 1 ≤ bits J Q := by unfold bits; omega
  have lift : 2*B+1 ≤ (2*H+1)*bits J Q := by
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc]
    omega
  have run := Return.write_exec s (quotients s w)
  obtain ⟨width,time⟩ := Return.paid s (quotients s w) (by omega : s ≤ 2*B+1)
    (Return.quotients_length s w hs hw pd) hj lift
  rw [Return.quotients_value s w pd] at run width
  exact ⟨run,time,width⟩

variable {net : Fin D → I4.LayerWeights d}
variable {I W R Y C : Type}
variable [Fintype I] [Fintype W] [DecidableEq I] [DecidableEq W]
    [Fintype R] [Fintype Y] [Fintype C]

/-- Execute the last storage pass in the scheduler's installed layer table.
Only the right output remains in the private block. All other ports outside
that block, including the cache slots, retain their original stacks. -/
theorem installed_runs (cfg : Recognizer net) (entry : R) (resume : Option (Fin D) → Y)
    (init : Driver.CellStore C) (test : Driver.CellStore C → Bool)
    (pos : R → Driver.Code (Bank.Aux net I W) (Driver.Loop (Plan.Stage D (R ⊕ Y)))
      (Driver.CellStore C))
    (layer : Y → Driver.Code (Bank.Aux net I W) (Driver.Loop (Plan.Stage D (R ⊕ Y)))
      (Driver.CellStore C))
    (p : Port d ↪ W) (tags : Fin (Return.code d).span ↪ Y)
    (ret : Driver.Addr (Driver.Loop (Plan.Stage D (R ⊕ Y))))
    (hcode : ∀ j, layer (tags j) = Native.instructions p (Return.code d) tags ret j)
    (other : Mem (Ports (Bank.Aux net I W))) (saved : Driver.CellStore C)
    (s : ℕ) (w : Fin d → RationalWord) {B H J Q : ℕ}
    (pd : ∀ i, 0 < value (w i).denominator) (hw : ∀ i, Fits (w i) B)
    (hs : s ≤ B) (hb : B ≤ H * bits J Q) (hj : 0 < J) :
    let x := fun i => J1.roundDown s (w i).getValue
    let port := Native.ports (net := net) (I := I) p
    let output := overlay port other (done x)
    Runs (Driver.machine cfg (Plan.layout cfg (Bank.assemble entry resume init test pos layer))).step
      (Cmd.atPC (A := Bank.Aux net I W) port other saved
        (Bank.layer (D := D) (R := R) (tags ⟨0,(Return.code d).span_pos⟩))
        (ready s (quotients s w)))
      (Cmd.atPC (A := Bank.Aux net I W) port other saved ret (done x))
      (duration s (quotients s w)) ∧
    duration s (quotients s w) ≤ (29*d+2)*(2*H+2)^3*localWork J Q ∧
    Out.pushOnly (.inl .right) (Return.code d) ∧
    output (port (.inl .right)) = wire (emitHidden x).input.right ∧
    (∀ k, k ≠ .inl .right → output (port k) = []) ∧
    (∀ k, (∀ i, port i ≠ k) → output k = other k) ∧
    (∀ h : FixedWindow.HeadIndex net,
      output (.inr (Bank.cache h)) = other (.inr (Bank.cache h))) ∧
    frameWidth x ≤ d*(2*(2*H+2)+4)*bits J Q := by
  obtain ⟨run,time,width⟩ := rounded_exec s w pd hw hs hb hj
  intro x port output
  refine ⟨Native.installed_runs cfg entry resume init test pos layer p (Return.code d)
    tags ret hcode other saved run,time,Return.writeOnce d,overlay_at port other (done x) _,
    ?_,fun _ away => overlay_away port other (done x) away,
    Native.cache_preserved p other (done x),width⟩
  intro k ne
  unfold output
  rw [overlay_at]
  rcases k with k | k
  · cases k <;> simp [done] at *
  · rfl

end CoconutDecember.PEJ5NativeLayerTail.Stored

namespace CoconutDecember.PEJ5NativeLayerTail.Stage

open I4 J4 J5 PEJ5WindowMachineTime
open PEJ3BitSubtract (value)
open PEJ3CacheRoundCodes (RationalWord wordCells)
open PEJ3AffineToBirthCache (affineCoordinate affineCoordinate_spec readHidden_framed)
open PEJ5FramedRowAndCache (fractionOf fractionOf_positive fractionOf_value emit_framed)
open PEJ5WindowMachineTime.LayerFrames
  (wordMoments wordMoments_spec normalizeLane momentsWidth moments_scan_bound)
open PEJ5WindowMachineTime.LayerOutputResidual (Fits maxWidth affine_scan_bound)
open PEJ5WindowMachineTime.RationalRoot (grid execute execute_spec setup_spec lane_spec)
open Width (Params rootWidth normWidth)

variable {d : ℕ}

/-- Both the search interval and its stopping count are obtained from
the moments of this row and the supplied tolerance word. -/
def seed (eps : ℚ) (t : RationalWord) (input : Fin d → RationalWord) : RationalRoot.Seed :=
  let m := wordMoments eps input
  RationalRoot.setup (fractionOf eps) m.bound.word t m.radicand.word

def scaled (eps : ℚ) (t : RationalWord) (input : Fin d → RationalWord) (i : Fin d) :
    RationalWord :=
  (affineCoordinate (d := 1) (fun _ => (seed eps t input).inverse)
    (fun _ => (wordMoments eps input).centered[i.val].word) (fractionOf 0)).word

def normalized (storage : ℕ) (last : Bool) (eps : ℚ) (t : RationalWord)
    (input : Fin d → RationalWord) (i : Fin d) : RationalWord :=
  let s := grid last d storage t
  Out.dyadic s (Return.quotients s (scaled eps t input) i)

theorem seed_positive (eps : ℚ) (t : RationalWord) (input : Fin d → RationalWord)
    (hw : ∀ i, 0 < value (input i).denominator) : (seed eps t input).Positive := by
  have h := (wordMoments_spec eps input hw).2.2.2.1
  unfold seed RationalRoot.setup
  exact RationalRoot.seed_positive _ _ _ _ h

/-- The actual readback, including both integer fields, agrees with the
endpoint used in every subsequent multiplication. -/
theorem execute_seed (eps : ℚ) (t : RationalWord) (input : Fin d → RationalWord)
    (hw : ∀ i, 0 < value (input i).denominator) :
    let s := seed eps t input
    ∃ o, execute s = some o ∧ o.word = s.inverse ∧ 0 < value o.word.denominator ∧
      o.used ≤ s.fuel.length ∧ o.charge ≤ 2048*(s.width+s.fuel.length+1)^3 := by
  let s := seed eps t input
  have hp := seed_positive eps t input hw
  obtain ⟨o, h, eq, count, cost⟩ := execute_spec s hp
  exact ⟨o, h, eq, eq.symm ▸ (RationalRoot.seed_inverse s hp).1, count,
    cost.trans (RationalRoot.work_cubic _ _)⟩

theorem scaled_positive (eps : ℚ) (t : RationalWord) (input : Fin d → RationalWord)
    (hw : ∀ i, 0 < value (input i).denominator) (i : Fin d) :
    0 < value (scaled eps t input i).denominator := by
  have den := (RationalRoot.seed_inverse _ (seed_positive eps t input hw)).1
  have pos := ((wordMoments_spec eps input hw).2.1 i).1
  exact (affineCoordinate_spec (d := 1) (fun _ => (seed eps t input).inverse)
    (fun _ => (wordMoments eps input).centered[i.val].word) (fractionOf 0)
    (fun _ => den) (fun _ => pos) (fractionOf_positive _)).1

theorem normalized_eq_lane (storage : ℕ) (last : Bool) (eps : ℚ) (t : RationalWord)
    (input : Fin d → RationalWord) (i : Fin d) :
    normalized storage last eps t input i =
      (normalizeLane (grid last d storage t) (seed eps t input).inverse
        (wordMoments eps input).centered[i.val].word).word := rfl

/-- Exact words in the evaluator's own intermediate frame, before any
canonicalization of the final output. Incoming cursor tails are arbitrary. -/
theorem normalizeTape_exact (storage : ℕ) (last : Bool) (eps : ℚ) (t : RationalWord)
    (input : Fin d → RationalWord) (hw : ∀ i, 0 < value (input i).denominator)
    (past tail : List PEJ3ScoreTape.Cell) :
    ∃ frame, RationalRoot.normalizeTape d storage last eps t
        ⟨past, wordCells input ++ .endRows :: tail⟩ = some frame ∧
      frame.tape.input = ⟨[], wordCells (normalized storage last eps t input) ++ [.endRows]⟩ := by
  obtain ⟨o, run, eq, _⟩ := execute_seed eps t input hw
  unfold seed at run
  unfold RationalRoot.normalizeTape
  rw [readHidden_framed input hw]
  simp only [bind, Option.bind]
  rw [run]
  simp only [pure, emit_framed, eq, Vector.getElem_ofFn]
  exact ⟨_, rfl, rfl⟩

set_option maxHeartbeats 1200000 in
theorem normalized_spec (storage : ℕ) (last : Bool) (eps : ℚ) (t : RationalWord)
    (input : Fin d → RationalWord) (he : 0 < eps) (pt : 0 < value t.denominator)
    (ht : 0 < t.getValue) (hw : ∀ i, 0 < value (input i).denominator) :
    (∀ i, 0 < value (normalized storage last eps t input i).denominator) ∧
    (fun i => (normalized storage last eps t input i).getValue) =
      normalizeWithPlan (storage,t.getValue) last eps (fun i => (input i).getValue) := by
  let m := wordMoments eps input
  obtain ⟨_, hc, hb, ha⟩ := wordMoments_spec eps input hw
  have pos : 0 ≤ m.radicand.word.getValue := by
    rw [ha.2]
    unfold radicand
    exact add_nonneg (div_nonneg (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
      (Nat.cast_nonneg _)) he.le
  obtain ⟨o, run, den, inv, _⟩ := setup_spec (fractionOf eps) m.bound.word t m.radicand.word
    (fractionOf_positive _) hb.1 pt ha.1 (by rwa [fractionOf_value]) ht pos
  obtain ⟨actual, executeEq, word, _⟩ := execute_seed eps t input hw
  have e : o = actual := Option.some.inj (run.symm.trans executeEq)
  subst o
  rw [word] at den inv
  rw [fractionOf_value, hb.2, ha.2] at inv
  have gs : grid last d storage t = layerGrid last d t.getValue storage := by
    unfold grid layerGrid
    rw [RationalRoot.laneBits_eq d t (by unfold ScaleRoot.number; exact_mod_cast pt) ht]
  constructor
  · intro i
    rw [normalized_eq_lane]
    exact (lane_spec _ _ _ _ den inv (hc i).1).1
  · funext i
    rw [normalized_eq_lane, gs]
    have lane := lane_spec (layerGrid last d t.getValue storage) _ _ _ den inv (hc i).1
    simpa only [(hc i).2, normalizeWithPlan, normalizeOnGrid, J4.normalize,
      sharedDenominator] using lane.2

theorem quotients_spec (storage : ℕ) (last : Bool) (eps : ℚ) (t : RationalWord)
    (input : Fin d → RationalWord) (he : 0 < eps) (pt : 0 < value t.denominator)
    (ht : 0 < t.getValue) (hw : ∀ i, 0 < value (input i).denominator) :
    let s := grid last d storage t
    CanonicalVector.values s (Return.quotients s (scaled eps t input)) =
      normalizeWithPlan (storage,t.getValue) last eps (fun i => (input i).getValue) := by
  rw [← (normalized_spec storage last eps t input he pt ht hw).2]
  funext i
  exact (Out.dyadic_value _ _).symm

theorem return_exec (storage : ℕ) (last : Bool) (eps : ℚ) (t : RationalWord)
    (input : Fin d → RationalWord) (he : 0 < eps) (pt : 0 < value t.denominator)
    (ht : 0 < t.getValue) (hw : ∀ i, 0 < value (input i).denominator) :
    let s := grid last d storage t
    let q := Return.quotients s (scaled eps t input)
    Exec (Return.code d) (Return.ready s q)
      (Return.done (normalizeWithPlan (storage,t.getValue) last eps (fun i => (input i).getValue)))
      (Return.duration s q) := by
  rw [← quotients_spec storage last eps t input he pt ht hw]
  exact Return.write_exec _ _

private theorem stretch {w : RationalWord} {L U : ℕ} (h : Fits w L) (le : L ≤ U) :
    Fits w U := ⟨h.1.trans le, h.2.trans le⟩

set_option maxHeartbeats 1200000 in
theorem widths {storage B : ℕ} {eps : ℚ} {t : RationalWord} {input : Fin d → RationalWord}
    (last : Bool) (p : Params d storage eps t B)
    (hw : ∀ i, 0 < value (input i).denominator) (fw : ∀ i, Fits (input i) B) :
    let s := grid last d storage t
    Fits (seed eps t input).inverse (rootWidth d B) ∧ s ≤ rootWidth d B ∧
      (∀ i, Fits (scaled eps t input i) (maxWidth (rootWidth d B) 1)) ∧
      (∀ i, Fits (normalized storage last eps t input i) (normWidth d B)) ∧
      (∀ i, (Return.quotients s (scaled eps t input) i).2.length ≤ normWidth d B) := by
  obtain ⟨_, center, bound, rad, _⟩ := moments_scan_bound eps input B fw p.epsilon p.invDim
  have l : B ≤ max B (momentsWidth d B 4) := le_max_left _ _
  have r : momentsWidth d B 4 ≤ max B (momentsWidth d B 4) := le_max_right _ _
  have gs : grid last d storage t ≤ rootWidth d B :=
    (Width.grid_length last p.dimension p.tolerance p.storage_le).trans (by unfold rootWidth; omega)
  have ws : Fits (seed eps t input).inverse (rootWidth d B) := by
    obtain ⟨a, b⟩ := Width.setup_length (stretch p.epsilon l) (stretch bound r)
      (stretch p.tolerance l) (stretch rad r)
    exact stretch (Width.inverse_fit _) ((Nat.add_le_add a b).trans (by unfold rootWidth; omega))
  have wc (i : Fin d) : Fits (wordMoments eps input).centered[i.val].word (rootWidth d B) :=
    stretch (center i) (by unfold rootWidth; omega)
  have wd : 1 ≤ rootWidth d B := by unfold rootWidth; omega
  have weight (i : Fin d) : Fits (scaled eps t input i) (maxWidth (rootWidth d B) 1) :=
    (affine_scan_bound (n := 1) (fun _ => (seed eps t input).inverse)
      (fun _ => (wordMoments eps input).centered[i.val].word) (fractionOf 0)
      (rootWidth d B) (fun _ => ws) (fun _ => wc i)
      (stretch (by unfold Fits; decide : Fits (fractionOf 0) 1) wd)).1
  have den := (RationalRoot.seed_inverse _ (seed_positive eps t input hw)).1
  have norm (i : Fin d) : Fits (normalized storage last eps t input i) (normWidth d B) := by
    rw [normalized_eq_lane]
    exact Width.normalizeLane_fit den ((wordMoments_spec eps input hw).2.1 i).1 ws (wc i) gs wd
  exact ⟨ws, gs, weight, norm, fun i => (norm i).1⟩

end CoconutDecember.PEJ5NativeLayerTail.Stage

namespace CoconutDecember.PEJ5NativeLayerTail.Repack

open Function (update)
open PEJ5WindowMachineTime.StoredFrames (signedBody storage)
open PEJ5WindowMachineTime.LayerOutputResidual (Fits)
open PEJ3BirthValueTape (SignedWord)
open PEJ3CacheRoundCodes (RationalWord)
open Head (Key readPort splitPort)
open Head (plug)

variable {d : ℕ}

def words (s : ℕ) (q : Fin d → SignedWord) (i : Fin d) := Out.dyadic s (q i)

def entry (s : ℕ) (q : Fin d → SignedWord) : Mem (Key d)
  | .num i => (signedBody (q i)).map some
  | .scale => List.replicate s (some true)
  | _ => []

private def frame (s : ℕ) (q : Fin d → SignedWord) : Mem (Key d)
  | .right => storage (words s q)
  | _ => []

def exit (s : ℕ) (q : Fin d → SignedWord) : Mem (Key d)
  | .num i => field (signedBody (q i))
  | .den i => field (signedBody (false,(words s q i).denominator))
  | _ => []

def slots : Fin d × Bool → Key d
  | (i,false) => .num i
  | (i,true) => .den i

theorem slots_injective : Function.Injective (slots (d := d)) := by
  rintro ⟨i,b⟩ ⟨j,c⟩
  cases b <;> cases c <;> simp [slots]

theorem exit_slots (s : ℕ) (q : Fin d → SignedWord) (i : Fin d × Bool) :
    exit s q (slots i) = Static.fields (words s q) i := by
  rcases i with ⟨i,b⟩
  cases b <;> rfl

theorem exit_fields (s : ℕ) (q : Fin d → SignedWord) :
    exit s q = overlay ⟨slots,slots_injective⟩ (fun _ => []) (Static.fields (words s q)) := by
  symm
  apply plug
  · exact fun i => (exit_slots s q i).symm
  · intro j h
    cases j with
    | num i => exact (h (i,false) rfl).elim
    | den i => exact (h (i,true) rfl).elim
    | _ => rfl

/-- LN₁ retains its original dyadic denominator. The intermediate storage
frame is consumed, so the only nonempty final stacks are the FFN fields. -/
def cmd (d : ℕ) : Cmd (Key d) :=
  .seq (Out.emit (readPort d) (some true))
    (.seq (Static.erase .scale) ((Scatter.ingest d).rename (splitPort d)))

def time (s : ℕ) (q : Fin d → SignedWord) :=
  Out.ticks s q + (2*s+1 + Scatter.cost (words s q))

theorem run_exact (s : ℕ) (q : Fin d → SignedWord) :
    Exec (cmd d) (entry s q) (exit s q) (time s q) := by
  let p := readPort d
  let m := entry s q
  let n := Out.finish p s q m
  have emit := Out.emit_exec p (some true) s q m rfl rfl (fun _ => rfl)
  have clean : update n Key.scale [] = frame s q := by
    funext k
    cases k with
    | scale => rfl
    | num i => exact Out.finish_lane p s q m i
    | right =>
      have eq := Out.finish_right p s q m
      rw [show m (p .right) = [] by rfl,List.append_nil] at eq
      exact eq
    | den i =>
      exact Out.finish_away p s q m (.den i) (by intro h; cases h) (by intro j h; cases h)
    | spare =>
      exact Out.finish_away p s q m .spare (by intro h; cases h) (by intro j h; cases h)
    | left =>
      exact Out.finish_away p s q m .left (by intro h; cases h) (by intro j h; cases h)
  have hs : n .scale = List.replicate s (some true) :=
    Out.finish_away p s q m .scale (by intro h; cases h) (by intro j h; cases h)
  have wipe := Static.erase_exec n .scale
  rw [clean,hs,List.length_replicate] at wipe
  have split := (Scatter.ingest_exec (words s q) [] []).rename (splitPort d) (fun _ => [])
  have start : overlay (splitPort d) (fun _ => []) (Scatter.source (words s q) [] []) =
      frame s q := by
    apply plug
    · intro i
      cases i with
      | right => exact List.append_nil _
      | _ => rfl
    · intro j h
      cases j with
      | right => exact (h .right rfl).elim
      | _ => rfl
  have stop : overlay (splitPort d) (fun _ => []) (Scatter.loaded (words s q) [] []) =
      exit s q := by
    apply plug
    · intro i; cases i <;> rfl
    · intro j h
      cases j with
      | num i => exact (h (.num i) rfl).elim
      | den i => exact (h (.den i) rfl).elim
      | _ => rfl
  rw [start,stop] at split
  exact .seq emit (.seq wipe split)

theorem words_fit (s : ℕ) (q : Fin d → SignedWord) {B : ℕ} (hs : s ≤ B)
    (hq : ∀ i, (q i).2.length ≤ B) (i : Fin d) :
    Fits (words s q i) (B+1) := by
  have h := Out.width s (q i) B (hq i)
  exact ⟨h.1.trans (by omega),h.2.trans (by omega)⟩

theorem time_le (s : ℕ) (q : Fin d → SignedWord) {B : ℕ} (hs : s ≤ B)
    (hq : ∀ i, (q i).2.length ≤ B) :
    time s q ≤ (56*d+3)*(B+1) := by
  have a := Out.ticks_le s q B hq
  have b := Scatter.cost_bound (words s q) (B+1) (words_fit s q hs hq)
  unfold time
  nlinarith

theorem rounded (s : ℕ) (w : Fin d → RationalWord) {B : ℕ} (hs : s ≤ B)
    (hw : ∀ i, Fits (w i) B) (pd : ∀ i, 0 < PEJ3BitSubtract.value (w i).denominator) :
    let q := Return.quotients s w
    Exec (cmd d) (entry s q) (exit s q) (time s q) ∧
    time s q ≤ (56*d+3)*(2*B+2) ∧
    (∀ i, Fits (words s q i) (2*B+2)) ∧
    (∀ i, (words s q i).getValue = J1.roundDown s (w i).getValue) ∧
    (∀ i, exit s q (slots i) = Static.fields (words s q) i) := by
  intro q
  have hq := Return.quotients_length s w hs hw pd
  have le : s ≤ 2*B+1 := by omega
  refine ⟨run_exact s q,time_le s q le hq,words_fit s q le hq,?_,exit_slots s q⟩
  intro i
  exact (Out.dyadic_value s (q i)).trans (congrFun (Return.quotients_value s w pd) i)

end CoconutDecember.PEJ5NativeLayerTail.Repack

namespace CoconutDecember.PEJ5NativeLayerTail.Middle

open I4 I10
open PEJ3BirthValueTape (SignedWord)
open Project (left right place_right charge)

variable {d : ℕ}

/-- One fixed command from the shared first grid and its raw quotients
through the FFN and the second moment calculation. Only the new fields
survive, including the bound and the radicand. -/
structure Block (W : LayerWeights d) (b : LayerBiases W) (eps : ℚ) where
  T : Type
  ft : Fintype T
  de : DecidableEq T
  dst : Project.Field d ↪ T
  C : ℕ
  code : Cmd (Head.Key d ⊕ T)
  run :
    letI : DecidableEq T := de
    ∀ (s : ℕ) (q : Fin d → SignedWord) (B : ℕ),
      s ≤ B → (∀ i, (q i).2.length ≤ B) →
      ∃ steps ≤ C*(B+1)^2, Exec code (Sum.elim (Repack.entry s q) (fun _ => []))
        (Sum.elim (fun _ => []) (overlay dst (fun _ => [])
          (Static.fields (Static.momentsOf eps (Static.ffn W b) (Repack.words s q))))) steps

private theorem left_bank {X T : Type} (m : Mem X) (n : Mem T) :
    overlay (left X T) (Sum.elim (fun _ => []) n) m = Sum.elim m n := by
  funext i
  cases i with
  | inl k => exact overlay_at (left X T) _ m k
  | inr k => exact overlay_away (left X T) _ m (fun _ h => by cases h)

private theorem input_width (s : ℕ) (q : Fin d → SignedWord) (B : ℕ)
    (hs : s ≤ B) (hq : ∀ i, (q i).2.length ≤ B) (i : Fin d × Bool) :
    (Static.raw (Repack.words s q) i).2.length ≤ B+1 := by
  rcases i with ⟨i,_|_⟩
  · exact (Repack.words_fit s q hs hq i).1
  · exact (Repack.words_fit s q hs hq i).2

private theorem erase_width (s : ℕ) (q : Fin d → SignedWord) (B : ℕ)
    (hs : s ≤ B) (hq : ∀ i, (q i).2.length ≤ B) (k : Head.Key d) :
    (Repack.exit s q k).length ≤ B+3 := by
  have width (i : Fin d × Bool) : (Repack.exit s q (Repack.slots i)).length ≤ B+3 := by
    have h := input_width s q B hs hq i
    rw [Repack.exit_slots]
    simp only [Static.fields,Static.signed,field,List.length_append,List.length_cons,
      List.length_map,List.length_nil]
    omega
  cases k with
  | num i => exact width (i,false)
  | den i => exact width (i,true)
  | _ => exact Nat.zero_le _

private theorem total_le {r t B a b : ℕ} (hr : r ≤ a*(B+1)^2)
    (ht : t ≤ b*(B+3+1)) : r+t ≤ (a+4*b)*(B+1)^2 := by
  have e : B+3+1 ≤ 4*(B+1)^2 := by nlinarith
  rw [Nat.add_mul]
  refine Nat.add_le_add hr (ht.trans ?_)
  rw [Nat.mul_comm 4 b,Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ e

theorem run (W : LayerWeights d) (b : LayerBiases W) (eps : ℚ) :
    Nonempty (Block W b eps) := by
  obtain ⟨T,ft,dst,c,build⟩ := ((Static.ffn_program W b).momentsOf_program eps).vectorize
  let _ : DecidableEq T := Classical.typeDecidableEq T
  let src (j : Fin d × Bool) : Head.Key d ⊕ T := .inl (Repack.slots j)
  let p := left (Head.Key d) T
  obtain ⟨gate,exec⟩ := build (Head.Key d ⊕ T) src (right (Head.Key d) T)
    (by intro j k h; cases h)
  let clear := Storage.wipe (fun _ : Head.Key d => false)
  let program := Cmd.seq (.seq ((Repack.cmd d).rename p) gate) (clear.rename p)
  let C := 56*d+3+4*c + 4*(1+Fintype.card (Head.Key d)*3)
  refine ⟨⟨T,ft,inferInstance,dst,C,program,?_⟩⟩
  intro s q B hs hq
  have first := (Repack.run_exact s q).rename p (Sum.elim (fun _ => []) (fun _ => []))
  rw [left_bank,left_bank] at first
  let x := Static.raw (Repack.words s q)
  let m := Repack.exit s q
  obtain ⟨_,u,hu,second⟩ := exec x (Sum.elim m (fun _ => [])) (B+1)
    (input_width s q B hs hq) (Repack.exit_slots s q) (fun _ => rfl)
  rw [place_right] at second
  simp only [x,Static.unpack_raw] at second
  let n := overlay dst (fun _ => [])
    (Static.fields (Static.momentsOf eps (Static.ffn W b) (Repack.words s q)))
  obtain ⟨t,ht,wipe⟩ := Storage.wipe_exec (fun _ => false) m (B+3)
    (fun k _ => erase_width s q B hs hq k)
  have last := wipe.rename p (Sum.elim (fun _ => []) n)
  rw [left_bank,left_bank] at last
  exact ⟨Repack.time s q+u+t, total_le (charge (Repack.time_le s q hs hq) hu) ht,
    .seq (.seq first second) last⟩

end CoconutDecember.PEJ5NativeLayerTail.Middle

namespace CoconutDecember.PEJ5NativeLayerTail.Link

/-- A fixed block with private storage and separate source and target
banks. Neither the temporary port type nor the code depends on input. -/
structure Chip (A B : Type) where
  T : Type
  [ft : Fintype T]
  [de : DecidableEq T]
  code : Cmd (A ⊕ T ⊕ B)

attribute [instance] Chip.ft Chip.de

namespace Chip

variable {A B C : Type}

def Run [DecidableEq A] [DecidableEq B] (c : Chip A B) (x : Mem A) (y : Mem B) (t : ℕ) : Prop :=
  Exec c.code (Sum.elim x (fun _ => [])) (Sum.elim (fun _ => []) (Sum.elim (fun _ => []) y)) t

private def front (c : Chip A B) (d : Chip B C) :
    A ⊕ c.T ⊕ B ↪ A ⊕ (c.T ⊕ B ⊕ d.T) ⊕ C :=
  ⟨fun
    | .inl a => .inl a
    | .inr (.inl i) => .inr (.inl (.inl i))
    | .inr (.inr b) => .inr (.inl (.inr (.inl b))),
    by rintro (a | (i | b)) (a' | (i' | b')) <;> simp⟩

private def back (c : Chip A B) (d : Chip B C) :
    B ⊕ d.T ⊕ C ↪ A ⊕ (c.T ⊕ B ⊕ d.T) ⊕ C :=
  ⟨fun
    | .inl b => .inr (.inl (.inr (.inl b)))
    | .inr (.inl j) => .inr (.inl (.inr (.inr j)))
    | .inr (.inr z) => .inr (.inr z),
    by rintro (b | (j | z)) (b' | (j' | z')) <;> simp⟩

/-- The first output and second input are the same physical B ports.
There is no copying pass or additional transition between the blocks. -/
def chain [Fintype B] [DecidableEq B] (c : Chip A B) (d : Chip B C) : Chip A C where
  T := c.T ⊕ B ⊕ d.T
  code := .seq (c.code.rename (front c d)) (d.code.rename (back c d))

private theorem spread {K I : Type} [DecidableEq K] [DecidableEq I]
    (p : K ↪ I) (m n : Mem I) {code : Cmd K} {x y : Mem K} {t : ℕ}
    (run : Exec code x y t) (before : ∀ k, m (p k) = x k) (after : ∀ k, n (p k) = y k)
    (outside : ∀ i, (∀ k, p k ≠ i) → m i = n i) :
    Exec (code.rename p) m n t := by
  have a : m ∘ p = x := funext before
  have b : n ∘ p = y := funext after
  rw [← a, ← b] at run
  have eq : overlay p m (n ∘ p) = n := by
    funext i
    by_cases h : ∃ k, p k = i
    · obtain ⟨k,rfl⟩ := h
      exact overlay_at p m (n ∘ p) k
    · have off : ∀ k, p k ≠ i := fun k e => h ⟨k,e⟩
      exact (overlay_away p m _ off).trans (outside i off)
  have result := run.rename p m
  rw [overlay_self, eq] at result
  exact result

theorem Run.thenRun [DecidableEq A] [Fintype B] [DecidableEq B] [DecidableEq C]
    {c : Chip A B} {d : Chip B C} {x : Mem A} {y : Mem B} {z : Mem C} {t u : ℕ}
    (first : c.Run x y t) (second : d.Run y z u) : (c.chain d).Run x z (t+u) := by
  let start : Mem (A ⊕ (c.T ⊕ B ⊕ d.T) ⊕ C) := Sum.elim x (fun _ => [])
  let middle : Mem (A ⊕ (c.T ⊕ B ⊕ d.T) ⊕ C) :=
    Sum.elim (fun _ => []) (Sum.elim
      (Sum.elim (fun _ => []) (Sum.elim y (fun _ => []))) (fun _ => []))
  let finish : Mem (A ⊕ (c.T ⊕ B ⊕ d.T) ⊕ C) :=
    Sum.elim (fun _ => []) (Sum.elim (fun _ => []) z)
  unfold Run at first second
  have l : Exec (c.code.rename (front c d)) start middle t := by
    refine spread (front c d) start middle first ?_ ?_ ?_
    · rintro (a | (i | b)) <;> rfl
    · rintro (a | (i | b)) <;> rfl
    · rintro (a | ((i | (b | j)) | w)) off
      · exact (off (.inl a) rfl).elim
      · rfl
      · exact (off (.inr (.inr b)) rfl).elim
      · rfl
      · rfl
  have r : Exec (d.code.rename (back c d)) middle finish u := by
    refine spread (back c d) middle finish second ?_ ?_ ?_
    · rintro (b | (j | w)) <;> rfl
    · rintro (b | (j | w)) <;> rfl
    · rintro (a | ((i | (b | j)) | w)) off
      · rfl
      · rfl
      · exact (off (.inl b) rfl).elim
      · rfl
      · exact (off (.inr (.inr w)) rfl).elim
  exact Exec.seq l r

end Chip

end CoconutDecember.PEJ5NativeLayerTail.Link

namespace CoconutDecember.PEJ5NativeLayerTail.Link

variable {K A B : Type}

/-- A nested placement into an empty bank agrees with placement at
the composed ports, including the unused private positions. -/
private theorem overlay_twice {I : Type} (e : A ↪ K) (p : K ↪ I) (m : Mem A) :
    overlay p (fun _ => []) (overlay e (fun _ => []) m) =
      overlay (e.trans p) (fun _ => []) m := by
  funext i
  by_cases h : ∃ k, p k = i
  · obtain ⟨k,rfl⟩ := h
    rw [overlay_at]
    by_cases g : ∃ a, e a = k
    · obtain ⟨a,rfl⟩ := g
      rw [overlay_at]
      exact (overlay_at (e.trans p) _ _ a).symm
    · rw [overlay_away e _ _ (fun a v => g ⟨a,v⟩)]
      exact (overlay_away (e.trans p) (fun _ => []) m (fun a v => g ⟨a,p.injective v⟩)).symm
  · rw [overlay_away p _ _ (fun k v => h ⟨k,v⟩)]
    exact (overlay_away (e.trans p) (fun _ => []) m (fun a v => h ⟨e a,v⟩)).symm

variable [Fintype A] [Fintype B] [DecidableEq K]

private def locate (src : A ↪ K) (dst : B ↪ K) (k : K) : A ⊕ K ⊕ B :=
  if h : ∃ a, src a = k then .inl (src.invOfMemRange ⟨k,h⟩)
  else if h : ∃ b, dst b = k then .inr (.inr (dst.invOfMemRange ⟨k,h⟩))
  else .inr (.inl k)

/-- The finite lookup is used only to lay out code. Runtime operations
continue to address one stack per port. -/
private def layout (src : A ↪ K) (dst : B ↪ K) (apart : ∀ a b, src a ≠ dst b) :
    {p : K ↪ A ⊕ K ⊕ B //
      (∀ a, p (src a) = .inl a) ∧ (∀ b, p (dst b) = .inr (.inr b))} := by
  have inv : Function.LeftInverse (Sum.elim src (Sum.elim id dst)) (locate src dst) := by
    intro k
    unfold locate
    split
    next h => exact src.left_inv_of_invOfMemRange ⟨k,h⟩
    next =>
      split
      next h => exact dst.left_inv_of_invOfMemRange ⟨k,h⟩
      next => rfl
  refine ⟨⟨locate src dst, inv.injective⟩, ?_, ?_⟩
  · intro a
    change locate src dst (src a) = _
    rw [locate, dif_pos (show ∃ j, src j = src a from ⟨a,rfl⟩)]
    exact congrArg Sum.inl (src.right_inv_of_invOfMemRange a)
  · intro b
    change locate src dst (dst b) = _
    rw [locate, dif_neg (show ¬∃ a, src a = dst b from
      fun ⟨a,h⟩ => apart a b h), dif_pos (show ∃ j, dst j = dst b from ⟨b,rfl⟩)]
    exact congrArg (fun j => Sum.inr (Sum.inr j)) (dst.right_inv_of_invOfMemRange b)

variable [Fintype K]

def route (cmd : Cmd K) (src : A ↪ K) (dst : B ↪ K) (apart : ∀ a b, src a ≠ dst b) :
    Chip A B where
  T := K
  code := cmd.rename (layout src dst apart).val

theorem route_run [DecidableEq A] [DecidableEq B]
    (cmd : Cmd K) (src : A ↪ K) (dst : B ↪ K) (apart : ∀ a b, src a ≠ dst b)
    {x : Mem A} {y : Mem B} {t : ℕ}
    (h : Exec cmd (overlay src (fun _ => []) x) (overlay dst (fun _ => []) y) t) :
    (route cmd src dst apart).Run x y t := by
  let p := (layout src dst apart).val
  have hs (a : A) : (src.trans p) a = Sum.inl a := (layout src dst apart).property.1 a
  have hd (b : B) : (dst.trans p) b = Sum.inr (Sum.inr b) := (layout src dst apart).property.2 b
  have entry : overlay (src.trans p) (fun _ => []) x = Sum.elim x (fun _ => []) := by
    funext j
    cases j with
    | inl a =>
      have e := overlay_at (src.trans p) (fun _ => []) x a
      rw [hs] at e
      exact e
    | inr z =>
      exact overlay_away (src.trans p) (fun _ => []) x (i := .inr z) (fun a => by rw [hs]; simp)
  have finish : overlay (dst.trans p) (fun _ => []) y =
      Sum.elim (fun _ => []) (Sum.elim (fun _ => []) y) := by
    funext j
    rcases j with a | (k | b)
    · exact overlay_away (dst.trans p) (fun _ => []) y (i := .inl a) (fun b => by rw [hd]; simp)
    · exact overlay_away (dst.trans p) (fun _ => []) y (i := .inr (.inl k))
        (fun b => by rw [hd]; simp)
    · have e := overlay_at (dst.trans p) (fun _ => []) y b
      rw [hd] at e
      exact e
  have run := h.rename p (fun _ => [])
  rw [overlay_twice, overlay_twice, entry, finish] at run
  exact run

end CoconutDecember.PEJ5NativeLayerTail.Link

namespace CoconutDecember.PEJ5NativeLayerTail.Link

open I4 I10
open PEJ3BirthValueTape (SignedWord)
open PEJ5WindowMachineTime.StoredFrames (signedBody)

attribute [instance] Middle.Block.ft Middle.Block.de

variable {d : ℕ} {W : LayerWeights d} {b : LayerBiases W} {eps : ℚ}

/-- One precision stack and one unframed signed quotient per coordinate. -/
def quotient (s : ℕ) (q : Fin d → SignedWord) : Mem (Option (Fin d))
  | none => List.replicate s (some true)
  | some i => (signedBody (q i)).map some

private def middleSrc (d : ℕ) (T : Type) : Option (Fin d) ↪ Head.Key d ⊕ T :=
  ⟨fun
    | none => .inl .scale
    | some i => .inl (.num i),
   by rintro (_ | i) (_ | j) <;> simp⟩

private def middleDst (M : Middle.Block W b eps) : Project.Field d ↪ Head.Key d ⊕ M.T :=
  M.dst.trans ⟨Sum.inr,Sum.inr_injective⟩

private theorem middleApart (M : Middle.Block W b eps) (i : Option (Fin d)) (j : Project.Field d) :
    middleSrc d M.T i ≠ middleDst M j := by
  cases i <;> simp [middleSrc,middleDst]

noncomputable def middle (M : Middle.Block W b eps) : Chip (Option (Fin d)) (Project.Field d) :=
  route M.code (middleSrc d M.T) (middleDst M) (middleApart M)

private theorem middle_entry (T : Type) (s : ℕ) (q : Fin d → SignedWord) :
    overlay (middleSrc d T) (fun _ => []) (quotient s q) =
      Sum.elim (Repack.entry s q) (fun _ => []) := by
  funext k
  rcases k with k | k
  · cases k with
    | num i => exact overlay_at (middleSrc d T) (fun _ => []) (quotient s q) (some i)
    | scale => exact overlay_at (middleSrc d T) (fun _ => []) (quotient s q) none
    | _ =>
      exact overlay_away (middleSrc d T) (fun _ => []) (quotient s q)
        (fun j h => by cases j <;> cases h)
  · exact overlay_away (middleSrc d T) (fun _ => []) (quotient s q)
      (fun j h => by cases j <;> cases h)

private theorem middle_exit (M : Middle.Block W b eps) (y : Mem (Project.Field d)) :
    overlay (middleDst M) (fun _ => []) y =
      Sum.elim (fun _ => []) (overlay M.dst (fun _ => []) y) := by
  funext k
  rcases k with k | k
  · exact overlay_away (middleDst M) (fun _ => []) y (fun _ h => by cases h)
  · by_cases e : ∃ j, M.dst j = k
    · obtain ⟨j,rfl⟩ := e
      exact (overlay_at (middleDst M) (fun _ => []) y j).trans
        (overlay_at M.dst (fun _ => []) y j).symm
    · have off : ∀ j, M.dst j ≠ k := fun j h => e ⟨j,h⟩
      exact (overlay_away (middleDst M) (fun _ => []) y
        (fun j h => off j (Sum.inr.inj h))).trans (overlay_away M.dst (fun _ => []) y off).symm

theorem middle_run (M : Middle.Block W b eps) (s : ℕ) (q : Fin d → SignedWord) (B : ℕ)
    (hs : s ≤ B) (hq : ∀ i, (q i).2.length ≤ B) :
    ∃ steps ≤ M.C*(B+1)^2, (middle M).Run (quotient s q)
      (Static.fields (Static.momentsOf eps (Static.ffn W b) (Repack.words s q))) steps := by
  obtain ⟨steps,cost,exec⟩ := M.run s q B hs hq
  refine ⟨steps,cost,route_run M.code (middleSrc d M.T) (middleDst M) (middleApart M) ?_⟩
  rw [middle_entry,middle_exit]
  exact exec

end CoconutDecember.PEJ5NativeLayerTail.Link

namespace CoconutDecember.PEJ5NativeLayerTail.Link

open PEJ5WindowMachineTime.StoredFrames (wire signedBody)
open PEJ3BirthValueTape (SignedWord)
open PEJ5FramedRowAndCache (emitHidden)
open CanonicalVector (Port)

variable {d : ℕ}

private def writerInputs (d : ℕ) : Option (Fin d) ↪ Port d :=
  ⟨fun
    | none => .inl .scale
    | some i => .inl (.lane i),
    by rintro (_ | i) (_ | j) <;> simp⟩

private def writerOutput (d : ℕ) : Unit ↪ Port d :=
  ⟨fun _ => .inl .right, fun _ _ _ => Subsingleton.elim _ _⟩

private theorem writerApart (d : ℕ) (i : Option (Fin d)) (u : Unit) :
    writerInputs d i ≠ writerOutput d u := by
  cases i <;> intro h <;> cases h

/-- The source consists exactly of one shared scale and the signed
quotient stacks. The sole destination holds the canonical hidden row. -/
noncomputable def finalWriter (d : ℕ) : Chip (Option (Fin d)) Unit :=
  route (Return.code d) (writerInputs d) (writerOutput d) (writerApart d)

def payload (s : ℕ) (q : Fin d → SignedWord) : Mem (Option (Fin d))
  | none => List.replicate s (some true)
  | some i => (signedBody (q i)).map some

private theorem writer_ready (s : ℕ) (q : Fin d → SignedWord) :
    overlay (writerInputs d) (fun _ => []) (payload s q) = Return.ready s q := by
  funext k
  rcases k with k | u
  · cases k with
    | lane i => exact overlay_at (writerInputs d) (fun _ => []) (payload s q) (some i)
    | scale => exact overlay_at (writerInputs d) (fun _ => []) (payload s q) none
    | spare | left | right =>
      refine overlay_away (writerInputs d) (fun _ => []) (payload s q) ?_
      rintro (_ | i) h <;> cases h
  · refine overlay_away (writerInputs d) (fun _ => []) (payload s q) ?_
    rintro (_ | i) h <;> cases h

private theorem writer_done (x : Fin d → ℚ) :
    overlay (writerOutput d) (fun _ => []) (fun _ => wire (emitHidden x).input.right) =
      Return.done x := by
  let out : Mem Unit := fun _ => wire (emitHidden x).input.right
  funext k
  rcases k with k | u
  · cases k with
    | right => exact overlay_at (writerOutput d) (fun _ => []) out ()
    | lane | scale | spare | left =>
      refine overlay_away (writerOutput d) (fun _ => []) out ?_
      intro k h
      cases h
  · refine overlay_away (writerOutput d) (fun _ => []) out ?_
    intro k h
    cases h

theorem writer_run (s : ℕ) (q : Fin d → SignedWord) :
    (finalWriter d).Run (payload s q)
      (fun _ => wire (emitHidden (CanonicalVector.values s q)).input.right) (Return.duration s q) := by
  refine route_run (Return.code d) (writerInputs d) (writerOutput d) (writerApart d) ?_
  rw [writer_ready, writer_done]
  exact Return.write_exec s q

theorem rename_pushOnly {K I : Type} (p : K ↪ I) (k : K) (c : Cmd K)
    (h : Out.pushOnly k c) : Out.pushOnly (p k) (c.rename p) := by
  induction c with
  | skip | push => trivial
  | pop => exact fun e => h (p.injective e)
  | seq _ _ a b => exact ⟨a h.1, b h.2⟩
  | test _ _ _ _ a b => exact ⟨fun e => h.1 (p.injective e), a h.2.1, b h.2.2⟩
  | loop _ _ _ a => exact ⟨fun e => h.1 (p.injective e), a h.2⟩

theorem route_pushOnly {A B K : Type} [Fintype A] [Fintype B] [Fintype K] [DecidableEq K]
    (cmd : Cmd K) (src : A ↪ K) (dst : B ↪ K) (apart : ∀ a b, src a ≠ dst b)
    (b : B) (h : Out.pushOnly (dst b) cmd) :
    Out.pushOnly (.inr (.inr b)) (route cmd src dst apart).code := by
  have hp := rename_pushOnly (layout src dst apart).val (dst b) cmd h
  rw [(layout src dst apart).property.2 b] at hp
  exact hp

theorem writer_pushOnly (d : ℕ) : Out.pushOnly (.inr (.inr ())) (finalWriter d).code :=
  route_pushOnly (Return.code d) (writerInputs d) (writerOutput d) (writerApart d) ()
    (Return.writeOnce d)

end CoconutDecember.PEJ5NativeLayerTail.Link

namespace CoconutDecember.PEJ5NativeLayerTail.Link.Chip

variable {A B U V : Type}

def west (c : Chip A B) (d : Chip U V) :
    (A ⊕ c.T ⊕ B) ↪ (A ⊕ U) ⊕ (c.T ⊕ d.T) ⊕ (B ⊕ V) :=
  ⟨fun
    | .inl i => .inl (.inl i)
    | .inr (.inl j) => .inr (.inl (.inl j))
    | .inr (.inr k) => .inr (.inr (.inl k)),
    by rintro (a | (b | c)) (e | (f | g)) <;> simp⟩

def east (c : Chip A B) (d : Chip U V) :
    (U ⊕ d.T ⊕ V) ↪ (A ⊕ U) ⊕ (c.T ⊕ d.T) ⊕ (B ⊕ V) :=
  ⟨fun
    | .inl i => .inl (.inr i)
    | .inr (.inl j) => .inr (.inl (.inr j))
    | .inr (.inr k) => .inr (.inr (.inr k)),
    by rintro (a | (b | c)) (e | (f | g)) <;> simp⟩

def beside (c : Chip A B) (d : Chip U V) : Chip (A ⊕ U) (B ⊕ V) where
  T := c.T ⊕ d.T
  code := .seq (c.code.rename (west c d)) (d.code.rename (east c d))

theorem Run.beside [DecidableEq A] [DecidableEq B] [DecidableEq U] [DecidableEq V]
    {c : Chip A B} {d : Chip U V} {x : Mem A} {y : Mem B} {u : Mem U} {v : Mem V}
    {s t : ℕ} (a : c.Run x y s) (b : d.Run u v t) :
    (c.beside d).Run (Sum.elim x u) (Sum.elim y v) (s+t) := by
  let m : Mem ((A ⊕ U) ⊕ (c.T ⊕ d.T) ⊕ (B ⊕ V)) := Sum.elim (Sum.elim x u) (fun _ => [])
  let n : Mem ((A ⊕ U) ⊕ (c.T ⊕ d.T) ⊕ (B ⊕ V)) :=
    Sum.elim (Sum.elim (fun _ => []) u) (Sum.elim (fun _ => []) (Sum.elim y (fun _ => [])))
  let r : Mem ((A ⊕ U) ⊕ (c.T ⊕ d.T) ⊕ (B ⊕ V)) :=
    Sum.elim (fun _ => []) (Sum.elim (fun _ => []) (Sum.elim y v))
  unfold Run at a b
  refine Exec.seq (spread (west c d) m n a ?_ ?_ ?_) (spread (east c d) n r b ?_ ?_ ?_)
  · rintro (_|(_|_)) <;> rfl
  · rintro (_|(_|_)) <;> rfl
  · rintro ((i|_)|(_|(j|_))) h
    · exact (h (.inl i) rfl).elim
    · rfl
    · rfl
    · exact (h (.inr (.inr j)) rfl).elim
    · rfl
  · rintro (_|(_|_)) <;> rfl
  · rintro (_|(_|_)) <;> rfl
  · rintro ((_|i)|(_|(_|j))) h
    · rfl
    · exact (h (.inl i) rfl).elim
    · rfl
    · rfl
    · exact (h (.inr (.inr j)) rfl).elim

end CoconutDecember.PEJ5NativeLayerTail.Link.Chip

namespace CoconutDecember.PEJ5NativeLayerTail.Link

open Function (update)

namespace Relay

inductive Wire
  | src
  | tmp
  | dst
  deriving DecidableEq

/-- The outer option detects the bottom of the stack. An inner none
is transported just like a bit, with one skip to match the branch cost. -/
def pass (a b : Wire) : Cmd Wire :=
  .loop a Option.isSome
    (.seq (.test a (fun c => c == some none) (.seq .skip (.push b none))
      (.test a (fun c => c == some (some true)) (.push b (some true)) (.push b (some false))))
      (.pop a))

private theorem pass_exec (a b : Wire) (ab : a ≠ b) (xs : Tape) (m : Mem Wire) (h : m a = xs) :
    Exec (pass a b) m (update (update m a []) b (xs.reverse ++ m b)) (5*xs.length+1) := by
  induction xs generalizing m with
  | nil =>
    have e : update (update m a []) b (m b) = m := by simp [← h]
    rw [List.reverse_nil,List.nil_append,e]
    exact .stop (by simp [h])
  | cons x xs ih =>
    let n := update m b (x :: m b)
    have move : Exec (.test a (fun c => c == some none) (.seq .skip (.push b none))
        (.test a (fun c => c == some (some true)) (.push b (some true)) (.push b (some false))))
        m n (1+(1+1)) := by
      rcases x with _ | (_|_)
      · exact .yes (by simp [h]) (.seq (.skip m) (.push m b none))
      · exact .no (by simp [h]) (.no (by simp [h]) (.push _ _ _))
      · exact .no (by simp [h]) (.yes (by simp [h]) (.push _ _ _))
    have rest := ih (update n a (n a).tail) (by simp [n,h,ab])
    have run := Exec.more (k := a) (pred := Option.isSome) (by simp [h])
      (.seq move (.pop n a)) rest
    have e : update (update (update n a (n a).tail) a []) b
          (xs.reverse ++ update n a (n a).tail b) =
        update (update m a []) b ((x :: xs).reverse ++ m b) := by
      funext k
      by_cases g : k = b
      · subst k; simp [n,ab.symm]
      by_cases f : k = a
      · subst k; simp [ab]
      simp [n,f,g]
    rw [e] at run
    rw [show 5*(x::xs).length+1 = 1+(1+(1+1)+1)+(5*xs.length+1) by simp; omega]
    exact run

def code : Cmd Wire := .seq (pass .src .tmp) (pass .tmp .dst)

def start (xs : Tape) : Mem Wire
  | .src => xs
  | _ => []

def finish (xs : Tape) : Mem Wire
  | .dst => xs
  | _ => []

theorem run (xs : Tape) : Exec code (start xs) (finish xs) (10*xs.length+2) := by
  let m := update (update (start xs) .src []) .tmp (xs.reverse ++ start xs .tmp)
  have first := pass_exec .src .tmp (by decide) xs (start xs) rfl
  have last := pass_exec .tmp .dst (by decide) xs.reverse m (by simp [m,start])
  have done : update (update m .tmp []) .dst (xs.reverse.reverse ++ m .dst) = finish xs := by
    funext k; cases k <;> simp [m,start,finish]
  rw [done,List.length_reverse] at last
  rw [show 10*xs.length+2 = (5*xs.length+1)+(5*xs.length+1) by omega]
  exact .seq first last

abbrev Address (A : Type) [Fintype A] := A ⊕ Fin (Fintype.card A) ⊕ A

noncomputable def port (A : Type) [Fintype A] : (Σ _ : A, Wire) ↪ Address A :=
  ⟨fun
    | ⟨i,.src⟩ => .inl i
    | ⟨i,.tmp⟩ => .inr (.inl (Fintype.equivFin A i))
    | ⟨i,.dst⟩ => .inr (.inr i),
   by
     rintro ⟨i,k⟩ ⟨j,t⟩
     cases k <;> cases t <;> simp⟩

variable {A : Type} [Fintype A]

private theorem arrange (x : Mem A) (m : Tape → Mem Wire) (src dst : Mem A)
    (hs : ∀ i, m (x i) .src = src i) (ht : ∀ i, m (x i) .tmp = [])
    (hd : ∀ i, m (x i) .dst = dst i) :
    overlay (port A) (fun _ => []) (Bundle.bank (T := fun _ => Wire) (fun i => m (x i))) =
      Sum.elim src (Sum.elim (fun _ => []) dst) := by
  funext k
  rcases k with i | (j | i)
  · exact (overlay_at (port A) _ _ ⟨i,.src⟩).trans (hs i)
  · obtain ⟨i,rfl⟩ := (Fintype.equivFin A).surjective j
    exact (overlay_at (port A) _ _ ⟨i,.tmp⟩).trans (ht i)
  · exact (overlay_at (port A) _ _ ⟨i,.dst⟩).trans (hd i)

end Relay

noncomputable def relay (A : Type) [Fintype A] : Chip A A where
  T := Fin (Fintype.card A)
  code := (Bundle.program (T := fun _ : A => Relay.Wire) (fun _ => Relay.code)).rename
    (Relay.port A)

variable {A : Type} [Fintype A] [DecidableEq A]

theorem relay_exact (x : Mem A) :
    (relay A).Run x x ((Finset.univ.toList.map (fun i => 10*(x i).length+2)).sum+1) := by
  have h := Bundle.independent (T := fun _ : A => Relay.Wire) (cmd := fun _ => Relay.code)
    (m := fun i => Relay.start (x i)) (n := fun i => Relay.finish (x i))
    (ticks := fun i => 10*(x i).length+2) (fun i => Relay.run (x i))
  have run := h.rename (Relay.port A) (fun _ => [])
  rw [Relay.arrange x Relay.start x (fun _ => []) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl),
    Relay.arrange x Relay.finish (fun _ => []) x (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)] at run
  have nilEq : (Sum.elim (fun _ : Fin (Fintype.card A) => ([] : Tape)) (fun _ : A => [])) =
      fun _ => [] := by funext k; cases k <;> rfl
  rw [nilEq] at run
  exact run

theorem relay_run (x : Mem A) (B : ℕ) (h : ∀ i, (x i).length ≤ B) :
    ∃ t ≤ (15*Fintype.card A + 1)*(B+1), (relay A).Run x x t := by
  refine ⟨_,?_,relay_exact x⟩
  have b := Bundle.cost_bound (fun i => 10*(x i).length+2) (fun _ => 15) (B+1)
    (by omega) (fun i => by have := h i; omega)
  simpa [Nat.mul_comm 15,Nat.add_comm 1] using b

end CoconutDecember.PEJ5NativeLayerTail.Link

namespace CoconutDecember.PEJ5NativeLayerTail.Project.Block

open I4 I10
open PEJ3CacheRoundCodes (RationalWord)
open PEJ5WindowMachineTime.PhysicalLayer (runHead)
open PEJ5WindowMachineTime.LayerOutputResidual (Fits)
open Link.Chip (spread)

variable {d : ℕ} {W : LayerWeights d} {b : LayerBiases W} {eps : ℚ}
variable {H Z : Type}

abbrev SolderKey (P : Block W b eps) (c : Link.Chip (Field d ⊕ H) Z) :=
  (Front.K W ⊕ P.T) ⊕ H ⊕ c.T ⊕ Z

private def projectSide (P : Block W b eps) (c : Link.Chip (Field d ⊕ H) Z) :
    Front.K W ⊕ P.T ↪ P.SolderKey c :=
  ⟨Sum.inl,fun _ _ e => Sum.inl.inj e⟩

private def chipSide (P : Block W b eps) (c : Link.Chip (Field d ⊕ H) Z) :
    (Field d ⊕ H) ⊕ c.T ⊕ Z ↪ P.SolderKey c :=
  ⟨fun
    | .inl (.inl i) => .inl (.inr (P.dst i))
    | .inl (.inr h) => .inr (.inl h)
    | .inr r => .inr (.inr r),
    by rintro ((i|h)|r) ((j|g)|s) <;> simp⟩

/-- The downstream command reads its moment fields at the very addresses
written by the projection command. The separate header is left alone
until this second command starts. -/
def solder (P : Block W b eps) (c : Link.Chip (Field d ⊕ H) Z) : Cmd (P.SolderKey c) :=
  .seq (P.code.rename (P.projectSide c)) (c.code.rename (P.chipSide c))

theorem solder_run [DecidableEq H] [DecidableEq Z] (P : Block W b eps)
    (c : Link.Chip (Field d ⊕ H) Z)
    {n B : ℕ} {t : RationalWord} {jobs : Front.Jobs W n} {out : Front.Outputs W}
    {hidden : Fin d → RationalWord} {hdr : Mem H} {result : Mem Z} {u : ℕ}
    (past tail : Tape) (runs : ∀ h, runHead (jobs h) t = some (out h))
    (hx : ∀ i, Fits (hidden i) B) (ho : ∀ h, Width.HeadFits (Front.got W out h) B)
    (linked : c.Run (Sum.elim (fun i =>
        Static.signed (Static.raw (values W b eps hidden (Front.got W out)) i)) hdr) result u) :
    ∃ steps, steps ≤ P.C*(B+1)^2 + u ∧
      Exec (P.solder c)
        (Sum.elim (Sum.elim (Front.entry W hidden past tail (Front.cursors W out)) (fun _ => []))
          (Sum.elim hdr (fun _ => [])))
        (Sum.elim (Sum.elim (cleared W past tail (Front.tails W out)) (fun _ => []))
          (Sum.elim (fun _ => []) (Sum.elim (fun _ => []) result))) steps := by
  obtain ⟨s,hs,first⟩ := P.run past tail runs hx ho
  let data (i : Field d) :=
    Static.signed (Static.raw (values W b eps hidden (Front.got W out)) i)
  let kept := cleared W past tail (Front.tails W out)
  let start : Mem (P.SolderKey c) :=
    Sum.elim (Sum.elim (Front.entry W hidden past tail (Front.cursors W out)) (fun _ => []))
      (Sum.elim hdr (fun _ => []))
  let middle : Mem (P.SolderKey c) :=
    Sum.elim (Sum.elim kept (overlay P.dst (fun _ => []) data)) (Sum.elim hdr (fun _ => []))
  let finish : Mem (P.SolderKey c) :=
    Sum.elim (Sum.elim kept (fun _ => []))
      (Sum.elim (fun _ => []) (Sum.elim (fun _ => []) result))
  have a : Exec (P.code.rename (P.projectSide c)) start middle s := by
    refine spread (P.projectSide c) start middle first (fun _ => rfl) (fun _ => rfl) ?_
    rintro (f|r) off
    · exact (off f rfl).elim
    · rfl
  unfold Link.Chip.Run at linked
  have z : Exec (c.code.rename (P.chipSide c)) middle finish u := by
    refine spread (P.chipSide c) middle finish linked ?_ ?_ ?_
    · rintro ((i|h)|r)
      · exact overlay_at P.dst (fun _ => []) data i
      · rfl
      · rfl
    · rintro ((i|h)|(k|w)) <;> rfl
    · rintro ((f|i)|(h|r)) off
      · rfl
      · exact overlay_away P.dst (fun _ => []) data
          (fun j e => off (.inl (.inl j)) (congrArg (fun a => Sum.inl (Sum.inr a)) e))
      · exact (off (.inl (.inr h)) rfl).elim
      · exact (off (.inr r) rfl).elim
  exact ⟨s+u,Nat.add_le_add_right hs u,.seq a z⟩

end CoconutDecember.PEJ5NativeLayerTail.Project.Block

namespace CoconutDecember.PEJ5NativeLayerTail.Link

variable {A B C D : Type}

theorem rename_off {K I : Type} (p : K ↪ I) (i : I) (off : ∀ k, p k ≠ i)
    (c : Cmd K) : Out.pushOnly i (c.rename p) := by
  induction c with
  | skip | push => trivial
  | pop k => exact off k
  | seq _ _ h g => exact ⟨h, g⟩
  | test k _ _ _ h g => exact ⟨off k, h, g⟩
  | loop k _ _ h => exact ⟨off k, h⟩

theorem terminal_chain [Fintype B] [DecidableEq B] (a : Chip A B) (b : Chip B C)
    (i : C) (h : Out.pushOnly (.inr (.inr i)) b.code) :
    Out.pushOnly (.inr (.inr i)) (a.chain b).code := by
  refine ⟨rename_off (Chip.front a b) (.inr (.inr i)) ?_ a.code,
    rename_pushOnly (Chip.back a b) (.inr (.inr i)) b.code h⟩
  rintro (_ | (_ | _)) e <;> cases e

theorem terminal_beside (a : Chip A B) (b : Chip C D)
    (i : B) (h : Out.pushOnly (.inr (.inr i)) a.code) :
    Out.pushOnly (.inr (.inr (.inl i))) (a.beside b).code := by
  refine ⟨rename_pushOnly (Chip.west a b) (.inr (.inr i)) a.code h,
    rename_off (Chip.east a b) (.inr (.inr (.inl i))) ?_ b.code⟩
  rintro (_ | (_ | _)) e <;> cases e

end CoconutDecember.PEJ5NativeLayerTail.Link

namespace CoconutDecember.PEJ5NativeLayerTail.Project.Block

open I4 I10

variable {d : ℕ} {W : LayerWeights d} {b : LayerBiases W} {eps : ℚ} {H Z : Type}

theorem solder_pushOnly (P : Block W b eps) (c : Link.Chip (Field d ⊕ H) Z)
    (i : Z) (h : Out.pushOnly (.inr (.inr i)) c.code) :
    Out.pushOnly (.inr (.inr (.inr i))) (P.solder c) := by
  refine ⟨Link.rename_off (projectSide P c) (.inr (.inr (.inr i))) ?_ P.code,
    Link.rename_pushOnly (chipSide P c) (.inr (.inr i)) c.code h⟩
  intro k e
  cases e

end CoconutDecember.PEJ5NativeLayerTail.Project.Block

namespace CoconutDecember.PEJ5NativeLayerTail.Link

open I4 I10
open PEJ5WindowMachineTime StoredFrames
open PEJ3CacheRoundCodes (RationalWord)
open PEJ3BitSubtract (value)
open PEJ3BirthValueTape (SignedWord)
open PEJ5FramedRowAndCache (fractionOf)
open LayerOutputResidual (Fits)
open LayerFrames (wordMoments)
open Width (Params rootWidth normWidth)

variable {A B C D : Type} [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D]
variable {a : Chip A B} {b : Chip B C} {p : Chip C D} {x : Mem A} {y : Mem B} {z : Mem C}
    {w : Mem D} {U V k l : ℕ}

/-- Cubic time in the *literal* word bound, on one fixed block. -/
def Within (a : Chip A B) (x : Mem A) (y : Mem B) (k U : ℕ) : Prop :=
  ∃ t ≤ k*(U+1)^3, a.Run x y t

theorem Within.quad (h : ∃ t ≤ k*(U+1)^2, a.Run x y t) : Within a x y k U := by
  obtain ⟨t,ht,r⟩ := h
  exact ⟨t,ht.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by decide))),r⟩

theorem Within.widen (h : Within a x y k U) (le : U ≤ V) : Within a x y k V := by
  obtain ⟨t,ht,r⟩ := h
  exact ⟨t,ht.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)),r⟩

theorem Within.thenRun [Fintype B] (h : Within a x y k U) (g : Within b y z l U) :
    Within (a.chain b) x z (k+l) U := by
  obtain ⟨s,hs,r⟩ := h
  obtain ⟨t,ht,q⟩ := g
  exact ⟨s+t,by rw [add_mul]; omega,r.thenRun q⟩

theorem Within.beside (h : Within a x y k U) (g : Within p z w l U) :
    Within (a.beside p) (Sum.elim x z) (Sum.elim y w) (k+l) U := by
  obtain ⟨s,hs,r⟩ := h
  obtain ⟨t,ht,q⟩ := g
  exact ⟨s+t,by rw [add_mul]; omega,r.beside q⟩

theorem relay_charge [Fintype A] (x : Mem A) (h : ∀ i, (x i).length ≤ U+2) :
    Within (relay A) x x (3*(15*Fintype.card A+1)) U := by
  obtain ⟨t,ht,r⟩ := relay_run x (U+2) h
  refine ⟨t,ht.trans ?_,r⟩
  rw [Nat.mul_comm 3, Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (by have : U+1 ≤ (U+1)^3 := Nat.le_self_pow (by decide) _; omega)

abbrev Header := Option Bool
abbrev Grid := Unit ⊕ Header
abbrev QPort (d : ℕ) := Option (Fin d)

def unary (s : ℕ) : Tape := List.replicate s (some true)

def header (s : ℕ) (t : RationalWord) : Mem Header
  | none => unary s
  | some b => Static.signed (Static.splitWord t b)

def gridHeader (g s : ℕ) (t : RationalWord) : Mem Grid :=
  Sum.elim (fun _ => unary g) (header s t)

def relayC (A : Type) [Fintype A] := 3*(15*Fintype.card A+1)

variable {d storage : ℕ} {eps : ℚ} {t : RationalWord}

theorem header_width (h : Params d storage eps t U) (i : Header) :
    (header storage t i).length ≤ U+2 := by
  have ⟨hn,hd⟩ := h.tolerance
  have hs := h.storage_le
  rcases i with _ | (_|_) <;> simp [header,unary,Static.signed,Static.splitWord,field] <;> omega

theorem header_paid (h : Params d storage eps t U) :
    Within (relay Header) (header storage t) (header storage t) (relayC Header) U :=
  relay_charge _ (header_width h)

theorem grid_paid {g : ℕ} (h : Params d storage eps t U) (hg : g ≤ U) :
    Within (relay Grid) (gridHeader g storage t) (gridHeader g storage t) (relayC Grid) U := by
  apply relay_charge
  rintro (_|i)
  · simp [gridHeader,unary]; omega
  · exact header_width h i

def moments (eps : ℚ) (xs : Fin d → RationalWord) : Project.Axis d → RationalWord :=
  Static.momentsOf eps id xs

def arguments (eps : ℚ) (t : RationalWord) (xs : Fin d → RationalWord) :
    Option (Fin d) → RationalWord
  | none => (Stage.seed eps t xs).inverse
  | some i => (wordMoments eps xs).centered[i.val].word

theorem scale_eq (eps : ℚ) (t : RationalWord) (xs : Fin d → RationalWord) :
    Static.scale (arguments eps t xs) = Stage.scaled eps t xs := rfl

theorem argument_width {xs : Fin d → RationalWord} (h : Params d storage eps t U)
    (hp : ∀ i, 0 < value (xs i).denominator) (hx : ∀ i, Fits (xs i) U)
    (i : Option (Fin d)) : Fits (arguments eps t xs i) (rootWidth d U) := by
  cases i with
  | none => exact (Stage.widths false h hp hx).1
  | some i =>
    have center := (LayerFrames.moments_scan_bound eps xs U hx h.epsilon h.invDim).2.1 i
    change Fits (wordMoments eps xs).centered[i.val].word _
    unfold rootWidth
    exact ⟨center.1.trans (by omega),center.2.trans (by omega)⟩

end CoconutDecember.PEJ5NativeLayerTail.Link

namespace CoconutDecember.PEJ5NativeLayerTail.Link

open I4 I10
open PEJ5WindowMachineTime
open LayerOutputResidual (Fits maxWidth)
open PEJ5WindowMachineTime.RationalRoot (grid)
open PEJ3CacheRoundCodes (RationalWord)
open PEJ3BitSubtract (value)
open Width (Params rootWidth normWidth)
open PEJ5FramedRowAndCache (emitHidden)
open PEJ5WindowMachineTime.StoredFrames (wire)

variable {d storage B : ℕ} {eps : ℚ} {t : RationalWord}

abbrev MomentInput (d : ℕ) := Project.Field d ⊕ Header
abbrev ScaleInput (d : ℕ) := (Option (Fin d) × Bool) ⊕ Grid
abbrev FloorInput (d : ℕ) := (Fin d × Bool) ⊕ Grid
abbrev FloorOutput (d : ℕ) := QPort d ⊕ Header

def request (storage : ℕ) (eps : ℚ) (t : RationalWord) (xs : Fin d → RationalWord) :
    Mem (MomentInput d) :=
  Sum.elim (Static.fields (moments eps xs)) (header storage t)

def answer (storage : ℕ) (last : Bool) (eps : ℚ) (t : RationalWord)
    (xs : Fin d → RationalWord) : Mem (FloorOutput d) :=
  let g := grid last d storage t
  Sum.elim (payload g (Return.quotients g (Stage.scaled eps t xs))) (header storage t)

/-- Outstanding native operation. No order, seed, endpoint or grid is
present at entry. The target includes the input centered coordinates,
the exact shared reciprocal, and the internally selected grid. -/
structure Root (d : ℕ) (eps : ℚ) (last : Bool) where
  block : Chip (MomentInput d) (ScaleInput d)
  C : ℕ
  run : ∀ {storage B : ℕ} {t : RationalWord} {xs : Fin d → RationalWord},
    0 < eps → 0 < value t.denominator → 0 < t.getValue →
    Params d storage eps t B → (∀ i, 0 < value (xs i).denominator) →
    (∀ i, Fits (xs i) B) →
    Within block (request storage eps t xs)
      (Sum.elim (Static.fields (arguments eps t xs))
        (gridHeader (grid last d storage t) storage t)) C B

/-- Outstanding native operation. Its ordinary inputs are signed
rational fields and a shared unary grid. Every header stack is returned. -/
structure Floor (d : ℕ) where
  block : Chip (FloorInput d) (FloorOutput d)
  C : ℕ
  run : ∀ {g storage B : ℕ} {t : RationalWord} {w : Fin d → RationalWord},
    g ≤ B → storage ≤ B → Fits t B → (∀ i, 0 < value (w i).denominator) →
    (∀ i, Fits (w i) B) →
    Within block (Sum.elim (Static.fields w) (gridHeader g storage t))
      (Sum.elim (payload g (Return.quotients g w)) (header storage t)) C B

theorem norm_grows (d B : ℕ) : rootWidth d B ≤ normWidth d B := by
  unfold normWidth
  omega

theorem final_paid (s : ℕ) (q : Fin d → PEJ3BirthValueTape.SignedWord)
    (hs : s ≤ B) (hq : ∀ i, (q i).2.length ≤ B) :
    Within (finalWriter d) (payload s q)
      (fun _ => wire (emitHidden (CanonicalVector.values s q)).input.right) (29*d+2) B := by
  exact ⟨_,(Return.duration_le s q B hs hq).trans
    (Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide) _)),writer_run s q⟩

end CoconutDecember.PEJ5NativeLayerTail.Link

namespace CoconutDecember.PEJ5NativeLayerTail.Link

open I4 I10 J4 J5 PEJ5WindowMachineTime
open LayerOutputResidual (Fits)
open LayerFrames (ffnWords_spec ffn_scan_bound)
open RationalRoot (grid)
open PEJ3CacheRoundCodes (RationalWord)
open PEJ3BirthValueTape (SignedWord)
open PEJ3BitSubtract (value)

variable {d : ℕ}

def second (W : LayerWeights d) (b : LayerBiases W) (eps : ℚ) (s : ℕ)
    (t : RationalWord) (xs : Fin d → RationalWord) :=
  Static.ffn W b (Stage.normalized s false eps t xs)

theorem quotient_payload (g : ℕ) (q : Fin d → SignedWord) : quotient g q = payload g q := by
  funext i
  cases i <;> rfl

variable {W : LayerWeights d} {b : LayerBiases W} {eps : ℚ}

set_option maxHeartbeats 1200000 in
/-- The first floor result is the entire numerical input to the FFN.
The original storage and tolerance fields pass alongside the arithmetic
unchanged, ready for the second normalization. -/
theorem advance (M : Middle.Block W b eps) {s B : ℕ} {t : RationalWord}
    {xs : Fin d → RationalWord} (p : Width.Params d s eps t B)
    (hw : Width.Weights W b B) (he : 0 < eps)
    (pt : 0 < value t.denominator) (ht : 0 < t.getValue)
    (hp : ∀ i, 0 < value (xs i).denominator) (hx : ∀ i, Fits (xs i) B) :
    let N := Width.normWidth d B
    let F := Width.ffnWidth d W.ffnDim N
    let ys := second W b eps s t xs
    Within ((middle M).beside (relay Header)) (answer s false eps t xs)
      (request s eps t ys) (M.C+relayC Header) N ∧
    (∀ i, 0 < value (ys i).denominator) ∧ (∀ i, Fits (ys i) F) ∧
    (fun i => (ys i).getValue) =
      ffnResidual W b (normalizeWithPlan (s,t.getValue) false eps (fun i => (xs i).getValue)) := by
  intro N F ys
  let g := grid false d s t
  let q := Return.quotients g (Stage.scaled eps t xs)
  obtain ⟨_,hg,_,normFit,hq⟩ := Stage.widths false p hp hx
  have ge : B ≤ N := Width.normWidth_ge d B
  have eq : Static.momentsOf eps (Static.ffn W b) (Repack.words g q) = moments eps ys := by
    funext i
    rcases i with i | (_|_) <;> rfl
  have arithmetic : Within (middle M) (payload g q) (Static.fields (moments eps ys)) M.C N := by
    rw [← quotient_payload,← eq]
    exact Within.quad (middle_run M g q N (hg.trans (norm_grows d B)) hq)
  obtain ⟨pd,actual⟩ := Stage.normalized_spec s false eps t xs he pt ht hp
  have spec := ffnWords_spec W b _ pd
  have weights := hw.mono ge
  have fit := (ffn_scan_bound W b _ N normFit weights.inMatrix weights.inBias
    weights.outMatrix weights.outBias).1
  refine ⟨arithmetic.beside ((header_paid p).widen ge),fun i => (spec i).1,?_,?_⟩
  · intro i
    exact ⟨(fit i).1.trans (le_max_right _ _),(fit i).2.trans (le_max_right _ _)⟩
  · rw [← actual]
    exact funext fun i => (spec i).2

end CoconutDecember.PEJ5NativeLayerTail.Link

namespace CoconutDecember.PEJ5NativeLayerTail.Link

open PEJ3CacheRoundCodes (RationalWord)
open PEJ5WindowMachineTime.LayerOutputResidual (Fits)

variable {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z]
variable {f : (X → RationalWord) → Z → RationalWord}

private def panelSrc (P : Static.Panel f) : X × Bool ↪ (X × Bool) ⊕ P.T :=
  ⟨Sum.inl,Sum.inl_injective⟩

private def panelDst (P : Static.Panel f) : Z × Bool ↪ (X × Bool) ⊕ P.T :=
  P.dst.trans ⟨Sum.inr,Sum.inr_injective⟩

private def panelKeep (P : Static.Panel f) : (X × Bool) ⊕ P.T → Bool :=
  Sum.elim (fun _ => false) (fun _ => true)

private noncomputable def panelCode (P : Static.Panel f) : Cmd ((X × Bool) ⊕ P.T) :=
  .seq P.code (Storage.wipe (panelKeep P))

noncomputable def panel (P : Static.Panel f) : Chip (X × Bool) (Z × Bool) :=
  route (panelCode P) (panelSrc P) (panelDst P) (by intro a b h; cases h)

def panelC (P : Static.Panel f) :=
  P.C + 3 * (1 + Fintype.card ((X × Bool) ⊕ P.T)*3)

omit [Fintype X] [Fintype Z] in
private theorem panel_in (P : Static.Panel f) (x : X → RationalWord) :
    overlay (panelSrc P) (fun _ => []) (Static.fields x) =
      Sum.elim (Static.fields x) (fun _ => []) := by
  funext k
  cases k with
  | inl a => exact overlay_at (panelSrc P) (fun _ => []) (Static.fields x) a
  | inr b => exact overlay_away (panelSrc P) (fun _ => []) (Static.fields x) (fun _ e => by cases e)

omit [Fintype X] in
private theorem panel_out (P : Static.Panel f) (y : Mem (Z × Bool)) :
    overlay (panelDst P) (fun _ => []) y =
      Sum.elim (fun _ => []) (overlay P.dst (fun _ => []) y) := by
  funext k
  cases k with
  | inl a => exact overlay_away (panelDst P) (fun _ => []) y (fun _ e => by cases e)
  | inr b =>
    by_cases e : ∃ j, P.dst j = b
    · obtain ⟨j,rfl⟩ := e
      exact (overlay_at (panelDst P) (fun _ => []) y j).trans
        (overlay_at P.dst (fun _ => []) y j).symm
    · have off : ∀ j, P.dst j ≠ b := fun j h => e ⟨j,h⟩
      exact (overlay_away (panelDst P) (fun _ => []) y
        (fun j h => off j (Sum.inr.inj h))).trans (overlay_away P.dst (fun _ => []) y off).symm

private theorem panelTime {s u B a b : ℕ} (hs : s ≤ a*(B+1)^2) (hu : u ≤ b*(B+2+1)) :
    s+u ≤ (a+3*b)*(B+1)^2 := by
  have r : B+2+1 ≤ 3*(B+1)^2 := by nlinarith
  rw [Nat.add_mul]
  exact Nat.add_le_add hs (hu.trans ((Nat.mul_le_mul_left _ r).trans
    (by rw [← Nat.mul_assoc,Nat.mul_comm b])))

theorem panel_run [DecidableEq Z] (P : Static.Panel f) (x : X → RationalWord) (B : ℕ)
    (hw : ∀ i, Fits (x i) B) :
    ∃ t ≤ panelC P * (B+1)^2, (panel P).Run (Static.fields x) (Static.fields (f x)) t := by
  obtain ⟨_,s,hs,first⟩ := P.run x B hw
  let y := overlay P.dst (fun _ => []) (Static.fields (f x))
  let m := Sum.elim (Static.fields x) y
  have bound : ∀ k, panelKeep P k = false → (m k).length ≤ B+2 := by
    rintro (⟨i,b⟩|j) e
    · have he : (Static.raw x (i,b)).2.length ≤ B := by
        cases b
        · exact (hw i).1
        · exact (hw i).2
      change (Static.signed (Static.raw x (i,b))).length ≤ _
      simp only [Static.signed,field,List.length_append,List.length_map,List.length_cons,List.length_nil]
      omega
    · cases e
  obtain ⟨u,hu,last⟩ := Storage.wipe_exec (panelKeep P) m (B+2) bound
  have done : (fun k => if panelKeep P k then m k else []) = Sum.elim (fun _ => []) y := by
    funext k
    cases k <;> rfl
  rw [done] at last
  refine ⟨s+u,panelTime hs hu,?_⟩
  unfold panel
  apply route_run
  rw [panel_in,panel_out]
  exact .seq first last

end CoconutDecember.PEJ5NativeLayerTail.Link

namespace CoconutDecember.PEJ5NativeLayerTail.Link

open I4 I10 PEJ5WindowMachineTime
open PEJ3CacheRoundCodes (RationalWord)
open PEJ3BitSubtract (value)
open PEJ5FramedRowAndCache (emitHidden)
open LayerOutputResidual (Fits)
open Width (Params rootWidth normWidth)
open RationalRoot (grid)
open StoredFrames (wire)

variable {d s B : ℕ} {eps : ℚ} {last : Bool}
    {xs : Fin d → RationalWord} {t : RationalWord}

abbrev ScalePanel (d : ℕ) := Static.Panel (Static.scale (d := d))

noncomputable def normalize (R : Root d eps last) (A : ScalePanel d) (F : Floor d) :
    Chip (MomentInput d) (FloorOutput d) :=
  (R.block.chain ((panel A).beside (relay Grid))).chain F.block

def normalC (R : Root d eps last) (A : ScalePanel d) (F : Floor d) :=
  R.C + (panelC A + relayC Grid) + F.C

/-- Only the two indicated variable-length operations need external
implementations. The affine scaling, register connections and header
transfer are included, and no precomputed reciprocal is assumed. -/
theorem normalize_run (R : Root d eps last) (A : ScalePanel d) (F : Floor d)
    (p : Params d s eps t B) (he : 0 < eps) (pt : 0 < value t.denominator)
    (ht : 0 < t.getValue) (hp : ∀ i, 0 < value (xs i).denominator) (hx : ∀ i, Fits (xs i) B) :
    Within (normalize R A F) (request s eps t xs) (answer s last eps t xs)
      (normalC R A F) (normWidth d B) := by
  obtain ⟨_,hg,hw,_,_⟩ := Stage.widths last p hp hx
  have le := norm_grows d B
  have first := (R.run he pt ht p hp hx).widen (Width.normWidth_ge d B)
  have mul := (Within.quad (panel_run A (arguments eps t xs) (rootWidth d B)
    (argument_width p hp hx))).widen le
  rw [scale_eq] at mul
  have u := p.mono (Width.normWidth_ge d B)
  have g := hg.trans le
  have mid := mul.beside (grid_paid u g)
  have width (i) : Fits (Stage.scaled eps t xs i) (normWidth d B) := by
    have f := hw i
    unfold normWidth
    exact ⟨f.1.trans (by omega),f.2.trans (by omega)⟩
  have floor := F.run g u.storage_le u.tolerance (Stage.scaled_positive eps t xs hp) width
  exact (first.thenRun mid).thenRun floor

abbrev Result := Unit ⊕ Header
def target (s : ℕ) (t : RationalWord) (x : Fin d → ℚ) : Mem Result :=
  Sum.elim (fun _ => wire (emitHidden x).input.right) (header s t)

noncomputable def finish (d : ℕ) := (finalWriter d).beside (relay Header)

theorem finish_run (last : Bool) (p : Params d s eps t B) (he : 0 < eps)
    (pt : 0 < value t.denominator) (ht : 0 < t.getValue)
    (hp : ∀ i, 0 < value (xs i).denominator) (hx : ∀ i, Fits (xs i) B) :
    Within (finish d) (answer s last eps t xs)
      (target s t (normalizeWithPlan (s,t.getValue) last eps (fun i => (xs i).getValue)))
      (29*d+2+relayC Header) (normWidth d B) := by
  obtain ⟨_,hg,_,_,hq⟩ := Stage.widths last p hp hx
  have w := final_paid (grid last d s t) (Return.quotients _ (Stage.scaled eps t xs))
    (hg.trans (norm_grows d B)) hq
  rw [Stage.quotients_spec s last eps t xs he pt ht hp] at w
  exact w.beside (header_paid (p.mono (Width.normWidth_ge d B)))

end CoconutDecember.PEJ5NativeLayerTail.Link

namespace CoconutDecember.PEJ5NativeLayerTail.Link

open I4 I10 J4 J5 PEJ5WindowMachineTime
open PEJ3CacheRoundCodes (RationalWord)
open PEJ3BitSubtract (value)
open LayerOutputResidual (Fits)
open Width (Params Weights rootWidth normWidth ffnWidth tailWidth)

variable {d : ℕ} {W : LayerWeights d} {b : LayerBiases W} {eps : ℚ} {last : Bool}

/-- The two passes share the same scaling and floor implementations.
Only the choice of grid in the second pass can depend on last. -/
structure Layer (W : LayerWeights d) (b : LayerBiases W) (eps : ℚ) (last : Bool) where
  projection : Project.Block W b eps
  mid : Middle.Block W b eps
  scale : ScalePanel d
  first : Root d eps false
  second : Root d eps last
  divider : Floor d

theorem layer_of_operations (W : LayerWeights d) (b : LayerBiases W) (eps : ℚ) (last : Bool)
    (root : ∀ flag, Nonempty (Root d eps flag)) (floor : Nonempty (Floor d)) :
    Nonempty (Layer W b eps last) := by
  obtain ⟨P⟩ := Project.block_nonempty W b eps
  obtain ⟨M⟩ := Middle.run W b eps
  obtain ⟨A⟩ := Static.scale_panel d
  obtain ⟨R⟩ := root false
  obtain ⟨S⟩ := root last
  obtain ⟨F⟩ := floor
  exact ⟨⟨P,M,A,R,S,F⟩⟩

namespace Layer

variable (L : Layer W b eps last)

noncomputable def body : Chip (MomentInput d) Result :=
  (((normalize L.first L.scale L.divider).chain
    ((middle L.mid).beside (relay Header))).chain
    (normalize L.second L.scale L.divider)).chain (finish d)

def bodyC := normalC L.first L.scale L.divider + (L.mid.C+relayC Header) +
  normalC L.second L.scale L.divider + (29*d+2+relayC Header)

abbrev Key := L.projection.SolderKey L.body

noncomputable def program : Cmd L.Key := L.projection.solder L.body

def output : L.Key := .inr (.inr (.inr (.inl ())))

/-- The control has no read or pop at this destination, even while the
earlier normalization and the FFN are running. -/
theorem single_write : Out.pushOnly L.output L.program := by
  exact L.projection.solder_pushOnly L.body (.inl ())
    (terminal_chain _ (finish d) (.inl ())
      (terminal_beside (finalWriter d) (relay Header) () (writer_pushOnly d)))

theorem body_run {s B : ℕ} {t : RationalWord} {xs : Fin d → RationalWord}
    (p : Params d s eps t B) (hw : Weights W b B) (he : 0 < eps)
    (pt : 0 < value t.denominator) (ht : 0 < t.getValue)
    (hp : ∀ i, 0 < value (xs i).denominator) (hx : ∀ i, Fits (xs i) B) :
    Within L.body (request s eps t xs)
      (target s t (rationalLayerTail W b eps (s,t.getValue) last (fun i => (xs i).getValue)))
      L.bodyC (tailWidth d W.ffnDim B) := by
  let N := normWidth d B
  let U := ffnWidth d W.ffnDim N
  have le : N ≤ U := le_max_left _ _
  have bN : B ≤ N := Width.normWidth_ge d B
  have big : N ≤ normWidth d U := le.trans (Width.normWidth_ge d U)
  obtain ⟨mid,positive,width,values⟩ := advance L.mid p hw he pt ht hp hx
  have p' := p.mono (bN.trans le)
  have first := normalize_run L.first L.scale L.divider p he pt ht hp hx
  have secondRun := normalize_run L.second L.scale L.divider p' he pt ht positive width
  have endRun := finish_run last p' he pt ht positive width
  rw [values] at endRun
  exact (((first.widen big).thenRun (mid.widen big)).thenRun secondRun).thenRun endRun

end Layer

end CoconutDecember.PEJ5NativeLayerTail.Link

namespace CoconutDecember.PEJ5NativeLayerTail.Link.Layer

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1500000

open I4 I10 J4 J5 PEJ5WindowMachineTime
open PEJ3CacheRoundCodes (RationalWord)
open PEJ3BitSubtract (value)
open LayerOutputResidual (Fits coordinate coordinate_spec residual write)
open PEJ5FramedRowAndCache (fractionOf HiddenAt emitHidden)
open Width (Params Weights woWidth wholeWidth)
open GeometricClock (bits localWork)
open PhysicalLayer (runHead)
open StoredFrames (wire)
variable {d n : ℕ} {W : LayerWeights d} {b : LayerBiases W} {eps : ℚ} {last : Bool}
    (L : Layer W b eps last)

def result (W : LayerWeights d) (b : LayerBiases W) (eps : ℚ) (last : Bool)
    (s : ℕ) (t : RationalWord) (hidden : Fin d → RationalWord) (out : Front.Outputs W) :=
  rationalLayerTail W b eps (s,t.getValue) last (residual W b hidden (Front.got W out))

def start (s : ℕ) (t : RationalWord) (hidden : Fin d → RationalWord) (out : Front.Outputs W)
    (past suffix : Tape) : Mem L.Key :=
  Sum.elim (Sum.elim (Front.entry W hidden past suffix (Front.cursors W out)) (fun _ => []))
    (Sum.elim (header s t) (fun _ => []))

def stop (s : ℕ) (t : RationalWord) (x : Fin d → ℚ) (out : Front.Outputs W)
    (past suffix : Tape) : Mem L.Key :=
  Sum.elim (Sum.elim (Project.cleared W past suffix (Front.tails W out)) (fun _ => []))
    (Sum.elim (fun _ => []) (Sum.elim (fun _ => []) (target s t x)))

theorem stop_output (s : ℕ) (t : RationalWord) (x : Fin d → ℚ) (out : Front.Outputs W)
    (past suffix : Tape) :
    L.stop s t x out past suffix L.output = wire (emitHidden x).input.right := rfl

theorem stop_private (s : ℕ) (t : RationalWord) (x : Fin d → ℚ) (out : Front.Outputs W)
    (past suffix : Tape) :
    (∀ k, L.stop s t x out past suffix (.inl (.inr k)) = []) ∧
    (∀ k, L.stop s t x out past suffix (.inr (.inl k)) = []) ∧
    (∀ k, L.stop s t x out past suffix (.inr (.inr (.inl k))) = []) ∧
    (∀ k, L.stop s t x out past suffix (.inr (.inr (.inr (.inr k)))) = header s t k) ∧
    (∀ k, L.stop s t x out past suffix (.inl (.inl (Front.slots W k))) = []) :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
    Project.cleared_slots W past suffix (Front.tails W out)⟩

def factor (H : ℕ) := (L.projection.C+L.bodyC)*(wholeWidth W H+1)^3

private theorem dominates (W : LayerWeights d) (B : ℕ) : B ≤ wholeWidth W B := by
  have a := Width.woWidth_ge W B
  have n := Width.normWidth_ge d (woWidth W B)
  have f : Width.normWidth d (woWidth W B) ≤
      Width.ffnWidth d W.ffnDim (Width.normWidth d (woWidth W B)) := le_max_left _ _
  exact ((a.trans n).trans f).trans (Width.normWidth_ge _ _)

private theorem charge_all {C D B M N u : ℕ} (a : N ≤ C*(B+1)^2+u) (b : u ≤ D*(M+1)^3)
    (le : B ≤ M) : N ≤ (C+D)*(M+1)^3 := by
  have h : (B+1)^2 ≤ (M+1)^3 := (Nat.pow_le_pow_left (by omega : B+1 ≤ M+1) 2).trans
    (Nat.pow_le_pow_right (by omega) (by decide))
  rw [Nat.add_mul]
  exact a.trans (Nat.add_le_add (Nat.mul_le_mul_left _ h) b)

/-- One finite command, chosen before the input length, with no
externally supplied intermediate data. The hypotheses on L concern
the two uniform native operations Root and Floor. -/
theorem exec {B H J Q s : ℕ} {t : RationalWord}
    {jobs : Front.Jobs W n} {out : Front.Outputs W} {hidden : Fin d → RationalWord}
    (past suffix : Tape) (runs : ∀ h, runHead (jobs h) t = some (out h))
    (he : 0 < eps) (pt : 0 < value t.denominator) (ht : 0 < t.getValue)
    (hp : ∀ i, 0 < value (hidden i).denominator)
    (p : Params d s eps t B) (w : Weights W b B)
    (hx : ∀ i, Fits (hidden i) B) (hr : ∀ h, Width.HeadFits (Front.got W out h) B)
    (ho : ∀ i j, Fits (fractionOf (W.WO i j)) B) (hb : ∀ i, Fits (fractionOf (b.bO i)) B)
    (hj : 0 < J) (le : B ≤ H*bits J Q) :
    let x := result W b eps last s t hidden out
    ∃ ticks ≤ L.factor H * localWork J Q,
      Exec L.program (L.start s t hidden out past suffix) (L.stop s t x out past suffix) ticks := by
  let got := Front.got W out
  let xs := fun i => (coordinate W b hidden got i).word
  have pos : ∀ i, 0 < value (xs i).denominator :=
    fun i => (coordinate_spec W b hidden hp got i).1
  have xsval : (fun i => (xs i).getValue) = residual W b hidden got :=
    funext (fun i => (coordinate_spec W b hidden hp got i).2)
  have fit : ∀ i, Fits (xs i) (woWidth W B) :=
    fun i => (Width.coordinate_width (W := W) (b := b) hx hr ho hb i).1
  have step := Width.woWidth_ge W B
  obtain ⟨u,hu,run⟩ := L.body_run (p.mono step) (w.mono step) he pt ht pos fit
  rw [xsval] at run
  have meq : moments eps xs = Project.values W b eps hidden got := by
    funext i
    rcases i with i | (_|_) <;> rfl
  unfold request at run
  rw [meq] at run
  obtain ⟨v,hv,all⟩ :=
    L.projection.solder_run L.body past suffix runs hx hr run
  refine ⟨v,?_,all⟩
  exact (charge_all hv hu (dominates W B)).trans (Width.wholeWidth_localWork W _ hj le)

end CoconutDecember.PEJ5NativeLayerTail.Link.Layer

namespace CoconutDecember.PEJ5NativeLayerTail.Link.Layer

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 2200000

open I4 I10 J4 J5 PEJ5WindowMachineTime
open PEJ3CacheRoundCodes (RationalWord)
open PEJ3BitSubtract (value)
open LayerOutputResidual (Fits write)
open PEJ5FramedRowAndCache (fractionOf HiddenAt emitHidden)
open Width (Params Weights wholeWidth)
open GeometricClock (bits localWork)
open PhysicalLayer (runHead)
open StoredFrames (wire)
open EntryMachine Schedule145 MachineCost

variable {d D n : ℕ} {net : Fin D → LayerWeights d} {W : LayerWeights d}
    {b : LayerBiases W} {eps : ℚ} {last : Bool}
    {I K R Y C : Type} [Fintype I] [Fintype K] [DecidableEq I] [DecidableEq K]
    [Fintype R] [Fintype Y] [Fintype C]

/-- One installation, one set of physical head receipts, one shared
storage/tolerance header. The returned right stack matches the canonical
row byte for byte. Its width stops just before the first endRows. -/
theorem installed_runs (L : Layer W b eps last)
    (cfg : Recognizer net) (entry : R) (resume : Option (Fin D) → Y)
    (init : Driver.CellStore C) (test : Driver.CellStore C → Bool)
    (pos : R → Driver.Code (Bank.Aux net I K) (Driver.Loop (Plan.Stage D (R ⊕ Y))) (Driver.CellStore C))
    (layer : Y → Driver.Code (Bank.Aux net I K) (Driver.Loop (Plan.Stage D (R ⊕ Y))) (Driver.CellStore C))
    (ports : L.Key ↪ K) (tags : Fin L.program.span ↪ Y)
    (ret : Driver.Addr (Driver.Loop (Plan.Stage D (R ⊕ Y))))
    (installed : ∀ j, layer (tags j) = Native.instructions ports L.program tags ret j)
    (other : Mem (Ports (Bank.Aux net I K))) (saved : Driver.CellStore C)
    {s B H J Q : ℕ} {t : RationalWord} {jobs : Front.Jobs W n} {out : Front.Outputs W}
    {hidden : Fin d → RationalWord} (past suffix : Tape)
    (runs : ∀ h, runHead (jobs h) t = some (out h))
    (he : 0 < eps) (pt : 0 < value t.denominator) (ht : 0 < t.getValue)
    (hp : ∀ i, 0 < value (hidden i).denominator)
    (p : Params d s eps t B) (w : Weights W b B)
    (hx : ∀ i, Fits (hidden i) B) (hr : ∀ h, Width.HeadFits (Front.got W out h) B)
    (ho : ∀ i j, Fits (fractionOf (W.WO i j)) B) (hb : ∀ i, Fits (fractionOf (b.bO i)) B)
    (hj : 0 < J) (le : B ≤ H*bits J Q) :
    let x := result W b eps last s t hidden out
    let port := Native.ports (net := net) (I := I) ports
    let final := overlay port other (L.stop s t x out past suffix)
    ∃ ticks ≤ L.factor H * localWork J Q,
      Runs (Driver.machine cfg (Plan.layout cfg (Bank.assemble entry resume init test pos layer))).step
        (Cmd.atPC (A := Bank.Aux net I K) port other saved
          (Bank.layer (D := D) (R := R) (tags ⟨0,L.program.span_pos⟩))
          (L.start s t hidden out past suffix))
        (Cmd.atPC (A := Bank.Aux net I K) port other saved ret (L.stop s t x out past suffix))
        ticks ∧
      Out.pushOnly L.output L.program ∧
      final (port L.output) = wire (emitHidden x).input.right ∧
      (∀ k, (∀ i, port i ≠ k) → final k = other k) ∧
      (∀ h : FixedWindow.HeadIndex net,
        final (.inr (Bank.cache h)) = other (.inr (Bank.cache h))) ∧
      Return.frameWidth x ≤ d*(2*wholeWidth W H+4)*bits J Q ∧
      HiddenAt (emitHidden x).input x ∧
      ∃ framed, RationalRoot.runTail W b eps s t last
          (write W b hidden (Front.got W out)).tape.input = some framed ∧
        HiddenAt framed.lastNorm.tape.input x := by
  obtain ⟨ticks,time,run⟩ := L.exec past suffix runs he pt ht hp p w hx hr ho hb hj le
  obtain ⟨_,_,framed,eq,_,_,width,stored,_⟩ :=
    Width.write_runTail_width last he pt ht p w hp hx hr ho hb
  intro x port final
  exact ⟨ticks,time,
    Native.installed_runs cfg entry resume init test pos layer ports L.program tags ret installed
      other saved run,
    L.single_write,
    (overlay_at port other (L.stop s t x out past suffix) L.output).trans
      (L.stop_output s t x out past suffix),
    fun _ off => overlay_away _ _ _ off,Native.cache_preserved ports other _,
    Width.whole_frameWidth_bits W width le,PEJ5FramedRowAndCache.emitHidden_rep _,
    framed,eq,stored⟩

end CoconutDecember.PEJ5NativeLayerTail.Link.Layer

namespace CoconutDecember.PEJ5NativeLayerTail.Link.Layer

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 2200000

open I4 I10 J3 J4 J5 PEJ5WindowMachineTime
open PEJ3CacheRoundCodes (RationalWord)
open PEJ3BitSubtract (value)
open LayerOutputResidual (Fits write)
open PEJ5FramedRowAndCache (fractionOf HiddenAt emitHidden)
open Width (Params Weights wholeWidth)
open GeometricClock (bits localWork)
open PhysicalLayer (runHead sources resources)
open PEJ3FramedHeadBitTime.Output (consumeFromEnd)
open StoredFrames (wire)
open EntryMachine Schedule145 MachineCost

variable {d D n : ℕ} {net : Fin D → LayerWeights d} {W : LayerWeights d}
    {b : LayerBiases W} {eps : ℚ} {last : Bool}
    {I K R Y C : Type} [Fintype I] [Fintype K] [DecidableEq I] [DecidableEq K]
    [Fintype R] [Fintype Y] [Fintype C]

/-- The physical J.5 input theorem. Neither successful head answers nor
the intermediate arithmetic values have to be supplied by the caller.
The variable width tests are on the actual inputs of this layer. -/
theorem physical_runs (L : Layer W b eps last)
    (cfg : Recognizer net) (entry : R) (resume : Option (Fin D) → Y)
    (init : Driver.CellStore C) (test : Driver.CellStore C → Bool)
    (pos : R → Driver.Code (Bank.Aux net I K) (Driver.Loop (Plan.Stage D (R ⊕ Y))) (Driver.CellStore C))
    (layer : Y → Driver.Code (Bank.Aux net I K) (Driver.Loop (Plan.Stage D (R ⊕ Y))) (Driver.CellStore C))
    (ports : L.Key ↪ K) (tags : Fin L.program.span ↪ Y)
    (ret : Driver.Addr (Driver.Loop (Plan.Stage D (R ⊕ Y))))
    (installed : ∀ j, layer (tags j) = Native.instructions ports L.program tags ret j)
    (other : Mem (Ports (Bank.Aux net I K))) (saved : Driver.CellStore C)
    (he : 0 < eps) (s : ℕ) (t : RationalWord) (pt : 0 < value t.denominator)
    (ht : 0 < t.getValue) (hidden : Fin d → RationalWord)
    (hp : ∀ i, 0 < value (hidden i).denominator) (past suffix : Tape)
    (jobs : Front.Jobs W n)
    (old : (h : Fin W.headCount) → Fin n → KV (W.heads h).qkDim (W.valueDims h))
    (fresh : (h : Fin W.headCount) → KV (W.heads h).qkDim (W.valueDims h))
    (birth : Fin n → ℕ)
    (src : ∀ h, sources (jobs h) s t (old h) (fresh h) birth)
    (space : ∀ h, resources (jobs h) t) :
    let ref := fun h => certifiedHeadStep s t.getValue (jobs h).range.getValue
      (jobs h).input.query (old h) (fresh h)
    let x := rationalLayerTail W b eps (s,t.getValue) last
      ((fun i => (hidden i).getValue) +
        rationalAffine W.WO b.bO (concatHeads W.valueDims (fun h => (ref h).2)))
    ∃ (out : Front.Outputs W) (framed : LayerFrames.Tail),
      (∀ h, runHead (jobs h) t = some (out h) ∧
        (out h).tail.lanes.schedule.state.cache = (jobs h).input.cacheFront ∧
        consumeFromEnd (W.valueDims h) (Front.cursors W out h) = some (Front.got W out h) ∧
        ((jobs h).input.stored,(Front.got W out h).readout) = ref h) ∧
      RationalRoot.runTail W b eps s t last (write W b hidden (Front.got W out)).tape.input =
        some framed ∧ HiddenAt framed.lastNorm.tape.input x ∧
      ∀ {B H J Q : ℕ}, Params d s eps t B → Weights W b B →
        (∀ i, Fits (hidden i) B) → (∀ h, Width.HeadFits (Front.got W out h) B) →
        (∀ i j, Fits (fractionOf (W.WO i j)) B) → (∀ i, Fits (fractionOf (b.bO i)) B) →
        0 < J → B ≤ H*bits J Q →
        let port := Native.ports (net := net) (I := I) ports
        let final := overlay port other (L.stop s t x out past suffix)
        ∃ ticks ≤ L.factor H * localWork J Q,
          Runs (Driver.machine cfg (Plan.layout cfg (Bank.assemble entry resume init test pos layer))).step
            (Cmd.atPC (A := Bank.Aux net I K) port other saved
              (Bank.layer (D := D) (R := R) (tags ⟨0,L.program.span_pos⟩))
              (L.start s t hidden out past suffix))
            (Cmd.atPC (A := Bank.Aux net I K) port other saved ret (L.stop s t x out past suffix))
            ticks ∧
          Out.pushOnly L.output L.program ∧
          final (port L.output) = wire (emitHidden x).input.right ∧
          (∀ k, (∀ i, port i ≠ k) → final k = other k) ∧
          (∀ h : FixedWindow.HeadIndex net,
            final (.inr (Bank.cache h)) = other (.inr (Bank.cache h))) ∧
          Return.frameWidth x ≤ d*(2*wholeWidth W H+4)*bits J Q ∧
          HiddenAt (emitHidden x).input x := by
  intro ref x
  obtain ⟨out,framed,heads,hf,hh⟩ :=
    PhysicalLayer.tail W b eps he s t pt ht last hidden hp jobs old fresh birth src space
  refine ⟨out,framed,heads,hf,hh,?_⟩
  intro B H J Q p w hx hr ho hb hj le
  have eq : result W b eps last s t hidden out = x := by
    have read : (fun h => (Front.got W out h).readout) = (fun h => (ref h).2) :=
      funext fun h => congrArg Prod.snd (heads h).2.2.2
    unfold result LayerOutputResidual.residual
    rw [read]
  obtain ⟨ticks,cost,run,once,frame,off,cache,width,rep,_⟩ :=
    L.installed_runs cfg entry resume init test pos layer ports tags ret installed other saved
      past suffix (jobs := jobs) (out := out) (fun h => (heads h).1) he pt ht hp p w hx hr ho hb hj le
  rw [← eq]
  exact ⟨ticks,cost,run,once,frame,off,cache,width,rep⟩

end CoconutDecember.PEJ5NativeLayerTail.Link.Layer

namespace CoconutDecember.PEJ5NativeLayerTail.Link

open PEJ5WindowMachineTime.StoredFrames (signedBody)
open PEJ5WindowMachineTime.LayerOutputResidual (Fits)
open PEJ3CacheRoundCodes (RationalWord roundData)
open PEJ3BitSubtract (value)

inductive RoundPin
  | num
  | den
  | grid
  | out
  deriving DecidableEq

instance : Fintype RoundPin := ⟨{.num,.den,.grid,.out},by intro i; cases i <;> simp⟩

def roundInput (T : Type) (g : ℕ) (w : RationalWord) : Mem (RoundPin ⊕ T)
  | .inl .num => Static.signed w.numerator
  | .inl .den => Static.signed (false,w.denominator)
  | .inl .grid => unary g
  | _ => []

def roundOutput (T : Type) (g : ℕ) (w : RationalWord) : Mem (RoundPin ⊕ T)
  | .inl .out => (signedBody (roundData (List.replicate g ()) w).1).map some
  | k => roundInput T g w k

/-- The scalar routine restores the two delimited fields and the common
unary grid. Its sole new output is the unframed signed floor quotient. -/
structure RoundOne where
  T : Type
  [ft : Fintype T]
  [de : DecidableEq T]
  C : ℕ
  code : Cmd (RoundPin ⊕ T)
  run : ∀ {g B : ℕ} {w : RationalWord},
    0 < value w.denominator → Fits w B → g ≤ B →
    ∃ ticks ≤ C*(B+1)^3, Exec code (roundInput T g w) (roundOutput T g w) ticks

attribute [instance] RoundOne.ft RoundOne.de

namespace RoundOne

open Chip (spread)

variable {d : ℕ}

abbrev Work (a : RoundOne) := a.T ⊕ (relay Grid).T
abbrev Bank (a : RoundOne) (d : ℕ) := FloorInput d ⊕ Work a ⊕ FloorOutput d

/-- All coordinates share one grid stack and one private arithmetic bank. -/
def pins (a : RoundOne) (i : Fin d) : RoundPin ⊕ a.T ↪ Bank a d :=
  ⟨fun
    | .inl .num => .inl (.inl (i,false))
    | .inl .den => .inl (.inl (i,true))
    | .inl .grid => .inl (.inr (.inl ()))
    | .inl .out => .inr (.inr (.inl (some i)))
    | .inr t => .inr (.inl (.inl t)),
   by
     rintro (x|x) (y|y)
     · cases x <;> cases y <;> simp
     · cases x <;> simp
     · cases y <;> simp
     · simp⟩

def fieldsPort (a : RoundOne) (d : ℕ) : Fin d × Bool ↪ Bank a d :=
  ⟨fun i => .inl (.inl i), by intro i j e; simpa using e⟩

def gridPort (a : RoundOne) (d : ℕ) : Grid ⊕ (relay Grid).T ⊕ Grid ↪ Bank a d :=
  ⟨fun
    | .inl i => .inl (.inr i)
    | .inr (.inl t) => .inr (.inl (.inr t))
    | .inr (.inr (.inl _)) => .inr (.inr (.inl none))
    | .inr (.inr (.inr h)) => .inr (.inr (.inr h)),
   by rintro (i|(k|(u|h))) (j|(l|(v|r))) <;> simp⟩

def unroll (a : RoundOne) : List (Fin d) → Cmd (Bank a d)
  | [] => .skip
  | i :: is => .seq (a.unroll is) (a.code.rename (a.pins i))

noncomputable def block (a : RoundOne) (d : ℕ) : Chip (FloorInput d) (FloorOutput d) where
  T := a.Work
  code := .seq (a.unroll (List.finRange d))
    (.seq ((Storage.wipe (fun _ => false)).rename (a.fieldsPort d))
      ((relay Grid).code.rename (a.gridPort d)))

private def stage (a : RoundOne) (x : Mem (Fin d × Bool)) (h : Mem Grid)
    (y : Mem (Fin d)) : Mem (Bank a d)
  | .inl (.inl j) => x j
  | .inl (.inr k) => h k
  | .inr (.inr (.inl (some i))) => y i
  | _ => []

private def result (g : ℕ) (w : Fin d → RationalWord) (i : Fin d) : Tape :=
  (signedBody (Return.quotients g w i)).map some

private def partialResult (g : ℕ) (w : Fin d → RationalWord)
    (is : List (Fin d)) (i : Fin d) : Tape :=
  if i ∈ is then result g w i else []

private theorem vector (a : RoundOne) {g B : ℕ} (storage : ℕ) (t : RationalWord)
    (w : Fin d → RationalWord) (hg : g ≤ B)
    (pd : ∀ i, 0 < value (w i).denominator) (hw : ∀ i, Fits (w i) B) :
    let h := gridHeader g storage t
    ∃ ticks ≤ (1+d*a.C)*(B+1)^3,
      Exec (a.unroll (List.finRange d))
        (Sum.elim (Sum.elim (Static.fields w) h) (fun _ => []))
        (a.stage (Static.fields w) h (result g w)) ticks := by
  intro h
  let start : Mem (Bank a d) := Sum.elim (Sum.elim (Static.fields w) h) (fun _ => [])
  let state := fun is => a.stage (Static.fields w) h (partialResult g w is)
  have loop (is : List (Fin d)) (nd : is.Nodup) :
      ∃ ticks ≤ (1+is.length*a.C)*(B+1)^3, Exec (a.unroll is) start (state is) ticks := by
    induction is with
    | nil =>
      have eq : state [] = start := by
        funext k
        rcases k with (x|y) | (t|((_ | i)|j)) <;> rfl
      rw [eq]
      refine ⟨1,?_,.skip _⟩
      exact Nat.one_le_iff_ne_zero.mpr (by positivity)
    | cons i is ih =>
      obtain ⟨fresh,rest⟩ := List.nodup_cons.mp nd
      obtain ⟨s,hs,prev⟩ := ih rest
      obtain ⟨u,hu,next⟩ := a.run (pd i) (hw i) hg
      have step : Exec (a.code.rename (a.pins i)) (state is) (state (i::is)) u := by
        refine spread (a.pins i) _ _ next ?_ ?_ ?_
        · rintro (k|k)
          · cases k with
            | out => exact if_neg fresh
            | _ => rfl
          · rfl
        · rintro (k|k)
          · cases k with
            | out => exact if_pos (List.mem_cons_self ..)
            | _ => rfl
          · rfl
        · rintro ((x|z)|(r|((_ | j)|k))) off
          · rfl
          · rfl
          · rfl
          · rfl
          · have ne : j ≠ i := by rintro rfl; exact off (.inl .out) rfl
            simp [state,stage,partialResult,ne]
          · rfl
      refine ⟨s+u,?_,.seq prev step⟩
      rw [List.length_cons,Nat.succ_mul is.length,← add_assoc,Nat.add_mul]
      exact Nat.add_le_add hs hu
  have final : partialResult g w (List.finRange d) = result g w := by
    funext i; simp [partialResult]
  obtain ⟨ticks,cost,run⟩ := loop _ (List.nodup_finRange d)
  rw [List.length_finRange] at cost
  unfold state at run
  rw [final] at run
  exact ⟨ticks,cost,run⟩

def eraseC (d : ℕ) := 3*(1+Fintype.card (Fin d × Bool)*3)

private theorem erase (a : RoundOne) {B : ℕ} (w : Fin d → RationalWord) (h : Mem Grid)
    (y : Mem (Fin d)) (hw : ∀ i, Fits (w i) B) :
    ∃ ticks ≤ eraseC d * (B+1)^3,
      Exec ((Storage.wipe (fun _ => false)).rename (a.fieldsPort d))
        (a.stage (Static.fields w) h y) (a.stage (fun _ => []) h y) ticks := by
  have bound (i : Fin d × Bool) : (Static.fields w i).length ≤ B+2 := by
    have len : (Static.raw w i).2.length ≤ B := by
      rcases i with ⟨i,_|_⟩
      · exact (hw i).1
      · exact (hw i).2
    simp only [Static.fields,Static.signed,field,List.length_append,List.length_map,
      List.length_cons,List.length_nil]
    omega
  obtain ⟨u,cost,run⟩ := Storage.wipe_exec (fun _ => false) (Static.fields w) (B+2)
    (fun i _ => bound i)
  refine ⟨u,cost.trans ?_,spread (a.fieldsPort d) _ _ run (fun _ => rfl) (fun _ => rfl) ?_⟩
  · rw [eraseC,Nat.mul_comm 3,Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (by have : B+1 ≤ (B+1)^3 := Nat.le_self_pow (by decide) _; omega)
  · rintro ((i|k)|(j|((_ | r)|z))) off
    · exact (off i rfl).elim
    all_goals rfl

private theorem restore (a : RoundOne) {g storage B : ℕ} {t : RationalWord}
    (w : Fin d → RationalWord) (hg : g ≤ B) (hs : storage ≤ B) (ht : Fits t B) :
    ∃ ticks ≤ relayC Grid * (B+1)^3,
      Exec ((relay Grid).code.rename (a.gridPort d))
        (a.stage (fun _ => []) (gridHeader g storage t) (result g w))
        (Sum.elim (fun _ => []) (Sum.elim (fun _ => [])
          (Sum.elim (payload g (Return.quotients g w)) (header storage t)))) ticks := by
  have bound (k : Grid) : (gridHeader g storage t k).length ≤ B+2 := by
    obtain ⟨hn,hd⟩ := ht
    rcases k with _ | (_|(_|_)) <;>
      simp [gridHeader,header,unary,Static.signed,Static.splitWord,field] <;> omega
  obtain ⟨u,cost,run⟩ := relay_charge (gridHeader g storage t) bound
  unfold Chip.Run at run
  refine ⟨u,cost,spread (a.gridPort d) _ _ run ?_ ?_ ?_⟩
  · rintro (i|(k|(r|z))) <;> rfl
  · rintro (i|(k|(r|z))) <;> rfl
  · rintro ((i|j)|(k|((_ | r)|z))) off
    · rfl
    · exact (off (.inl j) rfl).elim
    · rfl
    · exact (off (.inr (.inr (.inl ()))) rfl).elim
    · rfl
    · exact (off (.inr (.inr (.inr z))) rfl).elim

def constant (a : RoundOne) (d : ℕ) := 1+d*a.C + (eraseC d + relayC Grid)

/-- The scalar cost is charged once per lane. Both the field erasure
and the transport of the original header use their own measured runs. -/
theorem block_run (a : RoundOne) {g storage B : ℕ} {t : RationalWord}
    {w : Fin d → RationalWord} (hg : g ≤ B) (hs : storage ≤ B) (ht : Fits t B)
    (pd : ∀ i, 0 < value (w i).denominator) (hw : ∀ i, Fits (w i) B) :
    Within (a.block d) (Sum.elim (Static.fields w) (gridHeader g storage t))
      (Sum.elim (payload g (Return.quotients g w)) (header storage t)) (a.constant d) B := by
  obtain ⟨s,cs,first⟩ := a.vector storage t w hg pd hw
  obtain ⟨u,cu,second⟩ := a.erase w (gridHeader g storage t) (result g w) hw
  obtain ⟨v,cv,third⟩ := a.restore w hg hs ht
  refine ⟨s+(u+v),?_,Exec.seq first (.seq second third)⟩
  rw [constant,Nat.add_mul,Nat.add_mul (eraseC d)]
  exact Nat.add_le_add cs (Nat.add_le_add cu cv)

noncomputable def toFloor (a : RoundOne) (d : ℕ) : Floor d where
  block := a.block d
  C := a.constant d
  run := a.block_run

theorem floor (a : RoundOne) (d : ℕ) : Nonempty (Floor d) := ⟨a.toFloor d⟩

end RoundOne
end CoconutDecember.PEJ5NativeLayerTail.Link

namespace CoconutDecember.PEJ5NativeLayerTail.Link

open PEJ5WindowMachineTime
open LayerOutputResidual (Fits)
open PEJ3CacheRoundCodes (RationalWord)
open PEJ3BitSubtract (value)

/-- The first two banks hold the four caller words and storage. The
first index picks epsilon, bound, or radicand. The second index picks
the signed numerator or the denominator with a positive sign field.
The header contains storage and both tolerance fields. -/
abbrev RootPins (T : Type) := ((Option Bool × Bool) ⊕ Header) ⊕ (Bool ⊕ Unit) ⊕ T

def pair (r : RationalWord) (bit : Bool) : Tape := Static.signed (Static.splitWord r bit)

def rootBanks (T : Type) (e : Mem Bool) (b t a : RationalWord) (s : ℕ)
    (out : Mem (Bool ⊕ Unit)) : Mem (RootPins T)
  | .inl (.inl (none,j)) => e j
  | .inl (.inl (some false,j)) => pair b j
  | .inl (.inl (some true,j)) => pair a j
  | .inl (.inr h) => header s t h
  | .inr (.inl r) => out r
  | .inr (.inr _) => []

def rootEntry (T : Type) (e b t a : RationalWord) (s : ℕ) : Mem (RootPins T) :=
  rootBanks T (pair e) b t a s (fun _ => [])

def rootExit (T : Type) (d : ℕ) (last : Bool) (e b t a : RationalWord) (s : ℕ) :
    Mem (RootPins T) :=
  rootBanks T (pair e) b t a s
    (Sum.elim (pair (RationalRoot.setup e b t a).inverse)
      (fun _ => unary (RationalRoot.grid last d s t)))

/-- Interface to the shared worker. It receives no precomputed level,
search interval, stopping count, inverse, or grid. Private ports are
empty at both endpoints. All four source words are preserved. -/
structure RootOp (d : ℕ) (last : Bool) where
  T : Type
  [ft : Fintype T]
  [de : DecidableEq T]
  code : Cmd (RootPins T)
  C : ℕ
  run : ∀ {e b t a : RationalWord} {s B : ℕ},
    0 < value e.denominator → 0 < value b.denominator → 0 < value t.denominator →
    0 < value a.denominator → 0 < e.getValue → 0 < t.getValue → 0 ≤ a.getValue →
    Fits e B → Fits b B → Fits t B → Fits a B → s ≤ B → (PEJ3WeightEncode.encode d).length ≤ B →
    ∃ ticks ≤ C*(B+1)^3, Exec code (rootEntry T e b t a s) (rootExit T d last e b t a s) ticks

attribute [instance] RootOp.ft RootOp.de

namespace RootWire

variable {K A B : Type}

theorem place {I : Type} (p : K ↪ I) (x : Mem K) (m : Mem I)
    (on : ∀ k, m (p k) = x k) (off : ∀ i, (∀ k, p k ≠ i) → m i = []) :
    overlay p (fun _ => []) x = m := by
  funext i
  by_cases h : ∃ k, p k = i
  · obtain ⟨k,rfl⟩ := h
    exact (overlay_at _ _ _ k).trans (on k).symm
  · have a : ∀ k, p k ≠ i := fun k e => h ⟨k,e⟩
    exact (overlay_away p (fun _ => []) x a).trans (off i a).symm

variable [Fintype B]

abbrev Collected (K B : Type) [Fintype B] := K ⊕ (relay B).T ⊕ B

private def base (K B : Type) [Fintype B] : K ↪ Collected K B := ⟨Sum.inl,Sum.inl_injective⟩

private def endPort (K B : Type) [Fintype B] : B ↪ Collected K B :=
  ⟨fun j => .inr (.inr j), by intro i j e; simpa using e⟩

private def gather (dst : B ↪ K) : (B ⊕ (relay B).T ⊕ B) ↪ Collected K B :=
  ⟨fun
    | .inl b => .inl (dst b)
    | .inr z => .inr z,
    by rintro (b | z) (b' | z') <;> simp⟩

private theorem apart (src : A ↪ K) (B : Type) [Fintype B] (a : A) (b : B) :
    (src.trans (base K B)) a ≠ endPort K B b := by intro e; cases e

variable [Fintype K] [DecidableEq K] [Fintype A]

/-- Some live input ports are also output ports. Relay the selected
output stacks after the command to leave the entire source bank empty. -/
noncomputable def collect [DecidableEq B] (cmd : Cmd K) (src : A ↪ K) (dst : B ↪ K) : Chip A B :=
  route (.seq (cmd.rename (base K B)) ((relay B).code.rename (gather dst)))
    (src.trans (base K B)) (endPort K B) (apart src B)

theorem collect_run [DecidableEq A] [DecidableEq B] (cmd : Cmd K) (src : A ↪ K) (dst : B ↪ K)
    (x : Mem A) (y : Mem B) (C W : ℕ)
    (run : ∃ t ≤ C*(W+1)^3, Exec cmd (overlay src (fun _ => []) x) (overlay dst (fun _ => []) y) t)
    (hy : ∀ k, (y k).length ≤ W+2) :
    Within (collect cmd src dst) x y (C+relayC B) W := by
  obtain ⟨t, ht, h⟩ := run
  obtain ⟨u, hu, g⟩ := relay_charge y hy
  have hu' : u ≤ relayC B * (W+1)^3 := hu
  refine ⟨t+u, by rw [Nat.add_mul]; exact Nat.add_le_add ht hu', ?_⟩
  unfold collect
  apply route_run
  let start : Mem (Collected K B) := Sum.elim (overlay src (fun _ => []) x) (fun _ => [])
  let mid : Mem (Collected K B) := Sum.elim (overlay dst (fun _ => []) y) (fun _ => [])
  let stop : Mem (Collected K B) := Sum.elim (fun _ => []) (Sum.elim (fun _ => []) y)
  have entry : overlay (src.trans (base K B)) (fun _ => []) x = start := by
    refine place _ _ _ (fun k => overlay_at src (fun _ => []) x k) ?_
    rintro (k|z) off
    · exact overlay_away src (fun _ => []) x (fun a e => off a (congrArg Sum.inl e))
    · rfl
  have exit : overlay (endPort K B) (fun _ => []) y = stop := by
    refine place _ _ _ (fun _ => rfl) ?_
    rintro (k|(_|b)) off
    · rfl
    · rfl
    · exact (off b rfl).elim
  rw [entry, exit]
  unfold Chip.Run at g
  refine .seq (Chip.spread (base K B) start mid h (fun _ => rfl) (fun _ => rfl) ?_)
    (Chip.spread (gather dst) mid stop g ?_ ?_ ?_)
  · rintro (k|_) off
    · exact (off k rfl).elim
    · rfl
  · rintro (b|_)
    · exact overlay_at dst (fun _ => []) y b
    · rfl
  · rintro (_|(_|_)) <;> rfl
  · rintro (k|z) off
    · exact overlay_away dst (fun _ => []) y (fun b e => off (.inl b) (congrArg Sum.inl e))
    · exact (off (.inr z) rfl).elim

end RootWire

end CoconutDecember.PEJ5NativeLayerTail.Link

namespace CoconutDecember.PEJ5NativeLayerTail.Link.RootWire

open Function (update)
open PEJ5WindowMachineTime
open PEJ3CacheRoundCodes (RationalWord)
open PEJ3BitSubtract (value)
open PEJ5FramedRowAndCache (fractionOf fractionOf_positive fractionOf_value)
open LayerFrames (wordMoments wordMoments_spec moments_scan_bound momentsWidth)
open LayerOutputResidual (Fits)
open RationalRoot (grid)
open Width (Params rootWidth)

set_option synthInstance.maxSize 512

variable {d storage B : ℕ} {last : Bool} {eps : ℚ} {t : RationalWord}
variable {T : Type}

private def epsPin (j : Bool) : RootPins T := .inl (.inl (none,j))

private def load (T : Type) (e : RationalWord) : Cmd (RootPins T) :=
  .seq (Active.literal (epsPin false) (pair e false))
    (Active.literal (epsPin true) (pair e true))

private def raw (T : Type) (b t a : RationalWord) (s : ℕ) : Mem (RootPins T) :=
  rootBanks T (fun _ => []) b t a s (fun _ => [])

private def keep : RootPins T → Bool
  | .inl (.inl _) => false
  | _ => true

private def cleared (T : Type) (d : ℕ) (last : Bool) (e b t a : RationalWord) (s : ℕ) :
    Mem (RootPins T) :=
  fun k => if keep k then rootExit T d last e b t a s k else []

theorem pair_length {r : RationalWord} (hr : Fits r B) (j : Bool) : (pair r j).length ≤ B+2 := by
  have ⟨hn,hd⟩ := hr
  cases j <;> simp [pair,Static.splitWord,Static.signed,field] <;> omega

private theorem load_exec [DecidableEq T] (e b t a : RationalWord) (s : ℕ) :
    Exec (load T e) (raw T b t a s) (rootEntry T e b t a s)
      (((pair e false).length+1) + ((pair e true).length+1)) := by
  let m := raw T b t a s
  let n := update m (epsPin false) (pair e false)
  have f := Active.literal_exec (epsPin false) (pair e false) m
  have g := Active.literal_exec (epsPin true) (pair e true) n
  have e₀ : m (epsPin false) = [] := rfl
  have e₁ : n (epsPin true) = [] := by
    simp [n, m, epsPin, raw, rootBanks]
  rw [e₀, List.append_nil] at f
  rw [e₁, List.append_nil] at g
  have done : update n (epsPin true) (pair e true) = rootEntry T e b t a s := by
    funext i
    rcases i with (⟨_ | (_|_), (_|_)⟩ | h) | (j | k) <;>
      simp [n,m,epsPin,raw,rootEntry,rootBanks]
  rw [done] at g
  exact .seq f g

private theorem wipe_width (T : Type) (d s : ℕ) (last : Bool) {e b t a : RationalWord}
    (fe : Fits e B) (fb : Fits b B) (fa : Fits a B) :
    ∀ k, keep k = false → (rootExit T d last e b t a s k).length ≤ B+2 := by
  rintro ((⟨_ | (_|_), j⟩ | h) | (r | k)) hk
  · exact pair_length fe j
  · exact pair_length fb j
  · exact pair_length fa j
  all_goals contradiction

private noncomputable def worker (op : RootOp d last) (e : RationalWord) : Cmd (RootPins op.T) :=
  .seq (load op.T e) (.seq op.code (Storage.wipe keep))

private def workerCost (op : RootOp d last) : ℕ :=
  6 + (op.C + (1 + Fintype.card (RootPins op.T)*3)*3)

private theorem worker_run (op : RootOp d last) {e b t a : RationalWord} {s : ℕ}
    (pe : 0 < value e.denominator) (pb : 0 < value b.denominator)
    (pt : 0 < value t.denominator) (pa : 0 < value a.denominator)
    (he : 0 < e.getValue) (ht : 0 < t.getValue) (ha : 0 ≤ a.getValue)
    (fe : Fits e B) (fb : Fits b B) (ft : Fits t B) (fa : Fits a B)
    (hs : s ≤ B) (hd : (PEJ3WeightEncode.encode d).length ≤ B) :
    ∃ ticks ≤ workerCost op * (B+1)^3, Exec (worker op e)
      (raw op.T b t a s) (cleared op.T d last e b t a s) ticks := by
  obtain ⟨u,hu,run⟩ := op.run pe pb pt pa he ht ha fe fb ft fa hs hd
  obtain ⟨v,hv,wipe⟩ := Storage.wipe_exec keep (rootExit op.T d last e b t a s) (B+2)
    (wipe_width op.T d s last fe fb fa)
  refine ⟨_, ?_, .seq (load_exec e b t a s) (.seq run wipe)⟩
  have le : B+1 ≤ (B+1)^3 := Nat.le_self_pow (by decide) _
  have n := pair_length fe false
  have l := pair_length fe true
  unfold workerCost
  rw [Nat.add_mul, Nat.add_mul, Nat.mul_assoc (1 + Fintype.card (RootPins op.T)*3)]
  exact Nat.add_le_add (by omega) (Nat.add_le_add hu (hv.trans (Nat.mul_le_mul_left _ (by omega))))

/-- The centered fields occupy a bank disjoint from the shared worker. -/
private abbrev Bank (d : ℕ) (T : Type) := RootPins T ⊕ (Fin d × Bool)

private def src (d : ℕ) (T : Type) : MomentInput d ↪ Bank d T :=
  ⟨fun
    | .inl (.inl i,j) => .inr (i,j)
    | .inl (.inr f,j) => .inl (.inl (.inl (some f,j)))
    | .inr h => .inl (.inl (.inr h)),
    by rintro (⟨i|f,j⟩|h) (⟨u|v,k⟩|a) <;> simp⟩

private def dst (d : ℕ) (T : Type) : ScaleInput d ↪ Bank d T :=
  ⟨fun
    | .inl (none,j) => .inl (.inr (.inl (.inl j)))
    | .inl (some i,j) => .inr (i,j)
    | .inr (.inl u) => .inl (.inr (.inl (.inr u)))
    | .inr (.inr h) => .inl (.inl (.inr h)),
    by rintro (⟨_|i,j⟩|(u|h)) (⟨_|v,k⟩|(l|a)) <;> simp⟩

private def centered (eps : ℚ) (xs : Fin d → RationalWord) : Mem (Fin d × Bool) :=
  Static.fields (fun i : Fin d => (wordMoments eps xs).centered[i.val].word)

private def supplied (T : Type) (storage : ℕ) (eps : ℚ) (t : RationalWord)
    (xs : Fin d → RationalWord) : Mem (Bank d T) :=
  let m := wordMoments eps xs
  Sum.elim (raw T m.bound.word t m.radicand.word storage) (centered eps xs)

private def released (T : Type) (storage : ℕ) (last : Bool) (eps : ℚ) (t : RationalWord)
    (xs : Fin d → RationalWord) : Mem (Bank d T) :=
  let m := wordMoments eps xs
  Sum.elim (cleared T d last (fractionOf eps) m.bound.word t m.radicand.word storage)
    (centered eps xs)

private def result (storage : ℕ) (last : Bool) (eps : ℚ) (t : RationalWord)
    (xs : Fin d → RationalWord) : Mem (ScaleInput d) :=
  Sum.elim (Static.fields (arguments eps t xs)) (gridHeader (grid last d storage t) storage t)

private theorem src_eq (T : Type) (storage : ℕ) (eps : ℚ) (t : RationalWord)
    (xs : Fin d → RationalWord) :
    overlay (src d T) (fun _ => []) (request storage eps t xs) = supplied T storage eps t xs := by
  apply place
  · rintro (⟨i|(_|_),j⟩|h) <;> rfl
  · rintro (((⟨_|f,j⟩|h)|(r|k))|⟨i,j⟩) off
    · rfl
    · exact (off (.inl (.inr f,j)) rfl).elim
    · exact (off (.inr h) rfl).elim
    · rfl
    · rfl
    · exact (off (.inl (.inl i,j)) rfl).elim

private theorem dst_eq (T : Type) (storage : ℕ) (last : Bool) (eps : ℚ)
    (t : RationalWord) (xs : Fin d → RationalWord) :
    overlay (dst d T) (fun _ => []) (result storage last eps t xs) =
      released T storage last eps t xs := by
  apply place
  · rintro (⟨_|i,j⟩|(u|h)) <;> rfl
  · rintro (((p|h)|((j|u)|k))|⟨i,j⟩) off
    · rfl
    · exact (off (.inr (.inr h)) rfl).elim
    · exact (off (.inl (none,j)) rfl).elim
    · exact (off (.inr (.inl u)) rfl).elim
    · rfl
    · exact (off (.inl (some i,j)) rfl).elim

private def side (d : ℕ) (T : Type) : RootPins T ↪ Bank d T :=
  ⟨Sum.inl, Sum.inl_injective⟩

private noncomputable def block (op : RootOp d last) (eps : ℚ) :
    Chip (MomentInput d) (ScaleInput d) :=
  collect ((worker op (fractionOf eps)).rename (side d op.T)) (src d op.T) (dst d op.T)

private def cost (op : RootOp d last) : ℕ :=
  (workerCost op + relayC (ScaleInput d)) * (rootWidth d 1 + 1)^3

private theorem grow {r : RationalWord} {U V : ℕ} (h : Fits r U) (l : U ≤ V) :
    Fits r V := ⟨h.1.trans l,h.2.trans l⟩

set_option maxHeartbeats 1500000 in
private theorem compiled (op : RootOp d last) {xs : Fin d → RationalWord}
    (he : 0 < eps) (pt : 0 < value t.denominator) (ht : 0 < t.getValue)
    (p : Params d storage eps t B) (hw : ∀ i, 0 < value (xs i).denominator)
    (fw : ∀ i, Fits (xs i) B) :
    Within (block op eps) (request storage eps t xs) (result storage last eps t xs) (cost op) B := by
  let M := rootWidth d B
  have le : B ≤ M := by unfold M rootWidth; omega
  have lm : momentsWidth d B 4 ≤ M := by unfold M rootWidth; omega
  let m := wordMoments eps xs
  obtain ⟨_,_,pb,pa⟩ := wordMoments_spec eps xs hw
  obtain ⟨_,_,fb,fa,_⟩ := moments_scan_bound eps xs B fw p.epsilon p.invDim
  have pos : 0 ≤ m.radicand.word.getValue := by
    rw [pa.2]
    unfold J4.radicand
    exact add_nonneg (div_nonneg (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
      (Nat.cast_nonneg _)) he.le
  obtain ⟨n,hn,run⟩ := worker_run op (fractionOf_positive eps) pb.1 pt pa.1
    (by rwa [fractionOf_value]) ht pos (grow p.epsilon le) (grow fb lm)
    (grow p.tolerance le) (grow fa lm) (p.storage_le.trans le) (p.dimension.trans le)
  have hwired : Exec ((worker op (fractionOf eps)).rename (side d op.T))
      (overlay (src d op.T) (fun _ => []) (request storage eps t xs))
      (overlay (dst d op.T) (fun _ => []) (result storage last eps t xs)) n := by
    rw [src_eq, dst_eq]
    refine Chip.spread _ _ _ run (fun _ => rfl) (fun _ => rfl) ?_
    rintro (k|j) off
    · exact (off k rfl).elim
    · rfl
  have hy (k : ScaleInput d) : (result storage last eps t xs k).length ≤ M+2 := by
    rcases k with ⟨i,j⟩ | (u|h)
    · exact pair_length (argument_width p hw fw i) j
    · have hg : grid last d storage t ≤ M := (Stage.widths last p hw fw).2.1
      change (unary (grid last d storage t)).length ≤ _
      rw [unary, List.length_replicate]
      omega
    · exact (header_width p h).trans (by omega)
  obtain ⟨ticks,charge,done⟩ := collect_run ((worker op (fractionOf eps)).rename (side d op.T))
    (src d op.T) (dst d op.T) (request storage eps t xs) (result storage last eps t xs)
    (workerCost op) M ⟨n,hn,hwired⟩ hy
  refine ⟨ticks, charge.trans ?_, done⟩
  have l : M ≤ rootWidth d 1 * (B+1) :=
    Width.rootWidth_scale d (by omega) (by omega)
  have u : M+1 ≤ (rootWidth d 1 + 1)*(B+1) := by rw [Nat.add_mul, Nat.one_mul]; omega
  unfold cost
  rw [Nat.mul_assoc, ← Nat.mul_pow]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left u _)

end CoconutDecember.PEJ5NativeLayerTail.Link.RootWire

namespace CoconutDecember.PEJ5NativeLayerTail.Link

/-- Install one shared four-word worker on the exact moment fields of
the caller. Only epsilon is compiled into the surrounding command. -/
noncomputable def RootOp.lift {d : ℕ} {last : Bool} (op : RootOp d last) (eps : ℚ) :
    Root d eps last where
  block := RootWire.block op eps
  C := RootWire.cost op
  run := RootWire.compiled op

end CoconutDecember.PEJ5NativeLayerTail.Link

namespace CoconutDecember.PEJ5NativeLayerTail.Link

open I4 I10

/-- The single layer program is selected once for the parameters and
the final-layer flag. Its two external code requirements are scalar
operations with empty private banks, never input-dependent witnesses. -/
theorem layer_of_native_exec {d : ℕ} (W : LayerWeights d) (b : LayerBiases W)
    (eps : ℚ) (last : Bool) (first : RootOp d false) (second : RootOp d last)
    (round : RoundOne) : Nonempty (Layer W b eps last) := by
  obtain ⟨P⟩ := Project.block_nonempty W b eps
  obtain ⟨M⟩ := Middle.run W b eps
  obtain ⟨A⟩ := Static.scale_panel d
  exact ⟨⟨P,M,A,first.lift eps,second.lift eps,round.toFloor d⟩⟩

end CoconutDecember.PEJ5NativeLayerTail.Link

namespace CoconutDecember.PEJ5NativeLayerTail.Front

open I4 I10 PEJ5WindowMachineTime
open PEJ3CacheRoundCodes (RationalWord)
open PEJ3ScoreTape (Cursor)
open PhysicalLayer (runHead)
open LayerOutputResidual (Fits)

variable {d : ℕ}

/-- What the projection actually needs from a returned head. The
certificate is a proof about the *fixed* parser, with no free clock. -/
structure Receipt (W : LayerWeights d) where
  atEnd : Fin W.headCount → Cursor
  data : Received W
  parsed : ∀ h, Exec (Head.cmd (W.valueDims h))
    (Head.entry _ (atEnd h)) (Head.exit (data h) (atEnd h).right) (Head.time (data h))

def physical {W : LayerWeights d} {n : ℕ} {t : RationalWord} {jobs : Jobs W n}
    {out : Outputs W} (runs : ∀ h, runHead (jobs h) t = some (out h)) : Receipt W :=
  ⟨cursors W out,got W out,fun h => Head.run_exact (runs h)⟩

def Receipt.rest {W : LayerWeights d} (p : Receipt W) : Tails W := fun h => (p.atEnd h).right

theorem Receipt.run {W : LayerWeights d} (p : Receipt W) (hidden : Fin d → RationalWord)
    (past tail : Tape) :
    Exec (cmd W) (entry W hidden past tail p.atEnd)
      (exit W hidden p.data past tail p.rest) (time W hidden p.data) := by
  refine Bundle.independent (cmd := block W) (m := before W hidden past tail p.atEnd)
    (n := after W hidden p.data past tail p.rest) (ticks := ticks W hidden p.data) ?_
  rintro (_|h)
  · exact Scatter.ingest_exec hidden past tail
  · exact p.parsed h

end CoconutDecember.PEJ5NativeLayerTail.Front

namespace CoconutDecember.PEJ5NativeLayerTail.Project

open I4 I10 PEJ5WindowMachineTime
open PEJ3CacheRoundCodes (RationalWord)
open LayerOutputResidual (Fits)

variable {d : ℕ} {W : LayerWeights d} {b : LayerBiases W} {eps : ℚ}

def Block.Accepts (P : Block W b eps) : Prop :=
  ∀ {B : ℕ} (p : Front.Receipt W) {hidden : Fin d → RationalWord} (past tail : Tape),
    (∀ i, Fits (hidden i) B) → (∀ h, Width.HeadFits (p.data h) B) →
    ∃ steps, steps ≤ P.C*(B+1)^2 ∧
      Exec P.code (Sum.elim (Front.entry W hidden past tail p.atEnd) (fun _ => []))
        (Sum.elim (cleared W past tail p.rest)
          (overlay P.dst (fun _ => []) (Static.fields (values W b eps hidden p.data)))) steps

/-- The projection can be chosen once to accept both the original
physical returns and the shorter, depadded equivalent frames. -/
theorem accepting (W : LayerWeights d) (b : LayerBiases W) (eps : ℚ) :
    ∃ P : Block W b eps, P.Accepts := by
  obtain ⟨T,ft,dst,c,build⟩ := ((Static.projection_program W b).momentsOf_program eps).vectorize
  let _ : DecidableEq T := Classical.typeDecidableEq T
  let src (i : Static.Axis W × Bool) : Front.K W ⊕ T := .inl (Front.slots W i)
  obtain ⟨code,exec⟩ := build (Front.K W ⊕ T) src (right (Front.K W) T) (by intro i k h; cases h)
  let cmd := Cmd.seq (.seq ((Front.cmd W).rename (left (Front.K W) T)) code) (clearCmd W T)
  let C := Front.K₀ W + 4*c + 4*clearCoeff W
  have generic {B : ℕ} (p : Front.Receipt W) {hidden : Fin d → RationalWord} (past tail : Tape)
      (hx : ∀ i, Fits (hidden i) B) (ho : ∀ h, Width.HeadFits (p.data h) B) :
      ∃ steps, steps ≤ C*(B+1)^2 ∧
        Exec cmd (Sum.elim (Front.entry W hidden past tail p.atEnd) (fun _ => []))
          (Sum.elim (cleared W past tail p.rest)
            (overlay dst (fun _ => []) (Static.fields (values W b eps hidden p.data)))) steps := by
    have first := (p.run hidden past tail).rename (left (Front.K W) T) (fun _ => [])
    rw [place_left,place_left] at first
    let x := Static.raw (Front.values W hidden p.data)
    let m := Front.exit W hidden p.data past tail p.rest
    obtain ⟨_,u,bound,second⟩ := exec x (Sum.elim m (fun _ => [])) (B+1)
      (Front.slots_width W hx ho) (Front.exit_slots W hidden p.data past tail p.rest)
      (fun _ => rfl)
    rw [place_right] at second
    simp only [x,Static.unpack_raw,values_eq] at second
    obtain ⟨v,cost,last⟩ := clear_exec W past tail p.rest
      (overlay dst (fun _ => []) (Static.fields (values W b eps hidden p.data))) hx ho
    exact ⟨_,clear_charge (charge (Front.time_le W hx ho) bound) cost,.seq (.seq first second) last⟩
  refine ⟨⟨T,ft,inferInstance,dst,C,cmd,?_⟩,@generic⟩
  intro n B t jobs out hidden past tail runs hx ho
  exact generic (Front.physical runs) past tail hx ho

end CoconutDecember.PEJ5NativeLayerTail.Project

namespace CoconutDecember.PEJ5NativeLayerTail.Project.Block

open I4 I10
open PEJ3CacheRoundCodes (RationalWord)
open PEJ5WindowMachineTime.PhysicalLayer (runHead)
open PEJ5WindowMachineTime.LayerOutputResidual (Fits)
open Link.Chip (spread)

variable {d : ℕ} {W : LayerWeights d} {b : LayerBiases W} {eps : ℚ}
variable {H Z : Type}

theorem solder_accepted [DecidableEq H] [DecidableEq Z] (P : Block W b eps)
    (c : Link.Chip (Field d ⊕ H) Z)
    (ok : P.Accepts) {B : ℕ} (recpt : Front.Receipt W)
    {hidden : Fin d → RationalWord} {hdr : Mem H} {result : Mem Z} {u : ℕ}
    (past tail : Tape)
    (hx : ∀ i, Fits (hidden i) B) (ho : ∀ h, Width.HeadFits (recpt.data h) B)
    (linked : c.Run (Sum.elim (fun i =>
        Static.signed (Static.raw (values W b eps hidden recpt.data) i)) hdr) result u) :
    ∃ steps, steps ≤ P.C*(B+1)^2 + u ∧
      Exec (P.solder c)
        (Sum.elim (Sum.elim (Front.entry W hidden past tail recpt.atEnd) (fun _ => []))
          (Sum.elim hdr (fun _ => [])))
        (Sum.elim (Sum.elim (cleared W past tail recpt.rest) (fun _ => []))
          (Sum.elim (fun _ => []) (Sum.elim (fun _ => []) result))) steps := by
  obtain ⟨s,hs,first⟩ := ok recpt past tail hx ho
  let data (i : Field d) :=
    Static.signed (Static.raw (values W b eps hidden recpt.data) i)
  let kept := cleared W past tail recpt.rest
  let start : Mem (P.SolderKey c) :=
    Sum.elim (Sum.elim (Front.entry W hidden past tail recpt.atEnd) (fun _ => []))
      (Sum.elim hdr (fun _ => []))
  let middle : Mem (P.SolderKey c) :=
    Sum.elim (Sum.elim kept (overlay P.dst (fun _ => []) data)) (Sum.elim hdr (fun _ => []))
  let finish : Mem (P.SolderKey c) :=
    Sum.elim (Sum.elim kept (fun _ => []))
      (Sum.elim (fun _ => []) (Sum.elim (fun _ => []) result))
  have a : Exec (P.code.rename (projectSide P c)) start middle s := by
    refine spread (projectSide P c) start middle first (fun _ => rfl) (fun _ => rfl) ?_
    rintro (f|r) off
    · exact (off f rfl).elim
    · rfl
  unfold Link.Chip.Run at linked
  have z : Exec (c.code.rename (chipSide P c)) middle finish u := by
    refine spread (chipSide P c) middle finish linked ?_ ?_ ?_
    · rintro ((i|h)|r)
      · exact overlay_at P.dst (fun _ => []) data i
      · rfl
      · rfl
    · rintro ((i|h)|(k|w)) <;> rfl
    · rintro ((f|i)|(h|r)) off
      · rfl
      · exact overlay_away P.dst (fun _ => []) data
          (fun j e => off (.inl (.inl j)) (congrArg (fun a => Sum.inl (Sum.inr a)) e))
      · exact (off (.inl (.inr h)) rfl).elim
      · exact (off (.inr r) rfl).elim
  exact ⟨s+u,Nat.add_le_add_right hs u,.seq a z⟩

end CoconutDecember.PEJ5NativeLayerTail.Project.Block

namespace CoconutDecember.PEJ5NativeLayerTail.Link

open I4 I10

theorem layer_accepting {d : ℕ} (W : LayerWeights d) (b : LayerBiases W)
    (eps : ℚ) (last : Bool) (first : RootOp d false) (second : RootOp d last)
    (round : RoundOne) : ∃ L : Layer W b eps last, L.projection.Accepts := by
  obtain ⟨P,ok⟩ := Project.accepting W b eps
  obtain ⟨M⟩ := Middle.run W b eps
  obtain ⟨A⟩ := Static.scale_panel d
  exact ⟨⟨P,M,A,first.lift eps,second.lift eps,round.toFloor d⟩,ok⟩

end CoconutDecember.PEJ5NativeLayerTail.Link

namespace CoconutDecember.PEJ5NativeLayerTail.Link.Layer

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1500000

open I4 I10 J4 J5 PEJ5WindowMachineTime
open PEJ3CacheRoundCodes (RationalWord)
open PEJ3BitSubtract (value)
open LayerOutputResidual (Fits coordinate coordinate_spec residual write)
open PEJ5FramedRowAndCache (fractionOf HiddenAt emitHidden)
open Width (Params Weights woWidth wholeWidth)
open GeometricClock (bits localWork)
open PhysicalLayer (runHead)
open StoredFrames (wire)

variable {d : ℕ} {W : LayerWeights d} {b : LayerBiases W} {eps : ℚ} {last : Bool}
    (L : Layer W b eps last)

def fromInput (s : ℕ) (t : RationalWord) (hidden : Fin d → RationalWord) (cursors : Fin W.headCount → PEJ3ScoreTape.Cursor)
    (past suffix : Tape) : Mem L.Key :=
  Sum.elim (Sum.elim (Front.entry W hidden past suffix cursors) (fun _ => []))
    (Sum.elim (header s t) (fun _ => []))

def returnTo (s : ℕ) (t : RationalWord) (x : Fin d → ℚ) (tails : Front.Tails W)
    (past suffix : Tape) : Mem L.Key :=
  Sum.elim (Sum.elim (Project.cleared W past suffix tails) (fun _ => []))
    (Sum.elim (fun _ => []) (Sum.elim (fun _ => []) (target s t x)))

theorem accepted_exec (ok : L.projection.Accepts) (recpt : Front.Receipt W) {B H J Q s : ℕ} {t : RationalWord}
    {hidden : Fin d → RationalWord}
    (past suffix : Tape)
    (he : 0 < eps) (pt : 0 < value t.denominator) (ht : 0 < t.getValue)
    (hp : ∀ i, 0 < value (hidden i).denominator)
    (p : Params d s eps t B) (w : Weights W b B)
    (hx : ∀ i, Fits (hidden i) B) (hr : ∀ h, Width.HeadFits (recpt.data h) B)
    (ho : ∀ i j, Fits (fractionOf (W.WO i j)) B) (hb : ∀ i, Fits (fractionOf (b.bO i)) B)
    (hj : 0 < J) (le : B ≤ H*bits J Q) :
    let x := rationalLayerTail W b eps (s,t.getValue) last (residual W b hidden recpt.data)
    ∃ ticks ≤ L.factor H * localWork J Q,
      Exec L.program (L.fromInput s t hidden recpt.atEnd past suffix) (L.returnTo s t x recpt.rest past suffix) ticks := by
  let got := recpt.data
  let xs := fun i => (coordinate W b hidden got i).word
  have pos : ∀ i, 0 < value (xs i).denominator :=
    fun i => (coordinate_spec W b hidden hp got i).1
  have xsval : (fun i => (xs i).getValue) = residual W b hidden got :=
    funext (fun i => (coordinate_spec W b hidden hp got i).2)
  have fit : ∀ i, Fits (xs i) (woWidth W B) :=
    fun i => (Width.coordinate_width (W := W) (b := b) hx hr ho hb i).1
  have step := Width.woWidth_ge W B
  obtain ⟨u,hu,run⟩ := L.body_run (p.mono step) (w.mono step) he pt ht pos fit
  rw [xsval] at run
  have meq : moments eps xs = Project.values W b eps hidden got := by
    funext i
    rcases i with i | (_|_) <;> rfl
  unfold request at run
  rw [meq] at run
  obtain ⟨v,hv,all⟩ :=
    L.projection.solder_accepted L.body ok recpt past suffix hx hr run
  refine ⟨v,?_,all⟩
  exact (charge_all hv hu (dominates W B)).trans (Width.wholeWidth_localWork W _ hj le)

end CoconutDecember.PEJ5NativeLayerTail.Link.Layer

namespace CoconutDecember.PEJ5NativeLayerTail.ForwardHead

open Head (Key)
open PEJ5WindowMachineTime.StoredFrames (wire signedBody wire_word)
open PEJ3BirthValueTape (SignedWord encodeBirth)
open PEJ3ScoreTape (Cursor encodeRows encodeWord)
open PEJ3FramedHeadBitTime.Output (frameCells)
open PEJ3WeightBitCost (trimBits trimBits_suffix trimBits_spec)
open Out (dropHigh_exec)

variable {d : ℕ}

def cut (w : SignedWord) : SignedWord := (w.1,trimBits w.2)

def here (g : ℕ) (q : Fin d → SignedWord) (suffix : List PEJ3ScoreTape.Cell) : Cursor :=
  ⟨[],frameCells (List.replicate g ()) (List.ofFn q) ++ suffix⟩

def there (g : ℕ) (q : Fin d → SignedWord) (suffix : List PEJ3ScoreTape.Cell) : Cursor :=
  ⟨(frameCells (List.replicate g ()) (List.ofFn (fun i => cut (q i)))).reverse,suffix⟩

private def bank (d : ℕ) (l r tmp : Tape) : Mem (Key d)
  | .left => l
  | .right => r
  | .spare => tmp
  | _ => []

private theorem target {c : Cmd (Key d)} {m n o : Mem (Key d)} {t : ℕ}
    (h : Exec c m n t) (e : ∀ k, n k = o k) : Exec c m o t := by
  rw [← funext e]
  exact h

private def stopCell (d : ℕ) : Cmd (Key d) := .seq (.pop .right) (.push .left none)

private theorem stop_exec (d : ℕ) (l r : Tape) :
    Exec (stopCell d) (bank d l (none :: r) []) (bank d (none :: l) r []) 2 := by
  have run := Exec.seq (Exec.pop (bank d l (none :: r) []) .right) (.push _ .left none)
  refine target run ?_
  intro k; cases k <;> rfl

private def sign (d : ℕ) : Cmd (Key d) :=
  .seq (.test .right (fun c => c == some (some true))
    (.push .left (some true)) (.push .left (some false))) (.pop .right)

private theorem sign_exec (d : ℕ) (b : Bool) (l r : Tape) :
    Exec (sign d) (bank d l (some b :: r) []) (bank d (some b :: l) r []) 3 := by
  let m := bank d l (some b :: r) []
  have put : Exec (.test .right (fun c => c == some (some true))
      (.push .left (some true)) (.push .left (some false))) m
      (Function.update m .left (some b :: m .left)) 2 := by
    cases b
    · exact .no rfl (.push _ _ _)
    · exact .yes rfl (.push _ _ _)
  have run := Exec.seq put (.pop _ .right)
  refine target run ?_
  intro k; cases k <;> rfl

private theorem copy_exec (d : ℕ) (xs : List Bool) (l r : Tape) :
    Exec (Read.flip .right .left) (bank d l (xs.map some ++ none :: r) [])
      (bank d (xs.reverse.map some ++ l) (none :: r) []) (4*xs.length+1) := by
  refine target (Read.flip_exec .right .left (by simp) xs
    (bank d l (xs.map some ++ none :: r) []) (none :: r) rfl rfl) ?_
  intro k; cases k <;> rfl

/-- Use the input stop as a fence for the return trip from the spare.
Only the magnitude is on the spare while high zeros are removed. -/
private def magnitude (d : ℕ) : Cmd (Key d) :=
  .seq (Read.flip .right .spare)
    (.seq (Out.dropHigh .spare) (.seq (Read.flip .spare .right) (Read.flip .right .left)))

private theorem magnitude_exec (d : ℕ) (xs : List Bool) (l r : Tape) :
    ∃ t ≤ 12*xs.length+4, Exec (magnitude d)
      (bank d l (xs.map some ++ none :: r) [])
      (bank d ((trimBits xs).reverse.map some ++ l) (none :: r) []) t := by
  obtain ⟨removed,shape⟩ := trimBits_suffix xs
  have len : xs.length = (trimBits xs).length + removed := by
    simpa only [List.length_append,List.length_replicate] using congrArg List.length shape
  let tail := (trimBits xs).reverse.map some
  have stop : (tail.head? == some (some false)) = false := by
    rcases (trimBits_spec xs).2.1 with e | ⟨low,e⟩ <;> simp [tail,e]
  let m := bank d l (xs.map some ++ none :: r) []
  let n := bank d l (none :: r) (xs.reverse.map some)
  let z := bank d l (none :: r) tail
  let v := bank d l ((trimBits xs).map some ++ none :: r) []
  have first : Exec (Read.flip .right .spare) m n (4*xs.length+1) := by
    refine target (Read.flip_exec .right .spare (by simp) xs m (none :: r) rfl rfl) ?_
    intro k
    cases k with
    | spare => exact List.append_nil _
    | _ => rfl
  have full : n .spare = List.replicate removed (some false) ++ tail := by
    change xs.reverse.map some = _
    conv => lhs; rw [shape]
    simp [tail]
  have trim : Exec (Out.dropHigh .spare) n z (2*removed+1) := by
    refine target (dropHigh_exec .spare removed n tail stop full) ?_
    intro k; cases k <;> rfl
  have back : Exec (Read.flip .spare .right) z v (4*(trimBits xs).length+1) := by
    have h := Read.flip_exec .spare .right (by simp) (trimBits xs).reverse z [] rfl
      (by simp [z,bank,tail])
    rw [List.reverse_reverse,List.length_reverse] at h
    refine target h ?_
    intro k; cases k <;> rfl
  exact ⟨_,by omega,.seq first (.seq trim (.seq back (copy_exec d (trimBits xs) l r)))⟩

private def row (d : ℕ) : Cmd (Key d) :=
  .seq (sign d) (.seq (magnitude d) (stopCell d))

private theorem wire_rev (xs : List PEJ3ScoreTape.Cell) : wire xs.reverse = (wire xs).reverse :=
  List.map_reverse

private theorem wire_app (xs ys : List PEJ3ScoreTape.Cell) :
    wire (xs ++ ys) = wire xs ++ wire ys := List.map_append

private theorem row_exec (d : ℕ) (w : SignedWord) (l r : Tape) :
    ∃ t ≤ 12*w.2.length+9, Exec (row d)
      (bank d l (wire (encodeWord w) ++ r) [])
      (bank d (wire (encodeWord (cut w)).reverse ++ l) r []) t := by
  obtain ⟨t,cost,run⟩ := magnitude_exec d w.2 (some w.1 :: l) r
  have first := sign_exec d w.1 l (w.2.map some ++ none :: r)
  have last := stop_exec d ((trimBits w.2).reverse.map some ++ some w.1 :: l) r
  refine ⟨3+(t+2),by omega,?_⟩
  rw [wire_rev,wire_word,wire_word]
  simpa [row,signedBody,cut,List.append_assoc] using Exec.seq first (.seq run last)

private def rows (d : ℕ) : ℕ → Cmd (Key d)
  | 0 => stopCell d
  | n+1 => .seq (row d) (rows d n)

private theorem rows_exec (d : ℕ) (ws : List SignedWord) (B : ℕ)
    (h : ∀ w ∈ ws, w.2.length ≤ B) (l r : Tape) :
    ∃ t ≤ ws.length*(12*B+9)+2, Exec (rows d ws.length)
      (bank d l (wire (encodeRows ws) ++ none :: r) [])
      (bank d (none :: (wire (encodeRows (ws.map cut)).reverse ++ l)) r []) t := by
  induction ws generalizing l with
  | nil => exact ⟨2,by simp,stop_exec d l r⟩
  | cons w ws ih =>
    obtain ⟨u,hu,run⟩ := row_exec d w l (wire (encodeRows ws) ++ none :: r)
    obtain ⟨v,hv,rest⟩ := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
      (wire (encodeWord (cut w)).reverse ++ l)
    refine ⟨u+v,?_,?_⟩
    · have hw := h w (List.mem_cons_self ..)
      rw [List.length_cons,Nat.succ_mul ws.length]
      omega
    · rw [List.length_cons,rows,List.map_cons,PEJ3ScoreTape.encodeRows_cons,
        PEJ3ScoreTape.encodeRows_cons,List.reverse_append,wire_app,wire_app,
        List.append_assoc,List.append_assoc]
      exact .seq run rest

/-- The birth field is copied in full, without signed-word processing. -/
def code (d : ℕ) : Cmd (Key d) :=
  .seq (Read.flip .right .left) (.seq (stopCell d) (rows d d))

def coeff (d : ℕ) := 12*d+5

private theorem frame_exec (g : ℕ) (q : Fin d → SignedWord) (suffix : List PEJ3ScoreTape.Cell)
    (B : ℕ) (hg : g ≤ B) (h : ∀ i, (q i).2.length ≤ B) :
    ∃ t ≤ coeff d * (B+1), Exec (code d)
      (bank d [] (wire (here g q suffix).right) [])
      (bank d (wire (there g q suffix).left) (wire suffix) []) t := by
  let grid := List.replicate g true
  let marks := grid.reverse.map some ++ ([] : Tape)
  let body := wire (encodeRows (List.ofFn q)) ++ none :: wire suffix
  have first := copy_exec d grid [] body
  have stop := stop_exec d marks body
  have bound : ∀ w ∈ List.ofFn q, w.2.length ≤ B := by
    intro w hw
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hw
    exact h i
  obtain ⟨u,hu,run⟩ := rows_exec d (List.ofFn q) B bound (none :: marks) (wire suffix)
  rw [List.length_ofFn] at run hu
  refine ⟨4*grid.length+1+(2+u),?_,?_⟩
  · simp only [grid,List.length_replicate,coeff]
    nlinarith
  · have seq := Exec.seq first (Exec.seq stop run)
    have a : wire (here g q suffix).right = grid.map some ++ none :: body := by
      simp [here,frameCells,encodeBirth,wire,body,grid,List.append_assoc]
    have b : wire (there g q suffix).left =
        none :: (wire (encodeRows ((List.ofFn q).map cut)).reverse ++ none :: marks) := by
      simp [there,frameCells,encodeBirth,wire,marks,grid,List.map_ofFn,Function.comp_def,
        List.append_assoc]
    rw [a,b]
    exact seq

theorem run (g : ℕ) (q : Fin d → SignedWord) (suffix : List PEJ3ScoreTape.Cell)
    (B : ℕ) (hg : g ≤ B) (h : ∀ i, (q i).2.length ≤ B) :
    ∃ t ≤ coeff d * (B+1), Exec (code d)
      (Head.entry d (here g q suffix)) (Head.entry d (there g q suffix)) t := by
  have first : Head.entry d (here g q suffix) = bank d [] (wire (here g q suffix).right) [] := by
    funext k; cases k <;> rfl
  have last : Head.entry d (there g q suffix) =
      bank d (wire (there g q suffix).left) (wire suffix) [] := by
    funext k; cases k <;> rfl
  rw [first,last]
  exact frame_exec g q suffix B hg h

end CoconutDecember.PEJ5NativeLayerTail.ForwardHead

namespace CoconutDecember.PEJ5NativeLayerTail.Significand

open PEJ3BirthValueTape (SignedWord decodeSigned)
open PEJ3WeightBitCost (trimBits trimBits_spec)
open PEJ3BitSubtract (value)

/-- Removing high zero padding preserves the signed integer, including
the two sign choices on an all-zero magnitude. -/
theorem value_eq (w : SignedWord) :
    decodeSigned (w.1, trimBits w.2) = decodeSigned w := by
  simp only [decodeSigned, PEJ3BitDivision.signedWord, (trimBits_spec w.2).1]

/-- Bound the retained bits even when the incoming frame has arbitrary
padding. Equality at the power-of-two endpoint needs the extra bit. -/
theorem width (w : SignedWord) (g M : ℕ)
    (h : |(decodeSigned w : ℚ) / 2^g| ≤ (2 : ℚ)^M) :
    (trimBits w.2).length ≤ g+M+1 := by
  have mag : |(decodeSigned w : ℚ)| = (value w.2 : ℚ) := by
    rcases w with ⟨s, xs⟩
    cases s <;> simp [decodeSigned, PEJ3BitDivision.signedWord]
  have pos : 0 < (2 : ℚ)^g := by positivity
  rw [abs_div, mag, abs_of_pos pos] at h
  have bound : (value w.2 : ℚ) ≤ 2^(g+M) := by
    rw [pow_add, mul_comm]
    exact (div_le_iff₀ pos).mp h
  obtain ⟨hv, hc, _⟩ := trimBits_spec w.2
  apply PEJ3BinaryWidths.length_le_of_value_le_pow hc
  rw [hv]
  exact_mod_cast bound

end CoconutDecember.PEJ5NativeLayerTail.Significand

namespace CoconutDecember.PEJ5NativeLayerTail.Incoming

open I4 I10 PEJ5WindowMachineTime
open PEJ3BirthValueTape (SignedWord decodeSigned encodeBirth)
open PEJ3FramedHeadBitTime.Output
open PEJ3ScoreTape (Cursor encodeRows)
open PEJ3CacheRoundCodes (RationalWord)
open ForwardHead (here there cut)
open LayerOutputResidual (Fits)

variable {d : ℕ}

/-- A returned native framed head, with its untouched right suffix. -/
structure Packet (v : ℕ) where
  g : ℕ
  q : Fin v → SignedWord
  suffix : List PEJ3ScoreTape.Cell

namespace Packet

variable (a : Packet d)

def input : Cursor := here a.g a.q a.suffix
def parked : Cursor := there a.g a.q a.suffix
def readout (i : Fin d) : ℚ := (decodeSigned (a.q i) : ℚ) / 2^a.g

/-- The sender's real width can greatly exceed the word width used
by the nonlinear layers. The latter follows from a numerical bound. -/
structure Size (A B : ℕ) : Prop where
  grid : a.g ≤ A
  raw : ∀ i, (a.q i).2.length ≤ A
  retained : ∃ M, a.g+M+1 ≤ B ∧ ∀ i, |a.readout i| ≤ 2^M

/-- The front-of-frame layout produced by the prepared native head.
No bound on the old cells beyond the endRows marker is needed. -/
def ofList (g : ℕ) (qs : List SignedWord) (len : qs.length = d)
    (junk : List PEJ3ScoreTape.Cell) : Packet d :=
  ⟨g,fun i => qs[i.val]'(by rw [len]; exact i.isLt),
    junk.drop ((encodeBirth g ++ encodeRows qs).length+1)⟩

theorem input_ofList (g : ℕ) (qs : List SignedWord) (len : qs.length = d)
    (junk : List PEJ3ScoreTape.Cell) :
    (ofList g qs len junk).input =
      ⟨[], (encodeBirth g ++ encodeRows qs) ++
        .endRows :: junk.drop ((encodeBirth g ++ encodeRows qs).length+1)⟩ := by
  subst d
  simp [ofList,input,here,frameCells,List.append_assoc]

theorem values_ofList (g : ℕ) (qs : List SignedWord) (len : qs.length = d)
    (junk : List PEJ3ScoreTape.Cell) :
    List.ofFn (ofList g qs len junk).readout =
      qs.map (fun w => (decodeSigned w : ℚ)/2^g) := by
  subst d
  rw [List.ext_getElem_iff]
  exact ⟨by simp, fun i hi hj => by simp [readout,ofList]⟩

theorem receive {A B : ℕ} (bounds : a.Size A B) :
    ∃ o : Consumed d,
      Exec (Head.cmd d) (Head.entry d a.parked) (Head.exit o a.parked.right) (Head.time o) ∧
      Width.HeadFits o B ∧ o.readout = a.readout := by
  let g := List.replicate a.g ()
  let v := fun i => cut (a.q i)
  let stale := frameCells g (List.ofFn v) ++ a.suffix
  have hw : a.parked = (writeRows g (List.ofFn v) ⟨[],stale⟩).cursor := by
    simp [writeRows_spec,stale,parked,there,g,v]
  obtain ⟨o,read,grid,words,_,_,_,_,vals⟩ := consumeFromEnd_written g v stale a.parked hw
  obtain ⟨M,size,mag⟩ := bounds.retained
  refine ⟨o,Head.written_exec _ v _ _ _ hw read,⟨?_,?_⟩,?_⟩
  · simp only [grid,g,List.length_replicate]
    omega
  · intro i
    simp only [words,List.getElem_ofFn]
    exact (Significand.width (a.q i) a.g M (mag i)).trans size
  · funext i
    rw [vals]
    change (decodeSigned (v i) : ℚ) / 2^g.length = a.readout i
    simp only [v,cut,Significand.value_eq,g,List.length_replicate,readout]

end Packet

abbrev Packets (W : LayerWeights d) := (h : Fin W.headCount) → Packet (W.valueDims h)

variable {W : LayerWeights d}

def initial (W : LayerWeights d) (a : Packets W) := fun h => (a h).input
def parked (W : LayerWeights d) (a : Packets W) := fun h => (a h).parked
def tails (W : LayerWeights d) (a : Packets W) := fun h => (a h).suffix

theorem parse (a : Packets W) {A B : ℕ} (bounds : ∀ h, (a h).Size A B) :
    ∃ p : Front.Receipt W, p.atEnd = parked W a ∧ p.rest = tails W a ∧
      (∀ h, Width.HeadFits (p.data h) B) ∧
      (∀ h, (p.data h).readout = (a h).readout) := by
  choose o parsed using fun h => (a h).receive (bounds h)
  exact ⟨⟨parked W a,o,fun h => (parsed h).1⟩,rfl,rfl,
    fun h => (parsed h).2.1,fun h => (parsed h).2.2⟩

end CoconutDecember.PEJ5NativeLayerTail.Incoming

namespace CoconutDecember.PEJ5NativeLayerTail.ScoreDecode

open Head (Key)
open PEJ5WindowMachineTime.WindowAlphabet (score stack token)
open PEJ5WindowMachineTime.StoredFrames (wire)

private abbrev Letter := PEJ3ScoreTape.Cell

def bank (d : ℕ) (r : Tape) : Mem (Key d)
  | .right => r
  | _ => []

private def state (d : ℕ) (l r s : Tape) : Mem (Key d)
  | .left => l
  | .right => r
  | .spare => s
  | _ => []

private theorem target {d : ℕ} {cmd : Cmd (Key d)} {m n v : Mem (Key d)} {t : ℕ}
    (h : Exec cmd m n t) (e : ∀ k, n k = v k) : Exec cmd m v t := by
  rw [← funext e]
  exact h

private theorem start (d : ℕ) (r : Tape) :
    Exec (.push .left none) (bank d r) (state d [none] r []) 1 := by
  refine target (Exec.push (bank d r) .left none) ?_
  intro k; cases k <;> rfl

private theorem readRight (d : ℕ) (x : Cell) (r s : Tape) :
    Exec (.pop .right) (state d [none] (x :: r) s) (state d [none] r s) 1 := by
  refine target (Exec.pop (state d [none] (x :: r) s) .right) ?_
  intro k; cases k <;> rfl

private theorem writeSpare (d : ℕ) (x : Cell) (r s : Tape) :
    Exec (.push .spare x) (state d [none] r s) (state d [none] r (x :: s)) 1 := by
  refine target (Exec.push (state d [none] r s) .spare x) ?_
  intro k; cases k <;> rfl

private theorem endFlag (d : ℕ) (r s : Tape) :
    Exec (.pop .left) (state d [none] r s) (state d [] r s) 1 := by
  refine target (Exec.pop (state d [none] r s) .left) ?_
  intro k; cases k <;> rfl

private def symbol : Letter → Cell
  | .sign b | .bit b => some b
  | _ => none

private theorem wire_cons (x : Letter) (xs : List Letter) :
    wire (x :: xs) = symbol x :: wire xs := by
  cases x <;> rfl

private def flag : Letter → Tape
  | .endRows => []
  | _ => [none]

private def emit (d : ℕ) (x : Letter) : Cmd (Key d) :=
  .seq (.push .spare (symbol x)) (match x with
    | .endRows => .pop .left
    | _ => .skip)

private theorem emit_exec (d : ℕ) (x : Letter) (r s : Tape) :
    Exec (emit d x) (state d [none] r s) (state d (flag x) r (symbol x :: s)) 2 := by
  have put := writeSpare d (symbol x) r s
  cases x with
  | endRows => exact .seq put (endFlag d r _)
  | _ => exact .seq put (.skip _)

/-- Only the fixed seven-way alphabet is unfolded into the command.
Every zero advances to the next branch and one ends the token. -/
private def select (d : ℕ) : List Letter → Cmd (Key d)
  | [] => .skip
  | x :: xs => .test .right (fun top => top == some (some true))
      (.seq (.pop .right) (emit d x)) (.seq (.pop .right) (select d xs))

private theorem select_exec (d : ℕ) (pre : List Letter) (x : Letter) (post : List Letter)
    (r s : Tape) :
    Exec (select d (pre ++ x :: post)) (state d [none] (token pre.length ++ r) s)
      (state d (flag x) r (symbol x :: s)) (2*pre.length+4) := by
  induction pre with
  | nil =>
    rw [List.nil_append,select]
    exact Exec.yes (s := 1+2) rfl (.seq (readRight d (some true) r s) (emit_exec d x r s))
  | cons y ys ih =>
    have split : token (ys.length+1) ++ r = some false :: (token ys.length ++ r) := by
      simp only [token,List.replicate_succ,List.cons_append]
    rw [List.cons_append,select,List.length_cons,split,
      show 2*(ys.length+1)+4 = 1+(1+(2*ys.length+4)) by omega]
    exact .no rfl (.seq (readRight d (some false) _ s) ih)

private def alphabet : List Letter :=
  [.origin,.sign false,.sign true,.bit false,.bit true,.stop,.endRows]

private theorem one (d : ℕ) (x : Letter) (r s : Tape) :
    Exec (select d alphabet) (state d [none] (token (score.index x).val ++ r) s)
      (state d (flag x) r (symbol x :: s)) (2*(score.index x).val+4) := by
  cases x with
  | origin =>
    exact select_exec d [] .origin [.sign false,.sign true,.bit false,.bit true,.stop,.endRows] r s
  | sign b =>
    cases b
    · exact select_exec d [.origin] (.sign false) [.sign true,.bit false,.bit true,.stop,.endRows] r s
    · exact select_exec d [.origin,.sign false] (.sign true) [.bit false,.bit true,.stop,.endRows] r s
  | bit b =>
    cases b
    · exact select_exec d [.origin,.sign false,.sign true] (.bit false) [.bit true,.stop,.endRows] r s
    · exact select_exec d [.origin,.sign false,.sign true,.bit false] (.bit true) [.stop,.endRows] r s
  | stop =>
    exact select_exec d [.origin,.sign false,.sign true,.bit false,.bit true] .stop [.endRows] r s
  | endRows =>
    exact select_exec d [.origin,.sign false,.sign true,.bit false,.bit true,.stop] .endRows [] r s

private def decode (d : ℕ) : Cmd (Key d) :=
  .loop .left Option.isSome (select d alphabet)

private theorem decode_exec (d : ℕ) (body : List Letter) (suffix s : Tape)
    (good : ∀ x ∈ body, x ≠ .endRows) :
    ∃ t ≤ 17*(body.length+1)+1, Exec (decode d)
      (state d [none] (stack score (body ++ [.endRows]) ++ suffix) s)
      (state d [] suffix ((wire (body ++ [.endRows])).reverse ++ s)) t := by
  induction body generalizing s with
  | nil =>
    have first := one d .endRows suffix s
    have last : Exec (decode d) (state d [] suffix (none :: s))
        (state d [] suffix (none :: s)) 1 := .stop rfl
    have step := Exec.more (k := Key.left) (pred := Option.isSome) (by rfl) first last
    exact ⟨18,by simp,step⟩
  | cons x xs ih =>
    have ne := good x (List.mem_cons_self ..)
    have keep : flag x = [none] := by
      cases x with
      | endRows => exact (ne rfl).elim
      | _ => rfl
    let r := stack score (xs ++ [.endRows]) ++ suffix
    have hit := one d x r s
    rw [keep] at hit
    obtain ⟨u,cost,rest⟩ := ih (symbol x :: s) (fun y hy => good y (List.mem_cons_of_mem _ hy))
    have step := Exec.more (k := Key.left) (pred := Option.isSome) (by rfl) hit rest
    have src : stack score ((x :: xs) ++ [.endRows]) ++ suffix =
        token (score.index x).val ++ r := by
      simp only [r,stack,List.cons_append,List.flatMap_cons,List.append_assoc]
    have dst : (wire ((x :: xs) ++ [.endRows])).reverse ++ s =
        (wire (xs ++ [.endRows])).reverse ++ symbol x :: s := by
      rw [List.cons_append,wire_cons,List.reverse_cons,List.append_assoc,List.singleton_append]
    rw [src,dst]
    refine ⟨_,?_,step⟩
    have size : (score.index x).val < 7 := (score.index x).isLt
    rw [List.length_cons]
    omega

/-- In the return pass, a delimiter is data. Only an empty spare ends
the pass, even when there are several adjacent delimiters. -/
private def copy (d : ℕ) : Cmd (Key d) :=
  .test .spare (fun c => c == some none) (.seq .skip (.push .right none))
    (.test .spare (fun c => c == some (some true))
      (.push .right (some true)) (.push .right (some false)))

private theorem copy_exec (d : ℕ) (x : Cell) (s r : Tape) :
    Exec (copy d) (state d [] r (x :: s)) (state d [] (x :: r) (x :: s)) 3 := by
  have push : Exec (.push .right x) (state d [] r (x :: s))
      (state d [] (x :: r) (x :: s)) 1 := by
    refine target (Exec.push (state d [] r (x :: s)) .right x) ?_
    intro k; cases k <;> rfl
  rcases x with _ | (_|_)
  · exact Exec.yes (s := 1+1) rfl (.seq (.skip _) push)
  · exact Exec.no (s := 1+1) rfl (.no rfl push)
  · exact Exec.no (s := 1+1) rfl (.yes rfl push)

private def restore (d : ℕ) : Cmd (Key d) :=
  .loop .spare Option.isSome (.seq (copy d) (.pop .spare))

private theorem restore_exec (d : ℕ) (s r : Tape) :
    Exec (restore d) (state d [] r s) (state d [] (s.reverse ++ r) []) (5*s.length+1) := by
  induction s generalizing r with
  | nil => exact .stop rfl
  | cons x xs ih =>
    have pop : Exec (.pop .spare) (state d [] (x :: r) (x :: xs)) (state d [] (x :: r) xs) 1 := by
      refine target (Exec.pop (state d [] (x :: r) (x :: xs)) .spare) ?_
      intro k; cases k <;> rfl
    have step := Exec.more (k := Key.spare) (pred := Option.isSome) (by rfl)
      (.seq (copy_exec d x xs r) pop) (ih (x :: r))
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,
      show 5*(xs.length+1)+1 = 1+(3+1)+(5*xs.length+1) by omega]
    exact step

def code (d : ℕ) : Cmd (Key d) :=
  .seq (.push .left none) (.seq (decode d) (restore d))

def C : ℕ := 25

theorem run (d : ℕ) (body : List PEJ3ScoreTape.Cell) (suffix : Tape)
    (good : ∀ x ∈ body, x ≠ .endRows) :
    ∃ t ≤ C*(body.length+1), Exec (code d)
      (bank d (stack score (body ++ [.endRows]) ++ suffix))
      (bank d (wire (body ++ [.endRows]) ++ suffix)) t := by
  obtain ⟨u,hu,read⟩ := decode_exec d body suffix [] good
  rw [List.append_nil] at read
  have back := restore_exec d (wire (body ++ [.endRows])).reverse suffix
  rw [List.reverse_reverse,List.length_reverse] at back
  have clean (r : Tape) : state d [] r [] = bank d r := by
    funext k; cases k <;> rfl
  rw [clean] at back
  have result := Exec.seq (start d (stack score (body ++ [.endRows]) ++ suffix)) (.seq read back)
  refine ⟨_,?_,result⟩
  have len : (wire (body ++ [.endRows])).length = body.length+1 := by simp [wire]
  unfold C
  omega

end CoconutDecember.PEJ5NativeLayerTail.ScoreDecode

namespace CoconutDecember.PEJ5NativeLayerTail.Incoming

open I4 I10 PEJ5WindowMachineTime StoredFrames WindowAlphabet
open PEJ3BirthValueTape (SignedWord encodeBirth)
open PEJ3ScoreTape (encodeRows encodeRows_cons encodeWord)
open PEJ3FramedHeadBitTime.Output (frameCells frameCells_length)
open PEJ3CacheRoundCodes (RationalWord)

variable {d A B : ℕ}

/-- Passive suffixes are left in their original score encoding. This
function is used only in the description of post-states. -/
def tailCells (xs : Tape) : List PEJ3ScoreTape.Cell :=
  xs.map (fun | some b => .bit b | none => .stop)

theorem tailCells_spec (xs : Tape) : wire (tailCells xs) = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases x <;> exact congrArg (_ :: ·) ih

namespace Packet

def tagged (a : Packet d) : Packet d :=
  { a with suffix := tailCells (stack score a.suffix) }

theorem tag_size {a : Packet d} (h : a.Size A B) : a.tagged.Size A B :=
  ⟨h.grid,h.raw,h.retained⟩

def body (a : Packet d) := encodeBirth a.g ++ encodeRows (List.ofFn a.q)

private theorem rows_good (qs : List SignedWord) :
    ∀ x ∈ encodeRows qs, x ≠ .endRows := by
  induction qs with
  | nil => simp [encodeRows]
  | cons q qs ih =>
    rw [encodeRows_cons]
    intro x h
    rcases List.mem_append.mp h with e | e
    · intro he
      subst x
      simp [encodeWord] at e
    · exact ih x e

theorem body_good (a : Packet d) : ∀ x ∈ a.body, x ≠ .endRows := by
  intro x h
  rcases List.mem_append.mp h with e | e
  · intro he
    subst x
    simp [encodeBirth] at e
  · exact rows_good _ x e

private theorem rows_le (qs : List SignedWord) (h : ∀ w ∈ qs, w.2.length ≤ A) :
    (encodeRows qs).length ≤ qs.length*(A+2) := by
  induction qs with
  | nil => simp [encodeRows]
  | cons q qs ih =>
    have ht := ih (fun w hw => h w (List.mem_cons_of_mem q hw))
    have hh := h q (List.mem_cons_self ..)
    rw [encodeRows_cons,List.length_append,PEJ3ScoreTape.encodeWord_length,
      List.length_cons,Nat.succ_mul]
    omega

theorem body_le {a : Packet d} (h : a.Size A B) :
    a.body.length+1 ≤ (2*d+2)*(A+1) := by
  have bound : ∀ w ∈ List.ofFn a.q, w.2.length ≤ A := by
    intro w hw
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hw
    exact h.raw i
  have le := rows_le _ bound
  rw [List.length_ofFn] at le
  simp only [body,encodeBirth,List.length_append,List.length_replicate,List.length_singleton]
  have := h.grid
  nlinarith

def coeff (d : ℕ) := ScoreDecode.C*(2*d+2) + ForwardHead.coeff d
def code (d : ℕ) : Cmd (Head.Key d) := .seq (ScoreDecode.code d) (ForwardHead.code d)

/-- Consume exactly one score-encoded frame, leaving even a nonempty
score-encoded suffix unchanged. Depad the lane magnitudes in the same
control before exposing the fields to the arithmetic. -/
theorem run {a : Packet d} (h : a.Size A B) :
    ∃ ticks ≤ coeff d*(A+1), Exec (code d)
      (ScoreDecode.bank d (stack score a.input.right))
      (Head.entry d a.tagged.parked) ticks := by
  obtain ⟨u,cost,first⟩ := ScoreDecode.run d a.body (stack score a.suffix) a.body_good
  obtain ⟨v,time,last⟩ := ForwardHead.run a.g a.q a.tagged.suffix A h.grid h.raw
  have src : stack score (a.body ++ [.endRows]) ++ stack score a.suffix =
      stack score a.input.right := by
    simp [stack,body,input,ForwardHead.here,frameCells,List.append_assoc]
  have mid : ScoreDecode.bank d (wire (a.body ++ [.endRows]) ++ stack score a.suffix) =
      Head.entry d (ForwardHead.here a.g a.q a.tagged.suffix) := by
    funext k
    cases k with
    | right =>
      change wire (a.body ++ [.endRows]) ++ stack score a.suffix =
        wire (ForwardHead.here a.g a.q a.tagged.suffix).right
      have eq : (ForwardHead.here a.g a.q a.tagged.suffix).right =
          a.body ++ [.endRows] ++ a.tagged.suffix := by
        simp [ForwardHead.here,body,frameCells]
      rw [eq,show wire (a.body ++ [.endRows] ++ a.tagged.suffix) =
        wire (a.body ++ [.endRows]) ++ wire a.tagged.suffix from List.map_append ..]
      rw [show wire a.tagged.suffix = stack score a.suffix from tailCells_spec _]
    | _ => rfl
  rw [src,mid] at first
  refine ⟨u+v,?_,.seq first last⟩
  rw [coeff,Nat.add_mul,Nat.mul_assoc]
  exact Nat.add_le_add (cost.trans (Nat.mul_le_mul_left _ (body_le h))) time

end Packet

def scored (W : LayerWeights d) (a : Packets W) (hidden : Fin d → RationalWord)
    (past tail : Tape) : (i : Front.Index W) → Mem (Front.T W i)
  | none => Scatter.source hidden past tail
  | some h => ScoreDecode.bank _ (stack score (a h).input.right)

def tagged (W : LayerWeights d) (a : Packets W) : Packets W := fun h => (a h).tagged

end CoconutDecember.PEJ5NativeLayerTail.Incoming

namespace CoconutDecember.PEJ5NativeLayerTail.Incoming

open I4 I10 PEJ5WindowMachineTime GeometricClock
open PEJ3CacheRoundCodes (RationalWord)

variable {d : ℕ} {W : LayerWeights d}

def prep (W : LayerWeights d) : (i : Front.Index W) → Cmd (Front.T W i)
  | none => .skip
  | some h => Packet.code (W.valueDims h)

def coefficient (W : LayerWeights d) : Front.Index W → ℕ
  | none => 1
  | some h => Packet.coeff (W.valueDims h)

noncomputable def cost (W : LayerWeights d) :=
  1 + (Finset.univ.toList.map (coefficient W)).sum

theorem prep_run (a : Packets W) {A B : ℕ} (bounds : ∀ h, (a h).Size A B)
    (hidden : Fin d → RationalWord) (past tail : Tape) :
    ∃ u ≤ cost W*(A+1), Exec (Bundle.program (prep W))
      (Bundle.bank (scored W a hidden past tail))
      (Front.entry W hidden past tail (parked W (tagged W a))) u := by
  have runs : ∀ i, ∃ u ≤ coefficient W i*(A+1), Exec (prep W i)
      (scored W a hidden past tail i)
      (Front.before W hidden past tail (parked W (tagged W a)) i) u := by
    rintro (_|h)
    · exact ⟨1,by simp [coefficient],Exec.skip _⟩
    · exact Packet.run (bounds h)
  choose ticks proved using runs
  exact ⟨_,Bundle.cost_bound ticks (coefficient W) (A+1) (by omega) (fun i => (proved i).1),
    Bundle.independent (cmd := prep W) (m := scored W a hidden past tail)
      (n := Front.before W hidden past tail (parked W (tagged W a))) (ticks := ticks)
      (fun i => (proved i).2)⟩

/-- The long raw quotient only incurs a linear scan. In particular
the padded J.3 scale J+bits² is paid before multiplication or division. -/
theorem prep_clock {A C J Q : ℕ} (hj : 0 < J)
    (h : A ≤ C*(J+(bits J Q)^2)) :
    cost W*(A+1) ≤ cost W*(2*C+1)*localWork J Q := by
  have b : 0 < bits J Q := by unfold bits; omega
  have a : J ≤ localWork J Q := (Nat.le_mul_of_pos_right _ (Nat.pow_pos b)).trans
    (Nat.le_add_right (J * bits J Q ^ 5) _)
  have z : (bits J Q)^2 ≤ localWork J Q :=
    ((Nat.pow_le_pow_right b (by decide : 2 ≤ 5)).trans
      (Nat.le_mul_of_pos_left _ hj)).trans (Nat.le_add_right _ _)
  have le : J+(bits J Q)^2 ≤ 2*localWork J Q := by omega
  have mid := h.trans (Nat.mul_le_mul_left C le)
  rw [Nat.mul_assoc, Nat.add_mul, one_mul, Nat.mul_comm 2 C, Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (Nat.add_le_add mid (by omega))

end CoconutDecember.PEJ5NativeLayerTail.Incoming

namespace CoconutDecember.PEJ5NativeLayerTail.Link.Layer

open I4 I10 PEJ5WindowMachineTime GeometricClock Incoming
open PEJ3CacheRoundCodes (RationalWord)
open Chip (spread)

variable {d : ℕ} {W : LayerWeights d} {b : LayerBiases W} {eps : ℚ} {last : Bool}
    (L : Layer W b eps last)

def sourcePorts : Front.K W ↪ L.Key :=
  ⟨fun k => .inl (.inl k), by intro i j h; exact Sum.inl.inj (Sum.inl.inj h)⟩

noncomputable def rightProgram : Cmd L.Key :=
  .seq ((Bundle.program (prep W)).rename L.sourcePorts) L.program

theorem right_pushOnly : Out.pushOnly L.output L.rightProgram :=
  ⟨rename_off L.sourcePorts L.output (by intro i h; cases h) _,L.single_write⟩

noncomputable def rightFactor (C H : ℕ) := cost W*(2*C+1) + L.factor H

def scoredInput (s : ℕ) (t : RationalWord) (hidden : Fin d → RationalWord)
    (a : Packets W) (past tail : Tape) : Mem L.Key :=
  Sum.elim (Sum.elim (Bundle.bank (scored W a hidden past tail)) (fun _ => []))
    (Sum.elim (header s t) (fun _ => []))

theorem prep_exec (a : Packets W) {A B C J Q : ℕ} (bounds : ∀ h, (a h).Size A B)
    (s : ℕ) (t : RationalWord) (hidden : Fin d → RationalWord) (past tail : Tape)
    (hj : 0 < J) (ha : A ≤ C*(J+(bits J Q)^2)) :
    ∃ u ≤ cost W*(2*C+1)*localWork J Q,
      Exec ((Bundle.program (prep W)).rename L.sourcePorts)
        (L.scoredInput s t hidden a past tail)
        (L.fromInput s t hidden (parked W (tagged W a)) past tail) u := by
  obtain ⟨u,hu,run⟩ := prep_run a bounds hidden past tail
  refine ⟨u,hu.trans (prep_clock hj ha),spread L.sourcePorts _ _ run
    (fun _ => rfl) (fun _ => rfl) ?_⟩
  rintro ((i|k)|r) off
  · exact (off i rfl).elim
  · rfl
  · rfl

end CoconutDecember.PEJ5NativeLayerTail.Link.Layer

namespace CoconutDecember.PEJ5NativeLayerTail.Link.Layer

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 2200000

open PEJ5WindowMachineTime.WindowAlphabet (stack score)
open Incoming I4 I10 J3 J4 J5 PEJ5WindowMachineTime
open PEJ3CacheRoundCodes (RationalWord)
open PEJ3BitSubtract (value)
open LayerOutputResidual (Fits write)
open PEJ5FramedRowAndCache (fractionOf HiddenAt emitHidden)
open Width (Params Weights wholeWidth)
open GeometricClock (bits localWork)
open PhysicalLayer (runHead)
open StoredFrames (wire)
open EntryMachine Schedule145 MachineCost

variable {d D : ℕ} {net : Fin D → LayerWeights d} {W : LayerWeights d}
    {b : LayerBiases W} {eps : ℚ} {last : Bool}
    {I K R Y C : Type} [Fintype I] [Fintype K] [DecidableEq I] [DecidableEq K]
    [Fintype R] [Fintype Y] [Fintype C]

theorem return_clean (L : Layer W b eps last) (s : ℕ) (t : RationalWord)
    (x : Fin d → ℚ) (tail : Front.Tails W) (past suffix : Tape) :
    let m := L.returnTo s t x tail past suffix
    (∀ k, m (.inl (.inr k)) = []) ∧
    (∀ k, m (.inr (.inl k)) = []) ∧
    (∀ k, m (.inr (.inr (.inl k))) = []) ∧
    (∀ k, m (.inr (.inr (.inr (.inr k)))) = header s t k) ∧
    (∀ k, m (.inl (.inl (Front.slots W k))) = []) ∧
    (∀ h, m (.inl (.inl ⟨some h,Head.Key.right⟩)) = wire (tail h)) ∧
    m (.inl (.inl ⟨none,Scatter.Key.left⟩)) = past ∧
    m (.inl (.inl ⟨none,Scatter.Key.right⟩)) = suffix := by
  exact ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
    Project.cleared_slots W past suffix tail,fun _ => rfl,rfl,rfl⟩

/-- Both stacks of the hidden cursor come from the real frame.
This applies to a preserved left stack and arbitrary suffix. -/
theorem hidden_ports (L : Layer W b eps last)
    (s : ℕ) (t : RationalWord) (a : Packets W)
    {src : PEJ3ScoreTape.Cursor} {x : Fin d → ℚ} {B : ℕ} (h : Width.Bounded src x B) :
    ∃ (hidden : Fin d → RationalWord) (past suffix : Tape),
      (∀ i, 0 < value (hidden i).denominator) ∧ (∀ i, Fits (hidden i) B) ∧
      (∀ i, (hidden i).getValue = x i) ∧
      let m := L.scoredInput s t hidden a past suffix
      m (.inl (.inl ⟨none,Scatter.Key.left⟩)) = wire src.left ∧
      m (.inl (.inl ⟨none,Scatter.Key.right⟩)) = wire src.right ∧
      ∀ h, m (.inl (.inl ⟨some h,Head.Key.left⟩)) = stack score (a h).input.left ∧
        m (.inl (.inl ⟨some h,Head.Key.right⟩)) = stack score (a h).input.right := by
  obtain ⟨ws,past,suffix,rfl,pos,vals,fit⟩ := h
  refine ⟨ws,wire past,wire suffix,pos,fit,vals,rfl,?_,fun _ => ⟨rfl,rfl⟩⟩
  change StoredFrames.storage ws ++ wire suffix =
    wire (PEJ3CacheRoundCodes.wordCells ws ++ PEJ3ScoreTape.Cell.endRows :: suffix)
  simp [StoredFrames.storage,wire]

/-- A canonical output is immediately suitable as the next layer's
input, with no recoding of zero, the denominator, or endRows. -/
theorem next_hidden (L : Layer W b eps last) (s : ℕ) (t : RationalWord)
    (a : Packets W) (x : Fin d → ℚ) :
    let m := L.scoredInput s t (fun i => fractionOf (x i)) a [] []
    m (.inl (.inl ⟨none,Scatter.Key.left⟩)) = wire (emitHidden x).input.left ∧
    m (.inl (.inl ⟨none,Scatter.Key.right⟩)) = wire (emitHidden x).input.right := by
  constructor
  · simp only [emitHidden,PEJ5FramedRowAndCache.emit_framed]
    rfl
  · change StoredFrames.storage (fun i => fractionOf (x i)) ++ [] =
      wire (emitHidden x).input.right
    simp only [List.append_nil,emitHidden,PEJ5FramedRowAndCache.emit_framed]
    rfl

theorem right_suffix (L : Layer W b eps last) (s : ℕ) (t : RationalWord)
    (x : Fin d → ℚ) (a : Packets W) (past suffix : Tape) (h : Fin W.headCount) :
    L.returnTo s t x (tails W (tagged W a)) past suffix (.inl (.inl ⟨some h,Head.Key.right⟩)) =
      stack score (a h).suffix := tailCells_spec _

/-- Direct use of all J.3 front-of-frame returns. Depadding is internal
to the installed control. The result refers to the original readouts.
The program is fixed by layer_accepting, independently of both widths,
the clock, the frames, and all of their suffixes. -/
theorem right_runs (L : Layer W b eps last)
    (ok : L.projection.Accepts) (cfg : Recognizer net) (entry : R) (resume : Option (Fin D) → Y)
    (init : Driver.CellStore C) (test : Driver.CellStore C → Bool)
    (pos : R → Driver.Code (Bank.Aux net I K) (Driver.Loop (Plan.Stage D (R ⊕ Y))) (Driver.CellStore C))
    (layer : Y → Driver.Code (Bank.Aux net I K) (Driver.Loop (Plan.Stage D (R ⊕ Y))) (Driver.CellStore C))
    (ports : L.Key ↪ K) (tags : Fin L.rightProgram.span ↪ Y)
    (ret : Driver.Addr (Driver.Loop (Plan.Stage D (R ⊕ Y))))
    (installed : ∀ j, layer (tags j) = Native.instructions ports L.rightProgram tags ret j)
    (other : Mem (Ports (Bank.Aux net I K))) (saved : Driver.CellStore C)
    {s A B H J Q U : ℕ} {t : RationalWord} {hidden : Fin d → RationalWord}
    (a : Packets W) (past suffix : Tape) (raw : ∀ h, (a h).Size A B)
    (he : 0 < eps) (pt : 0 < value t.denominator) (ht : 0 < t.getValue)
    (hp : ∀ i, 0 < value (hidden i).denominator)
    (p : Params d s eps t B) (w : Weights W b B) (hx : ∀ i, Fits (hidden i) B)
    (ho : ∀ i j, Fits (fractionOf (W.WO i j)) B) (hb : ∀ i, Fits (fractionOf (b.bO i)) B)
    (hj : 0 < J) (le : B ≤ H*bits J Q) (ha : A ≤ U*(J+(bits J Q)^2)) :
    let x := rationalLayerTail W b eps (s,t.getValue) last
      ((fun i => (hidden i).getValue) +
        rationalAffine W.WO b.bO (concatHeads W.valueDims (fun h => (a h).readout)))
    let port := Native.ports (net := net) (I := I) ports
    let final := overlay port other (L.returnTo s t x (tails W (tagged W a)) past suffix)
    ∃ ticks ≤ L.rightFactor U H * localWork J Q,
      Runs (Driver.machine cfg (Plan.layout cfg (Bank.assemble entry resume init test pos layer))).step
        (Cmd.atPC (A := Bank.Aux net I K) port other saved
          (Bank.layer (D := D) (R := R) (tags ⟨0,L.rightProgram.span_pos⟩))
          (L.scoredInput s t hidden a past suffix))
        (Cmd.atPC (A := Bank.Aux net I K) port other saved ret (L.returnTo s t x (tails W (tagged W a)) past suffix))
        ticks ∧
      Out.pushOnly L.output L.rightProgram ∧
      final (port L.output) = wire (emitHidden x).input.right ∧
      (∀ k, (∀ i, port i ≠ k) → final k = other k) ∧
      (∀ h : FixedWindow.HeadIndex net,
        final (.inr (Bank.cache h)) = other (.inr (Bank.cache h))) ∧
      Return.frameWidth x ≤ d*(2*wholeWidth W H+4)*bits J Q ∧
      HiddenAt (emitHidden x).input x ∧
      (∀ i, Fits (fractionOf (x i)) (wholeWidth W H * bits J Q)) ∧
      ∃ (data : Front.Received W) (framed : LayerFrames.Tail),
        (∀ h, (data h).readout = (a h).readout) ∧
        RationalRoot.runTail W b eps s t last (write W b hidden data).tape.input = some framed ∧
        HiddenAt framed.lastNorm.tape.input x := by
  intro x port final
  obtain ⟨recpt,atEnd,rest,fit,values⟩ := parse (tagged W a) (fun h => Packet.tag_size (raw h))
  obtain ⟨u,hu,prep⟩ := L.prep_exec a raw s t hidden past suffix hj ha
  obtain ⟨v,hv,layerRun⟩ := L.accepted_exec ok recpt past suffix he pt ht hp p w hx fit ho hb hj le
  obtain ⟨_,_,framed,eq,_,_,width,stored,_⟩ :=
    Width.write_runTail_width last he pt ht p w hp hx fit ho hb
  have actual : ∀ h, (recpt.data h).readout = (a h).readout := values
  have val : rationalLayerTail W b eps (s,t.getValue) last
      (LayerOutputResidual.residual W b hidden recpt.data) = x := by
    unfold LayerOutputResidual.residual
    rw [funext actual]
  rw [val] at width stored
  rw [val,atEnd,rest] at layerRun
  have time : u+v ≤ L.rightFactor U H * localWork J Q := by
    rw [rightFactor,Nat.add_mul]
    exact Nat.add_le_add hu hv
  refine ⟨u+v,time,
    Native.installed_runs cfg entry resume init test pos layer ports L.rightProgram tags ret installed
      other saved (.seq prep layerRun),
    L.right_pushOnly,?_,fun _ off => overlay_away _ _ _ off,
    Native.cache_preserved ports other _,Width.whole_frameWidth_bits W width le,
    PEJ5FramedRowAndCache.emitHidden_rep _,?_,recpt.data,framed,actual,eq,stored⟩
  · exact overlay_at port other (L.returnTo s t x (tails W (tagged W a)) past suffix) L.output
  · intro i
    have bound := width.reduced i
    have h := Width.wholeWidth_bits W le
    exact ⟨bound.1.trans h,bound.2.trans h⟩

end CoconutDecember.PEJ5NativeLayerTail.Link.Layer

namespace CoconutDecember.PEJ5NativeLayerTail.Incoming.Packet

open PEJ5WindowMachineTime GeometricClock
open PEJ3BirthValueTape (SignedWord decodeSigned)

variable {d : ℕ}

theorem readout_ofList (g : ℕ) (qs : List SignedWord) (len : qs.length = d)
    (junk : List PEJ3ScoreTape.Cell) {v : Fin d → ℚ}
    (h : qs.map (fun w => (decodeSigned w : ℚ)/2^g) = List.ofFn v) :
    (ofList g qs len junk).readout = v :=
  List.ofFn_injective ((values_ofList g qs len junk).trans h)

theorem size_ofList (g : ℕ) (qs : List SignedWord) (len : qs.length = d)
    (junk : List PEJ3ScoreTape.Cell) {v : Fin d → ℚ} {A B M : ℕ}
    (h : qs.map (fun w => (decodeSigned w : ℚ)/2^g) = List.ofFn v)
    (grid : g ≤ A) (raw : ∀ w ∈ qs, w.2.length ≤ A) (retained : g+M+1 ≤ B)
    (bound : ∀ i, |v i| ≤ 2^M) :
    (ofList g qs len junk).Size A B := by
  refine ⟨grid,fun i => raw _ (List.getElem_mem ..),M,retained,?_⟩
  rw [readout_ofList g qs len junk h]
  exact bound

/-- The J.3 cap for a row with n old positions, temporary word width
W and grid g. The size of that cap is charged linearly, separately from
the retained precision in size_ofList. -/
theorem cap_le {n W g J Q F G : ℕ} (hn : n+1 ≤ J)
    (width : W ≤ F*bits J Q^2) (grid : g ≤ G*bits J Q) :
    3*W+(n+1)+g+1 ≤ (3*F+G+2)*(J+bits J Q^2) := by
  have lift : bits J Q ≤ bits J Q^2 := Nat.le_self_pow (by decide) _
  have le : bits J Q^2 ≤ J+bits J Q^2 := by omega
  have a := width.trans (Nat.mul_le_mul_left F le)
  have z := grid.trans (Nat.mul_le_mul_left G (lift.trans le))
  rw [Nat.add_mul,Nat.add_mul,Nat.mul_assoc 3]
  omega

end CoconutDecember.PEJ5NativeLayerTail.Incoming.Packet

namespace CoconutDecember.PEJ5NativeLayerTail.Incoming.Packet

open I10
open PEJ3BirthValueTape (decodeSigned SignedWord)
open PEJ3FramedHeadBitTime (FramedInput)
open PEJ3BitSubtract (value value_lt_pow)

variable {n d k M : ℕ}

private theorem mass_bound (w : Fin n → ℚ) (v : Fin n → Fin d → ℚ)
    (hw : ∀ j, 0 ≤ w j) (h : ∀ j i, |v j i| ≤ 2^M) (i : Fin d) :
    |ratioRead w v i| ≤ 2^M := by
  have hs : 0 ≤ ∑ j, w j := Finset.sum_nonneg (fun j _ => hw j)
  unfold ratioRead
  rw [abs_div,abs_of_nonneg hs]
  rcases hs.eq_or_lt with e|p
  · rw [← e,div_zero]
    positivity
  rw [div_le_iff₀ p,Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro j _
  rw [abs_mul,abs_of_nonneg (hw j),mul_comm]
  exact mul_le_mul_of_nonneg_right (h j i) (hw j)

private theorem grid_bound (g : ℕ) (z : ℚ) (h : |z| ≤ 2^M) :
    |J1.roundDown g z| ≤ 2^M := by
  obtain ⟨lo,hi⟩ := abs_le.mp h
  have pos : 0 < (2:ℚ)^g := by positivity
  unfold J1.roundDown
  rw [abs_le,le_div_iff₀ pos,div_le_iff₀ pos]
  constructor
  · have a : (↑(-((2:ℤ)^M * 2^g)) : ℚ) ≤ (2:ℚ)^g*z := by
      push_cast
      rw [← neg_mul,mul_comm]
      exact mul_le_mul_of_nonneg_left lo pos.le
    have b := Int.le_floor.mpr a
    rw [neg_mul]
    exact_mod_cast b
  · refine (Int.floor_le _).trans ?_
    rw [mul_comm ((2:ℚ)^g)]
    exact mul_le_mul_of_nonneg_right hi pos.le

private theorem lane_bound (w : SignedWord) (birth : ℕ) (h : w.2.length ≤ M) :
    |(decodeSigned w : ℚ)/2^birth| ≤ 2^M := by
  have eq : |(decodeSigned w : ℚ)| = (value w.2 : ℚ) := by
    rcases w with ⟨s,xs⟩
    cases s <;> simp [decodeSigned,PEJ3BitDivision.signedWord]
  rw [abs_div,eq,abs_of_pos (by positivity : 0 < (2:ℚ)^birth)]
  apply (div_le_self (Nat.cast_nonneg _) (one_le_pow₀ (by norm_num : (1:ℚ) ≤ 2))).trans
  exact_mod_cast (value_lt_pow w.2).le.trans (Nat.pow_le_pow_right (by decide) h)

/-- The final layer does not need a separate amplitude certificate
for a prepared head. A width on the actual frozen value lanes suffices. -/
theorem raw_bound (f : FramedInput n k d) (τ V : ℚ)
    (h : ∀ j i, ((f.rows j).values i).2.length ≤ M) (i : Fin d) :
    |J3.rationalHead J2.rationalExp τ V
      (fun j => f.scale * J3.rationalDot f.query (f.stored j).key)
      (fun j => (f.stored j).value) i| ≤ 2^M := by
  apply grid_bound
  apply mass_bound
  · intro j
    simp only [expWeights]
    split
    · exact zero_le_one
    · exact le_max_left _ _
  · intro j l
    rw [← (f.represented j).2.2 l]
    exact lane_bound _ _ (h j l)

/-- Instantiation for an output list returned by a prepared head. All
time parameters refer to the untrimmed words, the grid, and the cache. -/
theorem size_of_prepared (f : FramedInput n k d) (τ V : ℚ)
    (g : ℕ) (qs : List SignedWord) (len : qs.length = d)
    (junk : List PEJ3ScoreTape.Cell) {A B W : ℕ}
    (h : qs.map (fun w => (decodeSigned w : ℚ)/2^g) =
      List.ofFn (J3.rationalHead J2.rationalExp τ V
        (fun j => f.scale * J3.rationalDot f.query (f.stored j).key)
        (fun j => (f.stored j).value)))
    (raw : ∀ w ∈ qs, w.2.length ≤ 3*W+(n+1)+g+1)
    (cap : 3*W+(n+1)+g+1 ≤ A)
    (cache : ∀ j i, ((f.rows j).values i).2.length ≤ M) (le : g+M+1 ≤ B) :
    (ofList g qs len junk).Size A B :=
  size_ofList g qs len junk h (by omega) (fun w hw => (raw w hw).trans cap)
    le (raw_bound f τ V cache)

end CoconutDecember.PEJ5NativeLayerTail.Incoming.Packet

namespace CoconutDecember.PEJ5NativeLayerTail.Incoming.Packet

open I10 PEJ5WindowMachineTime.GeometricClock
open PEJ3BirthValueTape (SignedWord decodeSigned encodeBirth)
open PEJ3FramedHeadBitTime (FramedInput)
open PEJ3ScoreTape (encodeRows Cursor)

/-- Input coefficients for a head with working precision u, Taylor
coefficient c, cache-field coefficient field, and u ≤ R * bits J Q. -/
def rawFactor (c field R : ℕ) := 3*((c+2*field)*R^2) + field*R + 2

def fieldFactor (field R : ℕ) := 2*(field*R)+1

theorem Size.mono {d A B A' B' : ℕ} {a : Packet d} (h : a.Size A B)
    (ha : A ≤ A') (hb : B ≤ B') : a.Size A' B' := by
  obtain ⟨M,le,mag⟩ := h.retained
  exact ⟨h.grid.trans ha,fun i => (h.raw i).trans ha,M,le.trans hb,mag⟩

private theorem sizes {n u g J Q R c field : ℕ}
    (count : n+1 ≤ J) (scale : u ≤ R*bits J Q) (grid : g ≤ field*u) :
    3*((c+2*field)*u^2)+(n+1)+g+1 ≤ rawFactor c field R * (J+bits J Q^2) ∧
      g+field*u+1 ≤ fieldFactor field R * bits J Q := by
  have le : field*u ≤ field*R*bits J Q := by
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left field scale
  have width : (c+2*field)*u^2 ≤ (c+2*field)*R^2 * bits J Q^2 := by
    rw [Nat.mul_assoc,← Nat.mul_pow]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left scale 2)
  refine ⟨cap_le count width (grid.trans le),?_⟩
  have pos : 0 < bits J Q := by unfold bits; omega
  rw [fieldFactor,Nat.add_mul,Nat.mul_assoc 2,Nat.one_mul]
  omega

/-- Inputs matching the prepared-head output and its Cost.Widths.
The returned cursor is at the frame's first grid symbol. Neither
the exact stored readout nor a magnitude bound is an extra input. -/
theorem prepared {n k d g u J Q c field R : ℕ} (f : FramedInput n k d) (τ V : ℚ)
    (qs : List SignedWord) (len : qs.length = d)
    (junk : List PEJ3ScoreTape.Cell) (cursor : Cursor)
    (location : cursor = ⟨[], (encodeBirth g ++ encodeRows qs) ++
      .endRows :: junk.drop ((encodeBirth g ++ encodeRows qs).length+1)⟩)
    (raw : ∀ w ∈ qs, w.2.length ≤ 3*((c+2*field)*u^2)+(n+1)+g+1)
    (read : qs.map (fun w => (decodeSigned w : ℚ)/2^g) =
      List.ofFn (J3.rationalHead J2.rationalExp τ V
        (fun j => f.scale * J3.rationalDot f.query (f.stored j).key)
        (fun j => (f.stored j).value)))
    (count : n+1 ≤ J) (grid : g ≤ field*u)
    (cache : ∀ j i, ((f.rows j).values i).2.length ≤ field*u)
    (scale : u ≤ R*bits J Q) :
    let packet := ofList g qs len junk
    packet.input = cursor ∧
      packet.readout = J3.rationalHead J2.rationalExp τ V
        (fun j => f.scale * J3.rationalDot f.query (f.stored j).key)
        (fun j => (f.stored j).value) ∧
      packet.Size (rawFactor c field R * (J+bits J Q^2)) (fieldFactor field R * bits J Q) := by
  obtain ⟨cap,le⟩ := sizes (c := c) count scale grid
  exact ⟨(input_ofList g qs len junk).trans location.symm,readout_ofList g qs len junk read,
    size_of_prepared f τ V g qs len junk read raw cap cache le⟩

end CoconutDecember.PEJ5NativeLayerTail.Incoming.Packet
