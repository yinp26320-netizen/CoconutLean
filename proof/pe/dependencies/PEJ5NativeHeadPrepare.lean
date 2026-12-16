import PEJ5WindowMachineTime

/-!
# Native query projection and cache birth (J.5, steps 1–2)

This block is installed once per head. The paper's two precision schedules
supply different binary storage counts to the same control graph. All data
operations use finite control and stacks of optional bits. The command
proofs count jumps. `Exec.runs` interprets the derivations on the actual
TM2 table, preserving the caller's register and all other tapes.

* Ports 0 and 1 hold a hidden frame (including its end marker) and the
  entire little-endian storage word or the layer header's unary marks. Both are restored.
* Ports 2 and 3 hold the left and right sides of the cache end cursor.
  The right side starts at endRows. Appending overwrites exactly the
  encoder's prescribed prefix, leaving the rest of its suffix intact.
* Port 4 receives the query in canonical signed rational form, including
  endRows. Its previous contents remain below that frame.
* Ports 5–31 are initially empty and are returned empty.

Use `headBlock W false` for a binary count or `headBlock W true` for
unary marks. Each variant has its own fixed labels and return point.
The main statements are `prepareHead_runs` and `driver_prepareHead`.
The input width assumptions charge both the physical length and numeric
value of the storage count. The query is reduced after the affine pass.
Only K and V are rounded to the current birth grid.
-/

namespace CoconutDecember.PEJ5NativeHeadPrepare
open PEJ5WindowMachineTime EntryMachine MachineCost Turing Function

abbrev PortId := Fin 32
abbrev Mem := PortId → List Symbol

/-- The finite syntax is independent of data, row and precision. Each guard
or primitive costs a jump. A sequence has no interpreter transition. -/
inductive Cmd where
  | skip
  | push (k : PortId) (x : Symbol)
  | take (k : PortId) (f : Option Symbol → Cmd)
  | look (k : PortId) (f : Option Symbol → Cmd)
  | seq (p q : Cmd)
  | loop (k : PortId) (test : Option Symbol → Bool) (p : Cmd)

infixr:62 " ;;ₕ " => Cmd.seq

def dropAt (s : Mem) (i : PortId) := update s i (s i).tail
def pushAt (s : Mem) (i : PortId) (x : Symbol) := update s i (x :: s i)

/-- Execution with a tick upper bound. -/
inductive Exec : Cmd → Mem → Mem → ℕ → Prop where
  | skip {s} : Exec .skip s s 1
  | push {s i x} : Exec (.push i x) s (pushAt s i x) 1
  | take {s t : Mem} {i : PortId} {f : Option Symbol → Cmd} {n : ℕ} : Exec (f (s i).head?) (dropAt s i) t n → Exec (.take i f) s t (1+n)
  | look {s t : Mem} {i : PortId} {f : Option Symbol → Cmd} {n : ℕ} : Exec (f (s i).head?) s t n → Exec (.look i f) s t (1+n)
  | seq {p q s t u m n} : Exec p s t m → Exec q t u n → Exec (.seq p q) s u (m+n)
  | stop {i : PortId} {test : Option Symbol → Bool} {p : Cmd} {s : Mem} : test (s i).head? = false → Exec (.loop i test p) s s 1
  | more {i : PortId} {test : Option Symbol → Bool} {p : Cmd} {s t u : Mem} {m n : ℕ} : test (s i).head? = true → Exec p s t m →
      Exec (.loop i test p) t u n → Exec (.loop i test p) s u (1+m+n)
  | weaken {p s t m n} : Exec p s t m → m ≤ n → Exec p s t n

abbrev raw (x : List Bool) : List Symbol := x.map some

end CoconutDecember.PEJ5NativeHeadPrepare

namespace CoconutDecember.PEJ5NativeHeadPrepare

open PEJ3ScoreTape (Cell Cursor)
open PEJ3BitSubtract (value)
open PEJ3CacheRoundCodes (RationalWord roundData roundedRow roundAndAppend roundAndAppend_writeCache wordCells)
open PEJ3CacheValueProjection (CacheRow cacheCells encodeRecord)
open PEJ3CacheBirthWrite (cacheCells_append_row)
open PEJ3AffineToBirthCache (affineCoordinate keyFractions valueFractions fractions_projectKV)
open PEJ5FramedRowAndCache (fractionOf fractionOf_positive CacheAt HiddenAt ExtendsCache prepareHead)
open PEJ5WindowMachineTime.LayerOutputResidual (Fits maxWidth affine_scan_bound)
open PEJ5WindowMachineTime.LayerFrames (linearLane linearLane_spec)

def queryWords {d : ℕ} (W : I4.HeadWeights d) (xs : Fin d → RationalWord) : Fin W.qkDim → RationalWord :=
  fun i => (linearLane W.WQ W.bQ xs i).word

def keyWords {d : ℕ} (W : I4.HeadWeights d) (xs : Fin d → RationalWord) : Fin W.qkDim → RationalWord :=
  fun i => (linearLane W.WK W.bK xs i).word

def valWords {d : ℕ} (W : I4.HeadWeights d) (xs : Fin d → RationalWord) : Fin W.valueDim → RationalWord :=
  fun i => (linearLane W.WV W.bV xs i).word

def record {d : ℕ} (W : I4.HeadWeights d) (bits : ℕ) (xs : Fin d → RationalWord) :=
  roundedRow (List.replicate bits ()) (keyWords W xs) (valWords W xs)

section
open private kvCells fixedKV fixedKV_positive fixedKV_encodes queryWork queryWork_spec
  from PEJ5FramedRowAndCache

/-- Identify the *literal* record of this preparation, including the
overwritten part of the right suffix, on the same cursor as the query. -/
theorem prepare_spec {d n : ℕ} (W : I4.HeadWeights d) (bits : ℕ)
    (xs : Fin d → RationalWord) (x : Fin d → ℚ)
    (den : ∀ i, 0 < value (xs i).denominator) (hx : ∀ i, (xs i).getValue = x i)
    (src : Cursor) (old : Fin n → I10.KV W.qkDim W.valueDim) (birth : Fin n → ℕ)
    (hc : CacheAt src old birth) :
    ∃ p, prepareHead W bits xs src = some p ∧ p.query = I10.projectQuery W x ∧
      (∀ i, 0 < value (queryWords W xs i).denominator ∧
        (queryWords W xs i).getValue = p.query i) ∧
      p.appended.readback.row = record W bits xs ∧
      p.appended.appended.tape.left = (encodeRecord (record W bits xs)).reverse ++ src.left ∧
      p.appended.appended.tape.right =
        Cell.endRows :: src.right.tail.drop (encodeRecord (record W bits xs)).length ∧
      CacheAt p.appended.appended.tape (I10.writeCache bits old (I10.projectKV W x))
        (PEJ3BornWords.writeBirths bits birth) ∧ ExtendsCache src p.appended.appended.tape := by
  obtain ⟨older,tail,rfl,rep⟩ := hc
  let keys := keyFractions (fixedKV W) xs
  let vals := valueFractions (fixedKV W) xs
  obtain ⟨hk,hv⟩ := fractions_projectKV W (fixedKV W) xs x
    (fixedKV_positive W) (fixedKV_encodes W) den hx
  obtain ⟨out,run,row,_,_,_,cache,_,_,_,kept⟩ :=
    roundAndAppend_writeCache (List.replicate bits ()) keys vals
      (fun i => (hk i).1) (fun i => (hv i).1) older birth old (I10.projectKV W x)
      (fun i => (hk i).2) (fun i => (hv i).2) rep [] [] tail
  simp only [List.length_replicate] at run row cache kept
  simp only [prepareHead, kvCells, PEJ3TapeWrite.writeCells_spec, PEJ3SourceLayoutCost.rewindToFront_spec,
    List.reverse_reverse, List.append_nil, List.drop_nil, List.append_assoc]
  change roundAndAppend _ _ _ ⟨[], wordCells keys ++ wordCells vals ++ Cell.endRows :: []⟩ _ =
    some out at run
  simp only [List.append_assoc] at run
  rw [run]
  let rs := Fin.snoc (α := fun _ => CacheRow W.qkDim W.valueDim) older out.readback.row
  have hrs : List.ofFn rs = List.ofFn older ++ [out.readback.row] := by
    rw [List.ofFn_succ_last]
    simp [rs]
  have present : CacheAt out.appended.tape (I10.writeCache bits old (I10.projectKV W x))
      (PEJ3BornWords.writeBirths bits birth) := by
    refine ⟨rs,tail.drop (encodeRecord out.readback.row).length,?_,kept⟩
    rw [hrs,row]
    exact cache
  rw [cacheCells_append_row,List.reverse_append] at cache
  have left := congrArg Cursor.left cache
  have right := congrArg Cursor.right cache
  refine ⟨_,rfl,queryWork_spec W xs x den hx,?_,row,left,right,present,?_⟩
  · intro i
    exact ⟨(linearLane_spec W.WQ W.bQ xs den i).1,by simp [queryWords, linearLane, queryWork]⟩
  · exact ⟨encodeRecord (record W bits xs),left,right⟩
end

/-- Compute the widths of fixed constants before any input or window. -/
def constWidth (x : ℚ) :=
  max (fractionOf x).numerator.2.length (fractionOf x).denominator.length

def coeffWidth {n d : ℕ} (M : Matrix (Fin n) (Fin d) ℚ) (b : Fin n → ℚ) : ℕ :=
  Finset.univ.sup fun i => max (constWidth (b i)) (Finset.univ.sup fun j => constWidth (M i j))

def modelWidth {d : ℕ} (W : I4.HeadWeights d) :=
  max (coeffWidth W.WQ W.bQ) (max (coeffWidth W.WK W.bK) (coeffWidth W.WV W.bV))

def outputWidth {d : ℕ} (W : I4.HeadWeights d) (B : ℕ) :=
  maxWidth (max B (modelWidth W)) d

private theorem lane_fits {n d : ℕ} (M : Matrix (Fin n) (Fin d) ℚ) (b : Fin n → ℚ)
    (xs : Fin d → RationalWord) (B : ℕ) (hc : coeffWidth M b ≤ B)
    (hxs : ∀ j, Fits (xs j) B) (i : Fin n) :
    Fits (linearLane M b xs i).word (maxWidth B d) := by
  have h := (Finset.le_sup
    (f := fun i => max (constWidth (b i)) (Finset.univ.sup fun j => constWidth (M i j)))
    (Finset.mem_univ i)).trans hc
  have bounded (q : ℚ) (hq : constWidth q ≤ B) : Fits (fractionOf q) B :=
    max_le_iff.mp hq
  apply (affine_scan_bound (fun j => fractionOf (M i j)) xs (fractionOf (b i)) B
    (fun j => bounded (M i j) ((Finset.le_sup (f := fun k => constWidth (M i k))
      (Finset.mem_univ j)).trans (max_le_iff.mp h).2))
    hxs (bounded (b i) (max_le_iff.mp h).1)).1

theorem word_fits {d : ℕ} (W : I4.HeadWeights d) (xs : Fin d → RationalWord) (B : ℕ)
    (hxs : ∀ i, Fits (xs i) B) :
    (∀ i, Fits (queryWords W xs i) (outputWidth W B)) ∧
    (∀ i, Fits (keyWords W xs i) (outputWidth W B)) ∧
    (∀ i, Fits (valWords W xs i) (outputWidth W B)) := by
  have hc := max_le_iff.mp (le_max_right B (modelWidth W))
  have hk := max_le_iff.mp hc.2
  have input (i : Fin d) : Fits (xs i) (max B (modelWidth W)) :=
    ⟨(hxs i).1.trans (le_max_left _ _),(hxs i).2.trans (le_max_left _ _)⟩
  exact ⟨lane_fits W.WQ W.bQ xs _ hc.1 input,
    lane_fits W.WK W.bK xs _ hk.1 input,lane_fits W.WV W.bV xs _ hk.2 input⟩

theorem outputWidth_le {d : ℕ} (W : I4.HeadWeights d) (B : ℕ) :
    outputWidth W B ≤ 4^d * (3 * (modelWidth W + 1)) * (B+1) := by
  unfold outputWidth maxWidth
  rw [Nat.mul_assoc, Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by
    rw [Nat.mul_add,Nat.add_mul, Nat.one_mul, Nat.mul_one]
    omega))

theorem rounded_length_le (w : RationalWord) (bits B : ℕ)
    (hd : 0 < value w.denominator) (hw : Fits w B) :
    (roundData (List.replicate bits ()) w).1.2.length ≤ B+bits+1 := by
  let grid := List.replicate bits ()
  let out := PEJ3BitDivision.divideGrid w.numerator.1 w.numerator.2 w.denominator grid []
  change (PEJ3WeightBitCost.trimBits out.magnitude).length ≤ _
  apply (PEJ3WeightBitCost.trimBits_spec out.magnitude).2.2.1.trans
  have h := PEJ3BitDivision.gridScans_spec w.numerator.1 w.numerator.2 w.denominator grid [] hd
  simp only [PEJ3BitDivision.scanBound] at h
  obtain ⟨hEq,hLe⟩ := h
  have sz : grid.length = bits := List.length_replicate ..
  have hn := hw.1
  dsimp only [out]
  omega

theorem record_length_le {d : ℕ} (W : I4.HeadWeights d) (bits : ℕ) (xs : Fin d → RationalWord)
    (B : ℕ) (den : ∀ i, 0 < value (xs i).denominator) (hxs : ∀ i, Fits (xs i) B) :
    (encodeRecord (record W bits xs)).length ≤
      bits+1 + (W.qkDim+W.valueDim)*(outputWidth W B+bits+3) := by
  obtain ⟨_,hk,hv⟩ := word_fits W xs B hxs
  let bound := outputWidth W B+bits+1
  have h := PEJ5WindowMachineTime.CacheSpace.record_length_le (record W bits xs) bits bound bound
    (by simp [record,roundedRow])
    (fun i => rounded_length_le (keyWords W xs i) bits (outputWidth W B)
      (linearLane_spec W.WK W.bK xs den i).1 (hk i))
    (fun i => rounded_length_le (valWords W xs i) bits (outputWidth W B)
      (linearLane_spec W.WV W.bV xs den i).1 (hv i))
  rw [Nat.add_mul,← Nat.add_assoc]
  exact h

end CoconutDecember.PEJ5NativeHeadPrepare

namespace CoconutDecember.PEJ5NativeHeadPrepare
open PEJ5WindowMachineTime EntryMachine Function

open private align from PEJ3SignedSubtract

def trial (x y : List Bool) :=
  let a := align x y
  PEJ3BitSubtract.subtractBits a.1 a.2 false

namespace ALU

def bit (sub x y c : Bool) : Bool × Bool :=
  (Bool.xor (Bool.xor x y) c,
     if sub then (!x && (y || c)) || (y && c) else (x && y) || ((x || y) && c))

def save (k : PortId) (v : Option Symbol) : Cmd :=
  match v with
  | none => .skip
  | some a => .push k a

def digit (x : Option Symbol) := x.join.getD false

def next (sub : Bool) (i j : PortId) : Cmd :=
  .take i fun x => .take j fun y => .take 31 fun c =>
    let r := bit sub (digit x) (digit y) (digit c)
    save 26 x ;;ₕ save 27 y ;;ₕ .push 28 (some r.1) ;;ₕ .push 31 (some r.2)

def restore (i j : PortId) : Cmd :=
  .loop i Option.isSome (.take i fun x => .push j (x.getD none))

def sweep (sub : Bool) (i j : PortId) : Cmd :=
  .loop i Option.isSome (next sub i j) ;;ₕ .loop j Option.isSome (next sub i j)

def finish (sub : Bool) (z : PortId) : Cmd :=
  .take 31 fun c =>
    if sub then restore 28 z ;;ₕ .push z (some (digit c))
    else (if digit c then .push z (some true) else .skip) ;;ₕ restore 28 z

def run (sub : Bool) (i j z : PortId) : Cmd :=
  .push 31 (some false) ;;ₕ sweep sub i j ;;ₕ restore 26 i ;;ₕ restore 27 j ;;ₕ finish sub z

end ALU

def addCmd (i j z : PortId) : Cmd := ALU.run false i j z
def subCmd (i j z : PortId) : Cmd := ALU.run true i j z

namespace ALU

private def tails (x : List Bool) (a : List Bool) := x.take 1 ++ a

private def front (x : List Bool) := x.head?.getD false

def result (sub : Bool) (x y : List Bool) (c : Bool) : List Bool × Bool :=
  match x, y with
  | [], [] => ([],c)
  | [], d :: ys =>
    let p := bit sub false d c
    let t := result sub [] ys p.2
    (p.1 :: t.1,t.2)
  | a :: xs, ys =>
    let p := bit sub a (front ys) c
    let t := result sub xs ys.tail p.2
    (p.1 :: t.1,t.2)
termination_by x.length + y.length
decreasing_by all_goals simp <;> omega


open private carryTail from PEJ3BitAdd

private def lastBit (c : Bool) : List Bool := if c then [true] else []

private theorem sum_tail (y : List Bool) (c : Bool) :
    (result false [] y c).1 ++ lastBit (result false [] y c).2 =
      (carryTail y c).1 := by
  induction y generalizing c with
  | nil => rw [result]; rfl
  | cons a xs ih =>
    rw [result]
    have same : bit false false a c = bit false a false c := by
      cases a <;> cases c <;> rfl
    rw [same]
    rw [carryTail]
    exact congrArg (List.cons (bit false a false c).1) (ih (bit false a false c).2)

private theorem sum_result (x y : List Bool) (c : Bool) :
    (result false x y c).1 ++ lastBit (result false x y c).2 =
      (PEJ3BitAdd.addWithCarry x y c).1 := by
  induction x generalizing y c with
  | nil => rw [PEJ3BitAdd.addWithCarry]; exact sum_tail _ _
  | cons a xs ih =>
    cases y with
    | nil =>
      rw [result]
      simp only [List.cons_append]
      have t := ih [] (bit false a false c).2
      have e : PEJ3BitAdd.addWithCarry xs [] (bit false a false c).2 =
          carryTail xs (bit false a false c).2 := by cases xs <;> rfl
      rw [e] at t
      exact congrArg (List.cons (bit false a false c).1) t
    | cons b ys =>
      rw [result]
      simp only [List.cons_append]
      exact congrArg (List.cons (bit false a b c).1) (ih ys (bit false a b c).2)

private theorem sub_result (x y : List Bool) (c : Bool) :
    result true x y c = PEJ3BitSubtract.subtractBits (align x y).1 (align x y).2 c := by
  induction x generalizing y c with
  | nil =>
    induction y generalizing c with
    | nil => rw [result]; rfl
    | cons b ys ih =>
      rw [result, ih]
      rfl
  | cons a xs ih =>
    cases y with
    | nil =>
      rw [result, ih]
      cases xs <;> rfl
    | cons b ys =>
      rw [result, ih]
      rfl

private theorem result_le (sub : Bool) (x y : List Bool) (c : Bool) :
    (result sub x y c).1.length ≤ x.length + y.length := by
  induction x generalizing y c with
  | nil =>
    induction y generalizing c with
    | nil => rw [result]; exact Nat.le_refl _
    | cons b ys ih =>
      rw [result]
      simpa only [List.length_cons, List.length_nil, Nat.zero_add] using
        Nat.succ_le_succ (ih (bit sub false b c).2)
  | cons a xs ih =>
    rw [result]
    simp only [List.length_cons]
    have := ih y.tail (bit sub a (front y) c).2
    rw [List.length_tail] at this
    omega

private structure Layout where
  i : PortId
  j : PortId
  ij : i ≠ j
  hi : i.val < 26
  hj : j.val < 26

private def mem (g : Layout) (s : Mem) (x y a b w c : List Bool) : Mem :=
  fun k => if k = g.i then raw x else if k = g.j then raw y else if k = 26 then raw a else
    if k = 27 then raw b else if k = 28 then raw w else if k = 31 then raw c else s k

section
variable (g : Layout) (s : Mem) (x y a b w c v : List Bool)

private theorem atI : mem g s x y a b w c g.i = raw x := by
  simp [mem]

private theorem updI : update (mem g s x y a b w c) g.i (raw v) =
    mem g s v y a b w c := by
  funext k
  by_cases hk : k = g.i
  · subst k
    rw [update_self, atI]
  · simp [mem,hk]

private theorem atJ : mem g s x y a b w c g.j = raw y := by
  simp [mem, Ne.symm g.ij]

private theorem updJ : update (mem g s x y a b w c) g.j (raw v) =
    mem g s x v a b w c := by
  funext k
  by_cases hk : k = g.j
  · subst k
    rw [update_self, atJ]
  · simp [mem,hk]

private theorem at26 : mem g s x y a b w c 26 = raw a := by
  have e : (26 : PortId) ≠ g.i := by intro e; have := g.hi; rw [← e] at this; revert this; decide
  have f : (26 : PortId) ≠ g.j := by intro e; have := g.hj; rw [← e] at this; revert this; decide
  simp [mem, e, f]

private theorem upd26 : update (mem g s x y a b w c) 26 (raw v) =
    mem g s x y v b w c := by
  funext k
  by_cases hk : k = 26
  · subst k
    rw [update_self, at26]
  · simp [mem,hk]

private theorem at27 : mem g s x y a b w c 27 = raw b := by
  have e : (27 : PortId) ≠ g.i := by intro e; have := g.hi; rw [← e] at this; revert this; decide
  have f : (27 : PortId) ≠ g.j := by intro e; have := g.hj; rw [← e] at this; revert this; decide
  simp [mem, e, f]

private theorem upd27 : update (mem g s x y a b w c) 27 (raw v) =
    mem g s x y a v w c := by
  funext k
  by_cases hk : k = 27
  · subst k
    rw [update_self, at27]
  · simp [mem,hk]

private theorem at28 : mem g s x y a b w c 28 = raw w := by
  have e : (28 : PortId) ≠ g.i := by intro e; have := g.hi; rw [← e] at this; revert this; decide
  have f : (28 : PortId) ≠ g.j := by intro e; have := g.hj; rw [← e] at this; revert this; decide
  simp [mem, e, f]

private theorem upd28 : update (mem g s x y a b w c) 28 (raw v) =
    mem g s x y a b v c := by
  funext k
  by_cases hk : k = 28
  · subst k
    rw [update_self, at28]
  · simp [mem,hk]

private theorem at31 : mem g s x y a b w c 31 = raw c := by
  have e : (31 : PortId) ≠ g.i := by intro e; have := g.hi; rw [← e] at this; revert this; decide
  have f : (31 : PortId) ≠ g.j := by intro e; have := g.hj; rw [← e] at this; revert this; decide
  simp [mem, e, f]

private theorem upd31 : update (mem g s x y a b w c) 31 (raw v) =
    mem g s x y a b w v := by
  funext k
  by_cases hk : k = 31
  · subst k
    rw [update_self, at31]
  · simp [mem,hk]

end

private theorem tail_raw (x : List Bool) : (raw x).tail = raw x.tail := by
  cases x <;> rfl

private theorem digit_raw (x : List Bool) : digit (raw x).head? = front x := by
  cases x <;> rfl

private theorem saveI (g : Layout) (s : Mem) (x y a b w c v : List Bool) :
    Exec (save 26 (raw v).head?) (mem g s x y a b w c)
      (mem g s x y (tails v a) b w c) 1 := by
  cases v with
  | nil => exact .skip
  | cons d ds =>
    have eq : pushAt (mem g s x y a b w c) 26 (some d) =
        mem g s x y (tails (d::ds) a) b w c := by
      rw [pushAt,at26]
      exact upd26 _ _ _ _ _ _ _ _ (d::a)
    rw [← eq]
    exact .push

private theorem saveJ (g : Layout) (s : Mem) (x y a b w c v : List Bool) :
    Exec (save 27 (raw v).head?) (mem g s x y a b w c)
      (mem g s x y a (tails v b) w c) 1 := by
  cases v with
  | nil => exact .skip
  | cons d ds =>
    have eq : pushAt (mem g s x y a b w c) 27 (some d) =
        mem g s x y a (tails (d::ds) b) w c := by
      rw [pushAt,at27]
      exact upd27 _ _ _ _ _ _ _ _ (d::b)
    rw [← eq]
    exact .push

private theorem offer (g : Layout) (s : Mem) (x y a b w : List Bool) (d e : Bool) :
    Exec (.push 28 (some d) ;;ₕ .push 31 (some e)) (mem g s x y a b w [])
      (mem g s x y a b (d :: w) [e]) 2 := by
  have h1 : pushAt (mem g s x y a b w []) 28 (some d) = mem g s x y a b (d::w) [] := by
    rw [pushAt,at28]
    exact upd28 _ _ _ _ _ _ _ _ (d::w)
  have h2 : pushAt (mem g s x y a b (d::w) []) 31 (some e) = mem g s x y a b (d::w) [e] := by
    rw [pushAt,at31]
    exact upd31 _ _ _ _ _ _ _ _ [e]
  rw [← h2,← h1]
  exact .seq .push .push

private theorem next_exec (g : Layout) (s : Mem) (sub : Bool) (x y a b w : List Bool) (c : Bool) :
    let p := bit sub (front x) (front y) c
    Exec (next sub g.i g.j) (mem g s x y a b w [c])
      (mem g s x.tail y.tail (tails x a) (tails y b) (p.1::w) [p.2]) 7 := by
  intro p
  unfold next
  refine Exec.take (n := 6) ?_
  simp only [dropAt,atI,tail_raw,updI]
  refine Exec.take (n := 5) ?_
  simp only [dropAt,atJ,tail_raw,updJ]
  refine Exec.take (n := 4) ?_
  simp only [dropAt,at31,tail_raw,upd31,digit_raw]
  exact .seq (saveI _ _ _ _ _ _ _ _ _) (.seq (saveJ _ _ _ _ _ _ _ _ _) (offer _ _ _ _ _ _ _ _ _))

private theorem second (g : Layout) (s : Mem) (sub : Bool) (y a b w : List Bool) (c : Bool) :
    let q := result sub [] y c
    Exec (.loop g.j Option.isSome (next sub g.i g.j)) (mem g s [] y a b w [c])
      (mem g s [] [] a (y.reverse ++ b) (q.1.reverse ++ w) [q.2]) (8*y.length+1) := by
  induction y generalizing b w c with
  | nil =>
    simp only [result,List.reverse_nil,List.nil_append,List.length_nil,Nat.mul_zero,Nat.zero_add]
    exact .stop (by rw [atJ]; rfl)
  | cons d ys ih =>
    let p := bit sub false d c
    have run := Exec.more (i := g.j) (test := Option.isSome)
      (by rw [atJ]; rfl)
      (next_exec g s sub [] (d::ys) a b w c)
      (ih (d::b) (p.1::w) p.2)
    rw [result]
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append]
    exact run.weaken (by simp only [List.length_cons]; omega)

private theorem sweep_run (g : Layout) (s : Mem) (sub : Bool) (x y a b w : List Bool) (c : Bool) :
    let q := result sub x y c
    ∃ t m n, m+n ≤ 8*(x.length+y.length)+2 ∧
      Exec (.loop g.i Option.isSome (next sub g.i g.j)) (mem g s x y a b w [c]) t m ∧
      Exec (.loop g.j Option.isSome (next sub g.i g.j)) t
        (mem g s [] [] (x.reverse ++ a) (y.reverse ++ b) (q.1.reverse ++ w) [q.2]) n := by
  induction x generalizing y a b w c with
  | nil =>
    exact ⟨_,1,8*y.length+1,by simp only [List.length_nil]; omega,
      .stop (by rw [atI]; rfl), second g s sub y a b w c⟩
  | cons d xs ih =>
    let p := bit sub d (front y) c
    obtain ⟨t,m,n,mn,first,last⟩ := ih y.tail (d::a) (tails y b) (p.1::w) p.2
    refine ⟨t,1+7+m,n,?_,.more ?_ (next_exec g s sub (d::xs) y a b w c) first,?_⟩
    · simp only [List.length_cons]
      rw [List.length_tail] at mn
      omega
    · rw [atI]
      rfl
    · have hy : y.reverse ++ b = y.tail.reverse ++ tails y b := by
        cases y <;> simp [tails]
      rw [result]
      simp only [List.reverse_cons,List.append_assoc,List.singleton_append,hy]
      exact last

private def pair (s : Mem) (i j : PortId) (a b : List Symbol) : Mem :=
  fun k => if k = i then a else if k = j then b else s k

private theorem transfer (s : Mem) (i j : PortId) (ne : i ≠ j) (a b : List Symbol) :
    Exec (restore i j) (pair s i j a b) (pair s i j [] (a.reverse ++ b))
      (3*a.length+1) := by
  induction a generalizing b with
  | nil =>
    simp only [List.reverse_nil,List.nil_append,List.length_nil,Nat.mul_zero,Nat.zero_add]
    exact .stop (by simp [pair])
  | cons d ds ih =>
    have drop : dropAt (pair s i j (d::ds) b) i = pair s i j ds b := by
      funext k
      by_cases hk : k = i <;> simp [dropAt,pair,hk]
    have push : pushAt (pair s i j ds b) j d = pair s i j ds (d::b) := by
      funext k
      by_cases hk : k = j <;> simp [pushAt,pair,hk,ne.symm]
    have step : Exec (.take i fun x => .push j (x.getD none))
        (pair s i j (d::ds) b) (pair s i j ds (d::b)) 2 := by
      refine Exec.take (n := 1) ?_
      rw [drop,← push]
      have hx : pair s i j (d::ds) b i = d::ds := by simp [pair]
      rw [hx]
      exact .push
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append]
    exact (Exec.more (test := Option.isSome) (i := i)
      (by simp [pair]) step (ih (d::b))).weaken (by simp only [List.length_cons]; omega)

private theorem move (s t : Mem) (i j : PortId) (ne : i ≠ j) (a : List Symbol)
    (src : s i = a) (out : t i = []) (dst : t j = a.reverse ++ s j)
    (side : ∀ k, k ≠ i → k ≠ j → t k = s k) :
    Exec (restore i j) s t (3*a.length+1) := by
  have h : pair s i j a (s j) = s := by
    funext k
    by_cases hi : k = i
    · subst k; simp [pair,src]
    by_cases hj : k = j
    · subst k; simp [pair,ne.symm]
    simp [pair,hi,hj]
  have h' : pair s i j [] (a.reverse ++ s j) = t := by
    funext k
    by_cases hi : k = i
    · subst k; simp [pair,out]
    by_cases hj : k = j
    · subst k; simp [pair,ne.symm,dst]
    simp [pair,hi,hj,side k hi hj]
  simpa only [h,h'] using transfer s i j ne a (s j)

private theorem restoreI (g : Layout) (s : Mem) (x y w c : List Bool) :
    Exec (restore 26 g.i) (mem g s [] [] x.reverse y w c)
      (mem g s x [] [] y w c) (3*x.length + 1) := by
  have ne : (26 : PortId) ≠ g.i := by
    intro e; have := g.hi; rw [← e] at this; revert this; decide
  have h := move (mem g s [] [] x.reverse y w c) (mem g s x [] [] y w c) 26 g.i ne
    (raw x.reverse) (at26 ..) (at26 ..) (by rw [atI,atI]; simp [raw])
    (by intro k hk hki; simp [mem,hk,hki])
  simpa only [raw,List.length_map,List.length_reverse] using h

private theorem restoreJ (g : Layout) (s : Mem) (x y w c : List Bool) :
    Exec (restore 27 g.j) (mem g s x [] [] y.reverse w c)
      (mem g s x y [] [] w c) (3*y.length + 1) := by
  have ne : (27 : PortId) ≠ g.j := by
    intro e; have := g.hj; rw [← e] at this; revert this; decide
  have h := move (mem g s x [] [] y.reverse w c) (mem g s x y [] [] w c) 27 g.j ne
    (raw y.reverse) (at27 ..) (at27 ..) (by rw [atJ,atJ]; simp [raw])
    (by intro k hk hkj; simp [mem,hk,hkj])
  simpa only [raw,List.length_map,List.length_reverse] using h

private theorem send (s : Mem) (z : PortId) (w : List Bool) (hz : (28 : PortId) ≠ z)
    (blank : s 28 = []) :
    Exec (restore 28 z) (update s 28 (raw w.reverse))
      (update s z (raw w ++ s z)) (3*w.length+1) := by
  have h := move (update s 28 (raw w.reverse)) (update s z (raw w ++ s z)) 28 z hz
    (raw w.reverse) (by simp) (by simp [hz,blank]) (by simp [hz.symm,raw])
    (by intro k h1 h2; simp [h1,h2])
  simpa only [raw,List.length_map,List.length_reverse] using h

private def output (sub : Bool) (w : List Bool) (c : Bool) : List Symbol :=
  if sub then some c :: raw w else raw (w ++ lastBit c)

private theorem finalBit (s : Mem) (z : PortId) (w : List Bool) (c : Bool)
    (ne : (28 : PortId) ≠ z) :
    Exec (if c then .push z (some true) else .skip) (update s 28 (raw w.reverse))
      (update (update s z (raw (lastBit c) ++ s z)) 28 (raw w.reverse)) 1 := by
  cases c with
  | false =>
    simp only [lastBit,Bool.false_eq_true,if_false,raw,List.map_nil,List.nil_append,update_eq_self]
    exact .skip
  | true =>
    have eq : pushAt (update s 28 (raw w.reverse)) z (some true) =
        update (update s z (raw (lastBit true) ++ s z)) 28 (raw w.reverse) := by
      funext k
      by_cases hk : k = 28
      · subst k; simp [pushAt,ne]
      by_cases h : k = z
      · subst k; simp [pushAt,ne.symm,lastBit,raw]
      simp [pushAt,h,hk]
    rw [← eq]
    exact .push

private theorem finish_run (s : Mem) (z : PortId) (sub : Bool) (w : List Bool) (c : Bool)
    (hz : z.val < 26) (h28 : s 28 = []) (h31 : s 31 = []) :
    Exec (finish sub z) (update (update s 28 (raw w.reverse)) 31 [some c])
      (update s z (output sub w c ++ s z)) (1+((3*w.length+1)+1)) := by
  have ne : (28 : PortId) ≠ z := by intro e; rw [← e] at hz; revert hz; decide
  have drop : dropAt (update (update s 28 (raw w.reverse)) 31 [some c]) 31 =
      update s 28 (raw w.reverse) := by
    funext k
    by_cases hk : k = 31
    · subst k; simp [dropAt,h31]
    simp [dropAt,hk]
  unfold finish
  refine Exec.take ?_
  rw [drop,update_self]
  change Exec (if sub then restore 28 z ;;ₕ .push z (some c)
        else (if c then .push z (some true) else .skip) ;;ₕ restore 28 z) _ _ _
  cases sub with
  | true =>
    have eq : pushAt (update s z (raw w ++ s z)) z (some c) =
        update s z (output true w c ++ s z) := by simp [pushAt,output]
    rw [← eq]
    exact .seq (send s z w ne h28) .push
  | false =>
    have h := Exec.seq (finalBit s z w c ne)
      (send (update s z (raw (lastBit c) ++ s z)) z w ne (by simp [ne,h28]))
    rw [Nat.add_comm 1 (3*w.length+1)] at h
    simpa [raw,output] using h

private theorem mem_eq (s : Mem) (g : Layout) (x y w c : List Bool)
    (hx : s g.i = raw x) (hy : s g.j = raw y)
    (blank : ∀ k : PortId, 26 ≤ k.val → s k = []) :
    mem g s x y [] [] w c = update (update s 28 (raw w)) 31 (raw c) := by
  funext k
  by_cases h31 : k = 31
  · subst k; rw [at31,update_self]
  by_cases h28 : k = 28
  · subst k; rw [at28,update_of_ne h31,update_self]
  rw [update_of_ne h31, update_of_ne h28]
  by_cases h26 : k = 26
  · subst k; rw [at26,blank 26 (by decide)]; rfl
  by_cases h27 : k = 27
  · subst k; rw [at27,blank 27 (by decide)]; rfl
  by_cases hi : k = g.i
  · subst k; rw [atI,hx]
  by_cases hj : k = g.j
  · subst k; rw [atJ,hy]
  simp [mem,hi,hj,h26,h27,h28,h31]

private theorem run_exec (s : Mem) (sub : Bool) (i j z : PortId) (x y : List Bool)
    (ij : i ≠ j) (hi : i.val < 26) (hj : j.val < 26) (hz : z.val < 26)
    (hx : s i = raw x) (hy : s j = raw y) (blank : ∀ k : PortId, 26 ≤ k.val → s k = []) :
    let q := result sub x y false
    Exec (run sub i j z) s (update s z (output sub q.1 q.2 ++ s z)) (100*(x.length+y.length+1)) := by
  intro q
  let g : Layout := ⟨i,j,ij,hi,hj⟩
  have h28 := blank 28 (by decide)
  have h31 := blank 31 (by decide)
  have start : Exec (.push 31 (some false)) s (mem g s x y [] [] [] [false]) 1 := by
    rw [mem_eq s g x y _ _ hx hy blank]
    have eq : update s 28 (raw []) = s := by
      change update s 28 [] = s
      rw [← h28, update_eq_self]
    rw [eq]
    have push : pushAt s 31 (some false) = update s 31 (raw [false]) := by
      rw [pushAt,h31]
      rfl
    rw [← push]
    exact .push
  obtain ⟨t,m,n,mn,first,last⟩ := sweep_run g s sub x y [] [] [] false
  simp only [List.append_nil] at last
  have post := finish_run s z sub q.1 q.2 hz h28 h31
  rw [show [some q.2] = raw [q.2] by rfl, ← mem_eq s g x y q.1.reverse [q.2] hx hy blank] at post
  have u := restoreI g s x y.reverse q.1.reverse [q.2]
  have v := restoreJ g s x y q.1.reverse [q.2]
  have bound : q.1.length ≤ x.length+y.length := result_le _ _ _ _
  exact (Exec.seq start (.seq (.seq first last) (.seq u (.seq v post)))).weaken (by omega)

/-- Explicit separation of the destination gives both input stacks back. -/
theorem preserved (s : Mem) (sub : Bool) (i j z : PortId) (x y : List Bool)
    (ij : i ≠ j) (iz : i ≠ z) (jz : j ≠ z)
    (hi : i.val < 26) (hj : j.val < 26) (hz : z.val < 26)
    (hx : s i = raw x) (hy : s j = raw y) (blank : ∀ k : PortId, 26 ≤ k.val → s k = []) :
    let q := result sub x y false
    let t := update s z (output sub q.1 q.2 ++ s z)
    Exec (run sub i j z) s t (100*(x.length+y.length+1)) ∧ t i = s i ∧ t j = s j :=
  ⟨run_exec s sub i j z x y ij hi hj hz hx hy blank,
    update_of_ne iz _ _, update_of_ne jz _ _⟩

end ALU

/-- Read both little-endian inputs, restore them and prepend the exact
adder output, including a final carry precisely when present. -/
theorem addCmd_exec (s : Mem) (i j z : PortId) (x y : List Bool)
    (ij : i ≠ j) (iz : i ≠ z) (jz : j ≠ z)
    (hi : i.val < 26) (hj : j.val < 26) (hz : z.val < 26)
    (hx : s i = raw x) (hy : s j = raw y) (blank : ∀ k : PortId, 26 ≤ k.val → s k = []) :
    Exec (addCmd i j z) s (update s z (raw (PEJ3BitAdd.add x y) ++ s z))
      (100*(x.length+y.length+1)) := by
  have h := (ALU.preserved s false i j z x y ij iz jz hi hj hz hx hy blank).1
  simpa only [ALU.output,Bool.false_eq_true,if_false,ALU.sum_result,PEJ3BitAdd.add,addCmd] using h

/-- Padded subtraction preserves all magnitude digits, including high
zeroes. The bit at the top of the destination is the final borrow. -/
theorem subCmd_exec (s : Mem) (i j z : PortId) (x y : List Bool)
    (ij : i ≠ j) (iz : i ≠ z) (jz : j ≠ z)
    (hi : i.val < 26) (hj : j.val < 26) (hz : z.val < 26)
    (hx : s i = raw x) (hy : s j = raw y) (blank : ∀ k : PortId, 26 ≤ k.val → s k = []) :
    Exec (subCmd i j z) s (update s z (some (trial x y).2 :: (raw (trial x y).1 ++ s z)))
      (100*(x.length+y.length+1)) := by
  have h := (ALU.preserved s true i j z x y ij iz jz hi hj hz hx hy blank).1
  simpa only [ALU.output,if_true,ALU.sub_result,List.cons_append,subCmd,trial] using h

end CoconutDecember.PEJ5NativeHeadPrepare

namespace CoconutDecember.PEJ5NativeHeadPrepare
open PEJ5WindowMachineTime EntryMachine Function
open PEJ3BitMultiply (mul mul_length_le)
open PEJ3BitAdd (add add_length_le)
open PEJ3BirthValueTape (SignedWord)

namespace ProductWork

def flip (i j : PortId) : Cmd :=
  .loop i Option.isSome (.take i fun t => .push j (t.getD none))

def wipe (i : PortId) : Cmd :=
  .loop i Option.isSome (.take i fun _ => .skip)

def send (i j : PortId) := flip i 23 ;;ₕ flip 23 j

/-- One multiplier digit. Keep the shifted accumulator on 21, use 22
for the new sum and 23 only to turn that sum back around. -/
def digitCmd (i : PortId) (b : Bool) : Cmd :=
  .push 21 (some false) ;;ₕ
    if b then addCmd i 21 22 ;;ₕ wipe 21 ;;ₕ send 22 21 else .skip

def advance (i j : PortId) : Cmd :=
  .take 20 fun b => .push j (b.getD none) ;;ₕ digitCmd i (ALU.digit b)

def iterate (i j : PortId) := Cmd.loop 20 Option.isSome (advance i j)

def diffCmd (i j z : PortId) : Cmd :=
  subCmd i j 20 ;;ₕ .take 20 fun t =>
    if ALU.digit t then
      wipe 20 ;;ₕ subCmd j i z ;;ₕ .take z fun _ => .push z (some true)
    else send 20 z ;;ₕ .push z (some false)

def signedBody (i j z : PortId) (a b : Bool) : Cmd :=
  if a = !b then
    if a then diffCmd j i z else diffCmd i j z
  else addCmd i j z ;;ₕ .push z (some a)

end ProductWork
open ProductWork

def mulCmd (i j z : PortId) : Cmd :=
  flip j 20 ;;ₕ ProductWork.iterate i j ;;ₕ send 21 z

def signedCmd (i j z : PortId) : Cmd :=
  .take i fun x => .take j fun y =>
    signedBody i j z (ALU.digit x) (ALU.digit y) ;;ₕ
    .push j (y.getD none) ;;ₕ .push i (x.getD none)

end CoconutDecember.PEJ5NativeHeadPrepare

namespace CoconutDecember.PEJ5NativeHeadPrepare
open PEJ5WindowMachineTime EntryMachine Function
open PEJ3BitMultiply (mul mul_length_le)
open PEJ3BitAdd (add add_length_le)
open PEJ3BirthValueTape (SignedWord)

namespace ProductWork

theorem flip_exec (s : Mem) (i j : PortId) (ij : i ≠ j) (xs : List Bool) (hi : s i = raw xs) :
    Exec (flip i j) s (update (update s i []) j (raw xs.reverse ++ s j)) (3*xs.length+1) := by
  induction xs generalizing s with
  | nil =>
    have e : update s i [] = s := by rw [show [] = s i from hi.symm,update_eq_self]
    rw [e,show raw ([] : List Bool).reverse ++ s j = s j by rfl,update_eq_self]
    exact Exec.stop (by rw [hi]; rfl)
  | cons b xs ih =>
    let t := pushAt (dropAt s i) j (some b)
    have ht : t i = raw xs := by simp [t,pushAt,dropAt,ij,hi,raw]
    have h : t j = some b :: s j := by simp [t,pushAt,dropAt,Ne.symm ij]
    have e : update (update t i []) j (raw xs.reverse ++ t j) =
        update (update s i []) j (raw (b::xs).reverse ++ s j) := by
      rw [h]
      funext k
      by_cases hj : k = j
      · subst k
        simp [raw]
      by_cases hk : k = i
      · simp [hk,ij]
      simp [hj,hk,t,pushAt,dropAt]
    rw [← e,show 3*(b::xs).length+1 = 1+(1+1)+(3*xs.length+1) by simp; omega]
    refine Exec.more (by rw [hi]; rfl) ?_ (ih t ht)
    apply Exec.take
    rw [show (s i).head? = some (some b) by rw [hi]; rfl]
    exact Exec.push

theorem wipe_exec (s : Mem) (i : PortId) (xs : List Bool) (hi : s i = raw xs) :
    Exec (wipe i) s (update s i []) (3*xs.length+1) := by
  induction xs generalizing s with
  | nil =>
    rw [show [] = s i from hi.symm,update_eq_self]
    exact Exec.stop (by rw [hi]; rfl)
  | cons b xs ih =>
    have h : dropAt s i i = raw xs := by simp [dropAt,hi,raw]
    have e : update (dropAt s i) i [] = update s i [] := by simp [dropAt]
    rw [← e,show 3*(b::xs).length+1 = 1+(1+1)+(3*xs.length+1) by simp; omega]
    exact Exec.more (by rw [hi]; rfl) (Exec.take Exec.skip) (ih _ h)

theorem send_exec (s : Mem) (i j : PortId) (ij : i ≠ j) (ii : i ≠ 23) (jj : j ≠ 23)
    (xs : List Bool) (hi : s i = raw xs) (blank : s 23 = []) :
    Exec (send i j) s (update (update s i []) j (raw xs ++ s j)) (6*xs.length+2) := by
  have left := flip_exec s i 23 ii xs hi
  rw [blank,List.append_nil] at left
  let t := update (update s i []) 23 (raw xs.reverse)
  have right := flip_exec t 23 j (Ne.symm jj) xs.reverse (by simp [t])
  have e : update t 23 [] = update s i [] := by
    have h : update s i [] 23 = [] := by simp [Ne.symm ii,blank]
    unfold t
    rw [update_idem]
    exact (congrArg (update (update s i []) 23) h.symm).trans (update_eq_self ..)
  have h : t j = s j := by simp [t,jj,Ne.symm ij]
  rw [e,h,List.reverse_reverse,List.length_reverse] at right
  rw [show 6*xs.length+2 = (3*xs.length+1)+(3*xs.length+1) by omega]
  exact Exec.seq left right

end ProductWork

section
open ProductWork

namespace ProductWork

theorem digit_exec (s : Mem) (i : PortId) (hi : i.val < 20)
    (x a : List Bool) (b : Bool) (hx : s i = raw x) (blank : ∀ k : PortId, 21 ≤ k.val → s k = []) :
    let y := false :: a
    Exec (digitCmd i b) (update s 21 (raw a))
      (update s 21 (raw (if b then add x y else y))) (150*(x.length+a.length+2)) := by
  intro y
  let t := update s 21 (raw y)
  have push : Exec (.push 21 (some false)) (update s 21 (raw a)) t 1 := by
    have e : pushAt (update s 21 (raw a)) 21 (some false) = t := by
      simp [pushAt,t,y,raw]
    rw [← e]
    exact Exec.push
  cases b with
  | false =>
    simpa only [digitCmd,Bool.false_eq_true,if_false] using
      (Exec.seq push Exec.skip).weaken (show 1+1 ≤ 150*(x.length+a.length+2) by omega)
  | true =>
    have h21 : i ≠ 21 := by intro he; have ev := congrArg Fin.val he; norm_num at ev; omega
    have h22 : i ≠ 22 := by intro he; have ev := congrArg Fin.val he; norm_num at ev; omega
    have plus := addCmd_exec t i 21 22 x y h21 h22 (by decide) (by omega) (by decide) (by decide)
      (by simp [t,h21,hx]) (by simp [t]) (by
        intro k hk
        have ne : k ≠ 21 := by intro he; have ev := congrArg Fin.val he; norm_num at ev; omega
        simp [t,ne,blank k (by omega)])
    rw [show t 22 = [] by simp [t,blank 22 (by decide)],List.append_nil] at plus
    let u := update t 22 (raw (add x y))
    have clear := wipe_exec u 21 y (by simp [u,t])
    have eq : update u 21 [] = update s 22 (raw (add x y)) := by
      funext k
      by_cases hk : k = 21
      · subst k
        simp [blank 21 (by decide)]
      simp [hk,u,t,update_apply]
    rw [eq] at clear
    have sendSum := send_exec (update s 22 (raw (add x y))) 22 21
      (by decide) (by decide) (by decide) (add x y) (by simp) (by simp [blank 23 (by decide)])
    rw [update_idem,show update s 22 [] = s by rw [← blank 22 (by decide),update_eq_self],
        show update s 22 (raw (add x y)) 21 = [] by simp [blank 21 (by decide)],
        List.append_nil] at sendSum
    refine Exec.weaken (Exec.seq push (Exec.seq plus (Exec.seq clear sendSum))) ?_
    have l := add_length_le x y
    have yl : y.length = a.length+1 := rfl
    omega
end ProductWork

namespace ProductWork

def context (s : Mem) (j : PortId) (r d : List Bool) :=
  update (update s j (raw d)) 20 (raw r)

def state (s : Mem) (j : PortId) (x r d : List Bool) :=
  update (context s j r d) 21 (raw (mul x d))

private theorem moveHead (s : Mem) (j : PortId) (hj : j.val < 20)
    (x r d : List Bool) (b : Bool) :
    pushAt (dropAt (state s j x (b::r) d) 20) j (some b) =
      update (context s j r (b::d)) 21 (raw (mul x d)) := by
  have h20 : j ≠ 20 := by intro he; have ev := congrArg Fin.val he; norm_num at ev; omega
  have h21 : j ≠ 21 := by intro he; have ev := congrArg Fin.val he; norm_num at ev; omega
  funext k
  by_cases hk : k = j
  · subst k
    simp [state,context,pushAt,dropAt,h20,h21,raw]
  by_cases k20 : k = 20
  · subst k
    simp [state,context,pushAt,dropAt,Ne.symm h20,raw]
  simp [state,context,pushAt,dropAt,hk,k20,update_apply]

theorem iterate_exec (s : Mem) (i j : PortId) (x r d : List Bool) (N : ℕ)
    (ij : i ≠ j) (hi : i.val < 20) (hj : j.val < 20)
    (hx : s i = raw x) (blank : ∀ k : PortId, 20 ≤ k.val → s k = [])
    (total : r.length+d.length = N) :
    Exec (ProductWork.iterate i j) (state s j x r d)
      (state s j x [] (r.reverse ++ d)) (500*(x.length+N+1)*r.length+1) := by
  induction r generalizing d with
  | nil =>
    simp only [List.length_nil,List.reverse_nil,List.nil_append,Nat.mul_zero,Nat.zero_add]
    exact Exec.stop (by simp [state,context,raw])
  | cons b r ih =>
    have ih' := ih (b::d) (by simp only [List.length_cons] at total ⊢; omega)
    rw [List.reverse_cons,List.append_assoc,List.singleton_append]
    have act := digit_exec (context s j r (b::d)) i hi x (mul x d) b
      (by simp [context,show i ≠ 20 by intro he; have ev := congrArg Fin.val he; norm_num at ev; omega,ij,hx]) (by
        intro k hk
        simp [context,show k ≠ 20 by intro he; have ev := congrArg Fin.val he; norm_num at ev; omega,show k ≠ j by intro he; subst k; omega,blank k (by omega)])
    have hstep : Exec (advance i j) (state s j x (b::r) d) (state s j x r (b::d))
        (1+(1+150*(x.length+(mul x d).length+2))) := by
      apply Exec.take
      rw [show (state s j x (b::r) d 20).head? = some (some b) by simp [state,context,raw]]
      refine Exec.seq Exec.push ?_
      change Exec (digitCmd i b) (pushAt _ j (some b)) _ _
      rw [moveHead s j hj]
      simpa only [state,mul] using act
    refine Exec.weaken (Exec.more (by simp [state,context,raw]) hstep ih') ?_
    have m := mul_length_le x d
    simp only [List.length_cons,Nat.mul_add,Nat.mul_one] at total ⊢
    omega
end ProductWork

theorem mulCmd_exec (s : Mem) (i j z : PortId) (x y : List Bool)
    (ij : i ≠ j) (_iz : i ≠ z) (_jz : j ≠ z)
    (hi : i.val < 20) (hj : j.val < 20) (hz : z.val < 20)
    (hx : s i = raw x) (hy : s j = raw y)
    (blank : ∀ k : PortId, 20 ≤ k.val → s k = []) :
    Exec (mulCmd i j z) s (update s z (raw (mul x y) ++ s z)) (2000*(x.length+y.length+1)^2) := by
  have start := flip_exec s j 20 (by intro he; have ev := congrArg Fin.val he; norm_num at ev; omega) y hy
  rw [blank 20 (by decide),List.append_nil] at start
  have go := iterate_exec s i j x y.reverse [] y.length ij hi hj hx blank (by simp)
  have entry : state s j x y.reverse [] = update (update s j []) 20 (raw y.reverse) := by
    have h : context s j y.reverse [] 21 = [] := by
      simp [context,show (21 : PortId) ≠ j by intro he; have ev := congrArg Fin.val he; norm_num at ev; omega,blank 21 (by decide)]
    change update (context s j y.reverse []) 21 [] = context s j y.reverse []
    exact (congrArg (update (context s j y.reverse []) 21) h.symm).trans (update_eq_self ..)
  have finish : context s j [] y = s := by
    change update (update s j (raw y)) 20 [] = s
    rw [←hy,update_eq_self,←blank 20 (by decide),update_eq_self]
  rw [entry,List.reverse_reverse,List.append_nil,List.length_reverse,state,finish] at go
  have z21 : z ≠ 21 := by intro he; have ev := congrArg Fin.val he; norm_num at ev; omega
  have last := send_exec (update s 21 (raw (mul x y))) 21 z (Ne.symm z21)
    (by decide) (by intro he; have ev := congrArg Fin.val he; norm_num at ev; omega) (mul x y) (by simp) (by simp [blank 23 (by decide)])
  rw [update_idem,show update s 21 [] = s by rw [←blank 21 (by decide),update_eq_self],
    show update s 21 (raw (mul x y)) z = s z by simp [z21]] at last
  refine Exec.weaken (Exec.seq start (Exec.seq go last)) ?_
  have ml := mul_length_le x y
  have bound := Nat.mul_le_mul_left (500*(x.length+y.length+1))
    (show y.length ≤ x.length+y.length+1 by omega)
  have square : x.length+y.length+1 ≤ (x.length+y.length+1)^2 := by
    rw [pow_two]
    exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  rw [Nat.mul_assoc 500 _ (x.length+y.length+1),←pow_two] at bound
  omega


namespace ProductWork
open private align align_spec diff from PEJ3SignedSubtract

private theorem trial_width (x y : List Bool) : (trial x y).1.length = max x.length y.length := by
  obtain ⟨l,r,_⟩ := align_spec x y
  exact (PEJ3BitSubtract.subtract_spec _ _ false (l.trans r.symm)).1.trans l

private theorem swapped (x y : List Bool) :
    (align y x).1 = (align x y).2 ∧ (align y x).2 = (align x y).1 := by
  induction x generalizing y with
  | nil => cases y <;> exact ⟨rfl,rfl⟩
  | cons b xs ih =>
    cases y with
    | nil => exact ⟨rfl,rfl⟩
    | cons c ys => simp [align,(ih ys).1,(ih ys).2]

private theorem diff_trial (x y : List Bool) :
    diff x y = if (trial x y).2 then (true,(trial y x).1) else (false,(trial x y).1) := by
  simp only [diff,trial,(swapped x y).1,(swapped x y).2]

theorem diff_exec (s : Mem) (i j z : PortId) (x y : List Bool)
    (ij : i ≠ j) (iz : i ≠ z) (jz : j ≠ z)
    (hi : i.val < 20) (hj : j.val < 20) (hz : z.val < 20)
    (hx : s i = raw x) (hy : s j = raw y)
    (blank : ∀ k : PortId, 20 ≤ k.val → s k = []) :
    Exec (diffCmd i j z) s (update s z (raw ((diff x y).1 :: (diff x y).2) ++ s z))
      (300*(x.length+y.length+1)) := by
  have i20 : i ≠ 20 := by intro he; subst i; exact absurd hi (by decide)
  have j20 : j ≠ 20 := by intro he; subst j; exact absurd hj (by decide)
  have z20 : z ≠ 20 := by intro he; subst z; exact absurd hz (by decide)
  have z23 : z ≠ 23 := by intro he; subst z; exact absurd hz (by decide)
  have b20 : s 20 = [] := blank 20 (by decide)
  have clean : ∀ k : PortId, 26 ≤ k.val → s k = [] := fun k hk => blank k (by omega)
  have start := subCmd_exec s i j 20 x y ij i20 j20 (by omega) (by omega) (by decide) hx hy clean
  rw [b20,List.append_nil] at start
  let a := (trial x y).1
  let t := update s 20 (raw a)
  have undo : update t 20 [] = s := by
    unfold t
    rw [update_idem,←b20,update_eq_self]
  have size : a.length = max x.length y.length := trial_width x y
  rw [diff_trial]
  cases h : (trial x y).2 with
  | false =>
    have write := send_exec t 20 z (Ne.symm z20) (by decide) z23 a (by simp [t])
      (by simp [t,blank 23 (by decide)])
    rw [undo,show t z = s z by simp [t,z20]] at write
    have out : Exec (.push z (some false)) (update s z (raw a ++ s z))
        (update s z (raw (false :: a) ++ s z)) 1 := by
      have e : pushAt (update s z (raw a ++ s z)) z (some false) =
          update s z (raw (false :: a) ++ s z) := by simp [pushAt,raw]
      rw [←e]
      exact Exec.push
    rw [h] at start
    refine Exec.weaken (Exec.seq start (Exec.take (n := (6*a.length+2)+1) ?_)) ?_
    · simp only [dropAt,update_self,update_idem,List.tail_cons,List.head?_cons]
      exact Exec.seq write out
    · omega
  | true =>
    have clear := wipe_exec t 20 a (by simp [t])
    rw [undo] at clear
    have retry := subCmd_exec s j i z y x (Ne.symm ij) jz iz (by omega) (by omega) (by omega) hy hx clean
    have out : Exec (.take z (fun _ => .push z (some true)))
        (update s z (some (trial y x).2 :: (raw (trial y x).1 ++ s z)))
        (update s z (raw (true :: (trial y x).1) ++ s z)) (1+1) := by
      apply Exec.take
      simp only [dropAt,update_self,update_idem,List.tail_cons]
      have e : pushAt (update s z (raw (trial y x).1 ++ s z)) z (some true) =
          update s z (raw (true :: (trial y x).1) ++ s z) := by simp [pushAt,raw]
      rw [←e]
      exact Exec.push
    rw [h] at start
    refine Exec.weaken (Exec.seq start (Exec.take
      (n := (3*a.length+1)+(100*(y.length+x.length+1)+(1+1))) ?_)) ?_
    · simp only [dropAt,update_self,update_idem,List.tail_cons,List.head?_cons]
      exact Exec.seq clear (Exec.seq retry out)
    · omega

theorem body_exec (s : Mem) (i j z : PortId) (x y : List Bool) (a b : Bool)
    (ij : i ≠ j) (iz : i ≠ z) (jz : j ≠ z)
    (hi : i.val < 20) (hj : j.val < 20) (hz : z.val < 20)
    (hx : s i = raw x) (hy : s j = raw y)
    (blank : ∀ k : PortId, 20 ≤ k.val → s k = []) :
    let r := PEJ3SignedSubtract.sub a x (!b) y
    Exec (signedBody i j z a b) s (update s z (raw (r.1 :: r.2) ++ s z)) (300*(x.length+y.length+1)) := by
  dsimp only [signedBody,PEJ3SignedSubtract.sub]
  split
  · split
    · rw [Nat.add_comm x.length y.length]
      exact diff_exec s j i z y x (Ne.symm ij) jz iz hj hi hz hy hx blank
    · exact diff_exec s i j z x y ij iz jz hi hj hz hx hy blank
  · have sum := addCmd_exec s i j z x y ij iz jz (by omega) (by omega) (by omega)
      hx hy (fun k hk => blank k (by omega))
    have out : Exec (.push z (some a)) (update s z (raw (add x y) ++ s z))
        (update s z (raw (a :: add x y) ++ s z)) 1 := by
      have e : pushAt (update s z (raw (add x y) ++ s z)) z (some a) =
          update s z (raw (a :: add x y) ++ s z) := by simp [pushAt,raw]
      rw [←e]
      exact Exec.push
    exact Exec.weaken (Exec.seq sum out) (by omega)

end ProductWork

theorem signedCmd_exec (s : Mem) (i j z : PortId) (x y : SignedWord)
    (ij : i ≠ j) (iz : i ≠ z) (jz : j ≠ z)
    (hi : i.val < 20) (hj : j.val < 20) (hz : z.val < 20)
    (hx : s i = raw (x.1::x.2)) (hy : s j = raw (y.1::y.2))
    (blank : ∀ k : PortId, 20 ≤ k.val → s k = []) :
    let r := PEJ3SignedSubtract.sub x.1 x.2 (!y.1) y.2
    Exec (signedCmd i j z) s (update s z (raw (r.1::r.2) ++ s z))
      (2000*(x.2.length+y.2.length+1)^2) := by
  intro r
  let t := dropAt (dropAt s i) j
  have tx : t i = raw x.2 := by simp [t,dropAt,ij,hx,raw]
  have ty : t j = raw y.2 := by simp [t,dropAt,Ne.symm ij,hy,raw]
  have clean : ∀ k : PortId, 20 ≤ k.val → t k = [] := by
    intro k hk
    simp [t,dropAt,show k ≠ i by intro he; subst k; omega,show k ≠ j by intro he; subst k; omega,blank k hk]
  have body := body_exec t i j z x.2 y.2 x.1 y.1
    ij iz jz hi hj hz tx ty clean
  let res := raw (r.1::r.2) ++ t z
  have restore : pushAt (pushAt (update t z res) j (some y.1)) i (some x.1) =
      update s z (raw (r.1::r.2) ++ s z) := by
    have tz : t z = s z := by simp [t,dropAt,Ne.symm iz,Ne.symm jz]
    funext k
    by_cases ki : k = i
    · subst k
      simp [pushAt,ij,iz,tx,hx,raw]
    by_cases kj : k = j
    · subst k
      simp [pushAt,Ne.symm ij,jz,ty,hy,raw]
    by_cases kz : k = z
    · subst k
      simp [pushAt,Ne.symm iz,Ne.symm jz,res,tz]
    simp [pushAt,dropAt,t,ki,kj,kz]
  rw [←restore]
  refine Exec.weaken (m := 1+(1+(300*(x.2.length+y.2.length+1)+(1+1)))) ?_ ?_
  · apply Exec.take
    apply Exec.take
    rw [show (s i).head? = some (some x.1) by rw [hx]; rfl,
        show (dropAt s i j).head? = some (some y.1) by simp [dropAt,Ne.symm ij,hy,raw]]
    exact Exec.seq body (Exec.seq Exec.push Exec.push)
  · have sq : x.2.length+y.2.length+1 ≤ (x.2.length+y.2.length+1)^2 := by
      rw [pow_two]
      exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    omega

end
end CoconutDecember.PEJ5NativeHeadPrepare

namespace CoconutDecember.PEJ5NativeHeadPrepare
open PEJ5WindowMachineTime EntryMachine Function
open PEJ3CacheRoundCodes (RationalWord)

def magIn (x : RationalWord) := raw (x.numerator.1 :: x.numerator.2)

def accAt (s : Mem) (x : RationalWord) := update (update s 6 (magIn x)) 7 (raw x.denominator)

def argsAt (s : Mem) (x : RationalWord) := update (update s 8 (magIn x)) 9 (raw x.denominator)

namespace MacWork
open ProductWork

def literal (k : PortId) : List Bool → Cmd
  | [] => .skip
  | b :: bits => literal k bits ;;ₕ .push k (some b)

def body (w : RationalWord) (xSign aSign : Bool) : Cmd :=
  literal 10 w.numerator.2 ;;ₕ literal 11 w.denominator ;;ₕ
  mulCmd 10 8 12 ;;ₕ mulCmd 11 9 13 ;;ₕ
  mulCmd 12 7 16 ;;ₕ mulCmd 6 13 17 ;;ₕ mulCmd 13 7 18 ;;ₕ
  wipe 6 ;;ₕ wipe 7 ;;ₕ
  .push 16 (some (Bool.xor w.numerator.1 xSign)) ;;ₕ .push 17 (some aSign) ;;ₕ
  signedCmd 16 17 6 ;;ₕ send 18 7 ;;ₕ
  wipe 17 ;;ₕ wipe 16 ;;ₕ wipe 13 ;;ₕ wipe 12 ;;ₕ
  wipe 11 ;;ₕ wipe 10 ;;ₕ wipe 9 ;;ₕ wipe 8

end MacWork

def macCmd (w : RationalWord) : Cmd :=
  .take 8 fun x => .take 6 fun a => MacWork.body w (ALU.digit x) (ALU.digit a)

open PEJ3BitMultiply (mul mul_length_le)
open PEJ3BirthValueTape (SignedWord)
open PEJ5WindowMachineTime.LayerOutputResidual (Fits)
open private wordProduct wordSum from PEJ3AffineToBirthCache

namespace MacWork
open ProductWork

private theorem literal_exec (s : Mem) (i : PortId) (x : List Bool) (h : s i = []) :
    Exec (literal i x) s (update s i (raw x)) (x.length+1) := by
  induction x with
  | nil =>
    have e : update s i [] = s := by rw [←h,update_eq_self]
    change Exec .skip s (update s i []) 1
    rw [e]
    exact Exec.skip
  | cons b xs ih =>
    have e : pushAt (update s i (raw xs)) i (some b) = update s i (raw (b::xs)) := by
      simp [pushAt,raw]
    rw [←e]
    exact Exec.seq ih Exec.push

private def Clean (s : Mem) := ∀ k : PortId, 20 ≤ k.val → s k = []

private theorem Clean.put {s : Mem} (c : Clean s) {i : PortId} (hi : i.val < 20) (w : List Symbol) :
    Clean (update s i w) := by
  intro k hk
  have e : k ≠ i := by intro h; subst k; omega
  simpa [e] using c k hk

private def budget (B : ℕ) := 400000*(B+1)^2

private theorem lin {B n : ℕ} (h : n ≤ 100*(B+1)) : n ≤ budget B := by
  have hh : B+1 ≤ (B+1)^2 := by
    rw [pow_two]
    exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  unfold budget
  omega

private theorem quad {B n : ℕ} (h : n ≤ 14*(B+1)) : 2000*n^2 ≤ budget B := by
  have hh := Nat.pow_le_pow_left h 2
  rw [mul_pow] at hh
  unfold budget
  omega

private theorem prod (s : Mem) (i j z : PortId) (x y : List Bool) (B : ℕ)
    (ij : i ≠ j) (iz : i ≠ z) (jz : j ≠ z) (hi : i.val < 20) (hj : j.val < 20) (hz : z.val < 20)
    (hx : s i = raw x) (hy : s j = raw y) (blank : s z = []) (hc : Clean s)
    (le : x.length+y.length+1 ≤ 14*(B+1)) :
    Exec (mulCmd i j z) s (update s z (raw (mul x y))) (budget B) := by
  have h := mulCmd_exec s i j z x y ij iz jz hi hj hz hx hy hc
  rw [blank,List.append_nil] at h
  exact h.weaken (quad le)

private theorem addSigned (s : Mem) (x y : SignedWord) (B : ℕ)
    (hx : s 16 = raw (x.1::x.2)) (hy : s 17 = raw (y.1::y.2)) (blank : s 6 = []) (hc : Clean s)
    (le : x.2.length+y.2.length+1 ≤ 14*(B+1)) :
    let r := PEJ3SignedSubtract.sub x.1 x.2 (!y.1) y.2
    Exec (signedCmd 16 17 6) s (update s 6 (raw (r.1::r.2))) (budget B) := by
  have h := signedCmd_exec s 16 17 6 x y (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hx hy hc
  dsimp only at h
  rw [blank,List.append_nil] at h
  exact h.weaken (quad le)

private theorem wipeAt (s : Mem) (i : PortId) (x : List Bool) (B : ℕ)
    (h : s i = raw x) (le : 3*x.length+1 ≤ 100*(B+1)) :
    Exec (wipe i) s (update s i []) (budget B) :=
  (wipe_exec s i x h).weaken (lin le)

private theorem tag (s : Mem) (i : PortId) (x : List Bool) (b : Bool)
    (h : s i = raw x) : Exec (.push i (some b)) s (update s i (raw (b :: x))) 1 := by
  have e : pushAt s i (some b) = update s i (raw (b::x)) := by rw [pushAt,h]; rfl
  rw [← e]
  exact Exec.push

private theorem ret (s : Mem) (x : List Bool) (B : ℕ)
    (h : s 18 = raw x) (blank : s 7 = []) (temp : s 23 = []) (le : 6*x.length+2 ≤ 100*(B+1)) :
    Exec (send 18 7) s (update (update s 18 []) 7 (raw x)) (budget B) := by
  have h := send_exec s 18 7 (by decide) (by decide) (by decide) x h temp
  rw [blank,List.append_nil] at h
  exact h.weaken (lin le)

end MacWork
open MacWork ProductWork

private theorem mac_count (n : ℕ) :
    n+(n+(n+(n+(n+(n+(n+(n+(n+(1+(1+(n+(n+(n+(n+(n+(n+(n+(n+(n+(n)))))))))))))))))))) ≤ 19*n+2 := by omega

set_option maxHeartbeats 4000000 in
theorem macCmd_exec (s : Mem) (w x a : RationalWord) (B : ℕ)
    (hw : Fits w B) (hx : Fits x B) (ha : Fits a B)
    (blank : ∀ k : PortId, 6 ≤ k.val → k.val ≠ 14 → k.val ≠ 15 → s k = []) :
    Exec (macCmd w) (argsAt (accAt s a) x) (accAt s (wordSum (wordProduct w x).word a).word)
      (10000000*(B+1)^2) := by
  let p := mul w.numerator.2 x.numerator.2
  let d := mul w.denominator x.denominator
  let l := mul p a.denominator
  let r := mul a.numerator.2 d
  let v := mul d a.denominator
  let neg := Bool.xor w.numerator.1 x.numerator.1
  let u := PEJ3SignedSubtract.sub neg l (!a.numerator.1) r
  have hp : p.length ≤ 3*B := (mul_length_le _ _).trans (by have := hw.1; have := hx.1; omega)
  have hd : d.length ≤ 3*B := (mul_length_le _ _).trans (by have := hw.2; have := hx.2; omega)
  have hl : l.length ≤ 5*B := (mul_length_le _ _).trans (by have := ha.2; omega)
  have hr : r.length ≤ 7*B := (mul_length_le _ _).trans (by have := ha.1; omega)
  have hv : v.length ≤ 5*B := (mul_length_le _ _).trans (by have := ha.2; omega)
  let s₀ := argsAt (accAt s a) x
  let s0 := dropAt (dropAt s₀ 8) 6
  have c0 : Clean s0 := by
    have c : Clean s := fun k h => blank k (by omega) (by omega) (by omega)
    exact (((((c.put (i := 6) (by decide) _).put (i := 7) (by decide) _).put
      (i := 8) (by decide) _).put (i := 9) (by decide) _).put (i := 8) (by decide) _).put
      (i := 6) (by decide) _
  obtain ⟨wn,wd⟩ := hw
  obtain ⟨xn,xd⟩ := hx
  obtain ⟨an,ad⟩ := ha
  have b6 : s0 6 = raw a.numerator.2 := by simp [s0,dropAt,s₀,argsAt,accAt,magIn,raw]
  have b7 : s0 7 = raw a.denominator := by simp [s0,dropAt,s₀,argsAt,accAt]
  have b8 : s0 8 = raw x.numerator.2 := by simp [s0,dropAt,s₀,argsAt,accAt,magIn,raw]
  have b9 : s0 9 = raw x.denominator := by simp [s0,dropAt,s₀,argsAt,accAt]
  have b10 : s0 10 = [] := by simp [s0,dropAt,s₀,argsAt,accAt,blank 10 (by decide) (by decide) (by decide)]
  have b11 : s0 11 = [] := by simp [s0,dropAt,s₀,argsAt,accAt,blank 11 (by decide) (by decide) (by decide)]
  have b12 : s0 12 = [] := by simp [s0,dropAt,s₀,argsAt,accAt,blank 12 (by decide) (by decide) (by decide)]
  have b13 : s0 13 = [] := by simp [s0,dropAt,s₀,argsAt,accAt,blank 13 (by decide) (by decide) (by decide)]
  have b16 : s0 16 = [] := by simp [s0,dropAt,s₀,argsAt,accAt,blank 16 (by decide) (by decide) (by decide)]
  have b17 : s0 17 = [] := by simp [s0,dropAt,s₀,argsAt,accAt,blank 17 (by decide) (by decide) (by decide)]
  have b18 : s0 18 = [] := by simp [s0,dropAt,s₀,argsAt,accAt,blank 18 (by decide) (by decide) (by decide)]
  let s1 := update s0 10 (raw w.numerator.2)
  have step1 := (literal_exec s0 10 w.numerator.2 (by simp [b10])).weaken
    (lin (B := B) (by omega))
  have c1 : Clean s1 := c0.put (i := 10) (by decide) _
  let s2 := update s1 11 (raw w.denominator)
  have step2 := (literal_exec s1 11 w.denominator (by simp [s1,b11])).weaken
    (lin (B := B) (by omega))
  have c2 : Clean s2 := c1.put (i := 11) (by decide) _
  let s3 := update s2 12 (raw p)
  have step3 := prod s2 10 8 12 w.numerator.2 x.numerator.2 B
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by simp [s2,s1]) (by simp [s2,s1,b8]) (by simp [s2,s1,b12]) c2 (by omega)
  have c3 : Clean s3 := c2.put (i := 12) (by decide) _
  let s4 := update s3 13 (raw d)
  have step4 := prod s3 11 9 13 w.denominator x.denominator B
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by simp [s3,s2]) (by simp [s3,s2,s1,b9]) (by simp [s3,s2,s1,b13]) c3 (by omega)
  have c4 : Clean s4 := c3.put (i := 13) (by decide) _
  let s5 := update s4 16 (raw l)
  have step5 := prod s4 12 7 16 p a.denominator B
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by simp [s4,s3]) (by simp [s4,s3,s2,s1,b7]) (by simp [s4,s3,s2,s1,b16]) c4 (by omega)
  have c5 : Clean s5 := c4.put (i := 16) (by decide) _
  let s6 := update s5 17 (raw r)
  have step6 := prod s5 6 13 17 a.numerator.2 d B
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by simp [s5,s4,s3,s2,s1,b6]) (by simp [s5,s4]) (by simp [s5,s4,s3,s2,s1,b17]) c5 (by omega)
  have c6 : Clean s6 := c5.put (i := 17) (by decide) _
  let s7 := update s6 18 (raw v)
  have step7 := prod s6 13 7 18 d a.denominator B
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by simp [s6,s5,s4]) (by simp [s6,s5,s4,s3,s2,s1,b7]) (by simp [s6,s5,s4,s3,s2,s1,b18]) c6 (by omega)
  have c7 : Clean s7 := c6.put (i := 18) (by decide) _
  let s8 := update s7 6 []
  have step8 := wipeAt s7 6 a.numerator.2 B (by simp [s7,s6,s5,s4,s3,s2,s1,b6]) (by omega)
  have c8 : Clean s8 := c7.put (i := 6) (by decide) _
  let s9 := update s8 7 []
  have step9 := wipeAt s8 7 a.denominator B (by simp [s8,s7,s6,s5,s4,s3,s2,s1,b7]) (by omega)
  have c9 : Clean s9 := c8.put (i := 7) (by decide) _
  let s10 := update s9 16 (raw (neg::l))
  have step10 := tag s9 16 l neg (by simp [s9,s8,s7,s6,s5])
  have c10 : Clean s10 := c9.put (i := 16) (by decide) _
  let s11 := update s10 17 (raw (a.numerator.1::r))
  have step11 := tag s10 17 r a.numerator.1 (by simp [s10,s9,s8,s7,s6])
  have c11 : Clean s11 := c10.put (i := 17) (by decide) _
  let s12 := update s11 6 (raw (u.1::u.2))
  have step12 := addSigned s11 (neg,l) (a.numerator.1,r) B (by simp [s11,s10]) (by simp [s11]) (by simp [s11,s10,s9,s8]) c11 (by dsimp; omega)
  have c12 : Clean s12 := c11.put (i := 6) (by decide) _
  let s13 := update (update s12 18 []) 7 (raw v)
  have step13 := MacWork.ret s12 v B (by simp [s12,s11,s10,s9,s8,s7]) (by simp [s12,s11,s10,s9]) (c12 23 (by decide)) (by omega)
  let s14 := update s13 17 []
  have step14 := wipeAt s13 17 (a.numerator.1::r) B (by simp [s13,s12,s11]) (by simp only [List.length_cons]; omega)
  let s15 := update s14 16 []
  have step15 := wipeAt s14 16 (neg::l) B (by simp [s14,s13,s12,s11,s10]) (by simp only [List.length_cons]; omega)
  let s16 := update s15 13 []
  have step16 := wipeAt s15 13 d B (by simp [s15,s14,s13,s12,s11,s10,s9,s8,s7,s6,s5,s4]) (by omega)
  let s17 := update s16 12 []
  have step17 := wipeAt s16 12 p B (by simp [s16,s15,s14,s13,s12,s11,s10,s9,s8,s7,s6,s5,s4,s3]) (by omega)
  let s18 := update s17 11 []
  have step18 := wipeAt s17 11 w.denominator B (by simp [s17,s16,s15,s14,s13,s12,s11,s10,s9,s8,s7,s6,s5,s4,s3,s2]) (by omega)
  let s19 := update s18 10 []
  have step19 := wipeAt s18 10 w.numerator.2 B (by simp [s18,s17,s16,s15,s14,s13,s12,s11,s10,s9,s8,s7,s6,s5,s4,s3,s2,s1]) (by omega)
  let s20 := update s19 9 []
  have step20 := wipeAt s19 9 x.denominator B (by simp [s19,s18,s17,s16,s15,s14,s13,s12,s11,s10,s9,s8,s7,s6,s5,s4,s3,s2,s1,b9]) (by omega)
  let s21 := update s20 8 []
  have step21 := wipeAt s20 8 x.numerator.2 B (by simp [s20,s19,s18,s17,s16,s15,s14,s13,s12,s11,s10,s9,s8,s7,s6,s5,s4,s3,s2,s1,b8]) (by omega)
  have run := (Exec.seq step1 (Exec.seq step2 (Exec.seq step3 (Exec.seq step4 (Exec.seq step5 (Exec.seq step6 (Exec.seq step7 (Exec.seq step8 (Exec.seq step9 (Exec.seq step10 (Exec.seq step11 (Exec.seq step12 (Exec.seq step13 (Exec.seq step14 (Exec.seq step15 (Exec.seq step16 (Exec.seq step17 (Exec.seq step18 (Exec.seq step19 (Exec.seq step20 step21))))))))))))))))))))
  have out : s21 = accAt s (wordSum (wordProduct w x).word a).word := by
    change s21 = update (update s 6 (raw (u.1::u.2))) 7 (raw v)
    funext k
    have ge (k : PortId) (h : 8 ≤ k.val) (h14 : k.val ≠ 14) (h15 : k.val ≠ 15) : [] = s k :=
      (blank k (by omega) h14 h15).symm
    simp only [s21,s20,s19,s18,s17,s16,s15,s14,s13,s12,s11,s10,s9,s8,s7,s6,s5,s4,s3,s2,s1,
      s0,s₀,dropAt,argsAt,accAt,update_apply]
    by_cases h6 : k = 6
    · subst k; simp
    by_cases h7 : k = 7
    · subst k; simp
    simp only [if_neg h6,if_neg h7]
    split_ifs with h <;> first | rfl | (subst k; apply ge <;> decide)
  change Exec (body w x.numerator.1 a.numerator.1) s0 s21 _ at run
  rw [out] at run
  have e : (s₀ 8).head? = some (some x.numerator.1) := by simp [s₀,argsAt,magIn,raw]
  have e' : (dropAt s₀ 8 6).head? = some (some a.numerator.1) := by
    simp [dropAt,s₀,argsAt,accAt,magIn,raw]
  have cap : 1 ≤ (B+1)^2 := Nat.succ_le_of_lt (by positivity)
  have trace : Exec (macCmd w) s₀ (accAt s (wordSum (wordProduct w x).word a).word)
      (1+(1+(19*budget B+2))) := by
    apply Exec.take
    apply Exec.take
    rw [e,e']
    exact Exec.weaken run (mac_count _)
  exact trace.weaken (by unfold budget; omega)

end CoconutDecember.PEJ5NativeHeadPrepare

namespace CoconutDecember.PEJ5NativeHeadPrepare
open PEJ5WindowMachineTime EntryMachine Function
open PEJ3CacheRoundCodes (RationalWord wordCells encodeRational)
open PEJ3AffineToBirthCache (affineCoordinate)
open PEJ5WindowMachineTime.LayerOutputResidual (Fits maxWidth affine_scan_bound)
open PEJ5WindowMachineTime.StoredFrames (wire wire_rational)
open private wordSum wordProduct from PEJ3AffineToBirthCache

namespace AffineWork

/-- Push a separator under the reversed field. Its own trailing
separator on the source is then consumed. -/
def park : Cmd :=
  .push 14 none ;;ₕ
  .loop 0 (fun x => x.join.isSome) (.take 0 fun x => .push 14 x.join) ;;ₕ
  .take 0 fun _ => .skip

/-- Read back one reversed field, restoring the source and copying
the signed little-endian payload to a clean operand stack. -/
def retrieve (k : PortId) : Cmd :=
  .push 0 none ;;ₕ
  .loop 14 (fun x => x.join.isSome)
    (.take 14 fun x => .push 0 x.join ;;ₕ .push k x.join) ;;ₕ
  .take 14 fun _ => .skip

def restore : Cmd := retrieve 9 ;;ₕ (.take 9 fun _ => .skip) ;;ₕ retrieve 8

end AffineWork

/-- The tail accumulator is evaluated first, in the same order as
the exact rational recurrence. Stack 14 retains the parked fields. -/
def affineCmd : {n : ℕ} → (Fin n → RationalWord) → RationalWord → Cmd
  | 0, _, bias =>
    MacWork.literal 6 (bias.numerator.1 :: bias.numerator.2) ;;ₕ
      MacWork.literal 7 bias.denominator
  | n+1, w, bias =>
    AffineWork.park ;;ₕ AffineWork.park ;;ₕ
    affineCmd (n := n) (fun j => w j.succ) bias ;;ₕ
    AffineWork.restore ;;ₕ macCmd (w 0)

def affineCost (B n : ℕ) := 20000000*(n+1)*(maxWidth B n + 1)^2

namespace AffineWork

private def both (s : Mem) (a b : List Symbol) : Mem :=
  update (update s 0 a) 14 b

private def field (x : List Bool) (t : List Symbol) : List Symbol := raw x ++ none :: t

private def back (x : List Bool) (t : List Symbol) : List Symbol := field x.reverse t

private theorem park_loop (s : Mem) (x : List Bool) (tail acc : List Symbol) :
    Exec (.loop 0 (fun a => a.join.isSome) (.take 0 fun a => .push 14 a.join))
      (both s (field x tail) acc) (both s (none :: tail) (raw x.reverse ++ acc))
      (3*x.length+1) := by
  induction x generalizing acc with
  | nil =>
    simp only [List.reverse_nil,List.length_nil,field,raw,List.map_nil,List.nil_append,
      Nat.mul_zero,Nat.zero_add]
    exact .stop (by simp [both])
  | cons b xs ih =>
    have step : Exec (.take 0 fun a => .push 14 a.join)
        (both s (field (b::xs) tail) acc) (both s (field xs tail) (some b :: acc)) 2 := by
      have h0 : both s (field (b::xs) tail) acc 0 = some b :: field xs tail := by
        simp [both,field,raw]
      have change0 : dropAt (both s (field (b::xs) tail) acc) 0 = both s (field xs tail) acc := by
        funext k
        by_cases h : k = 0
        · subst k; simp [dropAt,both,field,raw]
        simp [dropAt,both,update_apply,h]
      have change14 : pushAt (both s (field xs tail) acc) 14 (some b) =
          both s (field xs tail) (some b :: acc) := by simp [pushAt,both]
      refine Exec.take (n := 1) ?_
      rw [h0,change0,← change14]
      exact .push
    have same : raw (b::xs).reverse ++ acc = raw xs.reverse ++ some b :: acc := by simp [raw]
    rw [same]
    exact (Exec.more (test := fun a : Option Symbol => a.join.isSome) (i := 0)
      (by simp [both,field,raw]) step (ih (some b::acc))).weaken (by simp only [List.length_cons]; omega)

private theorem park_run (s : Mem) (x : List Bool) (tail acc : List Symbol) :
    Exec park (both s (field x tail) acc) (both s tail (back x acc)) (3*x.length+4) := by
  have start : Exec (.push 14 none) (both s (field x tail) acc)
      (both s (field x tail) (none::acc)) 1 := by
    have h : pushAt (both s (field x tail) acc) 14 none =
        both s (field x tail) (none::acc) := by simp [pushAt,both]
    rw [← h]
    exact .push
  have stop : Exec (.take 0 fun _ => .skip)
      (both s (none::tail) (back x acc)) (both s tail (back x acc)) 2 := by
    refine Exec.take (n := 1) ?_
    have h : dropAt (both s (none::tail) (back x acc)) 0 = both s tail (back x acc) := by
      funext k
      by_cases h : k = 0
      · subst k; simp [dropAt,both]
      simp [dropAt,both,update_apply,h]
    rw [h]
    exact .skip
  exact (Exec.seq start (.seq (park_loop s x tail (none::acc)) stop)).weaken (by omega)

private def triple (s : Mem) (k : PortId) (a b v : List Symbol) : Mem :=
  update (both s a b) k v

private theorem retrieve_loop (s : Mem) (k : PortId) (h0 : k ≠ 0) (h14 : k ≠ 14)
    (x : List Bool) (a tail v : List Symbol) :
    Exec (.loop 14 (fun f => f.join.isSome)
      (.take 14 fun f => .push 0 f.join ;;ₕ .push k f.join))
      (triple s k a (field x tail) v)
      (triple s k (raw x.reverse ++ a) (none::tail) (raw x.reverse ++ v))
      (4*x.length+1) := by
  induction x generalizing a v with
  | nil =>
    simp only [List.reverse_nil,List.length_nil,field,raw,List.map_nil,List.nil_append,
      Nat.mul_zero,Nat.zero_add]
    exact .stop (by simp [triple,both,h14.symm])
  | cons b xs ih =>
    have step : Exec (.take 14 fun f => .push 0 f.join ;;ₕ .push k f.join)
        (triple s k a (field (b::xs) tail) v)
        (triple s k (some b :: a) (field xs tail) (some b :: v)) 3 := by
      have top : triple s k a (field (b::xs) tail) v 14 = some b :: field xs tail := by
        simp [triple,both,h14.symm,field,raw]
      have change14 : dropAt (triple s k a (field (b::xs) tail) v) 14 =
          triple s k a (field xs tail) v := by
        funext l
        by_cases h : l = 14
        · subst l; simp [dropAt,triple,both,h14.symm,field,raw]
        simp [dropAt,triple,both,update_apply,h]
      have change0 : pushAt (triple s k a (field xs tail) v) 0 (some b) =
          triple s k (some b::a) (field xs tail) v := by
        funext l
        by_cases h : l = 0
        · subst l; simp [pushAt,triple,both,h0.symm]
        simp [pushAt,triple,both,update_apply,h]
      have write : pushAt (triple s k (some b::a) (field xs tail) v) k (some b) =
          triple s k (some b::a) (field xs tail) (some b::v) := by simp [pushAt,triple]
      refine Exec.take (n := 2) ?_
      rw [top,change14,← write,← change0]
      exact .seq .push .push
    have same (t : List Symbol) : raw (b::xs).reverse ++ t = raw xs.reverse ++ some b :: t := by
      simp [raw]
    rw [same,same]
    exact (Exec.more (test := fun f : Option Symbol => f.join.isSome) (i := 14)
      (by simp [triple,both,h14.symm,field,raw]) step (ih (some b::a) (some b::v))).weaken
        (by simp only [List.length_cons]; omega)

private theorem retrieve_run (s : Mem) (k : PortId) (h0 : k ≠ 0) (h14 : k ≠ 14)
    (x : List Bool) (a tail : List Symbol) :
    Exec (retrieve k) (triple s k a (back x tail) [])
      (triple s k (field x a) tail (raw x)) (4*x.length+4) := by
  have start : Exec (.push 0 none) (triple s k a (back x tail) [])
      (triple s k (none::a) (back x tail) []) 1 := by
    have h : pushAt (triple s k a (back x tail) []) 0 none =
        triple s k (none::a) (back x tail) [] := by
      funext l
      by_cases h : l = 0
      · subst l; simp [pushAt,triple,both,h0.symm]
      simp [pushAt,triple,both,update_apply,h]
    rw [← h]
    exact .push
  have stop : Exec (.take 14 fun _ => .skip)
      (triple s k (field x a) (none::tail) (raw x)) (triple s k (field x a) tail (raw x)) 2 := by
    refine Exec.take (n := 1) ?_
    have h : dropAt (triple s k (field x a) (none::tail) (raw x)) 14 =
        triple s k (field x a) tail (raw x) := by
      funext l
      by_cases h : l = 14
      · subst l; simp [dropAt,triple,both,h14.symm]
      simp [dropAt,triple,both,update_apply,h]
    rw [h]
    exact .skip
  have mid := retrieve_loop s k h0 h14 x.reverse (none::a) tail []
  rw [List.reverse_reverse,List.append_nil,List.length_reverse] at mid
  exact (Exec.seq start (.seq mid stop)).weaken (by omega)

private def num (x : RationalWord) := x.numerator.1 :: x.numerator.2
private def den (x : RationalWord) := false :: x.denominator
private def input (x : RationalWord) (tail : List Symbol) := field (num x) (field (den x) tail)
private def saved (s : Mem) (x : RationalWord) (tail : List Symbol) :=
  both s tail (back (den x) (back (num x) (s 14)))

private theorem park_then (s : Mem) (x : RationalWord) (tail : List Symbol)
    (h : s 0 = input x tail) {p : Cmd} {t : Mem} {n : ℕ}
    (run : Exec p (saved s x tail) t n) :
    Exec (park ;;ₕ park ;;ₕ p) s t (((3*(num x).length+4)+(3*(den x).length+4))+n) := by
  have h0 : both s (field (num x) (field (den x) tail)) (s 14) = s := by
    change both s (input x tail) (s 14) = s
    rw [← h]
    simp [both]
  have first := park_run s (num x) (field (den x) tail) (s 14)
  rw [h0] at first
  rw [Nat.add_assoc]
  exact .seq first (.seq (park_run s (den x) tail (back (num x) (s 14))) run)

private theorem restore_two (s : Mem) (x a : RationalWord) (tail : List Symbol)
    (h : s 0 = input x tail) (h8 : s 8 = []) (h9 : s 9 = []) :
    Exec restore (accAt (saved s x tail) a) (argsAt (accAt s a) x)
      ((4*(den x).length+4)+(2+(4*(num x).length+4))) := by
  let r := accAt s a
  let v := update r 9 (raw x.denominator)
  let b := back (num x) (s 14)
  let u := field (den x) tail
  have first := retrieve_run r 9 (by decide) (by decide) (den x) tail b
  have second := retrieve_run v 8 (by decide) (by decide) (num x) u (s 14)
  have src : triple r 9 tail (back (den x) b) [] = accAt (saved s x tail) a := by
    funext k
    by_cases hk : k = 9
    · subst k; simp [triple,accAt,saved,both,h9]
    by_cases hk6 : k = 6
    · subst k; simp [triple,accAt,saved,both,r]
    by_cases hk7 : k = 7
    · subst k; simp [triple,accAt,saved,both,r]
    simp [triple,both,saved,r,accAt,hk,hk6,hk7,b,update_apply]
  rw [src] at first
  have mid : Exec (.take 9 fun _ => .skip)
      (triple r 9 u b (raw (den x))) (triple v 8 u b []) 2 := by
    refine Exec.take (n := 1) ?_
    have eq : dropAt (triple r 9 u b (raw (den x))) 9 = triple v 8 u b [] := by
      funext k
      by_cases hk : k = 9
      · subst k; simp [dropAt,triple,both,v,den,raw]
      by_cases hk8 : k = 8
      · subst k; simp [dropAt,triple,both,r,accAt,h8]
      simp [dropAt,triple,v,both,update_apply,hk,hk8]
    rw [eq]
    exact .skip
  have dst : triple v 8 (field (num x) u) (s 14) (raw (num x)) = argsAt r x := by
    have h0 : v 0 = field (num x) u := by
      simp [v,r,accAt]
      exact h
    have h14 : v 14 = s 14 := by simp [v,r,accAt]
    rw [← h0,← h14]
    unfold triple both
    rw [update_eq_self,update_eq_self]
    funext k
    by_cases hk : k = 8
    · subst k; simp [argsAt,magIn,num]
    simp [argsAt,v,hk,update_apply]
  rw [dst] at second
  exact .seq first (.seq mid second)

private theorem wire_cons {n : ℕ} (xs : Fin (n+1) → RationalWord) (tail : List Symbol) :
    wire (wordCells xs) ++ tail =
      input (xs 0) (wire (wordCells (fun j : Fin n => xs j.succ)) ++ tail) := by
  have eq : wordCells xs =
      encodeRational (xs 0) ++ wordCells (fun j : Fin n => xs j.succ) := by
    rw [wordCells,List.ofFn_succ,List.flatMap_cons]
    rfl
  have map (x y : List PEJ3ScoreTape.Cell) : wire (x ++ y) = wire x ++ wire y := by
    simp [wire]
  rw [eq,map,wire_rational]
  simp [input,field,num,den,raw,StoredFrames.signedBody,List.append_assoc]

private theorem put (s : Mem) (k : PortId) (x : List Bool) :
    Exec (MacWork.literal k x) s (update s k (raw x ++ s k)) (x.length+1) := by
  induction x with
  | nil =>
    simp only [MacWork.literal,raw,List.map_nil,List.nil_append,update_eq_self]
    exact .skip
  | cons d ds ih =>
    have h : pushAt (update s k (raw ds ++ s k)) k (some d) =
        update s k (raw (d::ds) ++ s k) := by simp [pushAt,raw]
    rw [← h]
    exact .seq ih .push

private theorem width_bound (B n : ℕ) : B ≤ maxWidth B n := by
  have h : 0 < 4^n := pow_pos (by decide) _
  unfold maxWidth
  exact (by omega : B ≤ 3 * (B + 1)).trans (Nat.le_mul_of_pos_left _ h)

private theorem square_bound (B n : ℕ) : B+1 ≤ (maxWidth B n + 1)^2 :=
  (Nat.succ_le_succ (width_bound B n)).trans
    (Nat.le_self_pow (by decide : 2 ≠ 0) _)

private theorem base (s : Mem) (w xs : Fin 0 → RationalWord) (bias : RationalWord)
    (B : ℕ) (hb : Fits bias B) (h6 : s 6 = []) (h7 : s 7 = []) :
    Exec (affineCmd w bias) s (accAt s (affineCoordinate w xs bias).word) (affineCost B 0) := by
  have h := Exec.seq (put s 6 (num bias)) (put _ 7 bias.denominator)
  simp only [h6,List.append_nil] at h
  rw [update_of_ne (by decide : (7 : PortId) ≠ 6),h7,List.append_nil] at h
  refine h.weaken ?_
  have hsq := square_bound B 0
  have hnum := hb.1
  have hden := hb.2
  simp only [num,List.length_cons,affineCost]
  omega

private theorem wide {x : RationalWord} {B : ℕ} (n : ℕ) (h : Fits x B) :
    Fits x (maxWidth B n) :=
  ⟨h.1.trans (width_bound B n),h.2.trans (width_bound B n)⟩

private theorem budget (B n : ℕ) (x : RationalWord) (hx : Fits x B) :
    ((3*(num x).length+4)+(3*(den x).length+4)) +
      (affineCost B n + (((4*(den x).length+4)+(2+(4*(num x).length+4))) +
      10000000*(maxWidth B n+1)^2)) ≤ affineCost B (n+1) := by
  have m : maxWidth B n ≤ maxWidth B (n+1) := by
    unfold maxWidth
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (Nat.le_succ n))
  have h : affineCost B n + 20000000*(maxWidth B n + 1)^2 ≤ affineCost B (n+1) := by
    unfold affineCost
    rw [← Nat.add_mul,← Nat.mul_succ]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ m) 2)
  have hsq := square_bound B n
  have hnum := hx.1
  have hden := hx.2
  simp only [num,den,List.length_cons]
  omega

end AffineWork

open AffineWork

/-- An actual command trace for the exact affine numerator and denominator.
The source, the backed-up tail on port 14 and all unrelated ports are restored. -/
theorem affineCmd_exec {n : ℕ} (s : Mem) (w xs : Fin n → RationalWord)
    (bias : RationalWord) (B : ℕ) (hw : ∀ j, Fits (w j) B) (hx : ∀ j, Fits (xs j) B)
    (hb : Fits bias B) (tail : List Symbol) (hs : s 0 = wire (wordCells xs) ++ tail)
    (blank : ∀ k : PortId, 6 ≤ k.val → k.val ≠ 14 → k.val ≠ 15 → s k = []) :
    Exec (affineCmd w bias) s (accAt s (affineCoordinate w xs bias).word) (affineCost B n) := by
  induction n generalizing s with
  | zero =>
    exact base s w xs bias B hb (blank 6 (by decide) (by decide) (by decide))
      (blank 7 (by decide) (by decide) (by decide))
  | succ n ih =>
    let ws := fun j : Fin n => w j.succ
    let ys := fun j : Fin n => xs j.succ
    let rest := wire (wordCells ys) ++ tail
    let a := (affineCoordinate ws ys bias).word
    let r := saved s (xs 0) rest
    have first : s 0 = input (xs 0) rest := hs.trans (wire_cons xs tail)
    have hr : r 0 = wire (wordCells ys) ++ tail := by simp [r,saved,both,rest]
    have free : ∀ k : PortId, 6 ≤ k.val → k.val ≠ 14 → k.val ≠ 15 → r k = [] := by
      intro k hk e f
      have ne : k ≠ 0 := by intro h; subst k; revert hk; decide
      have ne' : k ≠ 14 := by intro h; subst k; exact e rfl
      simp [r,saved,both,ne,ne',blank k hk e f]
    have tailRun := ih r ws ys (fun j => hw j.succ) (fun j => hx j.succ) hr free
    have ha : Fits a (maxWidth B n) :=
      (affine_scan_bound ws ys bias B (fun j => hw j.succ) (fun j => hx j.succ) hb).1
    have restoreRun := restore_two s (xs 0) a rest first
      (blank 8 (by decide) (by decide) (by decide)) (blank 9 (by decide) (by decide) (by decide))
    have mac := macCmd_exec s (w 0) (xs 0) a (maxWidth B n)
      (wide n (hw 0)) (wide n (hx 0)) ha blank
    have all := park_then s (xs 0) rest first (Exec.seq tailRun (.seq restoreRun mac))
    exact all.weaken (budget B n (xs 0) (hx 0))

end CoconutDecember.PEJ5NativeHeadPrepare

namespace CoconutDecember.PEJ5NativeHeadPrepare
open PEJ5WindowMachineTime EntryMachine Function
open PEJ3BitSubtract (digit value)

namespace BirthWriter

/-- Stack 1 holds the little-endian plan word. Stack 26 reverses it
for a high-bit-first pass. Stacks 27 and 28 carry unary tallies. -/
def start : Cmd :=
  .loop 1 Option.isSome (.take 1 fun x => .push 26 (x.getD none))

def twice : Cmd :=
  .loop 27 Option.isSome (.take 27 fun _ => .push 28 (some true) ;;ₕ .push 28 (some true))

def restore : Cmd :=
  .loop 28 Option.isSome (.take 28 fun _ => .push 27 (some true))

def stepBit (x : Option Symbol) : Cmd :=
  .push 1 (x.getD none) ;;ₕ twice ;;ₕ restore ;;ₕ
    if x.join.getD false then .push 27 (some true) else .skip

def tally : Cmd := .loop 26 Option.isSome (.take 26 stepBit)

def flush : Cmd :=
  .loop 27 Option.isSome (.take 27 fun _ => .push 5 (some true))

private def marks (n : ℕ) : List Symbol := List.replicate n (some true)

private def bank (s : Mem) (x y : List Bool) (a b : ℕ) (dst : List Symbol) : Mem :=
  fun k => if k = 1 then raw x else if k = 26 then raw y else
    if k = 27 then marks a else if k = 28 then marks b else
    if k = 5 then dst else s k

variable (s : Mem) (x y : List Bool) (a b : ℕ) (dst : List Symbol)

private theorem drop1 (d : Bool) :
    dropAt (bank s (d::x) y a b dst) 1 = bank s x y a b dst := by
  funext k
  by_cases h : k = 1 <;> simp [h,dropAt,bank,update_apply,raw]

private theorem push1 (d : Bool) :
    pushAt (bank s x y a b dst) 1 (some d) = bank s (d::x) y a b dst := by
  funext k
  by_cases h : k = 1 <;> simp [h,pushAt,bank,raw]

private theorem drop26 (d : Bool) :
    dropAt (bank s x (d::y) a b dst) 26 = bank s x y a b dst := by
  funext k
  by_cases h : k = 26 <;> simp [h,dropAt,bank,update_apply,raw]

private theorem push26 (d : Bool) :
    pushAt (bank s x y a b dst) 26 (some d) = bank s x (d::y) a b dst := by
  funext k
  by_cases h : k = 26 <;> simp [h,pushAt,bank,raw]

private theorem drop27 :
    dropAt (bank s x y (a+1) b dst) 27 = bank s x y a b dst := by
  funext k
  by_cases h : k = 27 <;> simp [h,dropAt,bank,update_apply,marks,List.replicate_succ]

private theorem push27 :
    pushAt (bank s x y a b dst) 27 (some true) = bank s x y (a+1) b dst := by
  funext k
  by_cases h : k = 27 <;> simp [h,pushAt,bank,marks,List.replicate_succ]

private theorem drop28 :
    dropAt (bank s x y a (b+1) dst) 28 = bank s x y a b dst := by
  funext k
  by_cases h : k = 28 <;> simp [h,dropAt,bank,update_apply,marks,List.replicate_succ]

private theorem push28 :
    pushAt (bank s x y a b dst) 28 (some true) = bank s x y a (b+1) dst := by
  funext k
  by_cases h : k = 28 <;> simp [h,pushAt,bank,marks,List.replicate_succ]

private theorem push5 (c : Symbol) :
    pushAt (bank s x y a b dst) 5 c = bank s x y a b (c::dst) := by
  funext k
  by_cases h : k = 5 <;> simp [h,pushAt,bank]

private theorem start_exec :
    Exec start (bank s x y a b dst) (bank s [] (x.reverse ++ y) a b dst)
      (3*x.length+1) := by
  induction x generalizing y with
  | nil => exact Exec.stop rfl
  | cons d x ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append]
    rw [show 3*(d::x).length+1 = 1+(1+1)+(3*x.length+1) by simp; omega]
    refine Exec.more rfl ?_ (ih (d::y))
    apply Exec.take
    rw [drop1]
    change Exec (.push 26 (some d)) _ _ _
    rw [← push26]
    exact Exec.push

private theorem twice_exec :
    Exec twice (bank s x y a b dst) (bank s x y 0 (b+2*a) dst) (4*a+1) := by
  induction a generalizing b with
  | zero => exact Exec.stop rfl
  | succ a ih =>
    rw [show b+2*(a+1) = b+1+1+2*a by omega,
      show 4*(a+1)+1 = 1+(1+(1+1))+(4*a+1) by omega]
    refine Exec.more ?_ ?_ (ih (b+1+1))
    · simp [bank,marks,List.replicate_succ]
    · apply Exec.take
      rw [drop27,← push28,← push28]
      exact Exec.seq Exec.push Exec.push

private theorem restore_exec :
    Exec restore (bank s x y a b dst) (bank s x y (a+b) 0 dst) (3*b+1) := by
  induction b generalizing a with
  | zero => exact Exec.stop rfl
  | succ b ih =>
    rw [show a+(b+1) = a+1+b by omega,show 3*(b+1)+1 = 1+(1+1)+(3*b+1) by omega]
    refine Exec.more ?_ ?_ (ih (a+1))
    · simp [bank,marks,List.replicate_succ]
    · apply Exec.take
      rw [drop28,← push27]
      exact Exec.push

private theorem flush_exec :
    Exec flush (bank s x y a b dst) (bank s x y 0 b (marks a ++ dst)) (3*a+1) := by
  induction a generalizing dst with
  | zero => exact Exec.stop rfl
  | succ a ih =>
    rw [show marks (a+1) ++ dst = marks a ++ some true :: dst by
      simp [marks,List.replicate_succ',List.append_assoc],
      show 3*(a+1)+1 = 1+(1+1)+(3*a+1) by omega]
    refine Exec.more ?_ ?_ (ih (some true::dst))
    · simp [bank,marks,List.replicate_succ]
    · apply Exec.take
      rw [drop27,← push5]
      exact Exec.push

private theorem stepBit_exec (d : Bool) :
    Exec (stepBit (some (some d))) (bank s x y (value x) 0 dst)
      (bank s (d::x) y (value (d::x)) 0 dst)
      (1 + ((4*value x+1) + ((3*(2*value x)+1) + 1))) := by
  have ht := twice_exec s (d::x) y (value x) 0 dst
  have hr := restore_exec s (d::x) y 0 (2*value x) dst
  rw [zero_add] at ht hr
  refine Exec.seq ?_ (Exec.seq ht (Exec.seq hr ?_))
  · rw [← push1]
    exact Exec.push
  · rw [value]
    cases d with
    | false =>
      rw [show digit false = 0 by rfl,zero_add]
      exact Exec.skip
    | true =>
      rw [show digit true = 1 by rfl,add_comm 1,← push27]
      exact Exec.push

private theorem value_suffix : value x ≤ value (y ++ x) := by
  induction y with
  | nil => exact le_rfl
  | cons d y ih => rw [List.cons_append,value]; omega

private theorem tally_exec :
    Exec tally (bank s x y (value x) 0 dst)
      (bank s (y.reverse ++ x) [] (value (y.reverse ++ x)) 0 dst)
      (y.length*(10*value (y.reverse ++ x)+6)+1) := by
  induction y generalizing x with
  | nil =>
    rw [List.length_nil,zero_mul]
    exact Exec.stop rfl
  | cons d y ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,Nat.succ_mul]
    have one : Exec (.take 26 stepBit) (bank s x (d::y) (value x) 0 dst)
        (bank s (d::x) y (value (d::x)) 0 dst)
        (1 + (1 + ((4*value x+1) + ((3*(2*value x)+1) + 1)))) := by
      apply Exec.take
      rw [drop26]
      exact stepBit_exec s x y dst d
    refine Exec.weaken (Exec.more rfl one (ih (d::x))) ?_
    have h := value_suffix (d::x) y.reverse
    rw [value] at h
    omega

private theorem whole :
    Exec (start ;;ₕ tally ;;ₕ .push 5 none ;;ₕ flush)
      (bank s x [] 0 0 dst)
      (bank s x [] 0 0 (marks (value x) ++ none :: dst))
      (12 * (x.length + value x + 1)^2) := by
  have h₁ := start_exec s x [] 0 0 dst
  have h₂ := tally_exec s [] x.reverse dst
  have h₃ := flush_exec s x [] (value x) 0 (none::dst)
  rw [List.append_nil] at h₁
  rw [List.reverse_reverse,List.append_nil,List.length_reverse] at h₂
  have push : Exec (.push 5 none) (bank s x [] (value x) 0 dst)
      (bank s x [] (value x) 0 (none::dst)) 1 := by
    rw [← push5]
    exact Exec.push
  refine Exec.weaken (Exec.seq h₁ (Exec.seq h₂ (Exec.seq push h₃))) ?_
  nlinarith

end BirthWriter

open BirthWriter in
/-- Pop the plan's low bits, restore the plan while doubling the unary
count, then prepend the count and stop cell before an arbitrary suffix. -/
def emitBirth : Cmd := start ;;ₕ tally ;;ₕ .push 5 none ;;ₕ flush

open BirthWriter in
theorem emitBirth_exec (s : Mem) (bits : List Bool) (input : s 1 = raw bits)
    (blank : ∀ k : PortId, 26 ≤ k.val → s k = []) :
    Exec emitBirth s (Function.update s 5
      (StoredFrames.wire (PEJ3BirthValueTape.encodeBirth (PEJ3BitSubtract.value bits)) ++ s 5))
      (12*(bits.length + PEJ3BitSubtract.value bits + 1)^2) := by
  have same (dst : List Symbol) : bank s bits [] 0 0 dst = Function.update s 5 dst := by
    funext k
    by_cases h1 : k = 1
    · simp [bank,h1,input]
    by_cases h26 : k = 26
    · simp [bank,h26,blank 26 (by decide),raw]
    by_cases h27 : k = 27
    · simp [bank,h27,blank 27 (by decide),marks]
    by_cases h28 : k = 28
    · simp [bank,h28,blank 28 (by decide),marks]
    simp [bank,h1,h26,h27,h28,update_apply]
  have h := whole s bits (s 5)
  rw [same,same,update_eq_self] at h
  have hw : StoredFrames.wire (PEJ3BirthValueTape.encodeBirth (value bits)) ++ s 5 =
      marks (value bits) ++ none :: s 5 := by
    simp [StoredFrames.wire,PEJ3BirthValueTape.encodeBirth,marks]
  rw [hw]
  exact h

end CoconutDecember.PEJ5NativeHeadPrepare

namespace CoconutDecember.PEJ5NativeHeadPrepare
open PEJ5WindowMachineTime EntryMachine Function
open PEJ3BitSubtract (digit value)
open PEJ3CacheRoundCodes (RationalWord roundData)
open PEJ3WeightBitCost (trimBits trimBits_spec)

namespace BirthFloor

open private align align_spec from PEJ3SignedSubtract

private theorem trial_spec (x y : List Bool) :
    (trial x y).1.length = max x.length y.length ∧
    ((trial x y).2 = true ↔ value x < value y) ∧
    ((trial x y).2 = false → value (trial x y).1 = value x - value y) := by
  obtain ⟨xl,yl,xv,yv,_⟩ := align_spec x y
  have eq := xl.trans yl.symm
  refine ⟨(PEJ3BitSubtract.subtract_spec _ _ false eq).1.trans xl,?_,?_⟩
  · simpa only [PEJ3BitSubtract.subtract,digit,Nat.add_zero,xv,yv,trial] using
      PEJ3BitSubtract.subtract_underflow _ _ false eq
  · intro hn
    simpa only [PEJ3BitSubtract.subtract,digit,Nat.add_zero,xv,yv,trial] using
      PEJ3BitSubtract.subtract_success _ _ false eq hn

/-- The running remainder may retain high zeros. One trial consumes the
next high bit and addresses the real borrow bit of the aligned subtraction. -/
private def advance (d r : List Bool) (b : Bool) : Bool × List Bool :=
  let t := trial (b::r) d
  if t.2 then (false,b::r) else (true,t.1)

private theorem advance_spec (d r : List Bool) (b : Bool) (h : value r < value d) :
    let x := advance d r b
    x.2.length ≤ max (r.length+1) d.length ∧ value x.2 < value d ∧
      digit b + 2 * value r = digit x.1 * value d + value x.2 := by
  obtain ⟨hl,hb,hv⟩ := trial_spec (b::r) d
  have hbit : digit b ≤ 1 := by cases b <;> decide
  cases hc : (trial (b::r) d).2 with
  | true =>
    have hs := hb.mp hc
    simp only [advance,hc,if_true,List.length_cons,value,digit,Nat.zero_mul,Nat.zero_add]
    rw [value] at hs
    exact ⟨le_max_left ..,hs,trivial⟩
  | false =>
    have hs : ¬ value (b::r) < value d := fun hh => by have h' := hb.mpr hh; simp [hc] at h'
    have he := hv hc
    rw [value] at hs he
    simp only [advance,hc,Bool.false_eq_true,if_false,show digit true = 1 from rfl,Nat.one_mul]
    simp only [List.length_cons] at hl
    exact ⟨hl.le,by omega,by omega⟩

private def division (d : List Bool) : List Bool → List Bool → List Bool → List Bool × List Bool
  | [], q, r => (q,r)
  | b::xs,q,r => let y := advance d r b; division d xs (y.1::q) y.2

open PEJ3LongDivision (valueMSB valueMSB_cons unsigned_spec)

private theorem division_spec (d x q r : List Bool) (h : value r < value d) :
    let out := division d x q r
    out.1.length = q.length + x.length ∧ out.2.length ≤ max r.length d.length + x.length ∧
    value out.2 < value d ∧
    2^x.length*(value q * value d + value r) + valueMSB x =
      value out.1 * value d + value out.2 := by
  induction x generalizing q r with
  | nil => simp [division,h,valueMSB,value]
  | cons b xs ih =>
    let a := advance d r b
    obtain ⟨hl,hr,hv⟩ := advance_spec d r b h
    obtain ⟨hq,hrl,hr',he⟩ := ih (a.1::q) a.2 hr
    change a.2.length ≤ _ at hl
    change digit b + 2 * value r = digit a.1 * value d + value a.2 at hv
    change (division d xs (a.1::q) a.2).1.length = (a.1::q).length + xs.length at hq
    change (division d xs (a.1::q) a.2).2.length ≤ max a.2.length d.length + xs.length at hrl
    simp only [List.length_cons] at hq
    rw [division,List.length_cons]
    refine ⟨hq.trans (by omega),hrl.trans (by omega),hr',?_⟩
    calc
      _ = 2^xs.length*(2*(value q * value d)+(digit b+2*value r)) + valueMSB xs := by
        rw [pow_succ,valueMSB_cons]; ring
      _ = 2^xs.length*(value (a.1::q) * value d + value a.2) + valueMSB xs := by
        rw [hv,value]; ring
      _ = _ := he

private theorem division_zero (d x : List Bool) (h : 0 < value d) :
    let out := division d x [] []
    out.1.length = x.length ∧ out.2.length ≤ d.length + x.length ∧
      value out.1 = valueMSB x / value d ∧ value out.2 = valueMSB x % value d := by
  let o := division d x [] []
  obtain ⟨hq,hr,hle,he⟩ := division_spec d x [] [] h
  change value o.2 < value d at hle
  have hx : valueMSB x = value o.1 * value d + value o.2 := by simpa [value] using he
  have hu : valueMSB x / value d = value o.1 :=
    Nat.div_eq_of_lt_le (by rw [hx]; exact Nat.le_add_right _ _) (by
      rw [hx, Nat.add_mul, Nat.one_mul]
      exact Nat.add_lt_add_left hle _)
  have hv : valueMSB x % value d = value o.2 := by
    rw [hx, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hle]
  exact ⟨by simpa using hq,by simpa using hr,hu.symm,hv.symm⟩

open private reverseInto_eq prependZeros_eq copyBits_eq from PEJ3GridOperands
open PEJ3PhysicalTableBuild (trimBits_eq_encode)
open PEJ3BitAdd (add)

private def stream (n : List Bool) (bits : ℕ) := n.reverse ++ List.replicate bits false
private def carryBit (neg : Bool) (r : List Bool) := neg && decide (0 < value r)
private def rounded (neg : Bool) (q r : List Bool) := add q [carryBit neg r]
private def sign (neg : Bool) (m : List Bool) := neg && !(trimBits m).isEmpty

private theorem rounded_eq (neg : Bool) (n d : List Bool) (bits : ℕ) (hd : 0 < value d) :
    let out := division d (stream n bits) [] []
    let mag := rounded neg out.1 out.2
    (roundData (List.replicate bits ()) ⟨(neg,n),d⟩).1 =
      (sign neg mag,trimBits mag) := by
  let x := stream n bits
  let z := PEJ3LongDivision.unsigned x d
  let y := division d x [] []
  let g := List.replicate bits ()
  have eq : PEJ3GridOperands.prepare n d g [] = (x,d) := by
    simp only [PEJ3GridOperands.prepare,reverseInto_eq,prependZeros_eq,copyBits_eq,g,
      List.length_replicate,List.append_nil,List.length_nil,List.replicate_zero,List.nil_append]
    rfl
  obtain ⟨_,_,hq,hr⟩ := division_zero d x hd
  obtain ⟨hq',hr',_⟩ := unsigned_spec x d hd
  let f := PEJ3SignedFloor.adjust neg z.quotient z.remainder
  have mv : value f.magnitude = value (rounded neg y.1 y.2) := by
    have h1 : value z.quotient = value y.1 := hq'.trans hq.symm
    have h2 : value z.remainder = value y.2 := hr'.trans hr.symm
    rw [(PEJ3SignedFloor.adjust_spec neg z.quotient z.remainder).2.1,h1,h2]
    simp [rounded,PEJ3BitAdd.add_value,value,carryBit]
  have hm : trimBits f.magnitude = trimBits (rounded neg y.1 y.2) := by
    rw [trimBits_eq_encode,trimBits_eq_encode,mv]
  have he : PEJ3BitDivision.divideGrid neg n d g [] = PEJ3SignedFloor.floorDivide neg x d := by
    simp only [PEJ3BitDivision.divideGrid,eq]
  let run := PEJ3BitDivision.divideGrid neg n d g []
  change (run.negative && !(trimBits run.magnitude).isEmpty,trimBits run.magnitude) = _
  unfold run
  rw [he]
  change (neg && !(trimBits f.magnitude).isEmpty,trimBits f.magnitude) = _
  rw [hm]
  rfl

/-- A destructive reverse, a clear and a high-zero pass. These loops
use the outer option to test for physical end of stack. -/
private def move (i j : PortId) : Cmd :=
  .loop i Option.isSome (.take i fun v => .push j (v.getD none))
private def erase (i : PortId) : Cmd :=
  .loop i Option.isSome (.take i fun _ => .skip)
private def strip (i : PortId) : Cmd :=
  .loop i (fun c => c == some (some false)) (.take i fun _ => .skip)

private theorem raw_cons (b : Bool) (x : List Bool) :
    some b :: raw x = raw (b::x) := rfl

private theorem move_exec (s : Mem) (i j : PortId) (ne : i ≠ j)
    (x : List Bool) (h : s i = raw x) :
    Exec (move i j) s (update (update s i []) j (raw x.reverse ++ s j)) (3*x.length+1) := by
  induction x generalizing s with
  | nil =>
    have hi : s i = [] := h
    change Exec (move i j) s (update (update s i []) j (s j)) 1
    rw [←hi,update_eq_self,update_eq_self]
    apply Exec.stop
    rw [hi];rfl
  | cons b x ih =>
    let t := update (update s i (raw x)) j (some b::s j)
    have first : Exec (.take i fun v => .push j (v.getD none)) s t (1+1) := by
      apply Exec.take
      rw [h]
      have same : pushAt (dropAt s i) j (some b) = t := by
        simp [pushAt,dropAt,h,raw,t,ne.symm]
      rw [← same]
      exact Exec.push
    have hi : t i = raw x := by simp [t,ne]
    have eq : update (update t i []) j (raw x.reverse ++ t j) =
        update (update s i []) j (raw (b::x).reverse ++ s j) := by
      rw [List.reverse_cons]
      funext k
      by_cases h1 : k = j <;> by_cases h2 : k = i <;>
        simp [h1,h2,t,raw,ne]
    rw [←eq,show 3*(b::x).length+1 = 1+(1+1)+(3*x.length+1) by simp; omega]
    exact Exec.more (by rw [h];rfl) first (ih t hi)

private theorem erase_exec (s : Mem) (i : PortId) (x : List Bool) (h : s i = raw x) :
    Exec (erase i) s (update s i []) (3*x.length+1) := by
  induction x generalizing s with
  | nil =>
    have hi : s i = [] := h
    rw [←hi,update_eq_self]
    exact Exec.stop (by rw [hi];rfl)
  | cons b x ih =>
    have ht := ih (dropAt s i) (by simp [dropAt,h,raw])
    rw [show update (dropAt s i) i [] = update s i [] from update_idem ..] at ht
    rw [show 3*(b::x).length+1 = 1+(1+1)+(3*x.length+1) by simp;omega]
    exact Exec.more (by rw [h];rfl) (Exec.take Exec.skip) ht

private theorem strip_count (s : Mem) (i : PortId) (x : List Bool)
    (stop : x = [] ∨ ∃ l, x = true :: l)
    (n : ℕ) (h : s i = raw (List.replicate n false ++ x)) :
    Exec (strip i) s (update s i (raw x)) (3*n+1) := by
  induction n generalizing s with
  | zero =>
    have hi : s i = raw x := h
    rw [←hi,update_eq_self]
    apply Exec.stop
    rw [hi]
    rcases stop with rfl | ⟨l,rfl⟩ <;> rfl
  | succ n ih =>
    rw [List.replicate_succ,List.cons_append] at h
    have ht := ih (dropAt s i) (by simp [dropAt,h,raw])
    rw [show update (dropAt s i) i (raw x) = update s i (raw x) from update_idem ..] at ht
    rw [show 3*(n+1)+1 = 1+(1+1)+(3*n+1) by omega]
    exact Exec.more (by rw [h];rfl) (Exec.take Exec.skip) ht

private theorem strip_exec (s : Mem) (i : PortId) (x : List Bool) (h : s i = raw x.reverse) :
    Exec (strip i) s (update s i (raw (trimBits x).reverse)) (3*x.length+1) := by
  obtain ⟨n,hn⟩ := PEJ3WeightBitCost.trimBits_suffix x
  have c := (trimBits_spec x).2.1
  have h1 : (trimBits x).reverse = [] ∨ ∃ l, (trimBits x).reverse = true :: l := by
    rcases c with he | ⟨v,he⟩
    · exact .inl (by simp [he])
    · exact .inr ⟨v.reverse,by simp [he]⟩
  have h2 : n ≤ x.length := by
    have hl := congrArg List.length hn
    simp only [List.length_append,List.length_replicate] at hl
    omega
  rw [hn,List.reverse_append,List.reverse_replicate] at h
  exact Exec.weaken (strip_count s i _ h1 n h) (by omega)

private def bank (s : Mem) (n d g x q r u v : List Bool) (dst : List Symbol) : Mem :=
  fun i => if i = 6 then raw n else if i = 7 then raw d else if i = 15 then raw g else
    if i = 16 then raw x else if i = 17 then raw q else if i = 18 then raw r else
    if i = 19 then raw u else if i = 20 then raw v else if i = 5 then dst else s i

section
variable (s : Mem) (n d g x q r u v : List Bool) (dst : List Symbol)

private theorem get5 : bank s n d g x q r u v dst 5 = dst := rfl

private theorem set5 (z : List Symbol) :
    update (bank s n d g x q r u v dst) 5 z = bank s n d g x q r u v z := by
  funext i
  by_cases h : i = 5 <;> simp [bank,h]

private theorem get6 : bank s n d g x q r u v dst 6 = raw n := rfl

private theorem set6 (z : List Bool) :
    update (bank s n d g x q r u v dst) 6 (raw z) = bank s z d g x q r u v dst := by
  funext i
  by_cases h : i = 6 <;> simp [bank,h]

private theorem get7 : bank s n d g x q r u v dst 7 = raw d := rfl

private theorem set7 (z : List Bool) :
    update (bank s n d g x q r u v dst) 7 (raw z) = bank s n z g x q r u v dst := by
  funext i
  by_cases h : i = 7 <;> simp [bank,h]

private theorem get15 : bank s n d g x q r u v dst 15 = raw g := rfl

private theorem set15 (z : List Bool) :
    update (bank s n d g x q r u v dst) 15 (raw z) = bank s n d z x q r u v dst := by
  funext i
  by_cases h : i = 15 <;> simp [bank,h]

private theorem get16 : bank s n d g x q r u v dst 16 = raw x := rfl

private theorem set16 (z : List Bool) :
    update (bank s n d g x q r u v dst) 16 (raw z) = bank s n d g z q r u v dst := by
  funext i
  by_cases h : i = 16 <;> simp [bank,h]

private theorem get17 : bank s n d g x q r u v dst 17 = raw q := rfl

private theorem set17 (z : List Bool) :
    update (bank s n d g x q r u v dst) 17 (raw z) = bank s n d g x z r u v dst := by
  funext i
  by_cases h : i = 17 <;> simp [bank,h]

private theorem get18 : bank s n d g x q r u v dst 18 = raw r := rfl

private theorem set18 (z : List Bool) :
    update (bank s n d g x q r u v dst) 18 (raw z) = bank s n d g x q z u v dst := by
  funext i
  by_cases h : i = 18 <;> simp [bank,h]

private theorem get19 : bank s n d g x q r u v dst 19 = raw u := rfl

private theorem set19 (z : List Bool) :
    update (bank s n d g x q r u v dst) 19 (raw z) = bank s n d g x q r z v dst := by
  funext i
  by_cases h : i = 19 <;> simp [bank,h]

private theorem get20 : bank s n d g x q r u v dst 20 = raw v := rfl

private theorem set20 (z : List Bool) :
    update (bank s n d g x q r u v dst) 20 (raw z) = bank s n d g x q r u z dst := by
  funext i
  by_cases h : i = 20 <;> simp [bank,h]

private theorem blanks (h : ∀ k : PortId, 26 ≤ k.val → s k = []) :
    ∀ k : PortId, 26 ≤ k.val → bank s n d g x q r u v dst k = [] := by
  intro k hk
  have ne : ∀ t : PortId, t.val < 26 → k ≠ t := fun t ht => by intro e; subst t; omega
  simp only [bank,h k hk,if_neg (ne 5 (by decide)),if_neg (ne 6 (by decide)),
    if_neg (ne 7 (by decide)),if_neg (ne 15 (by decide)),if_neg (ne 16 (by decide)),
    if_neg (ne 17 (by decide)),if_neg (ne 18 (by decide)),if_neg (ne 19 (by decide)),
    if_neg (ne 20 (by decide))]

end

private theorem tail_raw (b : Bool) (x : List Bool) : (raw (b::x)).tail = raw x := rfl
private theorem app_raw (x : List Bool) : raw x ++ raw [] = raw x := List.append_nil _

private def feed : Cmd :=
  .loop 15 Option.isSome (.take 15 fun _ => .push 16 (some false) ;;ₕ .push 20 (some true))
private def setup : Cmd := feed ;;ₕ move 20 15 ;;ₕ move 6 16

private theorem feed_exec (s : Mem) (n d : List Bool) (dst : List Symbol) (z h : ℕ) :
    Exec feed
      (bank s n d (List.replicate z true) (List.replicate h false) [] [] []
        (List.replicate h true) dst)
      (bank s n d [] (List.replicate (h+z) false) [] [] [] (List.replicate (h+z) true) dst)
      (4*z+1) := by
  induction z generalizing h with
  | zero => exact Exec.stop (by rw [get15];rfl)
  | succ z ih =>
    rw [show h+(z+1) = h+1+z by omega,show 4*(z+1)+1 = 1+(1+(1+1))+(4*z+1) by omega]
    refine Exec.more ?_ ?_ (ih (h+1))
    · rw [get15,List.replicate_succ];rfl
    · apply Exec.take
      let t := bank s n d (List.replicate z true) (List.replicate h false) [] [] []
        (List.replicate h true) dst
      have he : pushAt (pushAt t 16 (some false)) 20 (some true) =
          bank s n d (List.replicate z true) (List.replicate (h+1) false) [] [] []
            (List.replicate (h+1) true) dst := by
        simp only [t,pushAt,get16,set16,get20,set20,raw_cons,List.replicate_succ]
      rw [←he,List.replicate_succ]
      simp only [dropAt,get15,tail_raw,set15]
      exact Exec.seq Exec.push Exec.push

private theorem setup_exec (s : Mem) (n d : List Bool) (dst : List Symbol) (z : ℕ) :
    Exec setup (bank s n d (List.replicate z true) [] [] [] [] [] dst)
      (bank s [] d (List.replicate z true) (stream n z) [] [] [] [] dst)
      (4*z+1+(3*z+1+(3*n.length+1))) := by
  have h₁ := feed_exec s n d dst z 0
  rw [zero_add] at h₁
  have h₂ := move_exec (bank s n d [] (List.replicate z false) [] [] []
    (List.replicate z true) dst) 20 15 (by decide) _ (get20 ..)
  have h₃ := move_exec (bank s n d (List.replicate z true)
    (List.replicate z false) [] [] [] [] dst) 6 16 (by decide) _ (get6 ..)
  rw [List.reverse_replicate,get15,List.length_replicate,app_raw] at h₂
  rw [show ([] : List Symbol) = raw [] from rfl,set20,set15] at h₂
  have ew : raw n.reverse ++ raw (List.replicate z false) = raw (stream n z) := by
    simp [stream,raw]
  rw [get16,ew] at h₃
  rw [show ([] : List Symbol) = raw [] from rfl,set6,set16] at h₃
  exact Exec.seq h₁ (Exec.seq h₂ h₃)

private def choose (borrow : Option Symbol) : Cmd :=
  if borrow.join.getD false then erase 19 ;;ₕ .push 17 (some false)
  else erase 18 ;;ₕ move 19 20 ;;ₕ move 20 18 ;;ₕ .push 17 (some true)

private def tick : Cmd :=
  (.take 16 fun x => .push 18 (x.getD none)) ;;ₕ subCmd 18 7 19 ;;ₕ .take 19 choose

private def divide : Cmd := .loop 16 Option.isSome tick

private theorem choose_exec (s : Mem) (d g x q r u : List Bool) (dst : List Symbol)
    (borrow : Bool) :
    Exec (.take 19 choose)
      (bank s [] d g x q r (borrow::u) [] dst)
      (bank s [] d g x ((!borrow)::q) (if borrow then r else u) [] [] dst)
      (3*r.length + 6*u.length + 5) := by
  refine Exec.weaken (m := 1+(3*r.length + 6*u.length + 4)) (Exec.take ?_) (by omega)
  simp only [dropAt,get19,tail_raw,set19]
  cases borrow with
  | true =>
    have h := erase_exec (bank s [] d g x q r u [] dst) 19 _ (get19 ..)
    rw [show ([] : List Symbol) = raw [] from rfl,set19] at h
    have push : Exec (.push 17 (some false)) (bank s [] d g x q r [] [] dst)
        (bank s [] d g x (false::q) r [] [] dst) 1 := by
      rw [←set17 s [] d g x q r [] [] dst (false::q),←raw_cons,←get17 s [] d g x q r [] [] dst]
      exact Exec.push
    exact Exec.weaken (Exec.seq h push) (by omega)
  | false =>
    have h₁ := erase_exec (bank s [] d g x q r u [] dst) 18 _ (get18 ..)
    rw [show ([] : List Symbol) = raw [] from rfl,set18] at h₁
    have h₂ := move_exec (bank s [] d g x q [] u [] dst) 19 20 (by decide) _ (get19 ..)
    rw [get20,app_raw,show ([] : List Symbol) = raw [] from rfl,set19,set20] at h₂
    have h₃ := move_exec (bank s [] d g x q [] [] u.reverse dst) 20 18 (by decide) _ (get20 ..)
    rw [get18,app_raw,show ([] : List Symbol) = raw [] from rfl,set20,set18,
      List.reverse_reverse,List.length_reverse] at h₃
    have push : Exec (.push 17 (some true)) (bank s [] d g x q u [] [] dst)
        (bank s [] d g x (true::q) u [] [] dst) 1 := by
      rw [←set17 s [] d g x q u [] [] dst (true::q),←raw_cons,←get17 s [] d g x q u [] [] dst]
      exact Exec.push
    exact Exec.weaken (Exec.seq h₁ (Exec.seq h₂ (Exec.seq h₃ push))) (by omega)

private theorem tick_exec (s : Mem) (d g x q r : List Bool) (dst : List Symbol)
    (b : Bool) (blank : ∀ k : PortId, 26 ≤ k.val → s k = []) :
    let y := advance d r b
    Exec tick (bank s [] d g (b::x) q r [] [] dst)
      (bank s [] d g x (y.1::q) y.2 [] [] dst)
      (250*(r.length+d.length+1)) := by
  have h₁ : Exec (.take 16 fun c => .push 18 (c.getD none))
      (bank s [] d g (b::x) q r [] [] dst) (bank s [] d g x q (b::r) [] [] dst) (1+1) := by
    apply Exec.take
    rw [dropAt,get16,tail_raw,set16,←set18 s [] d g x q r [] [] dst (b::r),←raw_cons b r,←get18 s [] d g x q r [] [] dst]
    exact Exec.push
  have h₂ := subCmd_exec (bank s [] d g x q (b::r) [] [] dst) 18 7 19 (b::r) d
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl
    (blanks _ _ _ _ _ _ _ _ _ _ blank)
  rw [get19,app_raw,raw_cons,set19] at h₂
  have h₃ := choose_exec s d g x q (b::r) (trial (b::r) d).1 dst (trial (b::r) d).2
  have eq : advance d r b = (!(trial (b::r) d).2,
      if (trial (b::r) d).2 then b::r else (trial (b::r) d).1) := by
    unfold advance
    cases hb : (trial (b::r) d).2 <;> simp [hb]
  dsimp only
  rw [eq]
  refine Exec.weaken (Exec.seq h₁ (Exec.seq h₂ h₃)) ?_
  rw [(trial_spec (b::r) d).1,List.length_cons]
  omega

private theorem divide_exec (s : Mem) (d g x q r : List Bool) (dst : List Symbol)
    (blank : ∀ k : PortId, 26 ≤ k.val → s k = [])
    (N : ℕ) (hl : max r.length d.length + x.length ≤ N) :
    let o := division d x q r
    Exec divide (bank s [] d g x q r [] [] dst)
      (bank s [] d g [] o.1 o.2 [] [] dst)
      (x.length*(500*(N+1)+1)+1) := by
  induction x generalizing q r with
  | nil =>
    rw [List.length_nil,zero_mul]
    exact Exec.stop rfl
  | cons b x ih =>
    have h₁ := tick_exec s d g x q r dst b blank
    have hl' : max (advance d r b).2.length d.length + x.length ≤ N := by
      rw [List.length_cons] at hl
      have hh := (trial_spec (b::r) d).1
      rw [List.length_cons] at hh
      simp only [advance]
      split <;> simp only [List.length_cons] <;> omega
    have h₂ := ih ((advance d r b).1::q) (advance d r b).2 hl'
    rw [division,List.length_cons,Nat.succ_mul]
    refine Exec.weaken (Exec.more ?_ h₁ h₂) ?_
    · rfl
    · rw [List.length_cons] at hl
      omega

private theorem nonempty (xs : List Bool) :
    (raw xs.reverse).head?.isSome = !xs.isEmpty := by
  have he : xs.reverse.isEmpty = xs.isEmpty := List.isEmpty_reverse
  rw [←he]
  generalize xs.reverse = ys
  cases ys <;> rfl

private theorem significant (r : List Bool) :
    (raw (trimBits r).reverse).head?.isSome = decide (0 < value r) := by
  rw [nonempty,← (trimBits_spec r).1]
  rcases (trimBits_spec r).2.1 with h | ⟨l,h⟩
  · rw [h]; rfl
  · have hp : 0 < value (l ++ [true]) := by
      rw [PEJ3BinaryWidths.value_append]
      have h1 : value [true] = 1 := rfl
      rw [h1]
      positivity
    rw [h,decide_eq_true hp]
    simp

/-- Leading zeroes in the remainder are stripped before the sign test.
Adding a single unsigned bit forces negative non-integral inputs down. -/
private def correction (neg : Bool) : Cmd :=
  move 18 19 ;;ₕ strip 19 ;;ₕ
    (.look 19 fun t => .push 20 (some (neg && t.isSome))) ;;ₕ erase 19

private theorem correction_exec (s : Mem) (d g q r : List Bool) (neg : Bool) (dst : List Symbol) :
    Exec (correction neg) (bank s [] d g [] q r [] [] dst)
      (bank s [] d g [] q [] [] [carryBit neg r] dst)
      (9*r.length+5) := by
  have h₁ := move_exec (bank s [] d g [] q r [] [] dst) 18 19 (by decide) _ (get18 ..)
  rw [get19,app_raw,show ([] : List Symbol) = raw [] from rfl,set18,set19] at h₁
  have h₂ := strip_exec (bank s [] d g [] q [] r.reverse [] dst) 19 r (get19 ..)
  rw [set19] at h₂
  have h₃ : Exec (.look 19 fun t => .push 20 (some (neg && t.isSome)))
      (bank s [] d g [] q [] (trimBits r).reverse [] dst)
      (bank s [] d g [] q [] (trimBits r).reverse [carryBit neg r] dst) (1+1) := by
    apply Exec.look
    rw [get19,significant]
    have hp : pushAt (bank s [] d g [] q [] (trimBits r).reverse [] dst) 20
        (some (carryBit neg r)) =
        bank s [] d g [] q [] (trimBits r).reverse [carryBit neg r] dst := by
      rw [pushAt,get20,raw_cons,set20]
    rw [←hp]
    exact Exec.push
  have h₄ := erase_exec (bank s [] d g [] q [] (trimBits r).reverse [carryBit neg r] dst)
    19 _ (get19 ..)
  rw [show ([] : List Symbol) = raw [] from rfl,set19,List.length_reverse] at h₄
  refine Exec.weaken (Exec.seq h₁ (Exec.seq h₂ (Exec.seq h₃ h₄))) ?_
  have h := (trimBits_spec r).2.2.1
  omega

private def correct (neg : Bool) : Cmd :=
  correction neg ;;ₕ addCmd 17 20 19 ;;ₕ erase 17 ;;ₕ erase 20 ;;ₕ erase 7

private theorem correct_exec (s : Mem) (d g q r : List Bool) (neg : Bool) (dst : List Symbol)
    (blank : ∀ k : PortId, 26 ≤ k.val → s k = []) :
    Exec (correct neg) (bank s [] d g [] q r [] [] dst)
      (bank s [] [] g [] [] [] (rounded neg q r) [] dst)
      (300*(d.length+q.length+r.length+1)) := by
  have h₁ := correction_exec s d g q r neg dst
  have h₂ := addCmd_exec (bank s [] d g [] q [] [] [carryBit neg r] dst) 17 20 19 q
    [carryBit neg r] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    rfl rfl (blanks _ _ _ _ _ _ _ _ _ _ blank)
  rw [get19,app_raw,set19] at h₂
  let m := rounded neg q r
  have h₃ := erase_exec (bank s [] d g [] q [] m [carryBit neg r] dst) 17 _ (get17 ..)
  have h₄ := erase_exec (bank s [] d g [] [] [] m [carryBit neg r] dst) 20 _ (get20 ..)
  have h₅ := erase_exec (bank s [] d g [] [] [] m [] dst) 7 _ (get7 ..)
  rw [show ([] : List Symbol) = raw [] from rfl,set17] at h₃
  rw [show ([] : List Symbol) = raw [] from rfl,set20] at h₄
  rw [show ([] : List Symbol) = raw [] from rfl,set7] at h₅
  refine Exec.weaken (Exec.seq h₁ (Exec.seq h₂ (Exec.seq h₃ (Exec.seq h₄ h₅)))) ?_
  simp only [List.length_cons,List.length_nil]
  omega

private def emit (neg : Bool) : Cmd :=
  move 19 20 ;;ₕ strip 20 ;;ₕ .look 20 fun t =>
    .push 5 none ;;ₕ move 20 5 ;;ₕ .push 5 (some (neg && t.isSome))

private theorem emit_exec (s : Mem) (g m : List Bool) (neg : Bool) (dst : List Symbol) :
    Exec (emit neg) (bank s [] [] g [] [] [] m [] dst)
      (bank s [] [] g [] [] [] [] [] (raw (sign neg m :: trimBits m) ++ none :: dst))
      (9*m.length+6) := by
  have h₁ := move_exec (bank s [] [] g [] [] [] m [] dst) 19 20 (by decide) _ (get19 ..)
  rw [get20,app_raw,show ([] : List Symbol) = raw [] from rfl,set19,set20] at h₁
  have h₂ := strip_exec (bank s [] [] g [] [] [] [] m.reverse dst) 20 m (get20 ..)
  rw [set20] at h₂
  have h₃ : Exec (.push 5 none) (bank s [] [] g [] [] [] [] (trimBits m).reverse dst)
      (bank s [] [] g [] [] [] [] (trimBits m).reverse (none::dst)) 1 := by
    rw [←set5 s [] [] g [] [] [] [] (trimBits m).reverse dst (none::dst)]
    exact Exec.push
  have h₄ := move_exec (bank s [] [] g [] [] [] [] (trimBits m).reverse (none::dst))
    20 5 (by decide) _ (get20 ..)
  rw [get5,show ([] : List Symbol) = raw [] from rfl,set20,set5,
    List.reverse_reverse,List.length_reverse] at h₄
  have h₅ : Exec (.push 5 (some (sign neg m)))
      (bank s [] [] g [] [] [] [] [] (raw (trimBits m) ++ none :: dst))
      (bank s [] [] g [] [] [] [] [] (raw (sign neg m :: trimBits m) ++ none :: dst)) 1 := by
    rw [←set5 s [] [] g [] [] [] [] [] (raw (trimBits m) ++ none :: dst)
        (raw (sign neg m :: trimBits m) ++ none :: dst)]
    exact Exec.push
  refine Exec.weaken (m := (3*m.length+1)+(3*m.length+1+(1+(1+(3*(trimBits m).length+1+1)))))
    (Exec.seq h₁ (Exec.seq h₂ ?_)) ?_
  · apply Exec.look
    rw [get20,nonempty]
    exact Exec.seq h₃ (Exec.seq h₄ h₅)
  · have h := (trimBits_spec m).2.2.1
    omega

private def start (neg : Bool) : Cmd :=
  setup ;;ₕ divide ;;ₕ correct neg ;;ₕ emit neg

private theorem charge (z n d x q r m : ℕ) (hx : x = n+z) (hq : q = x)
    (hr : r ≤ d+x) (hm : m ≤ max q 1 + 1) :
    1 + ((4*z+1+(3*z+1+(3*n+1))) +
      ((x*(500*(z+n+d+1)+1)+1) + (300*(d+q+r+1)+(9*m+6)))) ≤
        10000*(z+n+d+1)^3 := by
  let N := z+n+d
  have hx' : x ≤ N := by dsimp [N]; omega
  have h₁ : 4*z+1+(3*z+1+(3*n+1)) ≤ 10*(N+1) := by dsimp [N]; omega
  have h₂ : 300*(d+q+r+1)+(9*m+6) ≤ 1000*(N+1) := by dsimp [N]; omega
  have h₃ := Nat.mul_le_mul_right (500*(N+1)+1) hx'
  calc
    _ ≤ 1 + (10*(N+1) + ((N*(500*(N+1)+1)+1) + 1000*(N+1))) := by
      change 1 + (_ + ((x*(500*(N+1)+1)+1) + _)) ≤ _
      omega
    _ ≤ 10000*(N+1)^3 := by nlinarith [Nat.zero_le (N^3)]

end BirthFloor

open BirthFloor in
/-- The sign is consumed from the numerator stack before entering the
same restoring division in both sign branches. -/
def roundCmd : Cmd := .take 6 (fun c => start (c.join.getD false))

namespace BirthFloor

private theorem start_exec (s : Mem) (n d : List Bool) (neg : Bool)
    (bits : ℕ) (hd : 0 < value d) (dst : List Symbol)
    (blank : ∀ k : PortId, 26 ≤ k.val → s k = []) :
    let r := (roundData (List.replicate bits ()) ⟨(neg,n),d⟩).1
    Exec roundCmd (bank s (neg::n) d (List.replicate bits true) [] [] [] [] [] dst)
      (bank s [] [] (List.replicate bits true) [] [] [] [] [] (raw (r.1::r.2) ++ none :: dst))
      (10000*(bits+n.length+d.length+1)^3) := by
  let x := stream n bits
  let g := List.replicate bits true
  let qr := division d x [] []
  let mag := rounded neg qr.1 qr.2
  have hx : x.length = n.length+bits := by simp [x,stream]
  obtain ⟨hq,hr,_⟩ := division_zero d x hd
  have hm : mag.length ≤ max qr.1.length 1 + 1 :=
    PEJ3BitAdd.add_length_le qr.1 [carryBit neg qr.2]
  have h₁ := setup_exec s n d dst bits
  have h₂ := divide_exec s d g x [] [] dst blank (bits+n.length+d.length)
    (by rw [List.length_nil]; omega)
  have h₃ := correct_exec s d g qr.1 qr.2 neg dst blank
  have h₄ := emit_exec s g mag neg dst
  have hs := Exec.seq h₁ (Exec.seq h₂ (Exec.seq h₃ h₄))
  dsimp only
  rw [rounded_eq neg n d bits hd]
  refine Exec.weaken (Exec.take ?_) (charge bits n.length d.length x.length qr.1.length
    qr.2.length mag.length hx hq hr hm)
  rw [dropAt,get6,tail_raw,set6]
  exact hs

private theorem frame (s : Mem) (bits : ℕ) (hg : s 15 = List.replicate bits (some true))
    (blank : ∀ k : PortId, 16 ≤ k.val → s k = []) (n d : List Bool) (dst : List Symbol) :
    bank s n d (List.replicate bits true) [] [] [] [] [] dst =
      update (update (update s 6 (raw n)) 7 (raw d)) 5 dst := by
  funext i
  by_cases h5 : i = 5
  · simp [h5,bank]
  by_cases h6 : i = 6
  · simp [h6,bank]
  by_cases h7 : i = 7
  · simp [h7,bank]
  by_cases h15 : i = 15
  · simp [h15,bank,hg,raw]
  simp only [bank,if_neg h5,if_neg h6,if_neg h7,if_neg h15,
    update_of_ne h5,update_of_ne h6,update_of_ne h7]
  split_ifs with h16 h17 h18 h19 h20
  · subst i; exact (blank 16 (by decide)).symm
  · subst i; exact (blank 17 (by decide)).symm
  · subst i; exact (blank 18 (by decide)).symm
  · subst i; exact (blank 19 (by decide)).symm
  · subst i; exact (blank 20 (by decide)).symm
  · rfl

end BirthFloor

open BirthFloor in
/-- The whole rounded word is prepended to stack 5, including a stop
cell. Stack 15 is restored, both operands and all scratch are consumed. -/
theorem roundCmd_exec (s : Mem) (bits : ℕ) (w : RationalWord) (den : 0 < value w.denominator)
    (hg : s 15 = List.replicate bits (some true)) (hn : s 6 = raw (w.numerator.1::w.numerator.2))
    (hd : s 7 = raw w.denominator) (blank : ∀ k : PortId, 16 ≤ k.val → s k = []) :
    let r := (roundData (List.replicate bits ()) w).1
    Exec roundCmd s (update (update (update s 6 []) 7 []) 5 (raw (r.1::r.2) ++ none :: s 5))
      (10000*(bits + w.numerator.2.length + w.denominator.length + 1)^3) := by
  obtain ⟨⟨neg,n⟩,d⟩ := w
  have h := start_exec s n d neg bits den (s 5) (fun k hk => blank k (by omega))
  dsimp only at hn hd h
  rw [frame s bits hg blank,frame s bits hg blank,←hn,←hd,
    update_eq_self,update_eq_self,update_eq_self] at h
  exact h

end CoconutDecember.PEJ5NativeHeadPrepare

namespace CoconutDecember.PEJ5NativeHeadPrepare
open PEJ5WindowMachineTime EntryMachine Function
open PEJ3BitSubtract (value)

namespace GridEdges

private def liftMarks : Cmd :=
  .loop 5 (fun x => x.join.isSome) (.take 5 fun _ => .push 15 (some true))

private def marks (n : ℕ) : List Symbol := List.replicate n (some true)

private theorem lift_exec (s : Mem) (n : ℕ) (h : s 5 = marks n ++ [none]) :
    Exec liftMarks s (update (update s 5 [none]) 15 (marks n ++ s 15)) (3*n+1) := by
  induction n generalizing s with
  | zero =>
    change s 5 = [none] at h
    change Exec _ s (update (update s 5 [none]) 15 (s 15)) 1
    rw [←h,update_eq_self,update_eq_self]
    apply Exec.stop
    rw [h]; rfl
  | succ n ih =>
    let t := pushAt (dropAt s 5) 15 (some true)
    have ht : t 5 = marks n ++ [none] := by
      simp [t,pushAt,dropAt,h,marks,List.replicate_succ]
    have eq : update (update t 5 [none]) 15 (marks n ++ t 15) =
        update (update s 5 [none]) 15 (marks (n+1) ++ s 15) := by
      funext k
      by_cases h5 : k = 5 <;> by_cases h15 : k = 15 <;>
        simp [h5,h15,t,pushAt,dropAt,marks,List.replicate_succ',List.append_assoc]
    rw [←eq,show 3*(n+1)+1 = 1+(1+1)+(3*n+1) by omega]
    refine Exec.more ?_ (Exec.take Exec.push) (ih t ht)
    rw [h,marks,List.replicate_succ];rfl

private def copyGrid : Cmd := liftMarks ;;ₕ .take 5 (fun _ => .skip)

private theorem copy_exec (s : Mem) (n : ℕ) (h5 : s 5 = []) (h15 : s 15 = []) :
    Exec copyGrid (update s 5 (StoredFrames.wire (PEJ3BirthValueTape.encodeBirth n) ++ s 5))
      (update s 15 (marks n)) (3*n+1+(1+1)) := by
  have start : StoredFrames.wire (PEJ3BirthValueTape.encodeBirth n) ++ s 5 =
      marks n ++ [none] := by simp [StoredFrames.wire,PEJ3BirthValueTape.encodeBirth,h5,marks]
  rw [start]
  have h := lift_exec (update s 5 (marks n ++ [none])) n (update_self ..)
  rw [update_idem,update_of_ne (show (15 : PortId) ≠ 5 from by decide),h15,List.append_nil] at h
  refine Exec.seq h (Exec.take ?_)
  have eq : dropAt (update (update s 5 [none]) 15 (marks n)) 5 = update s 15 (marks n) := by
    funext k
    by_cases h : k = 5 <;> by_cases hl : k = 15 <;> simp [h,hl,dropAt,h5]
  rw [eq]
  exact Exec.skip

end GridEdges

def edgeCost (bits : List Bool) := 20*(bits.length + value bits + 1)^2

/-- Materialize the shared unary grid on 15 and keep the original binary
plan word. The temporary birth stop cell on 5 is consumed as well. -/
def openGrid : Cmd := emitBirth ;;ₕ GridEdges.copyGrid

theorem openGrid_exec (s : Mem) (bits : List Bool) (h : s 1 = raw bits)
    (blank : ∀ k : PortId, 5 ≤ k.val → s k = []) :
    Exec openGrid s (update s 15 (List.replicate (value bits) (some true))) (edgeCost bits) := by
  have hs := emitBirth_exec s bits h (fun k hk => blank k (by omega))
  have hc := GridEdges.copy_exec s (value bits) (blank 5 (by decide)) (blank 15 (by decide))
  refine Exec.weaken (Exec.seq hs hc) ?_
  unfold edgeCost
  have hm := Nat.le_mul_of_pos_left (bits.length + value bits + 1) (show 0 < bits.length + value bits + 1 by omega)
  rw [pow_two]
  omega

def closeGrid : Cmd := .loop 15 Option.isSome (.take 15 fun _ => .skip)

theorem closeGrid_exec (s : Mem) (n : ℕ) (h : s 15 = List.replicate n (some true)) :
    Exec closeGrid s (update s 15 []) (4*(n+1)) := by
  induction n generalizing s with
  | zero =>
    rw [List.replicate_zero] at h
    rw [←h,update_eq_self]
    refine Exec.weaken (Exec.stop ?_) (by decide)
    rw [h];rfl
  | succ n ih =>
    rw [List.replicate_succ] at h
    have hc := ih (dropAt s 15) (by simp [dropAt,h])
    rw [show update (dropAt s 15) 15 [] = update s 15 [] from update_idem ..] at hc
    refine Exec.weaken (Exec.more ?_ (Exec.take Exec.skip) hc) (by omega)
    rw [h];rfl

namespace GridEdges

/-- One overwrite consumes one cell of the old right stack when present.
The outer option keeps field delimiters distinct from exhaustion of stack 5. -/
private def appendLoop : Cmd :=
  .loop 5 Option.isSome (.take 5 fun c => .push 2 (c.getD none) ;;ₕ .take 3 fun _ => .skip)

private theorem append_exec (s : Mem) (body : List Symbol) (h : s 5 = body) :
    Exec appendLoop s (update (update (update s 2 (body.reverse ++ s 2))
      3 ((s 3).drop body.length)) 5 []) (5*body.length+1) := by
  induction body generalizing s with
  | nil =>
    have hs : update (update (update s 2 (s 2)) 3 (s 3)) 5 [] = s := by
      rw [update_eq_self,update_eq_self,←h,update_eq_self]
    simp only [List.reverse_nil,List.nil_append,List.length_nil,List.drop_zero,hs]
    apply Exec.stop
    rw [h];rfl
  | cons c body ih =>
    let t := dropAt (pushAt (dropAt s 5) 2 c) 3
    have ht : t 5 = body := by simp [t,dropAt,pushAt,h]
    have first : Exec (.take 5 fun a => .push 2 (a.getD none) ;;ₕ .take 3 fun _ => .skip)
        s t (1+(1+(1+1))) := by
      apply Exec.take
      rw [h]
      exact Exec.seq Exec.push (Exec.take Exec.skip)
    have eq :
        update (update (update t 2 (body.reverse ++ t 2)) 3 ((t 3).drop body.length)) 5 [] =
        update (update (update s 2 ((c::body).reverse ++ s 2))
          3 ((s 3).drop (c::body).length)) 5 [] := by
      have hdrop : (s 3).tail.drop body.length = (s 3).drop (c::body).length := by
        rw [←List.drop_one,List.drop_drop,List.length_cons,Nat.add_comm]
      funext k
      by_cases h5 : k = 5 <;> by_cases h2 : k = 2 <;> by_cases h3 : k = 3 <;>
        simp [h5,h2,h3,t,dropAt,pushAt,List.reverse_cons,List.append_assoc,hdrop]
    rw [←eq,show 5*(c::body).length+1 = 1+(1+(1+(1+1)))+(5*body.length+1) by simp;omega]
    refine Exec.more ?_ first (ih t ht)
    rw [h];rfl

end GridEdges

/-- Remove the old terminator, append the live record and place a fresh
terminator over the unconsumed tail. -/
def commitRecord : Cmd :=
  (.take 3 fun _ => .skip) ;;ₕ GridEdges.appendLoop ;;ₕ .push 3 none

theorem commitRecord_exec (s : Mem) (body tail : List Symbol) (h : s 5 = body)
    (hr : s 3 = none :: tail) :
    Exec commitRecord s (update (update (update s 2 (body.reverse ++ s 2)) 3
      (none :: tail.drop body.length)) 5 []) (8*(body.length+1)) := by
  let t := dropAt s 3
  have ht : t 5 = body := by simp [t,dropAt,h]
  let u := update (update (update t 2 (body.reverse ++ t 2)) 3 ((t 3).drop body.length)) 5 []
  have hu : pushAt u 3 none =
      update (update (update s 2 (body.reverse ++ s 2)) 3 (none :: tail.drop body.length)) 5 [] := by
    funext k
    by_cases h5 : k = 5 <;> by_cases h2 : k = 2 <;> by_cases h3 : k = 3 <;>
      simp [h5,h2,h3,t,u,dropAt,pushAt,hr]
  rw [←hu]
  exact Exec.weaken (Exec.seq (Exec.take Exec.skip)
    (Exec.seq (GridEdges.append_exec t body ht) Exec.push)) (by omega)

end CoconutDecember.PEJ5NativeHeadPrepare

namespace CoconutDecember.PEJ5NativeHeadPrepare

open PEJ5WindowMachineTime EntryMachine Function
open PEJ3CacheRoundCodes (RationalWord wordCells roundData roundedRow)
open PEJ3BitSubtract (value)
open PEJ5WindowMachineTime.LayerOutputResidual (Fits maxWidth affine_scan_bound)
open PEJ5WindowMachineTime.LayerFrames (linearLane linearLane_spec)
open PEJ5WindowMachineTime.StoredFrames (wire wire_word)
open PEJ5FramedRowAndCache (fractionOf)
open PEJ3ScoreTape (encodeWord encodeRows)
open PEJ3CacheValueProjection (encodeRecord)

namespace RecordWork

/-- The target is a stack, so write the last lane first. -/
def program {d : ℕ} : {n : ℕ} → (Fin n → Fin d → ℚ) → (Fin n → ℚ) → Cmd
  | 0, _, _ => .skip
  | n+1, M, b =>
    program (n := n) (fun i => M i.succ) (fun i => b i.succ) ;;ₕ
    affineCmd (fun j => fractionOf (M 0 j)) (fractionOf (b 0)) ;;ₕ roundCmd

def fields {d n : ℕ} (M : Fin n → Fin d → ℚ) (b : Fin n → ℚ)
    (xs : Fin d → RationalWord) (bits : ℕ) :=
  wire (encodeRows (List.ofFn fun i =>
    (roundData (List.replicate bits ()) (linearLane M b xs i).word).1))

private theorem fields_cons {d n : ℕ} (M : Fin (n+1) → Fin d → ℚ) (b : Fin (n+1) → ℚ)
    (xs : Fin d → RationalWord) (bits : ℕ) :
    fields M b xs bits =
      wire (encodeWord (roundData (List.replicate bits ()) (linearLane M b xs 0).word).1) ++
      fields (fun i : Fin n => M i.succ) (fun i => b i.succ) xs bits := by
  unfold fields
  rw [List.ofFn_succ,PEJ3ScoreTape.encodeRows_cons]
  exact List.map_append

private theorem emitted (s : Mem) (bits : ℕ) (y : RationalWord)
    (hd : 0 < value y.denominator)
    (hu : s 15 = List.replicate bits (some true))
    (blank : ∀ k : PortId, 6 ≤ k.val → k.val ≠ 15 → s k = []) :
    Exec roundCmd (accAt s y)
      (update s 5 (wire (encodeWord (roundData (List.replicate bits ()) y).1) ++ s 5))
      (10000*(bits+y.numerator.2.length+y.denominator.length+1)^3) := by
  have h := roundCmd_exec (accAt s y) bits y hd (by simp [accAt,hu])
    (by simp [accAt,magIn]) (by simp [accAt]) (by
      intro k hk
      have h6 : k ≠ 6 := by intro he; subst k; revert hk; decide
      have h7 : k ≠ 7 := by intro he; subst k; revert hk; decide
      simp [accAt,h6,h7,blank k (by omega) (by omega)])
  have clean : update (update (accAt s y) 6 []) 7 [] = s := by
    funext k
    by_cases h7 : k = 7
    · subst k
      simp [blank 7 (by decide) (by decide)]
    by_cases h6 : k = 6
    · subst k
      simp [blank 6 (by decide) (by decide)]
    simp [accAt,h6,h7]
  rw [wire_word]
  simpa only [clean,show accAt s y 5 = s 5 by simp [accAt],StoredFrames.signedBody,
    raw,List.append_assoc,List.singleton_append] using h

def cost (d B n : ℕ) (grid : List Bool) :=
  n*(21000000*((d+1)*(maxWidth B d+grid.length+value grid+1)^3))+1

private theorem step_cost (d B n : ℕ) (grid : List Bool) (y : RationalWord)
    (h : Fits y (maxWidth B d)) :
    cost d B n grid +
      (affineCost B d+10000*(value grid+y.numerator.2.length+y.denominator.length+1)^3) ≤
    cost d B (n+1) grid := by
  let L := maxWidth B d+grid.length+value grid+1
  have sq := Nat.pow_le_pow_left (show maxWidth B d+1 ≤ L by unfold L; omega) 2
  have q : L^2 ≤ L^3 := Nat.pow_le_pow_right (by unfold L; omega) (by decide)
  have m := Nat.mul_le_mul_left (d+1) (sq.trans q)
  have p : L^3 ≤ (d+1)*L^3 := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have cube := Nat.pow_le_pow_left
    (show value grid+y.numerator.2.length+y.denominator.length+1 ≤ 2*L by
      obtain ⟨h₁,h₂⟩ := h
      unfold L
      omega) 3
  rw [mul_pow] at cube
  have eq : cost d B (n+1) grid = cost d B n grid + 21000000*((d+1)*L^3) := by
    unfold cost L
    ring
  rw [eq,affineCost,Nat.mul_assoc 20000000]
  omega

theorem program_exec {d n : ℕ} (M : Fin n → Fin d → ℚ) (b : Fin n → ℚ)
    (s : Mem) (xs : Fin d → RationalWord) (grid : List Bool) (B : ℕ)
    (den : ∀ j, 0 < value (xs j).denominator)
    (hx : ∀ j, Fits (xs j) B)
    (hm : ∀ i j, Fits (fractionOf (M i j)) B) (hb : ∀ i, Fits (fractionOf (b i)) B)
    (tail : List Symbol) (hs : s 0 = wire (wordCells xs) ++ tail)
    (hu : s 15 = List.replicate (value grid) (some true))
    (blank : ∀ k : PortId, 6 ≤ k.val → k.val ≠ 15 → s k = []) :
    Exec (program M b) s (update s 5 (fields M b xs (value grid) ++ s 5)) (cost d B n grid) := by
  induction n with
  | zero =>
    have empty : fields M b xs (value grid) = [] := by simp [fields,encodeRows,wire]
    rw [empty,List.nil_append,update_eq_self]
    simp only [cost,Nat.zero_mul,Nat.zero_add,program]
    exact Exec.skip
  | succ n ih =>
    let ms := fun i : Fin n => M i.succ
    let bs := fun i : Fin n => b i.succ
    let t := update s 5 (fields ms bs xs (value grid) ++ s 5)
    have init : Exec (program ms bs) s t (cost d B n grid) :=
      ih ms bs (fun i => hm i.succ) (fun i => hb i.succ)
    have clean (k : PortId) (hk : 6 ≤ k.val) (ne : k.val ≠ 15) : t k = [] := by
      have h5 : k ≠ 5 := by intro he; subst k; revert hk; decide
      simp [t,h5,blank k hk ne]
    let w := fun j => fractionOf (M 0 j)
    let y := (linearLane M b xs 0).word
    have affine : Exec (affineCmd w (fractionOf (b 0))) t (accAt t y) (affineCost B d) :=
      affineCmd_exec t w xs (fractionOf (b 0)) B (hm 0) hx (hb 0) tail (by simp [t,hs])
        (fun k hk _ ne => clean k hk ne)
    have rounded := emitted t (value grid) y (linearLane_spec M b xs den 0).1 (by simp [t,hu]) clean
    have eq : update t 5 (wire (encodeWord (roundData (List.replicate (value grid) ()) y).1) ++ t 5) =
        update s 5 (fields M b xs (value grid) ++ s 5) := by
      rw [fields_cons]
      simp [t,ms,bs,y,List.append_assoc]
    rw [eq] at rounded
    exact (Exec.seq init (.seq affine rounded)).weaken
      (step_cost d B n grid y (affine_scan_bound w xs (fractionOf (b 0)) B (hm 0) hx (hb 0)).1)

theorem from_coeff {d n : ℕ} (M : Matrix (Fin n) (Fin d) ℚ) (b : Fin n → ℚ)
    (s : Mem) (xs : Fin d → RationalWord) (grid : List Bool) (B : ℕ)
    (den : ∀ j, 0 < value (xs j).denominator)
    (hx : ∀ j, Fits (xs j) B) (hc : coeffWidth M b ≤ B)
    (tail : List Symbol) (hs : s 0 = wire (wordCells xs) ++ tail)
    (hu : s 15 = List.replicate (value grid) (some true))
    (blank : ∀ k : PortId, 6 ≤ k.val → k.val ≠ 15 → s k = []) :
    Exec (program M b) s (update s 5 (fields M b xs (value grid) ++ s 5)) (cost d B n grid) := by
  have h (i : Fin n) := (Finset.le_sup
    (f := fun i => max (constWidth (b i)) (Finset.univ.sup fun j => constWidth (M i j)))
    (Finset.mem_univ i)).trans hc
  have fits (q : ℚ) (hq : constWidth q ≤ B) : Fits (fractionOf q) B := max_le_iff.mp hq
  exact program_exec M b s xs grid B den hx
    (fun i j => fits (M i j) ((Finset.le_sup (f := fun k => constWidth (M i k))
      (Finset.mem_univ j)).trans (max_le_iff.mp (h i)).2))
    (fun i => fits (b i) (max_le_iff.mp (h i)).1) tail hs hu blank

end RecordWork

def recordCmd {d : ℕ} (W : I4.HeadWeights d) : Cmd :=
  RecordWork.program W.WV W.bV ;;ₕ RecordWork.program W.WK W.bK ;;ₕ emitBirth

def recordCost {d : ℕ} (W : I4.HeadWeights d) (B : ℕ) (grid : List Bool) :=
  100000000*(W.qkDim+W.valueDim+1)*(d+1)*(outputWidth W B+grid.length+value grid+1)^3

open RecordWork (cost fields)

private theorem record_cost {d : ℕ} (W : I4.HeadWeights d) (B : ℕ) (grid : List Bool) :
    cost d (max B (modelWidth W)) W.valueDim grid +
        (cost d (max B (modelWidth W)) W.qkDim grid + 12*(grid.length + value grid + 1)^2) ≤
      recordCost W B grid := by
  let L := outputWidth W B+grid.length+value grid+1
  let S := (d+1)*L^3
  have sq := Nat.pow_le_pow_left (show grid.length+value grid+1 ≤ L by unfold L; omega) 2
  have q : L^2 ≤ L^3 := Nat.pow_le_pow_right (by unfold L; omega) (by decide)
  have p : L^3 ≤ S := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have pos : 0 < S := by unfold S L; positivity
  have eq : recordCost W B grid =
      100000000*(W.qkDim*S) + 100000000*(W.valueDim*S) + 100000000*S := by
    unfold recordCost S L
    ring
  have form (n : ℕ) : cost d (max B (modelWidth W)) n grid = 21000000*(n*S)+1 := by
    unfold cost S L outputWidth
    ring
  rw [eq,form,form]
  omega

/-- All output lanes use the same stored grid. Accumulators and
division ports are returned empty while the hidden frame and previous
contents of the destination are retained. -/
theorem recordCmd_exec {d : ℕ} (W : I4.HeadWeights d) (s : Mem) (xs : Fin d → RationalWord)
    (grid : List Bool) (B : ℕ) (den : ∀ j, 0 < value (xs j).denominator)
    (hx : ∀ j, Fits (xs j) B) (tail : List Symbol) (hs : s 0 = wire (wordCells xs) ++ tail)
    (hg : s 1 = raw grid) (hu : s 15 = List.replicate (value grid) (some true))
    (blank : ∀ k : PortId, 6 ≤ k.val → k.val ≠ 15 → s k = []) :
    Exec (recordCmd W) s (update s 5 (wire (encodeRecord (record W (value grid) xs)) ++ s 5))
      (recordCost W B grid) := by
  let C := max B (modelWidth W)
  have bounds := max_le_iff.mp (max_le_iff.mp (le_max_right B (modelWidth W))).2
  have input (i : Fin d) : Fits (xs i) C :=
    ⟨(hx i).1.trans (le_max_left _ _),(hx i).2.trans (le_max_left _ _)⟩
  let vs := fields W.WV W.bV xs (value grid)
  let ks := fields W.WK W.bK xs (value grid)
  let t := update s 5 (vs ++ s 5)
  let u := update t 5 (ks ++ t 5)
  have vals := RecordWork.from_coeff W.WV W.bV s xs grid C den input bounds.2 tail hs hu blank
  have keys := RecordWork.from_coeff W.WK W.bK t xs grid C den input bounds.1 tail
    (by simp [t,hs]) (by simp [t,hu]) (by
      intro k hk ne
      have h5 : k ≠ 5 := by intro he; subst k; revert hk; decide
      simp [t,h5,blank k hk ne])
  have stored := emitBirth_exec u grid (by simp [u,t,hg]) (by
    intro k hk
    have h5 : k ≠ 5 := by intro he; subst k; revert hk; decide
    simp [u,t,h5,blank k (by omega) (by omega)])
  have e : update u 5 (wire (PEJ3BirthValueTape.encodeBirth (value grid)) ++ u 5) =
      update s 5 (wire (encodeRecord (record W (value grid) xs)) ++ s 5) := by
    simp [u,t,ks,vs,fields,encodeRecord,record,roundedRow,wire,keyWords,valWords,List.append_assoc]
  rw [e] at stored
  exact (Exec.seq vals (.seq keys stored)).weaken (record_cost W B grid)

end CoconutDecember.PEJ5NativeHeadPrepare

namespace CoconutDecember.PEJ5NativeHeadPrepare
open PEJ5WindowMachineTime EntryMachine Function
open PEJ3BitSubtract (value)
open PEJ3WeightBitCost (trimBits trimBits_spec)
open PEJ3PhysicalTableBuild (trimBits_eq_encode)
open BirthFloor

/-- Restoring division on two unsigned words. After the last trial, both
outputs are stripped of high zeroes and returned in little-endian order. -/
def divModCmd : Cmd :=
  move 6 16 ;;ₕ divide ;;ₕ erase 7 ;;ₕ
    move 17 19 ;;ₕ strip 19 ;;ₕ move 19 6 ;;ₕ
    move 18 19 ;;ₕ strip 19 ;;ₕ move 19 7

private theorem divMod_charge (x y q r : ℕ) (hq : q = x) (hr : r ≤ y+x) :
    (3*x+1) + ((x*(500*(x+y+1)+1)+1) + ((3*y+1) +
      ((3*q+1) + ((3*q+1) + ((3*q+1) + ((3*r+1) + ((3*r+1) + (3*r+1)))))))) ≤
    10000*(x+y+1)^3 := by
  have hh := Nat.mul_le_mul_right (500*(x+y+1)+1) (Nat.le_add_right x y)
  calc
    _ ≤ (x+y)*(500*(x+y+1)+1) + 50*(x+y+1) := by omega
    _ ≤ _ := by
      generalize x+y = z
      nlinarith [Nat.zero_le (z^3)]

theorem divModCmd_exec (s : Mem) (x y : List Bool) (pos : 0 < value y)
    (hx : s 6 = raw x) (hy : s 7 = raw y) (blank : ∀ k : PortId, 15 ≤ k.val → s k = []) :
    Exec divModCmd s
      (update (update s 6 (raw (PEJ3WeightEncode.encode (value x / value y))))
        7 (raw (PEJ3WeightEncode.encode (value x % value y))))
      (10000*(x.length+y.length+1)^3) := by
  let v := division y x.reverse [] []
  let q := v.1
  let r := v.2
  have h₁ := move_exec (bank s x y [] [] [] [] [] [] (s 5)) 6 16 (by decide) _ (get6 ..)
  rw [get16,app_raw,show ([] : List Symbol) = raw [] from rfl,set6,set16] at h₁
  have h₂ := divide_exec s y [] x.reverse [] [] (s 5) (fun k hk => blank k (by omega))
    (x.length+y.length) (by simp [Nat.add_comm])
  rw [List.length_reverse] at h₂
  have h₃ := erase_exec (bank s [] y [] [] q r [] [] (s 5)) 7 _ (get7 ..)
  rw [show ([] : List Symbol) = raw [] from rfl,set7] at h₃
  have h₄ := move_exec (bank s [] [] [] [] q r [] [] (s 5)) 17 19 (by decide) _ (get17 ..)
  rw [get19,app_raw,show ([] : List Symbol) = raw [] from rfl,set17,set19] at h₄
  have h₅ := strip_exec (bank s [] [] [] [] [] r q.reverse [] (s 5)) 19 q (get19 ..)
  rw [set19] at h₅
  have h₆ := move_exec (bank s [] [] [] [] [] r (trimBits q).reverse [] (s 5)) 19 6
    (by decide) _ (get19 ..)
  rw [get6,app_raw,show ([] : List Symbol) = raw [] from rfl,set19,set6,
    List.reverse_reverse,List.length_reverse] at h₆
  have h₇ := move_exec (bank s (trimBits q) [] [] [] [] r [] [] (s 5)) 18 19
    (by decide) _ (get18 ..)
  rw [get19,app_raw,show ([] : List Symbol) = raw [] from rfl,set18,set19] at h₇
  have h₈ := strip_exec (bank s (trimBits q) [] [] [] [] [] r.reverse [] (s 5)) 19 r (get19 ..)
  rw [set19] at h₈
  have h₉ := move_exec (bank s (trimBits q) [] [] [] [] [] (trimBits r).reverse [] (s 5)) 19 7
    (by decide) _ (get19 ..)
  rw [get7,app_raw,show ([] : List Symbol) = raw [] from rfl,set19,set7,
    List.reverse_reverse,List.length_reverse] at h₉
  have h₆' := Exec.weaken h₆ (show 3*(trimBits q).length+1 ≤ 3*q.length+1 by
    have h := (trimBits_spec q).2.2.1
    omega)
  have h₉' := Exec.weaken h₉ (show 3*(trimBits r).length+1 ≤ 3*r.length+1 by
    have h := (trimBits_spec r).2.2.1
    omega)
  have run := Exec.seq h₁ (Exec.seq h₂ (Exec.seq h₃ (Exec.seq h₄ (Exec.seq h₅
    (Exec.seq h₆' (Exec.seq h₇ (Exec.seq h₈ h₉')))))))
  have bank_eq (n d : List Bool) :
      bank s n d [] [] [] [] [] [] (s 5) = update (update s 6 (raw n)) 7 (raw d) := by
    have he := frame s 0 (blank 15 (by decide)) (fun k hk => blank k (by omega)) n d (s 5)
    have hh : (update (update s 6 (raw n)) 7 (raw d)) 5 = s 5 := by simp
    rw [show update (update (update s 6 (raw n)) 7 (raw d)) 5 (s 5) =
        update (update s 6 (raw n)) 7 (raw d) by
          conv => lhs; arg 3; rw [←hh]
          exact update_eq_self ..] at he
    exact he
  obtain ⟨hql,hrl,hq,hr⟩ := division_zero y x.reverse pos
  change q.length = x.reverse.length at hql
  change r.length ≤ y.length+x.reverse.length at hrl
  change value q = PEJ3LongDivision.valueMSB x.reverse / value y at hq
  change value r = PEJ3LongDivision.valueMSB x.reverse % value y at hr
  rw [List.length_reverse] at hql hrl
  rw [PEJ3LongDivision.valueMSB_reverse] at hq hr
  rw [bank_eq,bank_eq,←hx,←hy,update_eq_self,update_eq_self] at run
  have eq₁ : trimBits q = PEJ3WeightEncode.encode (value x / value y) := by
    rw [trimBits_eq_encode,hq]
  have eq₂ : trimBits r = PEJ3WeightEncode.encode (value x % value y) := by
    rw [trimBits_eq_encode,hr]
  rw [←eq₁,←eq₂]
  exact Exec.weaken run (divMod_charge _ _ _ _ hql hrl)

end CoconutDecember.PEJ5NativeHeadPrepare

namespace CoconutDecember.PEJ5NativeHeadPrepare

open PEJ3BitSubtract (value)
open PEJ3CacheRoundCodes (RationalWord)
open PEJ3WeightEncode (encode encode_value)
open PEJ5FramedRowAndCache (fractionOf)

private theorem encoded_nonempty (z : ℕ) : (!(encode z).isEmpty) = decide (0 < z) := by
  cases z with
  | zero => rfl
  | succ z =>
    have ne : encode (z+1) ≠ [] := by
      intro eq
      have h := encode_value (z+1)
      rw [eq] at h
      exact Nat.succ_ne_zero _ h.symm
    simp [ne]

/-- Exact normalization also clears the sign of zero. Division of a
negative numerator here is exact since the divisor is the gcd. -/
theorem fraction_cancel (w : RationalWord) (hd : 0 < value w.denominator) :
    let x := value w.numerator.2
    let y := value w.denominator
    let g := Nat.gcd x y
    let u := encode (x / g)
    fractionOf w.getValue = ⟨(w.numerator.1 && !u.isEmpty, u),encode (y / g)⟩ := by
  let x := value w.numerator.2
  let y := value w.denominator
  let z := PEJ3BirthValueTape.decodeSigned w.numerator
  have r : w.getValue = Rat.divInt z (y : ℤ) := by
    rw [Rat.divInt_eq_div,Int.cast_natCast]; rfl
  have hy : 0 < (y : ℤ) := by unfold y; exact_mod_cast hd
  have mag : z.natAbs = x := by
    dsimp only [z,PEJ3BirthValueTape.decodeSigned,PEJ3BitDivision.signedWord]
    split <;> simp [x]
  have gc : Int.gcd (y : ℤ) z = Nat.gcd x y := by
    change Nat.gcd (y : ℤ).natAbs z.natAbs = _
    rw [mag,Int.natAbs_natCast,Nat.gcd_comm]
  dsimp only
  rw [r,fractionOf, Rat.num_divInt,Rat.den_divInt,gc,Int.sign_eq_one_of_pos hy,
    one_mul,if_neg hy.ne',Int.natAbs_natCast,encoded_nonempty]
  have dvd : ((Nat.gcd x y : ℕ) : ℤ) ∣ (x : ℤ) := by exact_mod_cast Nat.gcd_dvd_left x y
  change (⟨PEJ3ScoreBitInput.encodeSigned (z / ↑(x.gcd y)),encode (y / x.gcd y)⟩ :
    RationalWord) = ⟨(w.numerator.1 && decide (0 < x / x.gcd y),encode (x / x.gcd y)),_⟩
  dsimp only [z,PEJ3BirthValueTape.decodeSigned,PEJ3BitDivision.signedWord]
  cases h : w.numerator.1 <;>
    simp [PEJ3ScoreBitInput.encodeSigned,← show x = value w.numerator.2 from rfl,
      Int.neg_ediv_of_dvd dvd,← Int.natCast_ediv] <;> rfl

end CoconutDecember.PEJ5NativeHeadPrepare

namespace CoconutDecember.PEJ5NativeHeadPrepare
open PEJ5WindowMachineTime EntryMachine Function
open PEJ3BitSubtract (value)
open PEJ3WeightEncode (encode encode_value)
open ProductWork (flip wipe send)

namespace GcdWork

def duplicate : Cmd :=
  .loop 10 Option.isSome (.take 10 fun x => .push 7 (x.getD none) ;;ₕ .push 11 (x.getD none))

def cycle : Cmd :=
  flip 7 10 ;;ₕ duplicate ;;ₕ divModCmd ;;ₕ wipe 6 ;;ₕ send 11 6

def again : Cmd := .loop 7 Option.isSome cycle

end GcdWork

/-- The first divisor may have high zeroes. The final division by one
normalizes even the case where the first remainder was already zero. -/
def gcdCmd : Cmd :=
  GcdWork.cycle ;;ₕ GcdWork.again ;;ₕ .push 7 (some true) ;;ₕ divModCmd

end CoconutDecember.PEJ5NativeHeadPrepare

namespace CoconutDecember.PEJ5NativeHeadPrepare
open PEJ5WindowMachineTime EntryMachine Function
open PEJ3BitSubtract (value)
open PEJ3WeightEncode (encode encode_value)
open ProductWork (flip wipe send)

namespace GcdWork
def frame (s : Mem) (x y a b : List Bool) : Mem :=
  fun k => if k = 6 then raw x else if k = 7 then raw y else
    if k = 10 then raw a else if k = 11 then raw b else s k

section
variable (s : Mem) (x y a b w : List Bool)

private theorem set6 :
    update (frame s x y a b) 6 (raw w) = frame s w y a b := by
  funext k
  by_cases e : k = 6 <;> simp [e,frame]

private theorem set7 :
    update (frame s x y a b) 7 (raw w) = frame s x w a b := by
  funext k
  by_cases e : k = 7 <;> simp [e,frame]

private theorem set10 :
    update (frame s x y a b) 10 (raw w) = frame s x y w b := by
  funext k
  by_cases e : k = 10 <;> simp [e,frame]

private theorem set11 :
    update (frame s x y a b) 11 (raw w) = frame s x y a w := by
  funext k
  by_cases e : k = 11 <;> simp [e,frame]

private theorem duplicate_exec :
    Exec duplicate (frame s x y a b) (frame s x (a.reverse ++ y) [] (a.reverse ++ b)) (4*a.length+1) := by
  induction a generalizing y b with
  | nil =>
    exact Exec.stop (by simp [frame,raw])
  | cons d a ih =>
    have pop : dropAt (frame s x y (d::a) b) 10 = frame s x y a b := by
      rw [dropAt,show (frame s x y (d::a) b 10).tail = raw a by simp [frame,raw]]
      exact set10 ..
    have py : pushAt (frame s x y a b) 7 (some d) = frame s x (d::y) a b := by
      rw [pushAt,show frame s x y a b 7 = raw y by simp [frame]]
      exact set7 s x y a b (d::y)
    have pb : pushAt (frame s x (d::y) a b) 11 (some d) = frame s x (d::y) a (d::b) := by
      rw [pushAt,show frame s x (d::y) a b 11 = raw b by simp [frame]]
      exact set11 s x (d::y) a b (d::b)
    rw [List.reverse_cons,List.append_assoc,List.append_assoc,List.singleton_append,
      List.singleton_append,show 4*(d::a).length+1 = 1+(1+(1+1))+(4*a.length+1) by simp; omega]
    refine Exec.more (by simp [frame,raw]) ?_ (ih (d::y) (d::b))
    apply Exec.take
    rw [show (frame s x y (d::a) b 10).head? = some (some d) by simp [frame,raw],pop,←pb,←py]
    exact Exec.seq Exec.push Exec.push
end

private def Clean (s : Mem) := ∀ k : PortId, 10 ≤ k.val → s k = []

private theorem encoded_length (n k : ℕ) (h : n < 2^k) : (encode n).length ≤ k+1 := by
  rw [← PEJ3WeightEncode.encode_scans]
  exact PEJ3WeightEncode.encode_scans_le h.le

private theorem outer_clean {s : Mem} (clean : Clean s) (x y a b : List Bool)
    (k : PortId) (hk : 15 ≤ k.val) : frame s x y a b k = [] := by
  have e6 : k ≠ 6 := by intro e; subst k; revert hk; decide
  have e7 : k ≠ 7 := by intro e; subst k; revert hk; decide
  have e10 : k ≠ 10 := by intro e; subst k; revert hk; decide
  have e11 : k ≠ 11 := by intro e; subst k; revert hk; decide
  simp [frame,e6,e7,e10,e11,clean k (by omega)]

private def fee (N : ℕ) := 300000*N^3

private theorem cycle_cost (N a b q : ℕ) (ha : a ≤ N) (hb : b ≤ N)
    (hq : q ≤ a+1) (pos : 0 < N) :
    3*b+1+(4*b+1+(10000*(a+b+1)^3+(3*q+1+(6*b+2)))) ≤ fee N := by
  have cube := Nat.pow_le_pow_left (show a+b+1 ≤ 3*N by omega) 3
  rw [mul_pow] at cube
  have enough : N ≤ N^3 := Nat.le_self_pow (by decide) _
  unfold fee
  omega

private theorem cycle_exec (s : Mem) (x y : List Bool) (N : ℕ) (hn : 0 < N)
    (pos : 0 < value y) (hx : x.length ≤ N) (hy : y.length ≤ N) (clean : Clean s) :
    Exec cycle (frame s x y [] []) (frame s y (encode (value x % value y)) [] []) (fee N) := by
  let q := encode (value x / value y)
  let r := encode (value x % value y)
  have copied := ProductWork.flip_exec (frame s x y [] []) 7 10 (by decide) y (by simp [frame])
  rw [show frame s x y [] [] 10 = [] by simp [frame,raw],
    List.append_nil,show ([] : List Symbol) = raw [] from rfl,set7,set10] at copied
  have both := duplicate_exec s x [] y.reverse []
  rw [List.length_reverse,List.reverse_reverse,List.append_nil] at both
  have divide := divModCmd_exec (frame s x y [] y) x y pos (by simp [frame]) (by simp [frame])
    (outer_clean clean x y [] y)
  rw [set6,set7] at divide
  have clear := ProductWork.wipe_exec (frame s q r [] y) 6 q (by simp [frame])
  rw [show ([] : List Symbol) = raw [] from rfl,set6] at clear
  have transfer := ProductWork.send_exec (frame s [] r [] y) 11 6 (by decide) (by decide)
    (by decide) y (by simp [frame]) (outer_clean clean _ _ _ _ 23 (by decide))
  rw [show frame s [] r [] y 6 = [] by simp [frame,raw],
    List.append_nil,show ([] : List Symbol) = raw [] from rfl,set11,set6] at transfer
  have hq : q.length ≤ x.length+1 :=
    encoded_length _ _ (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (PEJ3BitSubtract.value_lt_pow x))
  exact (Exec.seq copied (.seq both (.seq divide (.seq clear transfer)))).weaken
    (cycle_cost N _ _ _ hx hy hq hn)

private theorem shift_gcd (x y : ℕ) : Nat.gcd x y = Nat.gcd y (x % y) := by
  rw [Nat.gcd_comm x y,Nat.gcd_rec y x,Nat.gcd_comm (x%y) y]

/-- The second remainder is strictly less than half of the first divisor.
This also covers the case of an exact second division. -/
private theorem shrink (y r : ℕ) (hr : 0 < r) (hy : r < y) :
    2 * (y % r) < y := by
  by_cases small : 2*r ≤ y
  · have h := Nat.mod_lt y hr
    omega
  rw [Nat.mod_eq_sub_mod hy.le, Nat.mod_eq_of_lt (show y-r < r by omega)]
  omega

private theorem nonempty (n : ℕ) (hn : 0 < n) :
    Option.isSome (raw (encode n)).head? = true := by
  have nonzero : encode n ≠ [] := by
    intro e
    have bad := encode_value n
    rw [e,value] at bad
    omega
  cases h : encode n with
  | nil => exact (nonzero h).elim
  | cons b xs => rfl

private def ticks (N k : ℕ) := 2*k*(fee N+1)+1

private theorem again_exec (s : Mem) (N : ℕ) (hn : 0 < N) (clean : Clean s)
    (k : ℕ) (x : List Bool) (y : ℕ) (hx : x.length ≤ N) (hy : y < 2^k)
    (hk : k+1 ≤ N) :
    ∃ z : List Bool, z.length ≤ N ∧ value z = Nat.gcd (value x) y ∧
      Exec again (frame s x (encode y) [] []) (frame s z [] [] []) (ticks N k) := by
  induction k generalizing x y with
  | zero =>
    have zero : y = 0 := by simpa using hy
    subst y
    refine ⟨x,hx,by simp,?_⟩
    simp only [ticks,Nat.mul_zero,Nat.zero_mul,Nat.zero_add,PEJ3WeightEncode.encode_zero]
    exact Exec.stop (by simp [frame,raw])
  | succ k ih =>
    by_cases hz : y = 0
    · subst y
      refine ⟨x,hx,by simp,?_⟩
      exact Exec.weaken (Exec.stop (by simp [frame,raw])) (by unfold ticks; omega)
    have pos : 0 < y := Nat.pos_of_ne_zero hz
    let r := value x % y
    have hr : r < y := Nat.mod_lt _ pos
    have len : (encode y).length ≤ N := (encoded_length _ _ hy).trans hk
    have first := cycle_exec s x (encode y) N hn (by rwa [encode_value]) hx len clean
    rw [encode_value] at first
    have hstart : Option.isSome (frame s x (encode y) [] [] 7).head? = true := by
      simpa [frame] using nonempty y pos
    by_cases done : r = 0
    · refine ⟨encode y,len,?_,?_⟩
      · rw [encode_value,shift_gcd,show value x % y = 0 from done,Nat.gcd_zero_right]
      rw [show value x % y = 0 from done,PEJ3WeightEncode.encode_zero] at first
      have ended : Exec again (frame s (encode y) [] [] []) (frame s (encode y) [] [] []) 1 :=
        Exec.stop (by simp [frame,raw])
      refine Exec.weaken (Exec.more hstart first ended) ?_
      unfold ticks
      rw [Nat.mul_add 2 k 1,Nat.mul_one,Nat.add_mul]
      omega
    have pr := Nat.pos_of_ne_zero done
    have lenR : (encode r).length ≤ N := (encoded_length _ _ (hr.trans hy)).trans hk
    have second := cycle_exec s (encode y) (encode r) N hn (by rwa [encode_value]) len lenR clean
    rw [encode_value,encode_value] at second
    have hnext : Option.isSome (frame s (encode y) (encode r) [] [] 7).head? = true := by
      simpa [frame] using nonempty r pr
    have half : y % r < 2^k := by
      have le := shrink y r pr hr
      rw [pow_succ] at hy
      omega
    obtain ⟨z,lz,vz,run⟩ := ih (encode r) (y % r) lenR half (by omega)
    refine ⟨z,lz,?_,?_⟩
    · rw [encode_value] at vz
      exact vz.trans ((shift_gcd y r).symm.trans (shift_gcd (value x) y).symm)
    refine Exec.weaken (Exec.more hstart first (Exec.more hnext second run)) ?_
    unfold ticks
    ring_nf
    omega

private theorem normalize (s : Mem) (x : List Bool) (N : ℕ)
    (hn : 0 < N) (hx : x.length ≤ N) (clean : Clean s) :
    Exec (.push 7 (some true) ;;ₕ divModCmd) (frame s x [] [] [])
      (frame s (encode (value x)) [] [] []) (fee N) := by
  have p : Exec (.push 7 (some true)) (frame s x [] [] []) (frame s x [true] [] []) 1 := by
    have h : pushAt (frame s x [] [] []) 7 (some true) = frame s x [true] [] [] := by
      rw [pushAt,show frame s x [] [] [] 7 = [] by simp [frame,raw]]
      exact set7 s x [] [] [] [true]
    rw [←h]
    exact Exec.push
  have h := divModCmd_exec (frame s x [true] [] []) x [true] (by decide)
    (by simp [frame]) (by simp [frame]) (outer_clean clean _ _ _ _)
  rw [set6,set7,show value [true] = 1 by rfl,Nat.div_one,Nat.mod_one,
    PEJ3WeightEncode.encode_zero] at h
  have b := Nat.pow_le_pow_left (show x.length+[true].length+1 ≤ 3*N by simp; omega) 3
  rw [mul_pow] at b
  have pos : 0 < N^3 := by positivity
  refine Exec.weaken (Exec.seq p h) ?_
  unfold fee
  omega

private theorem full_cost (N k : ℕ) (h : k+1 ≤ N) :
    fee N + (ticks N k + fee N) ≤ 1000000*N^4 := by
  have hh : 0 < N := by omega
  have b := Nat.mul_le_mul_right (fee N+1) h
  have e : N * (fee N+1) = 300000*N^4 + N := by
    unfold fee
    ring
  have enough : N ≤ N^4 := Nat.le_self_pow (by decide) _
  have q : fee N + (ticks N k + fee N) + 1 = 2*((k+1)*(fee N+1)) := by
    unfold ticks
    ring
  omega

end GcdWork

open GcdWork

/-- Euclid on the actual two little-endian input stacks. No canonical
form is required of either operand. In particular a zero dividend
leaves the normalized divisor, and the other stack returns empty. -/
theorem gcdCmd_exec (s : Mem) (x y : List Bool) (pos : 0 < value y)
    (hx : s 6 = raw x) (hy : s 7 = raw y)
    (blank : ∀ k : PortId, 10 ≤ k.val → s k = []) :
    Exec gcdCmd s (update (update s 6 (raw (encode (Nat.gcd (value x) (value y))))) 7 [])
      (1000000*(x.length+y.length+1)^4) := by
  let N := x.length+y.length+1
  have hn : 0 < N := Nat.succ_pos _
  have hk : y.length+1 ≤ N := by unfold N; omega
  have first := cycle_exec s x y N hn pos (by unfold N; omega) (by omega) blank
  have m := (Nat.mod_lt (value x) pos).trans (PEJ3BitSubtract.value_lt_pow y)
  obtain ⟨z,lz,vz,run⟩ := again_exec s N hn blank y.length y (value x % value y) (by omega) m hk
  have last := normalize s z N hn lz blank
  rw [vz,←shift_gcd] at last
  have eq (a b : List Bool) : frame s a b [] [] = update (update s 6 (raw a)) 7 (raw b) := by
    funext k
    by_cases ne : k = 6
    · subst k; simp [frame]
    by_cases nz : k = 7
    · subst k; simp [frame]
    by_cases t : k = 10
    · subst k; simp [frame,blank 10 (by decide),raw]
    by_cases u : k = 11
    · subst k; simp [frame,blank 11 (by decide),raw]
    simp [frame,ne,nz,t,u]
  rw [eq,←hx,update_eq_self,←hy,update_eq_self] at first
  rw [eq (encode (Nat.gcd (value x) (value y))) []] at last
  exact (Exec.seq first (.seq run last)).weaken (full_cost N y.length hk)

end CoconutDecember.PEJ5NativeHeadPrepare

namespace CoconutDecember.PEJ5NativeHeadPrepare
open PEJ5WindowMachineTime EntryMachine Function
open PEJ3CacheRoundCodes (RationalWord)
open PEJ3BitSubtract (value)
open PEJ3WeightEncode (encode encode_value encode_scans encode_scans_le)
open PEJ5FramedRowAndCache (fractionOf)
open ProductWork (send send_exec)

namespace CanonicalWork

/-- Copy each magnitude by running the adder against the empty port 12.
Save the gcd in port 10 across the first exact division. -/
def body (negative : Bool) : Cmd :=
  addCmd 6 12 8 ;;ₕ addCmd 7 12 9 ;;ₕ gcdCmd ;;ₕ
  addCmd 6 12 7 ;;ₕ send 6 10 ;;ₕ send 8 6 ;;ₕ divModCmd ;;ₕ
  send 6 8 ;;ₕ send 10 7 ;;ₕ send 9 6 ;;ₕ divModCmd ;;ₕ
  send 6 7 ;;ₕ send 8 6 ;;ₕ
    .look 6 fun head => .push 6 (some (negative && head.isSome))

end CanonicalWork

def canonicalCmd : Cmd :=
  .take 6 fun sign => CanonicalWork.body (ALU.digit sign)

namespace CanonicalWork

open private carryTail from PEJ3BitAdd

private theorem add_empty (x : List Bool) : PEJ3BitAdd.add x [] = x := by
  have aux (y : List Bool) : (carryTail y false).1 = y := by
    induction y with
    | nil => rfl
    | cons b xs ih =>
      cases b <;> exact congrArg (List.cons _) ih
  cases x with
  | nil => rfl
  | cons b xs => exact aux (b::xs)

private def stack (s : Mem) (p q x y z : List Bool) : Mem :=
  fun k => if k = 6 then raw p else if k = 7 then raw q else if k = 8 then raw x else
    if k = 9 then raw y else if k = 10 then raw z else s k

section
variable (s : Mem) (p q x y z v : List Bool)

private theorem set6 : update (stack s p q x y z) 6 (raw v) =
    stack s v q x y z := by
  funext k
  by_cases h : k = 6 <;> simp [stack,h]

private theorem set7 : update (stack s p q x y z) 7 (raw v) =
    stack s p v x y z := by
  funext k
  by_cases h : k = 7 <;> simp [stack,h]

private theorem set8 : update (stack s p q x y z) 8 (raw v) =
    stack s p q v y z := by
  funext k
  by_cases h : k = 8 <;> simp [stack,h]

private theorem set9 : update (stack s p q x y z) 9 (raw v) =
    stack s p q x v z := by
  funext k
  by_cases h : k = 9 <;> simp [stack,h]

private theorem set10 : update (stack s p q x y z) 10 (raw v) =
    stack s p q x y v := by
  funext k
  by_cases h : k = 10 <;> simp [stack,h]

private theorem clean (blank : ∀ k : PortId, 6 ≤ k.val → s k = []) :
    ∀ k : PortId, 11 ≤ k.val → stack s p q x y z k = [] := by
  intro k hk
  have ne : ∀ t : PortId, t.val < 11 → k ≠ t := fun t ht => by intro e; subst k; omega
  simp [stack, ne 6 (by decide), ne 7 (by decide), ne 8 (by decide), ne 9 (by decide),
    ne 10 (by decide), blank k (by omega)]

private theorem clean_first (blank : ∀ k : PortId, 6 ≤ k.val → s k = []) :
    ∀ k : PortId, 10 ≤ k.val → stack s p q x y [] k = [] := by
  intro k hk
  by_cases h : k = 10
  · subst k; rfl
  have ne : k.val ≠ 10 := by intro e; exact h (Fin.ext e)
  exact clean _ _ _ _ _ _ blank k (by omega)

end

private theorem copy (s : Mem) (i z : PortId) (ne : i ≠ z)
    (hi : i.val < 11) (hz : z.val < 11) (x : List Bool) (hx : s i = raw x)
    (hz0 : s z = []) (blank : ∀ k : PortId, 11 ≤ k.val → s k = []) :
    Exec (addCmd i 12 z) s (update s z (raw x)) (100*(x.length+1)) := by
  have n1 : i ≠ 12 := by intro h; subst i; revert hi; decide
  have n2 : (12 : PortId) ≠ z := by intro h; subst z; revert hz; decide
  have h := addCmd_exec s i 12 z x [] n1 ne n2 (by omega) (by decide) (by omega)
    hx (blank 12 (by decide)) (fun k hk => blank k (by omega))
  simpa only [add_empty,hz0,List.append_nil,List.length_nil,Nat.add_zero] using h

private theorem shift (s : Mem) (i z : PortId) (ne : i ≠ z)
    (hi : i ≠ 23) (hz : z ≠ 23) (x : List Bool) (hx : s i = raw x)
    (hz0 : s z = []) (blank : ∀ k : PortId, 11 ≤ k.val → s k = []) :
    Exec (send i z) s (update (update s i (raw [])) z (raw x)) (6*x.length+2) := by
  have h := send_exec s i z ne hi hz x hx (blank 23 (by decide))
  rw [hz0,List.append_nil] at h
  exact h

private theorem short {m : ℕ} {w : List Bool} (h : m ≤ value w) :
    (encode m).length ≤ w.length+1 := by
  rw [← encode_scans]
  exact encode_scans_le (h.trans (PEJ3BitSubtract.value_lt_pow w).le)

private theorem exact_div (s : Mem) (p x y z : List Bool) (g : ℕ) (pos : 0 < g)
    (divides : g ∣ value p) (blank : ∀ k : PortId, 6 ≤ k.val → s k = []) :
    Exec divModCmd (stack s p (encode g) x y z)
      (stack s (encode (value p / g)) [] x y z)
      (10000*(p.length+(encode g).length+1)^3) := by
  have h := divModCmd_exec (stack s p (encode g) x y z) p (encode g)
    (by rw [encode_value]; exact pos) rfl rfl
    (fun k hk => clean _ _ _ _ _ _ blank k (by omega))
  rw [encode_value,Nat.mod_eq_zero_of_dvd divides,set6,set7] at h
  exact h

private theorem finish (s : Mem) (sign : Bool) (u v : List Bool)
    (blank : ∀ k : PortId, 6 ≤ k.val → s k = []) :
    Exec (.look 6 fun head => .push 6 (some (sign && head.isSome)))
      (stack s u v [] [] [])
      (accAt s ⟨(sign && !u.isEmpty,u),v⟩) 2 := by
  refine Exec.look (n := 1) ?_
  have eq : (stack s u v [] [] [] 6).head?.isSome = !u.isEmpty := by cases u <;> rfl
  rw [eq]
  have out : pushAt (stack s u v [] [] []) 6 (some (sign && !u.isEmpty)) =
      accAt s ⟨(sign && !u.isEmpty,u),v⟩ := by
    rw [pushAt]
    funext k
    by_cases h6 : k = 6
    · subst k; simp [stack,accAt,magIn,raw]
    by_cases h7 : k = 7
    · subst k; simp [stack,accAt]
    by_cases h8 : k = 8
    · subst k; simp [stack,accAt,raw,blank 8 (by decide)]
    by_cases h9 : k = 9
    · subst k; simp [stack,accAt,raw,blank 9 (by decide)]
    by_cases h10 : k = 10
    · subst k; simp [stack,accAt,raw,blank 10 (by decide)]
    simp [stack,accAt,h6,h7,h8,h9,h10]
  rw [← out]
  exact .push

private theorem enter (s : Mem) (w : RationalWord)
    (blank : ∀ k : PortId, 6 ≤ k.val → s k = []) :
    dropAt (accAt s w) 6 = stack s w.numerator.2 w.denominator [] [] [] := by
  funext k
  by_cases h6 : k = 6
  · subst k; simp [stack,accAt,dropAt,magIn,raw]
  by_cases h7 : k = 7
  · subst k; simp [stack,accAt,dropAt]
  by_cases h8 : k = 8
  · subst k; simp [stack,accAt,dropAt,raw,blank 8 (by decide)]
  by_cases h9 : k = 9
  · subst k; simp [stack,accAt,dropAt,raw,blank 9 (by decide)]
  by_cases h10 : k = 10
  · subst k; simp [stack,accAt,dropAt,raw,blank 10 (by decide)]
  simp [stack,accAt,dropAt,h6,h7,h8,h9,h10]

private theorem budget (x y g u v : ℕ) (hg : g ≤ y+1) (hu : u ≤ x+1) (hv : v ≤ y+1) :
    1 + ((100*(x+1)) + ((100*(y+1)) + ((1000000*(x+y+1)^4) + ((100*(g+1)) +
        ((6*g+2) + ((6*x+2) + ((10000*(x+g+1)^3) + ((6*u+2) + ((6*g+2) +
        ((6*y+2) + ((10000*(y+g+1)^3) + ((6*v+2) + ((6*u+2) + 2))))))))))))) ≤
        100000000*(x+y+1)^4 := by
  let N := x+y+1
  have sq : N ≤ N^4 := Nat.le_self_pow (by decide : 4 ≠ 0) _
  have poly (k : ℕ) (hk : k ≤ 2*N) : k^3 ≤ 8*N^4 := by
    have l := Nat.pow_le_pow_left hk 3
    rw [mul_pow] at l
    exact l.trans (Nat.mul_le_mul_left 8 (Nat.pow_le_pow_right
      (by unfold N; omega : 0 < N) (by decide : 3 ≤ 4)))
  have h1 := poly (x+g+1) (by unfold N; omega)
  have h2 := poly (y+g+1) (by unfold N; omega)
  unfold N at sq h1 h2
  omega

end CanonicalWork

open CanonicalWork in
/-- Reduce the actual accumulator, using its stored sign and magnitudes.
Each division is exact. A zero magnitude clears the saved negative sign. -/
theorem canonicalCmd_exec (s : Mem) (w : RationalWord)
    (hd : 0 < value w.denominator) (blank : ∀ k : PortId, 6 ≤ k.val → s k = []) :
    Exec canonicalCmd (accAt s w) (accAt s (fractionOf w.getValue))
      (100000000*(w.numerator.2.length+w.denominator.length+1)^4) := by
  let x := w.numerator.2
  let y := w.denominator
  let g := Nat.gcd (value x) (value y)
  let q := encode g
  let u := encode (value x / g)
  let v := encode (value y / g)
  have hy : 0 < value y := hd
  have hp : 0 < g := Nat.gcd_pos_of_pos_right _ hy
  have hq : q.length ≤ y.length+1 :=
    short (Nat.le_of_dvd hy (Nat.gcd_dvd_right (value x) (value y)))
  have hu : u.length ≤ x.length+1 := short (Nat.div_le_self _ _)
  have hv : v.length ≤ y.length+1 := short (Nat.div_le_self _ _)
  have a := copy (stack s x y [] [] []) 6 8 (by decide) (by decide) (by decide) x rfl rfl
    (clean _ _ _ _ _ _ blank)
  rw [set8] at a
  have b := copy (stack s x y x [] []) 7 9 (by decide) (by decide) (by decide) y rfl rfl
    (clean _ _ _ _ _ _ blank)
  rw [set9] at b
  have c := gcdCmd_exec (stack s x y x y []) x y hy rfl rfl (clean_first _ _ _ _ _ blank)
  rw [set6,show ([] : List Symbol) = raw [] by rfl,set7] at c
  have d := copy (stack s q [] x y []) 6 7 (by decide) (by decide) (by decide) q rfl rfl
    (clean _ _ _ _ _ _ blank)
  rw [set7] at d
  have e := shift (stack s q q x y []) 6 10 (by decide) (by decide) (by decide) q rfl rfl
    (clean _ _ _ _ _ _ blank)
  rw [set6,set10] at e
  have f := shift (stack s [] q x y q) 8 6 (by decide) (by decide) (by decide) x rfl rfl
    (clean _ _ _ _ _ _ blank)
  rw [set8,set6] at f
  have h := exact_div s x [] y q g hp (Nat.gcd_dvd_left _ _) blank
  have i := shift (stack s u [] [] y q) 6 8 (by decide) (by decide) (by decide) u rfl rfl
    (clean _ _ _ _ _ _ blank)
  rw [set6,set8] at i
  have j := shift (stack s [] [] u y q) 10 7 (by decide) (by decide) (by decide) q rfl rfl
    (clean _ _ _ _ _ _ blank)
  rw [set10,set7] at j
  have k := shift (stack s [] q u y []) 9 6 (by decide) (by decide) (by decide) y rfl rfl
    (clean _ _ _ _ _ _ blank)
  rw [set9,set6] at k
  have l := exact_div s y u [] [] g hp (Nat.gcd_dvd_right _ _) blank
  have m := shift (stack s v [] u [] []) 6 7 (by decide) (by decide) (by decide) v rfl rfl
    (clean _ _ _ _ _ _ blank)
  rw [set6,set7] at m
  have n := shift (stack s [] v u [] []) 8 6 (by decide) (by decide) (by decide) u rfl rfl
    (clean _ _ _ _ _ _ blank)
  rw [set8,set6] at n
  have o := finish s w.numerator.1 u v blank
  have prepend {ticks : ℕ} (run : Exec (body w.numerator.1) (stack s x y [] [] [])
      (accAt s ⟨(w.numerator.1 && !u.isEmpty,u),v⟩) ticks) :
      Exec canonicalCmd (accAt s w) (accAt s (fractionOf w.getValue)) (1+ticks) := by
    have head : ALU.digit ((accAt s w) 6).head? = w.numerator.1 := by
      simp [ALU.digit,accAt,magIn,raw]
    apply Exec.take
    rw [enter s w blank,head,fraction_cancel w hd]
    exact run
  have run := Exec.seq a (.seq b (.seq c (.seq d (.seq e (.seq f (.seq h
    (.seq i (.seq j (.seq k (.seq l (.seq m (.seq n o))))))))))))
  exact (prepend run).weaken (budget _ _ _ _ _ hq hu hv)

end CoconutDecember.PEJ5NativeHeadPrepare

namespace CoconutDecember.PEJ5NativeHeadPrepare
open PEJ5WindowMachineTime EntryMachine Function
open PEJ3BitSubtract (value digit)
open PEJ3BitAdd (add add_length_le add_value)
open ProductWork

namespace UnaryAdapter

/-- The intermediate word is given by the sequence of physical increments.
It need only encode the number of consumed storage markers. -/
private def digits : ℕ → List Bool
  | 0 => []
  | n+1 => add (digits n) [true]

private theorem digits_spec (n : ℕ) : value (digits n) = n ∧ (digits n).length ≤ n := by
  induction n with
  | zero => exact ⟨rfl,le_rfl⟩
  | succ n ih =>
    rw [digits]
    refine ⟨by rw [add_value,ih.1];rfl,?_⟩
    cases h : digits n with
    | nil => exact Nat.succ_le_succ (Nat.zero_le n)
    | cons b xs =>
      have hl : (b::xs).length ≤ n := h ▸ ih.2
      exact (add_length_le _ _).trans
        (Nat.succ_le_succ (max_le hl (le_trans (by simp) hl)))

private def regs (s : Mem) (n count : ℕ) :=
  update (update (update s 1 (List.replicate n (some true))) 6 (raw (digits count))) 7
    [some true]

private def next : Cmd :=
  .take 1 fun _ => addCmd 6 7 8 ;;ₕ wipe 6 ;;ₕ send 8 6

private def scan : Cmd := .loop 1 Option.isSome next

private theorem next_exec (s : Mem) (n a : ℕ) (blank : ∀ k : PortId, 5 ≤ k.val → s k = []) :
    Exec next (regs s (n+1) a) (regs s n (a+1)) (300*(a+1)) := by
  let p := regs s n a
  let t := update p 8 (raw (digits (a+1)))
  let u := update t 6 []
  have pop : dropAt (regs s (n+1) a) 1 = p := by
    funext k
    by_cases h1 : k = 1
    · simp [h1,p,dropAt,regs,List.replicate_succ]
    by_cases h6 : k = 6 <;> by_cases h7 : k = 7 <;> simp [h1,h6,h7,p,dropAt,regs]
  have plus : Exec (addCmd 6 7 8) p t (100*((digits a).length+1+1)) := by
    have hs := addCmd_exec p 6 7 8 (digits a) [true] (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by simp [p,regs]) (by simp [p,regs]) (by
        intro k hk
        have ne : ∀ j : PortId, j.val < 26 → k ≠ j := fun j hj => by intro e; subst j; omega
        simp [p,regs,ne 1 (by decide),ne 6 (by decide),ne 7 (by decide),blank k (by omega)])
    rw [show p 8 = [] by simp [p,regs,blank 8 (by decide)],List.append_nil] at hs
    exact hs
  have clear : Exec (wipe 6) t u (3*(digits a).length+1) :=
    wipe_exec t 6 (digits a) (by simp [t,p,regs])
  have back := send_exec u 8 6 (by decide) (by decide) (by decide) (digits (a+1))
    (by simp [u,t]) (by simp [u,t,p,regs,blank 23 (by decide)])
  have eq : update (update u 8 []) 6 (raw (digits (a+1)) ++ u 6) = regs s n (a+1) := by
    funext k
    by_cases h8 : k = 8
    · simp [h8,regs,blank 8 (by decide)]
    by_cases h6 : k = 6
    · simp [h6,u,regs]
    by_cases h7 : k = 7 <;> simp [h6,h7,h8,u,t,p,regs]
  rw [eq] at back
  refine Exec.weaken (m := 1 + (100*((digits a).length+1+1) +
      (3*(digits a).length+1 + (6*(digits (a+1)).length+2)))) (Exec.take ?_) ?_
  · rw [pop]
    exact Exec.seq plus (Exec.seq clear back)
  · have h := (digits_spec a).2
    have h' := (digits_spec (a+1)).2
    omega

private theorem scan_exec (s : Mem) (n a : ℕ) (blank : ∀ k : PortId, 5 ≤ k.val → s k = []) :
    Exec scan (regs s n a) (regs s 0 (a+n)) (n*(300*(a+n+1)+1)+1) := by
  induction n generalizing a with
  | zero =>
    rw [zero_mul,Nat.add_zero]
    apply Exec.stop
    simp [regs]
  | succ n ih =>
    rw [Nat.succ_mul,show a+(n+1) = a+1+n by omega]
    refine Exec.weaken (Exec.more ?_ (next_exec s n a blank) (ih (a+1))) ?_
    · simp [regs,List.replicate_succ]
    · omega

end UnaryAdapter

/-- The unary storage port is borrowed in place. The binary word on the
same port is suitable for the ordinary head preparation entry. -/
def readUnary : Cmd :=
  .push 7 (some true) ;;ₕ UnaryAdapter.scan ;;ₕ wipe 7 ;;ₕ send 6 1

open UnaryAdapter in
theorem readUnary_exec (s : Mem) (n : ℕ) (hg : s 1 = List.replicate n (some true))
    (blank : ∀ k : PortId, 5 ≤ k.val → s k = []) :
    ∃ g : List Bool, value g = n ∧ g.length ≤ n ∧
      Exec readUnary s (update s 1 (raw g)) (10000*(n+1)^2) := by
  obtain ⟨hv,hl⟩ := digits_spec n
  refine ⟨digits n,hv,hl,?_⟩
  have h₁ : Exec (.push 7 (some true)) s (regs s n 0) 1 := by
    have eq : pushAt s 7 (some true) = regs s n 0 := by
      unfold regs pushAt
      rw [←hg,update_eq_self,show raw (digits 0) = s 6 from (blank 6 (by decide)).symm,
        update_eq_self,blank 7 (by decide)]
    rw [←eq]
    exact Exec.push
  have h₂ := scan_exec s n 0 blank
  rw [zero_add] at h₂
  let t := update (regs s 0 n) 7 []
  have h₃ : Exec (wipe 7) (regs s 0 n) t (3*1+1) :=
    wipe_exec _ 7 [true] (by simp [regs,raw])
  have h₄ := send_exec t 6 1 (by decide) (by decide) (by decide) (digits n)
    (by simp [t,regs]) (by simp [t,regs,blank 23 (by decide)])
  have he : update (update t 6 []) 1 (raw (digits n) ++ t 1) =
      update s 1 (raw (digits n)) := by
    funext k
    by_cases h1 : k = 1
    · simp [h1,t,regs]
    by_cases h6 : k = 6
    · simp [h6,blank 6 (by decide)]
    by_cases h7 : k = 7
    · simp [h7,t,blank 7 (by decide)]
    simp [h1,h6,h7,t,regs]
  rw [he] at h₄
  refine Exec.weaken (Exec.seq h₁ (Exec.seq h₂ (Exec.seq h₃ h₄))) ?_
  nlinarith [Nat.zero_le (n^2)]

/-- The conversion back consumes the actual binary word returned by the
head and re-emits the unary count on stack 1. The temporary stack 15
and the birth-frame workspace are empty on return. -/
def restoreUnary : Cmd := openGrid ;;ₕ wipe 1 ;;ₕ send 15 1

theorem restoreUnary_exec (s : Mem) (g : List Bool) (hg : s 1 = raw g)
    (blank : ∀ k : PortId, 5 ≤ k.val → s k = []) :
    Exec restoreUnary s (update s 1 (List.replicate (value g) (some true)))
      (100*(g.length+value g+1)^2) := by
  let t := update s 15 (List.replicate (value g) (some true))
  let u := update t 1 []
  have h₁ := openGrid_exec s g hg blank
  have h₂ : Exec (wipe 1) t u (3*g.length+1) := wipe_exec _ 1 g (by simp [t,hg])
  have h₃ := send_exec u 15 1 (by decide) (by decide) (by decide)
    (List.replicate (value g) true) (by simp [u,t,raw]) (by simp [u,t,blank 23 (by decide)])
  have he : update (update u 15 []) 1 (raw (List.replicate (value g) true) ++ u 1) =
      update s 1 (List.replicate (value g) (some true)) := by
    funext k
    by_cases h1 : k = 1
    · simp [h1,raw,u]
    by_cases h15 : k = 15
    · simp [h15,blank 15 (by decide)]
    simp [h1,h15,u,t]
  rw [he,List.length_replicate] at h₃
  refine Exec.weaken (Exec.seq h₁ (Exec.seq h₂ h₃)) ?_
  unfold edgeCost
  have hm := Nat.le_mul_of_pos_left (g.length + value g + 1)
    (show 0 < g.length + value g + 1 by omega)
  rw [pow_two]
  omega

end CoconutDecember.PEJ5NativeHeadPrepare

namespace CoconutDecember.PEJ5NativeHeadPrepare
open PEJ5WindowMachineTime EntryMachine Function
open PEJ3CacheRoundCodes (RationalWord wordCells encodeRational)
open PEJ3AffineToBirthCache (affineCoordinate)
open PEJ5WindowMachineTime.LayerOutputResidual (Fits maxWidth affine_scan_bound)
open PEJ5WindowMachineTime.StoredFrames (wire wire_rational storage)
open PEJ5FramedRowAndCache (fractionOf fractionOf_positive)
open PEJ3BitSubtract (value)
open PEJ3WeightEncode (encode)

private theorem reduced_length (z : List Bool) (g : ℕ) :
    (encode (value z / g)).length ≤ z.length := by
  change (value z / g).bits.length ≤ z.length
  rw [Nat.size_eq_bits_len,Nat.size_le]
  exact lt_of_le_of_lt (Nat.div_le_self _ _) (PEJ3BitSubtract.value_lt_pow z)

theorem reduced_fits {B : ℕ} {x : RationalWord} (hd : 0 < value x.denominator)
    (hx : Fits x B) : Fits (fractionOf x.getValue) B := by
  rw [fraction_cancel x hd]
  exact ⟨(reduced_length _ _).trans hx.1,(reduced_length _ _).trans hx.2⟩

def reducedQuery {d : ℕ} (W : I4.HeadWeights d) (xs : Fin d → RationalWord) :=
  fun i => fractionOf (queryWords W xs i).getValue

namespace QueryWork

/-- Consume both accumulator fields in reverse field order, maintaining
little-endian magnitude order on the destination. -/
def emit : Cmd :=
  .push 4 none ;;ₕ ProductWork.send 7 4 ;;ₕ .push 4 (some false) ;;ₕ
  .push 4 none ;;ₕ ProductWork.send 6 4

def program {d : ℕ} : {m : ℕ} → (Fin m → Fin d → RationalWord) → (Fin m → RationalWord) → Cmd
  | 0, _, _ => .push 4 none
  | m+1, w, b =>
    program (m := m) (fun i => w i.succ) (fun i => b i.succ) ;;ₕ
      affineCmd (w 0) (b 0) ;;ₕ canonicalCmd ;;ₕ emit

end QueryWork

def queryCmd {d : ℕ} (W : I4.HeadWeights d) : Cmd :=
  QueryWork.program (fun i j => fractionOf (W.WQ i j)) (fun i => fractionOf (W.bQ i))

def queryCost {d : ℕ} (W : I4.HeadWeights d) (B : ℕ) :=
  2000000000*(W.qkDim+1)*(d+1)*(outputWidth W B+1)^4

namespace QueryWork

private def emitCost (x : RationalWord) :=
  1+((6*x.denominator.length+2)+(1+(1+(6*(x.numerator.1 :: x.numerator.2).length+2))))

private theorem emit_run (s : Mem) (x : RationalWord)
    (h6 : s 6 = []) (h7 : s 7 = []) (h23 : s 23 = []) :
    Exec emit (accAt s x) (update s 4 (wire (encodeRational x) ++ s 4)) (emitCost x) := by
  let u := pushAt (accAt s x) 4 none
  have den := ProductWork.send_exec u 7 4 (by decide) (by decide) (by decide)
    x.denominator (by simp [u,pushAt,accAt]) (by simp [u,pushAt,accAt,h23])
  let v := update (update u 7 []) 4 (raw x.denominator ++ u 4)
  let z := pushAt (pushAt v 4 (some false)) 4 none
  have num := ProductWork.send_exec z 6 4 (by decide) (by decide) (by decide)
    (x.numerator.1 :: x.numerator.2)
    (by simp [z,v,u,pushAt,accAt,magIn]) (by simp [z,v,u,pushAt,accAt,h23])
  have eq : update (update z 6 []) 4 (raw (x.numerator.1 :: x.numerator.2) ++ z 4) =
      update s 4 (wire (encodeRational x) ++ s 4) := by
    funext k
    by_cases h : k = 4
    · subst k
      simp [z,v,u,pushAt,accAt,wire_rational,StoredFrames.signedBody,raw,List.append_assoc]
    by_cases h' : k = 6
    · subst k; simp [h6]
    by_cases h'' : k = 7
    · subst k; simp [h7,z,v,pushAt]
    simp [z,v,u,pushAt,accAt,h,h',h'']
  rw [eq] at num
  exact .seq .push (.seq den (.seq .push (.seq .push num)))

private def cost (B d n : ℕ) := 2000000000*(n+1)*(d+1)*(maxWidth B d+1)^4

private theorem step_budget (B d n : ℕ) (x : RationalWord)
    (hd : 0 < value x.denominator) (h : Fits x (maxWidth B d)) :
    cost B d n + (affineCost B d +
      (100000000*(x.numerator.2.length+x.denominator.length+1)^4 +
        emitCost (fractionOf x.getValue))) ≤ cost B d (n+1) := by
  let L := maxWidth B d
  have hxy : x.numerator.2.length+x.denominator.length+1 ≤ 2*(L+1) := by
    change x.numerator.2.length ≤ L ∧ x.denominator.length ≤ L at h
    omega
  have pow := Nat.pow_le_pow_left hxy 4
  rw [mul_pow] at pow
  have lin : L+1 ≤ (L+1)^4 := Nat.le_self_pow (by decide : 4 ≠ 0) _
  have pos : 0 < L+1 := Nat.succ_pos _
  have sq := Nat.mul_le_mul_left (d+1) (Nat.pow_le_pow_right pos (show 2 ≤ 4 by decide))
  have big : (L+1)^4 ≤ (d+1)*(L+1)^4 := Nat.le_mul_of_pos_left _ (Nat.succ_pos d)
  have num : (fractionOf x.getValue).numerator.2.length ≤ L := (reduced_fits hd h).1
  have den : (fractionOf x.getValue).denominator.length ≤ L := (reduced_fits hd h).2
  have eq : cost B d (n+1) =
      cost B d n + 2000000000*((d+1)*(L+1)^4) := by unfold cost L; ring
  have eq' : affineCost B d = 20000000*((d+1)*(L+1)^2) := by unfold affineCost L; ring
  rw [eq,eq']
  simp only [emitCost,List.length_cons]
  omega

private def laneWords {d n : ℕ} (w : Fin n → Fin d → RationalWord)
    (b : Fin n → RationalWord) (xs : Fin d → RationalWord) :=
  fun i => fractionOf (affineCoordinate (w i) xs (b i)).word.getValue

private theorem split {n : ℕ} (ys : Fin (n+1) → RationalWord) :
    storage ys = wire (encodeRational (ys 0)) ++
      storage (fun i : Fin n => ys i.succ) := by
  have h : wordCells ys =
      encodeRational (ys 0) ++ wordCells (fun i : Fin n => ys i.succ) := by
    rw [wordCells,List.ofFn_succ,List.flatMap_cons]
    rfl
  simp [storage,h,wire,List.append_assoc]

private theorem program_run {d n : ℕ} (w : Fin n → Fin d → RationalWord)
    (b : Fin n → RationalWord) (xs : Fin d → RationalWord) (s : Mem) (B : ℕ)
    (hw : ∀ i j, Fits (w i j) B) (hb : ∀ i, Fits (b i) B) (hx : ∀ j, Fits (xs j) B)
    (pw : ∀ i j, 0 < value (w i j).denominator) (pb : ∀ i, 0 < value (b i).denominator)
    (px : ∀ j, 0 < value (xs j).denominator)
    (tail : List Symbol) (hs : s 0 = wire (wordCells xs) ++ tail)
    (blank : ∀ k : PortId, 6 ≤ k.val → s k = []) :
    Exec (program w b) s (update s 4 (storage (laneWords w b xs) ++ s 4)) (cost B d n) := by
  induction n with
  | zero =>
    have eq : storage (laneWords w b xs) = [none] := by
      simp [storage,wordCells,wire]
    rw [eq]
    exact Exec.weaken .push (by unfold cost; exact Nat.succ_le_of_lt (by positivity))
  | succ n ih =>
    let ws := fun i : Fin n => w i.succ
    let bs := fun i : Fin n => b i.succ
    let r := update s 4 (storage (laneWords ws bs xs) ++ s 4)
    have first : Exec (program ws bs) s r (cost B d n) :=
      ih ws bs (fun i j => hw i.succ j) (fun i => hb i.succ)
        (fun i j => pw i.succ j) (fun i => pb i.succ)
    have clean (k : PortId) (hk : 6 ≤ k.val) : r k = [] := by
      have ne : k ≠ 4 := by intro ne; subst k; revert hk; decide
      simp [r,ne,blank k hk]
    let x := (affineCoordinate (w 0) xs (b 0)).word
    have lane : Exec (affineCmd (w 0) (b 0)) r (accAt r x) (affineCost B d) :=
      affineCmd_exec r (w 0) xs (b 0) B (hw 0) hx (hb 0) tail (by simp [r,hs])
        (fun k hk _ _ => clean k hk)
    have hd : 0 < value x.denominator :=
      (PEJ3AffineToBirthCache.affineCoordinate_spec (w 0) xs (b 0) (pw 0) px (pb 0)).1
    have normalized := canonicalCmd_exec r x hd clean
    have emitted := emit_run r (fractionOf x.getValue) (clean 6 (by decide))
      (clean 7 (by decide)) (clean 23 (by decide))
    have eq : update r 4 (wire (encodeRational (fractionOf x.getValue)) ++ r 4) =
        update s 4 (storage (laneWords w b xs) ++ s 4) := by
      rw [split]
      simp [r,laneWords,ws,bs,x,List.append_assoc]
      rfl
    rw [eq] at emitted
    exact (Exec.seq first (.seq lane (.seq normalized emitted))).weaken
      (step_budget B d n x hd (affine_scan_bound (w 0) xs (b 0) B (hw 0) hx (hb 0)).1)

end QueryWork

/-- Emit each exact query component once from the same restored input.
The destination tail is arbitrary. Only the current query, including
its end marker, is prepended there. -/
theorem queryCmd_exec {d : ℕ} (W : I4.HeadWeights d) (s : Mem) (xs : Fin d → RationalWord)
    (B : ℕ) (hx : ∀ j, Fits (xs j) B) (px : ∀ j, 0 < value (xs j).denominator) (tail : List Symbol)
    (hs : s 0 = wire (wordCells xs) ++ tail)
    (blank : ∀ k : PortId, 6 ≤ k.val → s k = []) :
    Exec (queryCmd W) s (update s 4 (storage (reducedQuery W xs) ++ s 4)) (queryCost W B) := by
  let C := max B (modelWidth W)
  have large : coeffWidth W.WQ W.bQ ≤ C := (max_le_iff.mp (le_max_right B (modelWidth W))).1
  have h (i : Fin W.qkDim) := (Finset.le_sup
    (f := fun i => max (constWidth (W.bQ i)) (Finset.univ.sup fun j => constWidth (W.WQ i j)))
    (Finset.mem_univ i)).trans large
  have fits (q : ℚ) (hq : constWidth q ≤ C) : Fits (fractionOf q) C := max_le_iff.mp hq
  exact QueryWork.program_run (fun i j => fractionOf (W.WQ i j)) (fun i => fractionOf (W.bQ i))
    xs s C (fun i j => fits (W.WQ i j) ((Finset.le_sup (f := fun k => constWidth (W.WQ i k))
      (Finset.mem_univ j)).trans (max_le_iff.mp (h i)).2))
    (fun i => fits (W.bQ i) (max_le_iff.mp (h i)).1)
    (fun j => ⟨(hx j).1.trans (le_max_left _ _),(hx j).2.trans (le_max_left _ _)⟩)
    (fun _ _ => fractionOf_positive _) (fun _ => fractionOf_positive _) px tail hs blank

end CoconutDecember.PEJ5NativeHeadPrepare

namespace CoconutDecember.PEJ5NativeHeadPrepare
open PEJ5WindowMachineTime EntryMachine MachineCost Turing Function

/-- Static addresses, with separate subprograms for each possible readback. -/
def Label : Cmd → Type
  | .skip | .push _ _ => Unit
  | .take _ f | .look _ f => Unit ⊕ (Σ x, Label (f x))
  | .seq c d => Label c ⊕ Label d
  | .loop _ _ p => Option (Label p)

instance labelFintype : (p : Cmd) → Fintype (Label p)
  | .skip | .push _ _ => inferInstanceAs (Fintype Unit)
  | .take _ f | .look _ f =>
    letI : ∀ x, Fintype (Label (f x)) := fun x => labelFintype (f x)
    inferInstanceAs (Fintype (Unit ⊕ (Σ x, Label (f x))))
  | .seq p q =>
    letI := labelFintype p
    letI := labelFintype q
    inferInstanceAs (Fintype (Label p ⊕ Label q))
  | .loop _ _ p =>
    letI := labelFintype p
    inferInstanceAs (Fintype (Option (Label p)))

def entry : (p : Cmd) → Label p
  | .skip | .push _ _ => ()
  | .take _ _ | .look _ _ => Sum.inl ()
  | .seq p _ => Sum.inl (entry p)
  | .loop _ _ _ => none

variable {K Λ β : Type}

abbrev Instr (K Λ β : Type) := TM2.Stmt (StoredFrames.Symbols K) Λ (StoredFrames.Register β)

private def go (l : Λ) : Instr K Λ β :=
  .load (fun s => (none, s.2)) (.goto (fun _ => l))

private def dispatch (next : Option Symbol → Λ) : Instr K Λ β :=
  .branch (fun s => s.1.isSome)
    (.branch (fun s => s.1.join.isSome)
      (.branch (fun s => s.1.join.getD false)
        (go (next (some (some true)))) (go (next (some (some false)))))
      (go (next (some none))))
    (go (next none))

/-- A branch dispatch and its register reset fit inside the same TM2 statement.
Sequence joins and loop edges use the chosen continuation directly. -/
def code (port : PortId ↪ K) :
    {p : Cmd} → (Label p → Λ) → Λ → Label p → Instr K Λ β
  | .skip, _, ret, _ => go ret
  | .push i x, _, ret, _ => .push (port i) (fun _ => x) (go ret)
  | .take i f, loc, ret, l =>
    Sum.elim (fun _ => .pop (port i) (fun s x => (x, s.2)) (dispatch
        (fun x => loc (.inr ⟨x,entry (f x)⟩))))
      (fun z => code port (p := f z.1) (fun j => loc (.inr ⟨z.1,j⟩)) ret z.2) l
  | .look i f, loc, ret, l =>
    Sum.elim (fun _ => .peek (port i) (fun s x => (x, s.2)) (dispatch
        (fun x => loc (.inr ⟨x,entry (f x)⟩))))
      (fun z => code port (p := f z.1) (fun j => loc (.inr ⟨z.1,j⟩)) ret z.2) l
  | .seq p q, loc, ret, l =>
    Sum.elim (code port (p := p) (fun j => loc (.inl j)) (loc (.inr (entry q))))
      (code port (p := q) (fun j => loc (.inr j)) ret) l
  | .loop i test p, loc, ret, l =>
    Option.elim l (.peek (port i) (fun s x => (x, s.2))
      (.branch (fun s => test s.1) (go (loc (some (entry p)))) (go ret)))
      (code port (p := p) (fun j => loc (some j)) (loc none))

noncomputable def frame (port : PortId ↪ K) (bank : K → List Symbol) (s : Mem) :
    K → List Symbol :=
  Function.extend port s bank

theorem frame_inside (port : PortId ↪ K) (bank : K → List Symbol) (s : Mem) (i : PortId) :
    frame port bank s (port i) = s i :=
  port.injective.extend_apply s bank i

theorem frame_outside (port : PortId ↪ K) (bank : K → List Symbol) (s : Mem) (k : K)
    (h : ∀ i, port i ≠ k) : frame port bank s k = bank k := by
  exact Function.extend_apply' s bank k (by simpa using h)

variable [DecidableEq K]

theorem frame_update (port : PortId ↪ K) (bank : K → List Symbol) (s : Mem)
    (i : PortId) (v : List Symbol) :
    frame port bank (update s i v) = update (frame port bank s) (port i) v := by
  funext k
  by_cases h : ∃ j, port j = k
  · obtain ⟨j,rfl⟩ := h
    simp only [frame_inside, update_apply, port.injective.eq_iff]
  · push Not at h
    rw [frame_outside _ _ _ _ h, update_of_ne (h i).symm, frame_outside _ _ _ _ h]

private theorem joinTicks {T : Type} {tick : T → Option T} {a b c : T} {i j : ℕ}
    (ab : Runs tick a b i) (bc : Runs tick b c j) : Runs tick a c (i+j) := by
  unfold Runs at *
  rw [Nat.add_comm, Function.iterate_add_apply, ab, bc]

private theorem dispatch_step (next : Option Symbol → Λ) (x : Option Symbol)
    (payload : β) (bank : K → List Symbol) :
    TM2.stepAux (dispatch next) (x,payload) bank =
      (⟨some (next x),(none,payload),bank⟩ : TM2.Cfg (StoredFrames.Symbols K) Λ (StoredFrames.Register β)) := by
  rcases x with _ | (_|(_|_)) <;> rfl

theorem Exec.runs_frame {p : Cmd} {s t n} (h : Exec p s t n)
    (table : Λ → Instr K Λ β) (port : PortId ↪ K) (payload : β) (bank : K → List Symbol)
    (loc : Label p → Λ) (ret : Λ)
    (inst : ∀ l, table (loc l) = code port loc ret l) :
    ∃ m ≤ n, Runs (TM2.step table)
      ⟨some (loc (entry p)),(none,payload),frame port bank s⟩
      ⟨some ret,(none,payload),frame port bank t⟩ m := by
  induction h generalizing ret with
  | skip =>
    refine ⟨1,le_rfl,?_⟩
    simp only [Runs, iterate_one, Option.bind_some, TM2.step, inst, code, go, TM2.stepAux]
  | push =>
    refine ⟨1,le_rfl,?_⟩
    simp only [Runs, iterate_one, Option.bind_some, TM2.step, inst, code, go, TM2.stepAux,
      pushAt, frame_update, frame_inside]
  | @take s t i f n _ ih =>
    let x := (s i).head?
    let sub : Label (f x) → Λ := fun j => loc (.inr ⟨x,j⟩)
    obtain ⟨m,le,run⟩ := ih sub ret (fun j => by
      simpa only [code, Sum.elim_inr] using inst (.inr ⟨x,j⟩))
    refine ⟨1+m,Nat.add_le_add_left le 1,joinTicks ?_ run⟩
    simp only [Runs, iterate_one, Option.bind_some, TM2.step]
    rw [inst]
    simp only [code, entry, Sum.elim_inl,
      TM2.stepAux, frame_inside, dispatch_step, dropAt, frame_update, sub, x]
  | @look s t i f n _ ih =>
    let x := (s i).head?
    let sub : Label (f x) → Λ := fun j => loc (.inr ⟨x,j⟩)
    obtain ⟨m,le,run⟩ := ih sub ret (fun j => by
      simpa only [code, Sum.elim_inr] using inst (.inr ⟨x,j⟩))
    refine ⟨1+m,Nat.add_le_add_left le 1,joinTicks ?_ run⟩
    simp only [Runs, iterate_one, Option.bind_some, TM2.step]
    rw [inst]
    simp only [code, entry, Sum.elim_inl,
      TM2.stepAux, frame_inside, dispatch_step, sub, x]
  | @seq p q s t u m n _ _ ih jh =>
    obtain ⟨a,ha,run⟩ := ih (fun j => loc (.inl j)) (loc (.inr (entry q))) (fun j => by
      simpa only [code, Sum.elim_inl] using inst (.inl j))
    obtain ⟨b,hb,run'⟩ := jh (fun j => loc (.inr j)) ret (fun j => by
      simpa only [code, Sum.elim_inr] using inst (.inr j))
    exact ⟨a+b,Nat.add_le_add ha hb,joinTicks run run'⟩
  | stop eq =>
    refine ⟨1,le_rfl,?_⟩
    simp only [Runs, iterate_one, Option.bind_some, TM2.step]
    rw [inst]
    simp only [code, entry, Option.elim,
      TM2.stepAux, go, frame_inside, eq]
    rfl
  | more eq _ _ ih jh =>
    obtain ⟨a,ha,run⟩ := ih (fun j => loc (some j)) (loc none) (fun j => by
      simpa only [code, Option.elim] using inst (some j))
    obtain ⟨b,hb,run'⟩ := jh loc ret inst
    refine ⟨1+a+b,Nat.add_le_add (Nat.add_le_add_left ha 1) hb,joinTicks (joinTicks ?_ run) run'⟩
    simp only [Runs, iterate_one, Option.bind_some, TM2.step]
    rw [inst]
    simp only [code, entry, Option.elim,
      TM2.stepAux, go, frame_inside, eq]
    rfl
  | weaken _ le ih =>
    obtain ⟨m,hm,run⟩ := ih loc ret inst
    exact ⟨m,hm.trans le,run⟩

/-- Turn a bounded command derivation into actual transitions of any
fixed table with this code installed. The register payload is preserved.
Only the image of the private ports is touched. -/
theorem Exec.runs {p : Cmd} {s t n} (h : Exec p s t n)
    (table : Λ → Instr K Λ β) (port : PortId ↪ K) (payload : β)
    (loc : Label p → Λ) (ret : Λ)
    (inst : ∀ l, table (loc l) = code port loc ret l)
    (bank bank' : K → List Symbol)
    (hin : ∀ j, bank (port j) = s j)
    (hout : ∀ j, bank' (port j) = t j)
    (side : ∀ k, (∀ j, port j ≠ k) → bank' k = bank k) :
    ∃ m ≤ n, Runs (TM2.step table) ⟨some (loc (entry p)),(none,payload),bank⟩
      ⟨some ret,(none,payload),bank'⟩ m := by
  have src : frame port bank s = bank := by
    funext k
    by_cases h : ∃ i, port i = k
    · obtain ⟨i,rfl⟩ := h
      rw [frame_inside,hin]
    · exact frame_outside port bank s k (by simpa using h)
  have dst : frame port bank t = bank' := by
    funext k
    by_cases h : ∃ i, port i = k
    · obtain ⟨i,rfl⟩ := h
      rw [frame_inside,hout]
    · push Not at h
      rw [frame_outside _ _ _ _ h,side k h]
  simpa only [src,dst] using h.runs_frame table port payload bank loc ret inst

end CoconutDecember.PEJ5NativeHeadPrepare

namespace CoconutDecember.PEJ5NativeHeadPrepare

open Turing PEJ5WindowMachineTime EntryMachine MachineCost StoredFrames
open PEJ3ScoreTape (Cell Cursor)
open PEJ3CacheRoundCodes (RationalWord wordCells)
open PEJ3BitSubtract (value)
open PEJ3CacheValueProjection (encodeRecord)
open PEJ5FramedRowAndCache (prepareHead CacheAt ExtendsCache HiddenAt)
open PEJ5WindowMachineTime.LayerOutputResidual (Fits)
open GeometricClock (localWork)
open Function (update)

variable {d n : ℕ}

/-- Only the weights and dimensions determine the program. A binary
storage word is expanded once for all K/V divisions. The last pass
overwrites cells at the old end cursor, including the new terminator. -/
def prepareCmd (W : I4.HeadWeights d) :=
  queryCmd W ;;ₕ openGrid ;;ₕ recordCmd W ;;ₕ closeGrid ;;ₕ commitRecord

def prepTicks (W : I4.HeadWeights d) (B : ℕ) (grid : List Bool) (len : ℕ) :=
  queryCost W B + (edgeCost grid + (recordCost W B grid +
    (4*(value grid+1) + 8*(len+1))))

/-- Port 0 is the readable side of the saved hidden cursor, 1 holds
the unframed little-endian storage count, 2/3 are the actual cache
stacks and 4 is the query output. All other ports are private. -/
def returnedMem (s : Mem) (q body : List Symbol) : Mem :=
  update (update (update s 4 (q ++ s 4)) 2 (body.reverse ++ s 2))
    3 (none :: (s 3).tail.drop body.length)

theorem prepareCmd_exec (W : I4.HeadWeights d) (s : Mem) (xs : Fin d → RationalWord)
    (grid : List Bool) (B : ℕ) (den : ∀ j, 0 < value (xs j).denominator)
    (hx : ∀ j, Fits (xs j) B) (tail stale : List Symbol)
    (hs : s 0 = wire (wordCells xs) ++ tail) (hg : s 1 = raw grid)
    (hr : s 3 = none :: stale) (blank : ∀ k : PortId, 5 ≤ k.val → s k = []) :
    let body := wire (encodeRecord (record W (value grid) xs))
    Exec (prepareCmd W) s (returnedMem s (storage (reducedQuery W xs)) body)
      (prepTicks W B grid body.length) := by
  intro body
  let a := update s (4 : PortId) (storage (reducedQuery W xs) ++ s 4)
  let b := update a (15 : PortId) (List.replicate (value grid) (some true))
  let c := update b (5 : PortId) (body ++ b 5)
  let e := update c (15 : PortId) []
  have ha (k : PortId) (hk : 5 ≤ k.val) : a k = [] := by
    rw [show a k = s k from Function.update_of_ne (show k ≠ (4 : PortId) from fun eq => by subst k; exact (by decide : ¬ 5 ≤ (4 : PortId).val) hk) _ _]
    exact blank k hk
  have hb (k : PortId) (hk : 6 ≤ k.val) (nk : k.val ≠ 15) : b k = [] := by
    rw [show b k = a k from Function.update_of_ne (show k ≠ (15 : PortId) from fun eq => nk (congrArg Fin.val eq)) _ _]
    exact ha k (by omega)
  have r₁ := queryCmd_exec W s xs B hx den tail hs (fun k h => blank k (by omega))
  have r₂ := openGrid_exec a grid (by simp [a,hg]) ha
  have r₃ := recordCmd_exec W b xs grid B den hx tail
    (by simp [b,a,hs]) (by simp [b,a,hg]) (by simp [b]) hb
  have r₄ := closeGrid_exec c (value grid) (by simp [c,b])
  have r₅ := commitRecord_exec e body stale
    (by simp [e,c,b,ha 5 (by decide)]) (by simp [e,c,b,a,hr])
  have done₀ : update (update (update e 2 (body.reverse ++ e 2))
      3 (none :: stale.drop body.length)) 5 [] =
      returnedMem s (storage (reducedQuery W xs)) body := by
    change _ = update (update a 2 (body.reverse ++ s 2)) 3 _
    have e2 : e 2 = s 2 := by simp [e,c,b,a]
    rw [e2,hr,List.tail_cons]
    funext i
    by_cases h5 : i = 5
    · subst i; simp [ha 5 (by decide)]
    by_cases h15 : i = 15
    · subst i; simp [e,ha 15 (by decide)]
    simp only [Function.update_of_ne h5,Function.update_apply,e,c,b,if_neg h15]
  rw [done₀] at r₅
  exact r₁.seq (r₂.seq (r₃.seq (r₄.seq r₅)))

end CoconutDecember.PEJ5NativeHeadPrepare

namespace CoconutDecember.PEJ5NativeHeadPrepare

open Turing PEJ5WindowMachineTime EntryMachine MachineCost StoredFrames
open PEJ3ScoreTape (Cell Cursor)
open PEJ3CacheRoundCodes (RationalWord wordCells)
open PEJ3BitSubtract (value)
open PEJ3CacheValueProjection (encodeRecord)
open PEJ5FramedRowAndCache (prepareHead CacheAt ExtendsCache HiddenAt)
open PEJ5WindowMachineTime.LayerOutputResidual (Fits)
open GeometricClock (localWork)
open Function (update)

variable {d n : ℕ}

/-- The coefficients are fixed before the word and observation deadline.
K bounds actual widths, including zero padding and the grid's numeric value. -/
def widthFactor (W : I4.HeadWeights d) (K : ℕ) :=
  4^d * (3 * (modelWidth W + 1)) * (K+1)

def prepFactor (W : I4.HeadWeights d) (K : ℕ) :=
  let a := widthFactor W K + K + K + 3
  (2000000000*(W.qkDim+1)*(d+1) + (20 +
    (100000000*(W.qkDim+W.valueDim+1)*(d+1) +
      (4 + 8*(1+(W.qkDim+W.valueDim)))))) * a^4

theorem width_window (W : I4.HeadWeights d) (B K b : ℕ) (hb : 1 ≤ b) (hB : B ≤ K*b) :
    outputWidth W B ≤ widthFactor W K * b := by
  apply (outputWidth_le W B).trans
  unfold widthFactor
  rw [Nat.mul_assoc _ (K+1) b, Nat.add_mul K 1 b, Nat.one_mul]
  exact Nat.mul_le_mul_left _ (by omega)

/-- Only the overwritten prefix of the cache tail is traversed. The
time bound does not depend on the size or content of the old cache. -/
theorem prepTicks_le (W : I4.HeadWeights d) (B K J Q : ℕ) (grid : List Bool)
    (hj : 1 ≤ J) (hB : B ≤ K * GeometricClock.bits J Q)
    (hw : grid.length ≤ K * GeometricClock.bits J Q)
    (hg : value grid ≤ K * GeometricClock.bits J Q)
    (len : ℕ) (hL : len ≤ value grid + 1 +
      (W.qkDim+W.valueDim)*(outputWidth W B+value grid+3)) :
    prepTicks W B grid len ≤ prepFactor W K * localWork J Q := by
  let b := GeometricClock.bits J Q
  let a := widthFactor W K + K + K + 3
  let F := a*b
  have hb : 1 ≤ b := by unfold b GeometricClock.bits; omega
  have ho := width_window W B K b hb hB
  have tall : outputWidth W B + grid.length + value grid + 3 ≤ F := by
    unfold F a
    rw [Nat.add_mul, Nat.add_mul, Nat.add_mul]
    change grid.length ≤ K*b at hw
    change value grid ≤ K*b at hg
    omega
  have fit : 1 ≤ F := by omega
  have square : F^2 ≤ F^4 := Nat.pow_le_pow_right fit (by decide)
  have linear : F ≤ F^4 := by
    simpa only [pow_one] using (Nat.pow_le_pow_right fit (show 1 ≤ 4 by decide))
  have q : (outputWidth W B+1)^4 ≤ F^4 :=
    Nat.pow_le_pow_left (by omega) 4
  have e : (grid.length + value grid + 1)^2 ≤ F^4 :=
    (Nat.pow_le_pow_left (show grid.length + value grid + 1 ≤ F by omega) 2).trans square
  have r : (outputWidth W B + grid.length + value grid + 1)^3 ≤ F^4 :=
    (Nat.pow_le_pow_left (show outputWidth W B + grid.length + value grid + 1 ≤ F by omega) 3).trans
      (Nat.pow_le_pow_right fit (by decide))
  have l : len+1 ≤ (1+(W.qkDim+W.valueDim))*F^4 := by
    have h := Nat.mul_le_mul_left (W.qkDim+W.valueDim)
      (show outputWidth W B + value grid + 3 ≤ F^4 by omega)
    rw [Nat.add_mul,Nat.one_mul]; omega
  have work : b^4 ≤ localWork J Q := by
    calc
      _ ≤ b^5 := Nat.pow_le_pow_right hb (by decide)
      _ ≤ J * b^5 := Nat.le_mul_of_pos_left _ hj
      _ ≤ _ := Nat.le_add_right _ _
  unfold prepTicks queryCost edgeCost recordCost
  let c := 2000000000*(W.qkDim+1)*(d+1) + (20 +
    (100000000*(W.qkDim+W.valueDim+1)*(d+1) + (4 + 8*(1+(W.qkDim+W.valueDim)))))
  apply le_trans (b := c * F^4)
  · unfold c
    simp only [Nat.add_mul _ _ (F^4)]
    rw [Nat.mul_assoc 8]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ q)
      (Nat.add_le_add (Nat.mul_le_mul_left _ e) (Nat.add_le_add (Nat.mul_le_mul_left _ r)
        (Nat.add_le_add (Nat.mul_le_mul_left _ (by omega)) (Nat.mul_le_mul_left _ l))))
  · change c * (a*b)^4 ≤ c * a^4 * localWork J Q
    rw [mul_pow,← Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ work

end CoconutDecember.PEJ5NativeHeadPrepare

namespace CoconutDecember.PEJ5NativeHeadPrepare

open Turing PEJ5WindowMachineTime EntryMachine MachineCost StoredFrames
open PEJ3ScoreTape (Cell Cursor)
open PEJ3CacheRoundCodes (RationalWord wordCells)
open PEJ3BitSubtract (value)
open PEJ3CacheValueProjection (encodeRecord)
open PEJ5FramedRowAndCache (prepareHead CacheAt ExtendsCache HiddenAt)
open PEJ5WindowMachineTime.LayerOutputResidual (Fits)
open GeometricClock (localWork)
open Function (update)

variable {d n : ℕ}

/-- Both producers expose the entire stack. A bit-vector count comes
from the allocation plan. The layer header stores one mark per bit.
The caller chooses a program variant statically. -/
inductive GridInput where
  | binary (word : List Bool)
  | unary (bits : ℕ)

def GridInput.bits : GridInput → ℕ
  | .binary g => value g
  | .unary n => n

def GridInput.cells : GridInput → List Symbol
  | .binary g => raw g
  | .unary n => List.replicate n (some true)

def GridInput.useMarks : GridInput → Bool
  | .binary _ => false
  | .unary _ => true

def headBlock (W : I4.HeadWeights d) : Bool → Cmd
  | false => prepareCmd W
  | true => readUnary ;;ₕ prepareCmd W ;;ₕ restoreUnary

def blockFactor (W : I4.HeadWeights d) (A : ℕ) :=
  10000*(A+1)^2 + (prepFactor W A + 100*(A+A+1)^2)

theorem headBlock_exec (W : I4.HeadWeights d) (s : Mem) (xs : Fin d → RationalWord)
    (grid : GridInput) (den : ∀ j, 0 < value (xs j).denominator)
    (tail stale : List Symbol)
    (hs : s 0 = wire (wordCells xs) ++ tail) (hg : s 1 = grid.cells)
    (hr : s 3 = none :: stale) (blank : ∀ k : PortId, 5 ≤ k.val → s k = [])
    (A J Q : ℕ) (hj : 1 ≤ J)
    (fit : ∀ i, Fits (xs i) (A * GeometricClock.bits J Q))
    (hw : grid.cells.length ≤ A * GeometricClock.bits J Q)
    (hn : grid.bits ≤ A * GeometricClock.bits J Q) :
    let body := wire (encodeRecord (record W grid.bits xs))
    Exec (headBlock W grid.useMarks) s (returnedMem s (storage (reducedQuery W xs)) body)
      (blockFactor W A * localWork J Q) := by
  let b := GeometricClock.bits J Q
  let B := A * b
  let out := storage (reducedQuery W xs)
  let frameOf := fun m => wire (encodeRecord (record W m xs))
  have binary (t : Mem) (g : List Bool) (i : t 0 = wire (wordCells xs) ++ tail)
      (word : t 1 = raw g) (endSide : t 3 = none :: stale)
      (free : ∀ k : PortId, 5 ≤ k.val → t k = [])
      (len : g.length ≤ B) (size : value g ≤ B) :
      Exec (prepareCmd W) t (returnedMem t out (frameOf (value g)))
        (prepFactor W A * localWork J Q) := by
    apply (prepareCmd_exec W t xs g B den fit _ _ i word endSide free).weaken
    apply prepTicks_le W B A J Q g hj le_rfl len size
    simpa only [wire,List.length_map] using record_length_le W (value g) xs B den fit
  cases grid with
  | binary g =>
    have len : g.length ≤ B := by simpa only [GridInput.cells,raw,List.length_map] using hw
    exact (binary s g hs hg hr blank len hn).weaken
      (Nat.mul_le_mul_right _ (by unfold blockFactor; omega))
  | unary m =>
    obtain ⟨g,eq,len,start⟩ := readUnary_exec s m hg blank
    let t := update s (1 : PortId) (raw g)
    have h1 : m ≤ B := hn
    have free (k : PortId) (h : 5 ≤ k.val) : t k = [] := by
      have ne : k ≠ 1 := by intro e; subst k; revert h; decide
      simp [t,ne,blank k h]
    have run := binary t g (by simp [t,hs]) (by simp [t]) (by simp [t,hr])
      free (len.trans h1) (by omega)
    rw [eq] at run
    let u := returnedMem t out (frameOf m)
    have clean (k : PortId) (h : 5 ≤ k.val) : u k = [] := by
      have h2 : k ≠ 2 := by intro e; subst k; revert h; decide
      have h3 : k ≠ 3 := by intro e; subst k; revert h; decide
      have h4 : k ≠ 4 := by intro e; subst k; revert h; decide
      simp [u,returnedMem,h2,h3,h4,free k h]
    have stop := restoreUnary_exec u g (by simp [u,returnedMem,t]) clean
    have doneEq : update u 1 (List.replicate (value g) (some true)) =
        returnedMem s out (frameOf m) := by
      change s 1 = List.replicate m (some true) at hg
      rw [eq,← hg]
      funext k
      by_cases h : k = 1 <;> simp [h,u,returnedMem,t,Function.update_apply]
    rw [doneEq] at stop
    have hb : 1 ≤ b := by unfold b GeometricClock.bits; omega
    have work : b^2 ≤ localWork J Q := by
      calc
        _ ≤ b^5 := Nat.pow_le_pow_right hb (by decide)
        _ ≤ J * b^5 := Nat.le_mul_of_pos_left _ hj
        _ ≤ _ := Nat.le_add_right _ _
    have bill (z a c : ℕ) (hz : z ≤ a*b) :
        c*z^2 ≤ c*a^2 * localWork J Q := by
      apply (Nat.mul_le_mul_left c (Nat.pow_le_pow_left hz 2)).trans
      rw [mul_pow,← Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ work
    apply (start.seq (run.seq stop)).weaken
    unfold blockFactor
    rw [Nat.add_mul, Nat.add_mul (prepFactor W A)]
    unfold B at h1
    refine Nat.add_le_add (bill _ _ _ ?_) (Nat.add_le_add le_rfl (bill _ _ _ ?_))
    · rw [Nat.add_mul,Nat.one_mul]; omega
    · rw [Nat.add_mul,Nat.one_mul,Nat.add_mul]; omega

end CoconutDecember.PEJ5NativeHeadPrepare

namespace CoconutDecember.PEJ5NativeHeadPrepare

open Turing PEJ5WindowMachineTime EntryMachine MachineCost StoredFrames
open PEJ3ScoreTape (Cell Cursor)
open PEJ3CacheRoundCodes (RationalWord wordCells)
open PEJ3BitSubtract (value)
open PEJ3CacheValueProjection (encodeRecord)
open PEJ5FramedRowAndCache (fractionOf fractionOf_value fractionOf_positive prepareHead CacheAt ExtendsCache HiddenAt)
open PEJ5WindowMachineTime.LayerOutputResidual (Fits)
open GeometricClock (localWork)
open Function (update)

variable {d n : ℕ}

section Return
variable {K Λ β : Type} [DecidableEq K]

/-- A successful call changes precisely the two cache stacks and the
query destination. The latter can already have a suffix. -/
def outputBank (port : PortId ↪ K) (bank : K → List Symbol) (dst : Cursor)
    {k : ℕ} (query : Fin k → RationalWord) :=
  update (update (update bank (port 4) (storage query ++ bank (port 4)))
    (port 2) (wire dst.left)) (port 3) (wire dst.right)

theorem output_side (port : PortId ↪ K) (bank : K → List Symbol) (dst : Cursor)
    {k : ℕ} (query : Fin k → RationalWord) (i : K)
    (hl : i ≠ port 2) (hr : i ≠ port 3) (hq : i ≠ port 4) :
    outputBank port bank dst query i = bank i := by
  simp [outputBank,hl,hr,hq]

theorem output_ports (port : PortId ↪ K) (bank : K → List Symbol) (dst : Cursor)
    {k : ℕ} (query : Fin k → RationalWord) :
    let t := outputBank port bank dst query
    t (port 2) = wire dst.left ∧ t (port 3) = wire dst.right ∧
      t (port 4) = storage query ++ bank (port 4) := by
  simp [outputBank,port.injective.eq_iff]

/-- The executable boundary for the scale pass. The same exact, reduced
query words are on port 4, and the very same appended cursor is on 2/3.
There is no argument for a projection, a rounded record or a run. -/
theorem prepareHead_runs (W : I4.HeadWeights d) (table : Λ → Instr K Λ β)
    (grid : GridInput) (port : PortId ↪ K) (loc : Label (headBlock W grid.useMarks) → Λ) (ret : Λ)
    (inst : ∀ l, table (loc l) = code port (p := headBlock W grid.useMarks) loc ret l)
    (v : β) (bank : K → List Symbol)
    (xs : Fin d → RationalWord) (x : Fin d → ℚ)
    (den : ∀ j, 0 < value (xs j).denominator) (hx : ∀ j, (xs j).getValue = x j)
    (tail : List Cell) (input : bank (port 0) = wire (wordCells xs ++ Cell.endRows :: tail))
    (hg : bank (port 1) = grid.cells)
    (src : Cursor) (old : Fin n → I10.KV W.qkDim W.valueDim) (birth : Fin n → ℕ)
    (hc : CacheAt src old birth)
    (hl : bank (port 2) = wire src.left) (hr : bank (port 3) = wire src.right)
    (blank : ∀ j : PortId, 5 ≤ j.val → bank (port j) = [])
    (A J Q : ℕ) (hj : 1 ≤ J)
    (fit : ∀ i, Fits (xs i) (A * GeometricClock.bits J Q))
    (hw : grid.cells.length ≤ A * GeometricClock.bits J Q)
    (hn : grid.bits ≤ A * GeometricClock.bits J Q) :
    ∃ p ticks, prepareHead W grid.bits xs src = some p ∧
      Runs (TM2.step table) ⟨some (loc (entry (headBlock W grid.useMarks))),(none,v),bank⟩
        ⟨some ret,(none,v),outputBank port bank p.appended.appended.tape (fun i => fractionOf (p.query i))⟩ ticks ∧
      ticks ≤ blockFactor W A * localWork J Q ∧
      p.query = I10.projectQuery W x ∧
      (∀ i, 0 < value (fractionOf (p.query i)).denominator ∧ (fractionOf (p.query i)).getValue = p.query i ∧
        Fits (fractionOf (p.query i)) (widthFactor W A * GeometricClock.bits J Q)) ∧
      CacheAt p.appended.appended.tape (I10.writeCache grid.bits old (I10.projectKV W x))
        (PEJ3BornWords.writeBirths grid.bits birth) ∧
      ExtendsCache src p.appended.appended.tape ∧
      p.appended.readback.row = record W grid.bits xs ∧
      p.appended.appended.tape.left = (encodeRecord p.appended.readback.row).reverse ++ src.left ∧
      p.appended.appended.tape.right =
        Cell.endRows :: src.right.tail.drop (encodeRecord p.appended.readback.row).length := by
  let b := GeometricClock.bits J Q
  let B := A*b
  let s : Mem := fun j => bank (port j)
  let qs := reducedQuery W xs
  let body := wire (encodeRecord (record W grid.bits xs))
  obtain ⟨p,hp,hq,vals,fresh,left,right,cache,ext⟩ :=
    prepare_spec W grid.bits xs x den hx src old birth hc
  have shape : ∃ stale, src.right = Cell.endRows :: stale := by
    obtain ⟨_,stale,h,_⟩ := hc
    exact ⟨stale,by rw [h]⟩
  obtain ⟨stale,he⟩ := shape
  have r : s 3 = none :: wire stale := by
    change bank (port 3) = _
    rw [hr,he]; rfl
  have start : s 0 = wire (wordCells xs) ++ wire (Cell.endRows :: tail) := by
    change bank (port 0) = _
    rw [input]; simp only [wire,List.map_append]
  have exec := headBlock_exec W s xs grid den _ _ start hg r blank A J Q hj fit hw hn
  let endBank := outputBank port bank p.appended.appended.tape qs
  have finish : ∀ j, endBank (port j) = returnedMem s (storage qs) body j := by
    have l : wire p.appended.appended.tape.left = body.reverse ++ s 2 := by
      change _ = body.reverse ++ bank (port 2)
      rw [left,hl]
      simp only [wire,body,List.map_append,List.map_reverse]
    have u : wire p.appended.appended.tape.right = none :: (s 3).tail.drop body.length := by
      rw [right,r,he]
      simp only [List.tail_cons,body,wire,List.map_cons,List.map_drop,List.length_map]
    intro j
    simp only [endBank,outputBank,returnedMem,Function.update_apply,port.injective.eq_iff,l,u]
    rfl
  obtain ⟨m,le,run⟩ := exec.runs table port v loc ret inst bank endBank (fun _ => rfl)
    finish (fun k h => output_side port bank _ qs k (h 2).symm (h 3).symm (h 4).symm)
  have reduced : qs = (fun i => fractionOf (p.query i)) := by
    funext i
    exact congrArg fractionOf (vals i).2
  unfold endBank at run
  rw [reduced] at run
  refine ⟨p,m,hp,run,le,hq,?_,cache,ext,fresh,?_,?_⟩
  · have bounds := (word_fits W xs B fit).1
    have lt := width_window W B A b (by unfold b GeometricClock.bits; omega) le_rfl
    intro i
    refine ⟨fractionOf_positive _,fractionOf_value _,?_⟩
    rw [← (vals i).2]
    exact reduced_fits (vals i).1 ⟨(bounds i).1.trans lt,(bounds i).2.trans lt⟩
  · rw [fresh]; exact left
  · rw [fresh]; exact right
end Return

end CoconutDecember.PEJ5NativeHeadPrepare

namespace CoconutDecember.PEJ5NativeHeadPrepare

open Turing PEJ5WindowMachineTime EntryMachine MachineCost StoredFrames
open PEJ3ScoreTape (Cell Cursor)
open PEJ3CacheRoundCodes (RationalWord wordCells)
open PEJ3BitSubtract (value)
open PEJ3CacheValueProjection (encodeRecord)
open PEJ5FramedRowAndCache (fractionOf prepareHead CacheAt ExtendsCache HiddenAt)
open PEJ5WindowMachineTime.LayerOutputResidual (Fits)
open GeometricClock (localWork)
open Function (update)

variable {d n : ℕ}

open Schedule145 Driver RowPrecisionMachine

/-- The visible size stops before the terminal cell, so a retained
suffix on the hidden port requires no width hypothesis. -/
def visibleSize (input : Cursor) :=
  (input.right.takeWhile (fun c => c != Cell.endRows)).length

theorem visible_fits (xs : Fin d → RationalWord) (past tail : List Cell) (j : Fin d) :
    Fits (xs j) (visibleSize ⟨past, wordCells xs ++ Cell.endRows :: tail⟩) := by
  have clean : Cell.endRows ∉ wordCells xs := by
    simp [wordCells,List.mem_flatMap,PEJ3CacheRoundCodes.encodeRational,PEJ3ScoreTape.encodeWord]
  have good : ∀ c ∈ wordCells xs, (c != Cell.endRows) = true :=
    fun _ hc => bne_iff_ne.mpr (fun h => clean (h ▸ hc))
  have mem : xs j ∈ List.ofFn xs := List.mem_ofFn.mpr ⟨j,rfl⟩
  obtain ⟨as,bs,eq⟩ := List.mem_iff_append.mp mem
  unfold visibleSize
  dsimp only
  rw [List.takeWhile_append_of_pos good]
  simp [Fits,wordCells,eq,PEJ3CacheRoundCodes.encodeRational,PEJ3ScoreTape.encodeWord]
  omega

/-- Width of the new cache entry is charged at its own birth grid.
This estimate imposes no size or precision change on older entries. -/
theorem born_widths (W : I4.HeadWeights d) (xs : Fin d → RationalWord)
    (den : ∀ j, 0 < value (xs j).denominator) (A b g : ℕ) (hb : 1 ≤ b)
    (hg : g ≤ A*b) (fit : ∀ j, Fits (xs j) (A*b)) :
    let row := record W g xs
    let L := (widthFactor W A + A + 1) * b
    row.birth = g ∧ (∀ i, (row.keys i).2.length ≤ L) ∧
      (∀ i, (row.values i).2.length ≤ L) ∧
      (encodeRecord row).length ≤ g+1 + W.qkDim*(L+2) + W.valueDim*(L+2) := by
  intro row L
  have total : outputWidth W (A*b) + g + 1 ≤ L := by
    have h := width_window W (A*b) A b hb le_rfl
    unfold L
    rw [Nat.add_mul,Nat.one_mul,Nat.add_mul]
    omega
  obtain ⟨_,hk,hv⟩ := word_fits W xs (A*b) fit
  have birth : row.birth = g := List.length_replicate ..
  have keys (i : Fin W.qkDim) : (row.keys i).2.length ≤ L :=
    (rounded_length_le _ _ _ (LayerFrames.linearLane_spec W.WK W.bK xs den i).1 (hk i)).trans total
  have vals (i : Fin W.valueDim) : (row.values i).2.length ≤ L :=
    (rounded_length_le _ _ _ (LayerFrames.linearLane_spec W.WV W.bV xs den i).1 (hv i)).trans total
  exact ⟨birth,keys,vals,CacheSpace.record_length_le row g L L birth.le keys vals⟩

section Layout
variable {D : ℕ} {net : Fin D → I4.LayerWeights d}
    {I K Y R : Type}

/-- Only the cache end uses the dedicated cache port. The old reversed
cache stack uses work lane 2. Work lane 3 is unused by this embedding. -/
def bankPorts (head : FixedWindow.HeadIndex net) (work : PortId ↪ K) :
    PortId ↪ Ports (Bank.Aux net I K) where
  toFun i := if i = 3 then .inr (Bank.cache head) else Bank.work (work i)
  inj' := by
    intro i j eq
    by_cases hi : i = 3 <;> by_cases hj : j = 3 <;> simp [hi,hj] at eq
    · exact hi.trans hj.symm
    · cases eq
    · cases eq
    · exact eq

/-- Map the finite command labels into the coordinated layer range. -/
def bankPC (W : I4.HeadWeights d) (unary : Bool) (f : Label (headBlock W unary) → Y) :
    Label (headBlock W unary) → Addr (Loop (Plan.Stage D (R ⊕ Y))) :=
  fun l => Bank.layer (f l)

section Install
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1000000
variable {C : Type} [Fintype I] [Fintype K] [DecidableEq I] [DecidableEq K]
    [Fintype R] [Fintype Y] [Fintype C]
local notation "T" => Bank.Aux net I K
local notation "U" => Loop (Plan.Stage D (R ⊕ Y))

/-- It suffices for the layer program to supply the literal instructions
at its reserved labels. Scheduler and position code are unchanged. -/
theorem bank_installed (cfg : Recognizer net) (start : R) (resume : Option (Fin D) → Y)
    (init : CellStore C) (test : CellStore C → Bool)
    (pos : R → Driver.Code T U (CellStore C)) (layer : Y → Driver.Code T U (CellStore C))
    (W : I4.HeadWeights d) (unary : Bool)
    (head : FixedWindow.HeadIndex net) (work : PortId ↪ K)
    (labels : Label (headBlock W unary) → Y) (ret : Addr U)
    (installed : ∀ j, layer (labels j) =
      code (bankPorts head work) (p := headBlock W unary) (bankPC W unary labels) ret j) :
    ∀ j, (Driver.machine cfg (Plan.layout cfg (Bank.assemble start resume init test pos layer))).m
      (bankPC W unary labels j) =
        code (bankPorts head work) (p := headBlock W unary) (bankPC W unary labels) ret j := by
  intro j
  exact (Bank.layer_code cfg start resume init test pos layer (labels j)).trans (installed j)

end Install

variable {A X C : Type} [DecidableEq A] [Fintype A] [Fintype X] [Fintype C]
    (cfg : Recognizer net) (r : Driver.Layout A X C)

local notation "M" => Driver.machine cfg r

/-- Specialization to the caller's actual driver. The input words are
obtained from HiddenAt. Returning both the frame and its decoded query
lets the scale block use exactly the canonical numerator and denominator. -/
theorem driver_prepareHead (W : I4.HeadWeights d)
    (grid : GridInput) (port : PortId ↪ Ports A) (loc : Label (headBlock W grid.useMarks) → Addr (Loop X)) (ret : Addr (Loop X))
    (inst : ∀ l, (M).m (loc l) = code port (p := headBlock W grid.useMarks) loc ret l)
    (v : CellStore C) (bank : Ports A → List Symbol)
    (hidden : Cursor) (x : Fin d → ℚ) (hx : HiddenAt hidden x)
    (input : bank (port 0) = wire hidden.right)
    (hg : bank (port 1) = grid.cells)
    (src : Cursor) (old : Fin n → I10.KV W.qkDim W.valueDim) (birth : Fin n → ℕ)
    (hc : CacheAt src old birth)
    (hl : bank (port 2) = wire src.left) (hr : bank (port 3) = wire src.right)
    (blank : ∀ j : PortId, 5 ≤ j.val → bank (port j) = [])
    (a J Q : ℕ) (hj : 1 ≤ J)
    (size : visibleSize hidden ≤ a * GeometricClock.bits J Q)
    (hw : grid.cells.length ≤ a * GeometricClock.bits J Q)
    (hn : grid.bits ≤ a * GeometricClock.bits J Q) :
    ∃ xs tail p ticks,
      hidden.right = wordCells xs ++ Cell.endRows :: tail ∧
      (∀ i, 0 < value (xs i).denominator ∧ (xs i).getValue = x i) ∧
      prepareHead W grid.bits xs src = some p ∧
      Runs (M).step ⟨some (loc (entry (headBlock W grid.useMarks))),(none,v),bank⟩
        ⟨some ret,(none,v),outputBank port bank p.appended.appended.tape (fun i => fractionOf (p.query i))⟩ ticks ∧
      ticks ≤ blockFactor W a * localWork J Q ∧
      p.query = I10.projectQuery W x ∧
      (∀ i, 0 < value (fractionOf (p.query i)).denominator ∧ (fractionOf (p.query i)).getValue = p.query i ∧
        Fits (fractionOf (p.query i)) (widthFactor W a * GeometricClock.bits J Q)) ∧
      CacheAt p.appended.appended.tape (I10.writeCache grid.bits old (I10.projectKV W x))
        (PEJ3BornWords.writeBirths grid.bits birth) ∧
      ExtendsCache src p.appended.appended.tape ∧
      p.appended.readback.row = record W grid.bits xs ∧
      (∀ i, Fits (xs i) (a * GeometricClock.bits J Q)) := by
  obtain ⟨xs,past,tail,rfl,den,hval⟩ := hx
  have fit (j : Fin d) : Fits (xs j) (a * GeometricClock.bits J Q) :=
    ⟨(visible_fits xs past tail j).1.trans size,(visible_fits xs past tail j).2.trans size⟩
  obtain ⟨p,m,ok,run,le,q,rep,cache,ext,fresh,_⟩ :=
    prepareHead_runs W (M).m grid port loc ret inst v bank xs x den hval tail input hg
      src old birth hc hl hr blank a J Q hj fit hw hn
  exact ⟨xs,tail,p,m,rfl,fun i => ⟨den i,hval i⟩,ok,run,le,q,rep,cache,ext,fresh,fit⟩

end Layout
end CoconutDecember.PEJ5NativeHeadPrepare

namespace CoconutDecember.PEJ5NativeHeadPrepare.Checks
open Turing PEJ5WindowMachineTime EntryMachine Function
open PEJ3CacheRoundCodes (RationalWord)
open PEJ3ScoreTape (Cell Cursor)
open PEJ5FramedRowAndCache (prepareHead)
open PEJ3BitSubtract (value)
open StoredFrames (storage wire)

/-- The same nonidentity head and the same table are used on every call. -/
private def weights : I4.HeadWeights 1 where
  qkDim := 1
  valueDim := 1
  WQ := fun _ _ => 1
  WK := fun _ _ => -1
  WV := fun _ _ => 1/2
  bQ := fun _ => 1/2
  bK := fun _ => 1/2
  bV := fun _ => -1/2

private abbrev PC (unary : Bool) := Option (Label (headBlock weights unary))

private def table (unary : Bool) : PC unary → Instr PortId (PC unary) Bool
  | none => .halt
  | some l => code (p := headBlock weights unary) (Function.Embedding.refl _) some none l

private def readBits : List Symbol → Option (List Bool × List Symbol)
  | [] => none
  | none :: rest => some ([], rest)
  | some b :: xs => do
    let (bits, rest) ← readBits xs
    return (b :: bits, rest)

/-- Decode the actual query port, including its denominator sign, second
delimiter and end marker. Return the untouched suffix too. -/
private def readQuery (xs : List Symbol) : Option (ℚ × List Symbol) := do
  let some sign :: body := xs | none
  let (num, some false :: d) ← readBits body | none
  let (den, none :: tail) ← readBits d | none
  guard (0 < value den)
  return ((⟨(sign,num),den⟩ : RationalWord).getValue,tail)

private def invoke (unary : Bool) (s : Mem) : Option Mem := Id.run do
  let mut st : TM2.Cfg (StoredFrames.Symbols PortId) (PC unary) (StoredFrames.Register Bool) :=
    ⟨some (some (entry (headBlock weights unary))), (none,true), s⟩
  for _ in [:50000] do
    let some next := TM2.step (table unary) st | return none
    st := next
    if st.l.map Option.isNone == some true then
      if st.var == (none,true) then return some st.stk
      return none
  return none

private def start (cache : Cursor) : Mem :=
  fun k => if k == 2 then wire cache.left else if k == 3 then wire cache.right else
    if k == 4 then [some false, none, some true] else []

/-- The next call receives the actual two returned stacks. Only the source
and precision ports are replaced between calls. Every port is checked. -/
private def check (cache : Cursor) (bank : Mem) (x : RationalWord) (grid : List Bool)
    (q : ℚ) (unary : Bool := false) : Option (Cursor × Mem) := do
  let xs := fun _ : Fin 1 => x
  let count := if unary then GridInput.unary (value grid) else GridInput.binary grid
  let s := update (update bank 0 (storage xs ++ [some true,none])) 1 count.cells
  let p ← prepareHead weights (value grid) xs cache
  let t ← invoke unary s
  let (actual, tail) ← readQuery (t 4)
  guard (actual = p.query ⟨0,by decide⟩ ∧ actual = q ∧ tail = s 4)
  let dst := p.appended.appended.tape
  let out := update (update (update s 2 (wire dst.left)) 3 (wire dst.right))
    4 (storage (fun i => PEJ5FramedRowAndCache.fractionOf (p.query i)) ++ s 4)
  guard (∀ k, t k = out k)
  return (dst,t)

private def blank : Cursor := ⟨[],[.endRows]⟩
private def padded : Cursor :=
  ⟨[],.endRows :: (List.replicate 64 Cell.origin ++ [.sign true,.bit false])⟩
private def twice : Option Bool := do
  let (c,b) ← check padded (start padded) ⟨(false,[false,true,false]),[true,false]⟩ [true,false] (5/2)
  let (d,t) ← check c b ⟨(true,[true]),[true,true]⟩ [false,true] (1/6)
  return t 2 != b 2 && t 3 != [] && d.right.length < c.right.length &&
    d.left.reverse.take c.left.length == c.left.reverse

#guard (check blank (start blank) ⟨(true,[]),[true]⟩ [] (1/2)).isSome
#guard (check padded (start padded) ⟨(true,[true]),[true,true]⟩ [true] (1/6)).isSome
#guard (check padded (start padded) ⟨(false,[false,true,false]),[true,false]⟩ [true,false] (5/2)).isSome
-- The first sum has unreduced components 4/4. These tests inspect
-- the actual signs and words against the exact numerator and denominator of fractionOf.
#guard (check blank (start blank) ⟨(false,[true]),[false,true]⟩ [true] 1).isSome
#guard (check blank (start blank) ⟨(true,[true]),[false,true]⟩ [true] 0).isSome
#guard (check padded (start padded) ⟨(true,[true,true]),[false,true]⟩ [false] (-1)).isSome
#guard twice == some true
-- The layer header variant takes an entire stack of marks.
#guard (check blank (start blank) ⟨(true,[true,true]),[false,true]⟩ [] (-1) true).isSome
#guard (check padded (start padded) ⟨(false,[true]),[false,true]⟩ [false,true] 1 true).isSome

end CoconutDecember.PEJ5NativeHeadPrepare.Checks
