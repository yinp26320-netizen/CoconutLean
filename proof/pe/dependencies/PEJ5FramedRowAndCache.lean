import PEJ3AffineToBirthCache
import PEJ3FramedCompleteHead
import PEJ5SameGridPhysicalRow

/-! A framed J.5 row. Each layer reads its input once, writes the current
KV records, consumes the complete framed heads, and emits the next hidden
vector. The layer tail uses the existing exact rational operators. -/
namespace CoconutDecember.PEJ5FramedRowAndCache

open scoped BigOperators
open I4 I10 J3 J5
open PEJ3ScoreTape PEJ3TapeWrite
open PEJ3CacheRoundCodes (RationalWord RoundAppend encodeRational roundAndAppend
  roundAndAppend_writeCache wordCells)
open PEJ3CacheValueProjection (CacheRow cacheCells encodeRecord)
open PEJ3CacheBirthWrite (Represents)
open PEJ3AffineToBirthCache (Arithmetic Parameters affineCoordinate affineCoordinate_spec
  computations keyFractions valueFractions fractions_projectKV readHidden readHidden_framed)
open PEJ3BirthValueTape (SignedWord decodeSigned)
open PEJ3BitSubtract (value)
open PEJ3SourceLayoutCost (rewindToFront rewindToFront_spec)

structure Traffic where
  chargedReads : ℕ
  chargedWrites : ℕ
  headMoves : ℕ
  booleanScans : ℕ
  deriving DecidableEq, Repr

def Traffic.plus (a b : Traffic) : Traffic :=
  ⟨a.chargedReads + b.chargedReads, a.chargedWrites + b.chargedWrites,
    a.headMoves + b.headMoves, a.booleanScans + b.booleanScans⟩

structure BuiltTape where
  input : Cursor
  writes : ℕ
  rewind : ℕ
  deriving DecidableEq, Repr

def emit (cells : List Cell) : BuiltTape :=
  let (after, writes) := writeCells cells ⟨[], []⟩
  let (front, moves) := rewindToFront after
  ⟨front, writes, moves⟩

theorem emit_framed (cells : List Cell) :
    emit cells = ⟨⟨[], cells⟩, cells.length, cells.length⟩ := by
  simp [emit, writeCells_spec, rewindToFront_spec]

def BuiltTape.traffic (t : BuiltTape) : Traffic := ⟨0, t.writes, t.writes + t.rewind, 0⟩

private def collect : {n : ℕ} → {α : Fin n → Type} →
    ((i : Fin n) → Option (α i)) → Option ((i : Fin n) → α i)
  | 0, _, _ => some (fun i => Fin.elim0 i)
  | _ + 1, _, jobs => do
    let first ← jobs 0
    let rest ← collect (fun i => jobs i.succ)
    return Fin.cases first rest

private theorem collect_some {n : ℕ} {α : Fin n → Type} (jobs : (i : Fin n) → Option (α i))
    (output : (i : Fin n) → α i) (h : ∀ i, jobs i = some (output i)) :
    collect jobs = some output := by
  induction n with
  | zero =>
    have he : (fun i : Fin 0 => (Fin.elim0 i : α i)) = output := funext fun i => Fin.elim0 i
    simp [collect, he]
  | succ n ih =>
    have he : Fin.cases (output 0) (fun i => output i.succ) = output := by
      funext i
      exact Fin.cases rfl (fun _ => rfl) i
    have hr := ih (fun i => jobs i.succ) (fun i => output i.succ) (fun i => h i.succ)
    simp only [collect, h 0, hr, bind, Option.bind]
    exact congrArg some he

/-- Representation predicates relate observations of reachable cursors
to the rational statements. They are used only in the proofs. -/
def HiddenAt {d : ℕ} (source : Cursor) (x : Fin d → ℚ) : Prop :=
  ∃ (input : Fin d → RationalWord) (past tail : List Cell),
    source = ⟨past, wordCells input ++ Cell.endRows :: tail⟩ ∧
      (∀ i, 0 < value (input i).denominator) ∧ (∀ i, (input i).getValue = x i)

def CacheAt {n k v : ℕ} (tape : Cursor) (stored : Fin n → KV k v) (birth : Fin n → ℕ) : Prop :=
  ∃ (rows : Fin n → CacheRow k v) (tail : List Cell),
    tape = ⟨(cacheCells (List.ofFn rows)).reverse, Cell.endRows :: tail⟩ ∧
    ∀ i, Represents (rows i) (birth i) (stored i)

def ExtendsCache (before after : Cursor) : Prop :=
  ∃ record : List Cell, after.left = record.reverse ++ before.left ∧
    after.right = Cell.endRows :: before.right.tail.drop record.length

def fractionOf (r : ℚ) : RationalWord :=
  ⟨PEJ3ScoreBitInput.encodeSigned r.num, PEJ3WeightEncode.encode r.den⟩

theorem fractionOf_num (r : ℚ) : decodeSigned (fractionOf r).numerator = r.num :=
  PEJ3ScoreBitInput.encodeSigned_value r.num

theorem fractionOf_den (r : ℚ) : value (fractionOf r).denominator = r.den :=
  PEJ3WeightEncode.encode_value r.den

theorem fractionOf_value (r : ℚ) : (fractionOf r).getValue = r := by
  rw [RationalWord.getValue, fractionOf_num, fractionOf_den]
  exact r.num_div_den

theorem fractionOf_positive (r : ℚ) : 0 < value (fractionOf r).denominator := by
  rw [fractionOf_den]
  exact r.den_pos

private def fixedKV {d : Nat} (W : I4.HeadWeights d) : Parameters d W.qkDim W.valueDim where
  keys i j := fractionOf (W.WK i j)
  keyBias i := fractionOf (W.bK i)
  values i j := fractionOf (W.WV i j)
  valueBias i := fractionOf (W.bV i)

private theorem fixedKV_positive {d : Nat} (W : I4.HeadWeights d) : (fixedKV W).positive :=
  ⟨fun _ _ => fractionOf_positive _, fun _ => fractionOf_positive _,
   fun _ _ => fractionOf_positive _, fun _ => fractionOf_positive _⟩

private theorem fixedKV_encodes {d : Nat} (W : I4.HeadWeights d) : (fixedKV W).encodes W :=
  ⟨fun _ _ => fractionOf_value _, fun _ => fractionOf_value _,
   fun _ _ => fractionOf_value _, fun _ => fractionOf_value _⟩

private def queryWork {d : Nat} (W : I4.HeadWeights d) (hidden : Fin d → RationalWord) :
    Vector Arithmetic W.qkDim :=
  Vector.ofFn fun i => affineCoordinate (fun j => fractionOf (W.WQ i j)) hidden (fractionOf (W.bQ i))

private theorem queryWork_spec {d : Nat} (W : I4.HeadWeights d) (hidden : Fin d → RationalWord)
    (x : Fin d → ℚ) (hx : ∀ i, 0 < value (hidden i).denominator)
    (hX : ∀ i, (hidden i).getValue = x i) :
    (fun i : Fin W.qkDim => ((queryWork W hidden)[i.val]).word.getValue) = I10.projectQuery W x := by
  funext i
  have h := (affineCoordinate_spec (fun j => fractionOf (W.WQ i j)) hidden (fractionOf (W.bQ i))
    (fun _ => fractionOf_positive _) hx (fractionOf_positive _)).2
  simpa only [queryWork, Vector.getElem_ofFn, fractionOf_value, hX, I10.projectQuery,
    I10.rationalAffine, Matrix.mulVec, dotProduct] using h

private theorem kvCells {d k v : Nat} (p : Parameters d k v) (hidden : Fin d → RationalWord) :
    (computations p hidden).flatMap (fun a => encodeRational a.word) =
    wordCells (keyFractions p hidden) ++ wordCells (valueFractions p hidden) := by
  have hm {n : Nat} (f : Fin n → Arithmetic) :
      (List.ofFn f).flatMap (fun a => encodeRational a.word) = wordCells (fun i => (f i).word) := by
    unfold wordCells
    rw [show List.ofFn (fun i => (f i).word) = (List.ofFn f).map Arithmetic.word by
      simp only [List.map_ofFn]
      rfl]
    simp only [List.flatMap_map]
  simp only [computations, List.flatMap_append, hm]
  rfl

structure HeadPrepared (k v : Nat) where
  query : Fin k → ℚ
  appended : RoundAppend k v
  kvWrites : Nat
  kvRewind : Nat
  affineScans : Nat

/-- Compute Q, K and V from the same hidden readback. The K/V emitter and
the arithmetic counter use the same materialized list of results. -/
def prepareHead {d : Nat} (W : I4.HeadWeights d) (bits : Nat)
    (hidden : Fin d → RationalWord) (cacheEnd : Cursor) : Option (HeadPrepared W.qkDim W.valueDim) := do
  let q := queryWork W hidden
  let kv := computations (fixedKV W) hidden
  let body := kv.flatMap (fun a => encodeRational a.word) ++ [Cell.endRows]
  let (after, writes) := writeCells body ⟨[], []⟩
  let (front, rewind) := rewindToFront after
  let rounded ← roundAndAppend (List.replicate bits ()) W.qkDim W.valueDim front cacheEnd
  return ⟨fun i => (q[i.val]).word.getValue, rounded, writes, rewind,
    (q.toList.map Arithmetic.scans).sum + (kv.map Arithmetic.scans).sum⟩

theorem prepareHead_framed {d n : Nat} (W : I4.HeadWeights d) (bits : Nat)
    (hidden : Fin d → RationalWord) (x : Fin d → ℚ)
    (hx : ∀ i, 0 < value (hidden i).denominator) (hX : ∀ i, (hidden i).getValue = x i)
    (older : Fin n → CacheRow W.qkDim W.valueDim) (birth : Fin n → Nat)
    (past : Fin n → I10.KV W.qkDim W.valueDim) (hold : ∀ j, Represents (older j) (birth j) (past j))
    (cacheTail : List Cell) :
    ∃ out, prepareHead W bits hidden ⟨(cacheCells (List.ofFn older)).reverse,
      Cell.endRows :: cacheTail⟩ = some out ∧ out.query = I10.projectQuery W x ∧
      out.appended.appended.tape = ⟨(cacheCells (List.ofFn older ++ [out.appended.readback.row])).reverse,
        Cell.endRows :: cacheTail.drop (encodeRecord out.appended.readback.row).length⟩ ∧
      ∀ j, Represents ((Fin.snoc (α := fun _ => CacheRow W.qkDim W.valueDim)
          older out.appended.readback.row) j) (PEJ3BornWords.writeBirths bits birth j)
        (I10.writeCache bits past (I10.projectKV W x) j) := by
  let keys := keyFractions (fixedKV W) hidden
  let vals := valueFractions (fixedKV W) hidden
  obtain ⟨hkeys, hvals⟩ := fractions_projectKV W (fixedKV W) hidden x
    (fixedKV_positive W) (fixedKV_encodes W) hx hX
  obtain ⟨rounded, hs, hrow, _, _, _, hcache, _, _, _, hrep⟩ :=
    roundAndAppend_writeCache (List.replicate bits ()) keys vals
      (fun i => (hkeys i).1) (fun i => (hvals i).1) older birth past (I10.projectKV W x)
      (fun i => (hkeys i).2) (fun i => (hvals i).2) hold [] [] cacheTail
  simp only [List.length_replicate] at hs hrow hcache hrep
  simp only [prepareHead, kvCells, writeCells_spec, rewindToFront_spec, List.reverse_reverse,
    List.append_nil, List.drop_nil, List.append_assoc]
  change roundAndAppend _ _ _ ⟨[], wordCells keys ++ wordCells vals ++ Cell.endRows :: []⟩ _ = some rounded at hs
  simp only [List.append_assoc] at hs
  rw [hs]
  refine ⟨_, rfl, queryWork_spec W hidden x hx hX, ?_, hrep⟩
  simpa only [hrow] using hcache

open PEJ3ScoreTape (Cell Cursor)
open PEJ3CacheValueProjection (CacheRow cacheCells)
open PEJ3CacheBirthWrite (Represents decodeAt)
structure ScaleResult where
  scale : ℚ
  cacheAfter : Cursor
  cacheMoves : Nat
  cacheReads : Nat
  deriving DecidableEq, Repr

private def rawDot {k : Nat} (q : Fin k → ℚ) (row : Nat × List SignedWord) : ℚ :=
  (List.zipWith (fun x w => x * decodeAt row.1 w) (List.ofFn q) row.2).sum

private theorem rawDot_framed {k v : Nat} (q : Fin k → ℚ) (row : CacheRow k v)
    (s : Nat) (stored : I10.KV k v) (rep : Represents row s stored) :
    rawDot q (row.birth, List.ofFn row.keys) = J3.rationalDot q stored.key := by
  have zip {α β γ : Type} (f : α → β → γ) {m : Nat} (u : Fin m → α) (w : Fin m → β) :
      List.zipWith f (List.ofFn u) (List.ofFn w) = List.ofFn (fun i => f (u i) (w i)) := by
    induction m with
    | zero => simp
    | succ m ih => simp only [List.ofFn_succ, List.zipWith_cons_cons, ih]
  simp only [rawDot, zip, rep.1, rep.2.1, List.sum_ofFn, J3.rationalDot]

/-- Starting at the live inclusive-cache terminator, return to its front and
scan the real birth and key words. The cache read count includes the final
stationary terminator check. The rational scale calculation is unmetered. -/
def scaleFromCache {k : Nat} (n v : Nat) (τ V : ℚ) (q : Fin k → ℚ)
    (cacheEnd : Cursor) : Option ScaleResult := do
  let (front, backMoves) := PEJ3SourceLayoutCost.rewindToFront cacheEnd
  let (keys, after, forwardMoves) ← PEJ3KeyDotToFirstPass.readCache k v (n+1) front
  let bound := (keys.map (fun row => |rawDot q row|)).sum
  return ⟨J3.headScale k (J3.scoreTolerance τ V) bound, after,
    backMoves + forwardMoves, forwardMoves + 1⟩

theorem scaleFromCache_framed {n k v : Nat} (τ V : ℚ) (q : Fin k → ℚ)
    (rows : Fin (n+1) → CacheRow k v) (birth : Fin (n+1) → Nat)
    (stored : Fin (n+1) → I10.KV k v) (hRep : ∀ j, Represents (rows j) (birth j) (stored j))
    (cacheTail : List Cell) :
    let body := cacheCells (List.ofFn rows)
    let endPos : Cursor := ⟨body.reverse, .endRows :: cacheTail⟩
    scaleFromCache n v τ V q endPos =
      some ⟨J3.headScale k (J3.scoreTolerance τ V) (J3.dotBound q stored), endPos,
        2 * body.length, body.length + 1⟩ := by
  dsimp only
  have hread := PEJ3KeyDotToFirstPass.readCache_framed (List.ofFn rows) [] cacheTail
  simp only [List.length_ofFn, List.append_nil] at hread
  simp only [scaleFromCache, PEJ3SourceLayoutCost.rewindToFront_spec, List.reverse_reverse,
    List.length_reverse, hread, bind, Option.bind, pure, List.map_ofFn, List.sum_ofFn,
    Function.comp_apply, fun j => rawDot_framed q _ _ _ (hRep j), J3.dotBound, Nat.two_mul]

structure ScoreFrames where
  numerators : BuiltTape
  factors : BuiltTape
  scaleNumerator : BuiltTape

def ScoreFrames.traffic (f : ScoreFrames) : Traffic :=
  f.numerators.traffic.plus (f.factors.traffic.plus f.scaleNumerator.traffic)

/-- The framed head uses the reduced rational representation for the
query and the independently planned scale. The query itself came from
the bit affine computation. -/
def scoreFrames {k : ℕ} (q : Fin k → ℚ) (scale : ℚ) : ScoreFrames :=
  let nums := List.ofFn (fun i => (fractionOf (q i)).numerator)
  let den := List.ofFn (fun i => (fractionOf (q i)).denominator)
  let scalar := fractionOf scale
  ⟨emit (encodeRows nums),
    emit (encodeRows (PEJ3ScoreDenominatorFrame.denominatorWords scalar.denominator den)),
    emit (encodeWord scalar.numerator)⟩

theorem scoreFrames_framed {k : ℕ} (q : Fin k → ℚ) (scale : ℚ) :
    let frames := scoreFrames q scale
    let nums := encodeRows (List.ofFn (fun i => (fractionOf (q i)).numerator))
    let factors := encodeRows (PEJ3ScoreDenominatorFrame.denominatorWords (fractionOf scale).denominator
      (List.ofFn (fun i => (fractionOf (q i)).denominator)))
    let scalar := encodeWord (fractionOf scale).numerator
    frames.numerators = ⟨⟨[], nums⟩, nums.length, nums.length⟩ ∧
      frames.factors = ⟨⟨[], factors⟩, factors.length, factors.length⟩ ∧
      frames.scaleNumerator = ⟨⟨[], scalar⟩, scalar.length, scalar.length⟩ := by
  simp [scoreFrames, emit_framed]

private theorem completeAtEnd {n k v : ℕ} (τ V : ℚ)
    (q : Fin k → ℚ) (scale : ℚ)
    (stored : Fin (n+1) → KV k v) (birth : Fin (n+1) → ℕ)
    (rows : Fin (n+1) → CacheRow k v) (hrep : ∀ i, Represents (rows i) (birth i) (stored i))
    (tail : List Cell) :
    let body := cacheCells (List.ofFn rows)
    let cache : Cursor := ⟨body.reverse, Cell.endRows :: tail⟩
    let frames := scoreFrames q scale
    ∃ out, PEJ3FramedCompleteHead.runFromCacheEnd n k v τ V cache
        frames.numerators.input frames.factors.input frames.scaleNumerator.input =
          some (body.length, out) ∧ out.cacheAfter = cache ∧
      out.readout = PEJ3ScoreInput.replayStored τ V q scale stored birth := by
  dsimp only
  obtain ⟨out, hRun, hCache, _, _, _, hValue⟩ := PEJ3FramedCompleteHead.run_framed τ V q scale
    stored birth rows (fun i => (fractionOf (q i)).numerator)
    (fun i => (fractionOf (q i)).denominator) (fractionOf scale).numerator (fractionOf scale).denominator
    hrep (fun i => fractionOf_num (q i)) (fun i => fractionOf_den (q i))
    (fractionOf_num scale) (fractionOf_den scale) tail [] [] [] [] [] []
  let old := List.ofFn (fun i : Fin n => rows i.castSucc)
  let current := rows (Fin.last n)
  have hs : old ++ [current] = List.ofFn rows := (List.ofFn_succ_last (f := rows)).symm
  have hn : old.length = n := List.length_ofFn
  obtain ⟨hf₁, hf₂, hf₃⟩ := scoreFrames_framed q scale
  refine ⟨out, ?_, hCache, hValue⟩
  rw [hf₁, hf₂, hf₃]
  have hb := PEJ3FramedCompleteHead.runFromCacheEnd_framed τ V old current tail
    ⟨[], encodeRows (List.ofFn (fun i => (fractionOf (q i)).numerator))⟩
    ⟨[], encodeRows (PEJ3ScoreDenominatorFrame.denominatorWords (fractionOf scale).denominator
      (List.ofFn (fun i => (fractionOf (q i)).denominator)))⟩
    ⟨[], encodeWord (fractionOf scale).numerator⟩
  dsimp only at hb hRun
  rw [hs, hn] at hb
  simp only [List.append_nil] at hRun
  rw [hb, hRun, Option.map_some]

structure HeadResult (k v : ℕ) where
  current : CacheRow k v
  cache : Cursor
  readout : Fin v → ℚ
  work : Traffic

private def preparationTraffic {k v : ℕ} (p : HeadPrepared k v) : Traffic :=
  let bits := p.appended.readback.work
  ⟨p.appended.readback.cellReads + p.appended.appended.cellReads,
    p.kvWrites + p.appended.appended.writes,
    p.kvWrites + p.kvRewind + p.appended.readback.moves + p.appended.appended.headMoves,
    p.affineScans + bits.denominatorScans + bits.divisionScans + bits.trimScans⟩

/-- Preserve the returned cache end from the one complete framed head.
The scalar planning pass reads the same just-written cache. -/
def runHead {d : ℕ} (W : HeadWeights d) (bits n : ℕ) (τ V : ℚ)
    (hidden : Fin d → RationalWord) (cacheEnd : Cursor) :
    Option (HeadResult W.qkDim W.valueDim) := do
  let prepared ← prepareHead W bits hidden cacheEnd
  let scale ← scaleFromCache n W.valueDim τ V prepared.query prepared.appended.appended.tape
  let frames := scoreFrames prepared.query scale.scale
  let (back, out) ← PEJ3FramedCompleteHead.runFromCacheEnd n W.qkDim W.valueDim τ V
    scale.cacheAfter frames.numerators.input frames.factors.input frames.scaleNumerator.input
  let scaleCost := Traffic.mk scale.cacheReads 0 scale.cacheMoves 0
  let headCost := Traffic.mk out.work.chargedReads out.work.chargedWrites
    (back + out.work.headMoves) out.work.booleanScans
  let traffic := (preparationTraffic prepared).plus
    (scaleCost.plus (frames.traffic.plus headCost))
  return ⟨prepared.appended.readback.row, out.cacheAfter, out.readout, traffic⟩

theorem runHead_framed {d n : ℕ} (W : HeadWeights d) (bits : ℕ) (τ V : ℚ)
    (hidden : Fin d → RationalWord) (x : Fin d → ℚ)
    (hx : ∀ i, 0 < value (hidden i).denominator) (hX : ∀ i, (hidden i).getValue = x i)
    (cacheEnd : Cursor) (past : Fin n → KV W.qkDim W.valueDim) (birth : Fin n → ℕ)
    (old : CacheAt cacheEnd past birth) :
    let reference := certifiedHeadStep bits τ V (projectQuery W x) past (projectKV W x)
    ∃ out, runHead W bits n τ V hidden cacheEnd = some out ∧
      out.readout = reference.2 ∧
      CacheAt out.cache reference.1 (PEJ3BornWords.writeBirths bits birth) ∧
      ExtendsCache cacheEnd out.cache := by
  obtain ⟨older, tail, hOld, hRep⟩ := old
  subst cacheEnd
  obtain ⟨prepared, hPrepare, hQuery, hTape, hRepNew⟩ :=
    prepareHead_framed W bits hidden x hx hX older birth past hRep tail
  let current := prepared.appended.readback.row
  let rows := Fin.snoc (α := fun _ => CacheRow W.qkDim W.valueDim) older current
  let stored := I10.writeCache bits past (projectKV W x)
  let born := PEJ3BornWords.writeBirths bits birth
  let q := projectQuery W x
  let suffix := tail.drop (encodeRecord current).length
  let scale := headScale W.qkDim (scoreTolerance τ V) (dotBound q stored)
  have hrows : List.ofFn rows = List.ofFn older ++ [current] := by
    rw [List.ofFn_succ_last]
    simp [rows]
  have hEnd : prepared.appended.appended.tape =
      ⟨(cacheCells (List.ofFn rows)).reverse, Cell.endRows :: suffix⟩ := by
    rw [hrows]
    exact hTape
  have hScale := scaleFromCache_framed τ V q rows born stored hRepNew suffix
  obtain ⟨result, hComplete, hAfter, hRead⟩ :=
    completeAtEnd τ V q scale stored born rows hRepNew suffix
  have hEq := PEJ3FramedCompleteHead.readout_eq_certifiedHeadStep bits τ V q past (projectKV W x)
    birth (PEJ3KeyDotToFirstPass.cache_onGrid_of_rep birth past older hRep) result hRead
  dsimp only [q, scale] at hScale hComplete
  dsimp only
  simp only [runHead, hPrepare, bind, Option.bind, hEnd, hQuery, hScale, hComplete]
  refine ⟨_, rfl, ?_, ?_, ?_⟩
  · exact congrArg Prod.snd hEq
  · exact ⟨rows, suffix, hAfter, hRepNew⟩
  · refine ⟨encodeRecord current, ?_, ?_⟩
    · simp only [hAfter, hrows, PEJ3CacheBirthWrite.cacheCells_append_row, List.reverse_append]
    · simp [hAfter, suffix]


def emitHidden {d : ℕ} (x : Fin d → ℚ) : BuiltTape :=
  emit (wordCells (fun i => fractionOf (x i)) ++ [Cell.endRows])

theorem emitHidden_rep {d : ℕ} (x : Fin d → ℚ) :
    HiddenAt (emitHidden x).input x := by
  refine ⟨fun i => fractionOf (x i), [], [], ?_, fun i => fractionOf_positive (x i),
    fun i => fractionOf_value (x i)⟩
  simp [emitHidden, emit_framed]

abbrev LayerTapes {d : ℕ} (W : LayerWeights d) := Fin W.headCount → Cursor

structure LayerResult {d : ℕ} (W : LayerWeights d) where
  heads : (h : Fin W.headCount) → HeadResult (W.heads h).qkDim (W.heads h).valueDim
  hidden : BuiltTape
  work : Traffic

def LayerResult.caches {d : ℕ} {W : LayerWeights d} (out : LayerResult W) : LayerTapes W :=
  fun h => (out.heads h).cache

def layerPlan {d L : ℕ} (net : Fin L → LayerWeights d) (R : Fin L → ℚ) (j : Fin L)
    (eps : ℚ) (pe : Bool) (a k0 len dmax n : ℕ) : ℕ × ℚ :=
  headWritePlan pe (rowPrecision a k0 len (n+1)) dmax
    (modelEvalConstant net eps R) (modelFactors net eps R) j

def runLayer {d L : ℕ} (net : Fin L → LayerWeights d) (R : Fin L → ℚ) (j : Fin L)
    (bias : LayerBiases (net j)) (eps : ℚ) (pe : Bool) (a k0 len dmax n : ℕ)
    (caches : LayerTapes (net j)) (source : Cursor) : Option (LayerResult (net j)) := do
  let hidden ← readHidden d source
  match hidden.after.right with
  | .endRows :: _ =>
    let W := net j
    let plan := layerPlan net R j eps pe a k0 len dmax n
    let heads ← collect (fun h : Fin W.headCount =>
      runHead (W.heads h) plan.1 n plan.2 ((W.heads h).bounds (R j)).V hidden.input (caches h))
    let joined := concatHeads W.valueDims (fun h => (heads h).readout)
    let residual := (fun i => (hidden.input i).getValue) + rationalAffine W.WO bias.bO joined
    let out := emitHidden (rationalLayerTail W bias eps plan (decide (j.val+1=L)) residual)
    let charged := ((List.ofFn fun h => (heads h).work).foldr Traffic.plus ⟨0, 0, 0, 0⟩)
    let inputCost : Traffic := ⟨hidden.moves + 1, 0, hidden.moves, hidden.denominatorScans⟩
    return ⟨heads, out, inputCost.plus (charged.plus out.traffic)⟩
  | _ => none

theorem runLayer_framed {d n L : ℕ} (net : Fin L → LayerWeights d) (R : Fin L → ℚ) (j : Fin L)
    (bias : LayerBiases (net j)) (eps : ℚ) (pe : Bool) (a k0 len dmax : ℕ)
    (caches : LayerTapes (net j)) (past : LayerCache (net j) n)
    (birth : Fin (net j).headCount → Fin n → ℕ) (source : Cursor) (x : Fin d → ℚ)
    (hx : HiddenAt source x) (hp : ∀ h, CacheAt (caches h) (past h) (birth h)) :
    let reference := rationalLayer net R j bias eps pe a k0 len dmax past x
    let bits := (layerPlan net R j eps pe a k0 len dmax n).1
    ∃ out, runLayer net R j bias eps pe a k0 len dmax n caches source = some out ∧
      HiddenAt out.hidden.input reference.2 ∧
      ∀ h, CacheAt (out.caches h) (reference.1 h) (PEJ3BornWords.writeBirths bits (birth h)) ∧
        ExtendsCache (caches h) (out.caches h) := by
  obtain ⟨input, inputPast, inputTail, hi, hpos, hval⟩ := hx
  subst source
  let W := net j
  let plan := layerPlan net R j eps pe a k0 len dmax n
  let jobs (h : Fin W.headCount) :=
    runHead (W.heads h) plan.1 n plan.2 ((W.heads h).bounds (R j)).V input (caches h)
  let ref (h : Fin W.headCount) :=
    certifiedProjectedOnline (W.heads h) (R j) x pe a k0 len dmax
      (modelEvalConstant net eps R) (modelFactors net eps R) j (past h)
  have hs (h : Fin W.headCount) : ∃ result, jobs h = some result ∧
      result.readout = (ref h).2 ∧ CacheAt result.cache (ref h).1
        (PEJ3BornWords.writeBirths plan.1 (birth h)) ∧ ExtendsCache (caches h) result.cache :=
    runHead_framed (W.heads h) plan.1 plan.2 ((W.heads h).bounds (R j)).V
      input x hpos hval (caches h) (past h) (birth h) (hp h)
  choose outputs hJob hOut hCache hExtend using hs
  have hkept := collect_some jobs outputs hJob
  have hj : (fun h : Fin W.headCount => (outputs h).readout) = fun h => (ref h).2 := funext hOut
  have he : (fun i => (input i).getValue) = x := funext hval
  have hread := readHidden_framed input hpos inputPast (Cell.endRows :: inputTail)
  dsimp only at hread
  dsimp only
  simp only [runLayer, hread, bind, Option.bind]
  change ∃ out, (do
      let heads ← collect jobs
      let joined := concatHeads W.valueDims (fun h => (heads h).readout)
      let residual := (fun i => (input i).getValue) + rationalAffine W.WO bias.bO joined
      let next := emitHidden (rationalLayerTail W bias eps plan (decide (j.val+1=L)) residual)
      let charged := (List.ofFn fun h => (heads h).work).foldr Traffic.plus ⟨0, 0, 0, 0⟩
      return (⟨heads, next, (Traffic.mk ((wordCells input).length + 1) 0 (wordCells input).length
        (PEJ3AffineToBirthCache.denominatorWork input)).plus (charged.plus next.traffic)⟩ : LayerResult W)) =
      some out ∧ _ ∧ _
  rw [hkept]
  simp only [bind, Option.bind, hj, he]
  refine ⟨_, rfl, ?_, ?_⟩
  · exact emitHidden_rep _
  · exact fun h => ⟨hCache h, hExtend h⟩


theorem CacheAt.onGrid {n k v : ℕ} {tape : Cursor} {stored : Fin n → KV k v}
    {birth : Fin n → ℕ} (h : CacheAt tape stored birth) :
    ∀ i, PEJ3ScoreBits.OnKVGrid (birth i) (stored i) := by
  obtain ⟨rows, _, _, hr⟩ := h
  exact PEJ3KeyDotToFirstPass.cache_onGrid_of_rep birth stored rows hr

theorem runLayer_eq_sameGrid {d n L : ℕ} (net : Fin L → LayerWeights d) (R : Fin L → ℚ)
    (j : Fin L) (bias : LayerBiases (net j)) (eps : ℚ) (pe : Bool) (a k0 len dmax : ℕ)
    (caches : LayerTapes (net j)) (past : LayerCache (net j) n)
    (birth : Fin (net j).headCount → Fin n → ℕ) (source : Cursor) (x : Fin d → ℚ)
    (hx : HiddenAt source x) (hp : ∀ h, CacheAt (caches h) (past h) (birth h)) :
    let bits := (layerPlan net R j eps pe a k0 len dmax n).1
    ∃ out reference, runLayer net R j bias eps pe a k0 len dmax n caches source = some out ∧
      PEJ5SameGridPhysicalRow.runLayer net R j bias eps pe a k0 len dmax past birth x =
        some reference ∧ HiddenAt out.hidden.input reference.2 ∧
      ∀ h, CacheAt (out.caches h) (reference.1 h) (PEJ3BornWords.writeBirths bits (birth h)) ∧
        ExtendsCache (caches h) (out.caches h) := by
  obtain ⟨out, hrun, hhidden, hc⟩ :=
    runLayer_framed net R j bias eps pe a k0 len dmax caches past birth source x hx hp
  exact ⟨out, _, hrun, PEJ5SameGridPhysicalRow.runLayer_eq_rationalLayer net R j bias eps pe
    a k0 len dmax past birth x (fun h => (hp h).onGrid), hhidden, hc⟩

abbrev RowTapes {d L : ℕ} (net : Fin L → LayerWeights d) :=
  (j : Fin L) → LayerTapes (net j)

structure Prefix {d L : ℕ} (net : Fin L → LayerWeights d) (t : ℕ) (ht : t ≤ L) where
  caches : (i : Fin t) → LayerTapes (net (i.castLE ht))
  hidden : Cursor
  work : Traffic

section Row

variable {d L : ℕ} (net : Fin L → LayerWeights d) (R : Fin L → ℚ)
    (bias : (j : Fin L) → LayerBiases (net j)) (eps : ℚ) (pe : Bool)
    (a k0 len dmax n : ℕ) (caches : RowTapes net)

def runPrefix (source : Cursor) : (t : ℕ) → (ht : t ≤ L) → Option (Prefix net t ht)
  | 0, _ => some ⟨fun i => Fin.elim0 i, source, ⟨0, 0, 0, 0⟩⟩
  | t+1, ht => do
    let previous ← runPrefix source t (Nat.le_of_succ_le ht)
    let j := (Fin.last t).castLE ht
    let next ← runLayer net R j (bias j) eps pe a k0 len dmax n (caches j) previous.hidden
    return ⟨Fin.snoc previous.caches next.caches, next.hidden.input, previous.work.plus next.work⟩

def runRow (source : Cursor) : Option (Prefix net L le_rfl) :=
  runPrefix net R bias eps pe a k0 len dmax n caches source L le_rfl


theorem runPrefix_framed (past : PEJ5KVRow.RowCache net n) (birth : PEJ5KVRow.Births net n)
    (source : Cursor) (x : Fin d → ℚ) (hx : HiddenAt source x)
    (hp : ∀ j h, CacheAt (caches j h) (past j h) (birth j h)) (t : ℕ) (ht : t ≤ L) :
    let reference := PEJ5KVRow.referencePrefix net R bias eps pe a k0 len dmax past x t ht
    ∃ out, runPrefix net R bias eps pe a k0 len dmax n caches source t ht = some out ∧
      HiddenAt out.hidden reference.hidden ∧
      ∀ i : Fin t, let j := i.castLE ht
        let bits := (layerPlan net R j eps pe a k0 len dmax n).1
        ∀ h, CacheAt (out.caches i h) (reference.cache i h)
            (PEJ3BornWords.writeBirths bits (birth j h)) ∧
          ExtendsCache (caches j h) (out.caches i h) := by
  induction t with
  | zero => exact ⟨_, rfl, hx, fun i => Fin.elim0 i⟩
  | succ t ih =>
    let j := (Fin.last t).castLE ht
    let ht' := Nat.le_of_succ_le ht
    let before := PEJ5KVRow.referencePrefix net R bias eps pe a k0 len dmax past x t ht'
    obtain ⟨previous, hprevious, hhidden, hcache⟩ := ih ht'
    obtain ⟨next, hnext, hnew, hheads⟩ := runLayer_framed net R j (bias j) eps pe a k0 len dmax
      (caches j) (past j) (birth j) previous.hidden before.hidden hhidden (hp j)
    dsimp only [j] at hnext
    simp only [runPrefix, hprevious, bind, Option.bind, hnext]
    refine ⟨_, rfl, hnew, ?_⟩
    intro i
    refine Fin.lastCases ?_ (fun k => ?_) i
    · intro h
      simpa only [PEJ5KVRow.referencePrefix, Fin.snoc_last] using hheads h
    · intro h
      simpa only [PEJ5KVRow.referencePrefix, Fin.snoc_castSucc, Fin.castLE_castSucc] using hcache k h

theorem runRow_eq_sameGrid (past : PEJ5KVRow.RowCache net n) (birth : PEJ5KVRow.Births net n)
    (source : Cursor) (x : Fin d → ℚ) (hx : HiddenAt source x)
    (hp : ∀ j h, CacheAt (caches j h) (past j h) (birth j h)) :
    ∃ out reference, runRow net R bias eps pe a k0 len dmax n caches source = some out ∧
      PEJ5SameGridPhysicalRow.runRow net R bias eps pe a k0 len dmax past birth x = some reference ∧
      HiddenAt out.hidden reference.hidden ∧
      ∀ j h, let bits := (layerPlan net R j eps pe a k0 len dmax n).1
        CacheAt (out.caches j h) (reference.cache j h) (PEJ3BornWords.writeBirths bits (birth j h)) ∧
          ExtendsCache (caches j h) (out.caches j h) := by
  let old := fun j h => (hp j h).onGrid
  have hr := (PEJ5SameGridPhysicalRow.runRow_eq_kvRow net R bias eps pe a k0 len dmax past birth x old).trans
    (PEJ5KVRow.runRow_eq_reference net R bias eps pe a k0 len dmax past birth x old)
  obtain ⟨out, hrun, hhidden, hc⟩ := runPrefix_framed net R bias eps pe a k0 len dmax n caches
    past birth source x hx hp L le_rfl
  exact ⟨out, _, hrun, hr, hhidden, hc⟩


/-- The returned cursor family of each layer is exactly the one that
layer produced from the previous prefix's actual hidden cursor. -/
theorem runPrefix_cache_actual (source : Cursor) (t : ℕ) (ht : t ≤ L) (i : Fin t)
    {out : Prefix net t ht}
    (hrun : runPrefix net R bias eps pe a k0 len dmax n caches source t ht = some out) :
    let j := i.castLE ht
    ∃ previous next,
      runPrefix net R bias eps pe a k0 len dmax n caches source j.val j.isLt.le = some previous ∧
      runLayer net R j (bias j) eps pe a k0 len dmax n (caches j) previous.hidden = some next ∧
      out.caches i = next.caches := by
  induction t with
  | zero => exact Fin.elim0 i
  | succ t ih =>
    rw [runPrefix] at hrun
    obtain ⟨previous, hprevious, hrun⟩ := Option.bind_eq_some_iff.mp hrun
    obtain ⟨next, hnext, hrun⟩ := Option.bind_eq_some_iff.mp hrun
    change some _ = some out at hrun
    cases Option.some.inj hrun
    refine Fin.lastCases ?_ (fun k => ?_) i
    · refine ⟨previous, next, hprevious, hnext, ?_⟩
      simp only [Fin.snoc_last]
    · obtain ⟨before, layer, hb, hl, hc⟩ := ih (Nat.le_of_succ_le ht) k hprevious
      refine ⟨before, layer, ?_, ?_, ?_⟩
      · simpa only [Fin.castLE_castSucc] using hb
      · simpa only [Fin.castLE_castSucc] using hl
      · simpa only [Fin.snoc_castSucc] using hc

/-- Transfer the existing same-grid row certificate to the decoded
hidden tape and inclusive KV records of the actual framed execution. -/
theorem runRow_record_error [NeZero d]
    (past : PEJ5KVRow.RowCache net n) (birth : PEJ5KVRow.Births net n)
    (source : Cursor) (x : Fin d → ℚ) (hx : HiddenAt source x)
    (hp : ∀ j h, CacheAt (caches j h) (past j h) (birth j h))
    (heps : 0 < eps) (hR : ∀ j, 0 ≤ R j) (hmax : d ≤ dmax)
    (hds : ∀ j h, 0 < ((net j).heads h).qkDim)
    (hkmax : ∀ j h, ((net j).heads h).qkDim ≤ dmax)
    (hvmax : ∀ j h, ((net j).heads h).valueDim ≤ dmax)
    (hNumeric : ∀ j : Fin L,
      ‖realVector (PEJ5KVRow.referencePrefix net R bias eps pe a k0 len dmax past x j.val j.isLt.le).hidden‖ ≤
        (R j : ℝ))
    (hIdeal : ∀ j : Fin L,
      ‖PEJ5KVRow.exactPrefix net bias eps past (realVector x) j.val j.isLt.le‖ ≤ (R j : ℝ))
    (hK : ∀ j h i, ‖realVector (past j h i).key‖ ≤ ((((net j).heads h).bounds (R j)).K : ℝ))
    (hV : ∀ j h i, ‖realVector (past j h i).value‖ ≤ ((((net j).heads h).bounds (R j)).V : ℝ))
    {out : Prefix net L le_rfl}
    (hrun : runRow net R bias eps pe a k0 len dmax n caches source = some out) :
    let η : ℝ := if pe then (rowUnit (rowPrecision a k0 len (n+1)) : ℝ)/2
      else (rowUnit (rowPrecision a k0 len (n+1)) : ℝ)
    ∃ reference,
      PEJ5SameGridPhysicalRow.runRow net R bias eps pe a k0 len dmax past birth x = some reference ∧
      HiddenAt out.hidden reference.hidden ∧
      (∀ j h, CacheAt (out.caches j h) (reference.cache j h)
        (PEJ3BornWords.writeBirths (layerPlan net R j eps pe a k0 len dmax n).1 (birth j h))) ∧
      dist (realVector reference.hidden)
        (PEJ5KVRow.exactPrefix net bias eps past (realVector x) L le_rfl) ≤ η ∧
      ∀ j h,
        let W := (net j).heads h
        let y := WithLp.ofLp (PEJ5KVRow.exactPrefix net bias eps past (realVector x) j.val j.isLt.le)
        let stored := reference.cache j h (Fin.last n)
        dist (realVector stored.key) (affineProjection W.WK W.bK y) ≤ η ∧
        dist (realVector stored.value) (affineProjection W.WV W.bV y) ≤ η := by
  obtain ⟨actual, reference, ha, hRef, hhidden, hcache⟩ :=
    runRow_eq_sameGrid net R bias eps pe a k0 len dmax n caches past birth source x hx hp
  have hsame := Option.some.inj (ha.symm.trans hrun)
  subst out
  refine ⟨reference, hRef, hhidden, fun j h => (hcache j h).1, ?_⟩
  exact PEJ5SameGridPhysicalRow.runRow_record_error net R bias eps pe a k0 len dmax past birth x
    (fun j h => (hp j h).onGrid) heps hR hmax hds hkmax hvmax hNumeric hIdeal hK hV hRef

end Row


section Checks

private def testHead (layer head : ℕ) : HeadWeights 2 :=
  ⟨if head = 0 then 1 else 2, if layer = 1 ∧ head = 0 then 2 else 1,
    0,
    fun _ i => if i.val = head then 1/4 else 0,
    fun l i => if (head + l.val) % 2 = i.val then 1/2 else 0, 0, 0, 0⟩

private def testNet (j : Fin 2) : LayerWeights 2 where
  headCount := j.val + 1
  heads h := testHead j.val h.val
  ffnDim := 1
  WO r c := if r.val = c.val then 1/2 else 0
  W1 := fun _ i => if i.val = 0 then 1/4 else 0
  W2 := fun i _ => if i.val = 1 then 1/8 else 0

private def testBias (j : Fin 2) := LayerBiases.zero (testNet j)

private def testBirth : PEJ5KVRow.Births testNet 2 :=
  fun j h i => 2 + j.val + h.val + i.val

private def testPast : PEJ5KVRow.RowCache testNet 2 :=
  fun j h i => ⟨fun _ => (((j.val+i.val : ℕ) : ℚ)-1)/4,
    fun _ => (((h.val+2*i.val : ℕ) : ℚ)-1)/4⟩

private def testBits (s : ℕ) (x : ℚ) : SignedWord :=
  let a := PEJ3BornWords.birthNum s x
  (decide (a < 0), PEJ3WeightEncode.encode a.natAbs)

private def testTapes : RowTapes testNet := fun j h =>
  let rows : Fin 2 → CacheRow ((testNet j).heads h).qkDim ((testNet j).heads h).valueDim :=
    fun i => ⟨testBirth j h i, fun lane => testBits (testBirth j h i) ((testPast j h i).key lane),
      fun lane => testBits (testBirth j h i) ((testPast j h i).value lane)⟩
  ⟨(cacheCells (List.ofFn rows)).reverse,
    Cell.endRows :: (List.replicate 256 Cell.origin ++ [Cell.sign true])⟩

private def testSource : Cursor := (emitHidden (![1/2, -3/8] : Fin 2 → ℚ)).input

private def decodedHidden (c : Cursor) : Option (List ℚ) :=
  (readHidden 2 c).map (fun loaded => List.ofFn (fun i => (loaded.input i).getValue))

#eval show IO Unit from do
  let R : Fin 2 → ℚ := fun _ => 1
  let some done := runRow testNet R testBias 16 true 0 0 2 2 2 testTapes testSource
    | throw (IO.userError "framed row rejected well-formed input")
  let some expected := PEJ5SameGridPhysicalRow.runRow testNet R testBias 16 true 0 0 2 2
      testPast testBirth ![1/2, -3/8]
    | throw (IO.userError "reference row rejected well-formed input")
  unless decodedHidden done.hidden == some (List.ofFn expected.hidden) do
    throw (IO.userError "framed output differs from reference")
  for j in List.finRange 2 do
    for h in List.finRange (testNet j).headCount do
      let before := testTapes j h
      let after := done.caches j h
      unless decide (after.left.reverse.take before.left.length = before.left.reverse ∧
          after.right.getLast? = some (Cell.sign true)) do
        throw (IO.userError "framed row altered the old cache or the untouched suffix")

#guard
  (runPrefix testNet (fun _ => 1) testBias 16 true 0 0 2 2 2 testTapes testSource 0 (by decide)).map
    (fun out => decide (out.hidden = testSource)) = some true

#guard
  (runRow testNet (fun _ => 1) testBias 16 true 0 0 2 2 2 testTapes
    ⟨[], [Cell.endRows]⟩).isNone

end Checks

#print axioms emit_framed
#print axioms prepareHead_framed
#print axioms scaleFromCache_framed
#print axioms scoreFrames_framed
#print axioms runHead_framed
#print axioms runLayer_framed
#print axioms runLayer_eq_sameGrid
#print axioms runPrefix_framed
#print axioms runRow_eq_sameGrid
#print axioms runPrefix_cache_actual
#print axioms runRow_record_error

end CoconutDecember.PEJ5FramedRowAndCache
