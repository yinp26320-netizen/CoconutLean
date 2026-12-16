import PEJ5NativeHeadPrepare
import PEJ11ReducedOffsetWidth

/-!
# Width of the physical birth cache (J.5–J.6)

The schedule chooses a grid anew for each position. Old records must
remain the actual signed words on the tape, including any padding.
Equality of decoded values alone would give no bound on such padding.

* Recover the records from their serialized cells by deterministic frame
  reads. Bound the actual shift at the first layer using the certified
  offset and either the fixed embedding or the previous stored output.
  At later layers use the norm and grid of the last normalization.
* Follow the successful head job at each layer. The cache after the
  head is the one produced by that job's preparation. Start at the
  empty tape and preserve each old word as the next record is appended.
* `prefix_cache_width` gives the uniform coefficient. `prefix_scale_rows`
  supplies the inclusive query and records at the scale boundary, and
  `prefix_cache_cells` counts the live cells on both stacks.

The error and dimension hypotheses are the standard positive epsilon
and model dimension bound. There are no externally supplied per-row
widths. This module does not install or execute the native scale loop.
-/

namespace CoconutDecember.PEJ5BirthCacheWidth

open PEJ3ScoreTape (Cell encodeRows encodeRows_cons readWord readWord_frame)
open PEJ3BirthValueTape (SignedWord)
open PEJ3CacheValueProjection (CacheRow cacheCells encodeRecord copyBirthEntry copyBirthEntry_framed)

private theorem frames_cancel {n : ℕ} {x y : Fin n → SignedWord} {l r : List Cell}
    (h : encodeRows (List.ofFn x) ++ l = encodeRows (List.ofFn y) ++ r) :
    x = y ∧ l = r := by
  induction n generalizing l r with
  | zero =>
    exact ⟨funext (fun i => Fin.elim0 i), by simpa [encodeRows] using h⟩
  | succ n ih =>
    simp only [List.ofFn_succ, encodeRows_cons, List.append_assoc] at h
    have e := congrArg (fun t => readWord ⟨[],t⟩) h
    rw [readWord_frame, readWord_frame] at e
    have p := Option.some.inj e
    obtain ⟨tail,rest⟩ := ih (x := fun i => x i.succ) (y := fun i => y i.succ)
      (congrArg (fun z => z.2.1.right) p)
    refine ⟨?_,rest⟩
    funext i
    exact Fin.cases (congrArg Prod.fst p) (fun j => congrFun tail j) i

private theorem record_cancel {k v : ℕ} {x y : CacheRow k v} {l r : List Cell}
    (h : encodeRecord x ++ l = encodeRecord y ++ r) : x = y ∧ l = r := by
  simp only [encodeRecord, List.append_assoc] at h
  have e := congrArg (fun t => copyBirthEntry ⟨[],t⟩ ⟨[],[]⟩) h
  rw [copyBirthEntry_framed, copyBirthEntry_framed] at e
  have p := Option.some.inj e
  have hb : x.birth = y.birth := Nat.succ.inj (congrArg (fun z => z.2.2) p)
  obtain ⟨hk,rest⟩ := frames_cancel (x := x.keys) (y := y.keys)
    (congrArg (fun z => z.1.right) p)
  obtain ⟨hv,eq⟩ := frames_cancel rest
  refine ⟨?_,eq⟩
  change (⟨x.birth,x.keys,x.values⟩ : CacheRow k v) = ⟨y.birth,y.keys,y.values⟩
  rw [hb,hk,hv]

/-- Identical cells determine all birth counts and signed frames, including
unsigned high zero bits and the sign of a zero magnitude. -/
theorem rows_of_cells_eq {k v i : ℕ} {xs ys : Fin i → CacheRow k v}
    (h : cacheCells (List.ofFn xs) = cacheCells (List.ofFn ys)) : xs = ys := by
  induction i with
  | zero => exact funext (fun i => Fin.elim0 i)
  | succ i ih =>
    simp only [List.ofFn_succ, cacheCells, List.flatMap_cons] at h
    obtain ⟨head,rest⟩ := record_cancel h
    have tail := ih (xs := fun j => xs j.succ) (ys := fun j => ys j.succ) rest
    funext j
    exact Fin.cases head (fun l => congrFun tail l) j



end CoconutDecember.PEJ5BirthCacheWidth

namespace CoconutDecember.PEJ5BirthCacheWidth
open PEJ5WindowMachineTime Schedule145 GeometricClock
open I4 J5 PEJ6StandardOnlineTrajectory PEJ6QuadraticWindowGain
open PEJ5FramedRowAndCache (layerPlan)
open PEJ5FramedOnlineEvaluator (Position)
open private standardBaseline_nonneg from PEJ6StandardOnlineTrajectory

variable {d D : ℕ} {net : Fin D → LayerWeights d}

/-- The reference radius is selected before the word, row and deadline.
Only the embedding and the rational base are used by standardBaseline. -/
def initialRadii (cfg : Recognizer net) (B : ℚ) : Fin D → ℚ :=
  standardBaseline (standardModel cfg []) B

def gridGuard (cfg : Recognizer net) : ℕ :=
  match cfg.encoding with
  | .none =>
    let R : Fin D → ℚ := noPERadius cfg.embedding
    noPEGuard cfg.dmax (modelEvalConstant net cfg.eps R) (modelFactors net cfg.eps R)
  | .geometric B =>
    let R := initialRadii cfg B
    peGuard cfg.dmax (modelEvalConstant net cfg.eps R) (modelFactors net |cfg.eps| R)

def gridCoeff (cfg : Recognizer net) : ℕ := gridGuard cfg + 2

/-- The storage estimate needs no positivity assumption on epsilon.
At a nonnegative radius its absolute value gives an upper bound for
the guard calculation even for inputs outside the decoder contract. -/
private theorem factor_abs (W : LayerWeights d) (eps R : ℚ) (hr : 0 ≤ R) :
    W.factorM eps R ≤ W.factorM |eps| R := by
  have res : 0 ≤ residualGain (matrixBound W.W1) (matrixBound W.W2) :=
    add_nonneg zero_le_one (mul_nonneg (matrixBound_nonneg _) (matrixBound_nonneg _))
  have ratio (x : ℚ) (hx : 0 ≤ x) : x / eps ≤ x / |eps| :=
    (le_abs_self (x / eps)).trans_eq (by rw [abs_div,abs_of_nonneg hx])
  have hg : ∀ i, 0 ≤ ((W.heads i).bounds R).G := by
    intro i
    obtain ⟨_,_,_,q,_,v⟩ := (W.heads i).bounds_nonneg R hr
    unfold HeadBounds.G
    positivity
  unfold LayerWeights.factorM upperM twoNormGain
  exact add_le_add (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (ratio _ res) (matrixBound_nonneg _))
      (add_nonneg (Finset.sum_nonneg (fun i _ => hg i)) (Nat.cast_nonneg _))))
    (mul_le_mul_of_nonneg_right (max_le_max le_rfl (ratio _ zero_le_one)) res)

private theorem radius_majorant (cfg : Recognizer net) (B : ℚ) (hB : 1 < B)
    (i J : ℕ) (hi : i < J) :
    let R := initialRadii cfg B
    let S := windowRadius R (i + 1)
    layerMax (modelFactors net cfg.eps S) ≤
      layerMax (modelFactors net |cfg.eps| R) * ((J+1 : ℕ) : ℚ)^2 := by
  intro R S
  have hR : ∀ j, 0 ≤ R j := standardBaseline_nonneg (standardModel cfg []) B hB
  have ht : (1 : ℚ) ≤ ((J+1 : ℕ) : ℚ) := by exact_mod_cast Nat.succ_pos J
  apply layerMax_le
  · refine mul_nonneg ?_ (sq_nonneg _)
    unfold layerMax
    exact Finset.le_max' _ _ (Finset.mem_insert_self _ _)
  intro j
  have hs : 0 ≤ S j := by
    unfold S windowRadius
    split
    · exact mul_nonneg (hR j) (Nat.cast_nonneg _)
    · exact hR j
  have le : S j ≤ R j * ((J+1 : ℕ) : ℚ) := by
    unfold S windowRadius
    split
    · exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.succ_le_succ hi) (hR j)
    · exact le_mul_of_one_le_right (hR j) ht
  exact (factor_abs (net j) cfg.eps _ hs).trans
    ((PEFixedBudgets.factorM_scale (net j) |cfg.eps| (S j) (R j) _ (abs_nonneg _) le hs (hR j) ht).trans
      (mul_le_mul_of_nonneg_right (layer_le_max _ j) (sq_nonneg _)))

private theorem geometric_guard (cfg : Recognizer net) (B : ℚ) (hB : 1 < B)
    (i J : ℕ) (hi : i < J) :
    let R := initialRadii cfg B
    let S := windowRadius R (i+1)
    peGuard cfg.dmax (modelEvalConstant net cfg.eps S) (modelFactors net cfg.eps S) ≤
      peGuard cfg.dmax (modelEvalConstant net cfg.eps R) (modelFactors net |cfg.eps| R) +
        2 * Nat.clog 2 (J+1) := by
  intro R S
  let C := modelEvalConstant net cfg.eps R
  let M := modelFactors net |cfg.eps| R
  have same : modelEvalConstant net cfg.eps S = C := by
    apply modelEvalConstant_eq_of_after_first
    intro j hj
    simp only [S,windowRadius,if_neg (Nat.ne_of_gt hj)]
  rw [same]
  have hC : 0 ≤ C := zero_le_one.trans (modelEvalConstant_ge_one _ _ _)
  have localBound : 4 * cfg.dmax * C * layerMax M ≤ (2 : ℚ)^peGuard cfg.dmax C M :=
    (peGuard_le_iff _ _ _ _).mp le_rfl
  apply peGuard_le_of_poly_envelope
  calc
    _ ≤ 4 * cfg.dmax * C * (layerMax M * ((J+1 : ℕ) : ℚ)^2) :=
      mul_le_mul_of_nonneg_left (radius_majorant cfg B hB i J hi) (by positivity)
    _ ≤ _ := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right localBound (sq_nonneg _)

/-- The actual first component of the per-head plan includes the
shared guard. On a window of length J only the guard is charged an
extra two logarithms. Both bounds use the current row's own precision. -/
theorem layerPlan_storage_guard (cfg : Recognizer net) (valid : cfg.Valid)
    (w : List Bool) (i J : ℕ) (hi : i < J) (j : Fin D) :
    let g := (layerPlan net (radii cfg w i) j cfg.eps (position cfg w).pe cfg.a 1
      (lengthArg cfg.encoding w) cfg.dmax i).1
    let q := Schedule145.precision cfg.encoding w cfg.a (i+1)
    q ≤ g ∧ g ≤ q + gridGuard cfg + 2 * Nat.clog 2 (J+1) := by
  simp only [layerPlan,I10.headWritePlan,base_precision]
  cases h : cfg.encoding with
  | none =>
    simp only [position,radii,gridGuard,h,Position.pe,Bool.false_eq_true,if_false,noPEStorageBits]
    omega
  | geometric B =>
    have hB : 1 < B := by simpa only [Recognizer.Valid,h] using valid
    have bound := geometric_guard cfg B hB i J hi
    simp only [position,radii,gridGuard,h,Position.pe,if_true,peStorageBits]
    have eq : standardRadius (standardModel cfg w) B i =
        windowRadius (initialRadii cfg B) (i+1) := rfl
    rw [eq]
    exact ⟨Nat.le_add_right _ _,by rw [Nat.add_assoc]; exact Nat.add_le_add_left bound _⟩

/-- A coefficient fixed before the input and the deadline bounds the
storage bits of each row, in either positional mode. -/
theorem layerPlan_storage_le (cfg : Recognizer net) (valid : cfg.Valid)
    (w : List Bool) (H i : ℕ) (hi : i < windowLength w H) (j : Fin D) :
    (layerPlan net (radii cfg w i) j cfg.eps (position cfg w).pe cfg.a 1
      (lengthArg cfg.encoding w) cfg.dmax i).1 ≤
      gridCoeff cfg * bits (windowLength w H) (peak cfg.encoding w cfg.a H) := by
  let J := windowLength w H
  let Q := peak cfg.encoding w cfg.a H
  have hq : Schedule145.precision cfg.encoding w cfg.a (i+1) ≤ Q :=
    Nat.mul_le_mul_left _ (Nat.add_le_add_left hi _)
  have hg : gridGuard cfg ≤ gridGuard cfg * bits J Q :=
    Nat.le_mul_of_pos_right _ (by unfold bits; omega)
  refine (layerPlan_storage_guard cfg valid w i J hi j).2.trans ?_
  change _ ≤ (gridGuard cfg + 2) * bits J Q
  rw [Nat.add_mul]
  unfold bits at hg ⊢
  omega

/-- The equivalent call with the recognizer's exponent parameter.
The lower bound is useful when the storage grid itself is used
to pay for the current absolute index. -/
theorem layerPlan_storage_bounds (cfg : Recognizer net) (valid : cfg.Valid)
    (hk : cfg.k0 = 1) (ha : 1 ≤ cfg.a)
    (w : List Bool) (H i : ℕ) (hi : i < windowLength w H) (j : Fin D) :
    let g := (layerPlan net (radii cfg w i) j cfg.eps (position cfg w).pe cfg.a cfg.k0
      (lengthArg cfg.encoding w) cfg.dmax i).1
    i+1 ≤ g ∧ g ≤ gridCoeff cfg * bits (windowLength w H) (peak cfg.encoding w cfg.a H) := by
  rw [hk]
  refine ⟨?_,layerPlan_storage_le cfg valid w H i hi j⟩
  exact (Nat.le_add_left (i+1) (Schedule145.base cfg.encoding w)).trans
    ((Nat.le_mul_of_pos_left _ ha).trans (layerPlan_storage_guard cfg valid w i _ hi j).1)

/-- Nonnegativity uses the positional base and embedding bounds alone. -/
theorem radii_nonneg (cfg : Recognizer net) (valid : cfg.Valid) (w : List Bool) (i : ℕ) :
    ∀ l, 0 ≤ radii cfg w i l := by
  intro l
  cases h : cfg.encoding with
  | none =>
    simp only [radii,h]
    exact (by positivity : (0 : ℚ) ≤ (d : ℚ) + 1).trans
      (normalizedRadius_le_noPERadius cfg.embedding l)
  | geometric B =>
    have hB : 1 < B := by simpa only [Recognizer.Valid,h] using valid
    have base := standardBaseline_nonneg (standardModel cfg w) B hB l
    simp only [radii,h,standardRadius,windowRadius]
    split
    · exact mul_nonneg base (Nat.cast_nonneg _)
    · exact base











end CoconutDecember.PEJ5BirthCacheWidth

namespace CoconutDecember.PEJ5BirthCacheWidth

open I4 I10 J5
open PEJ3ScoreTape PEJ5FramedRowAndCache
open PEJ5WindowMachineTime.LayerOutputResidual (Fits)

private theorem dyadicDen_le (s : ℕ) (x : ℚ) :
    (J1.roundDown s x).den ≤ 2^s := by
  have e : J1.roundDown s x = Rat.divInt ⌊(2 : ℚ)^s * x⌋ (↑(2^s : ℕ)) := by
    rw [J1.roundDown, Rat.divInt_eq_div]
    push_cast
    rfl
  rw [e]
  exact Nat.le_of_dvd (by positivity) (Int.natCast_dvd_natCast.mp (Rat.den_dvd ..))

private theorem rounded_fraction_fits (s storage d : ℕ) (x : ℚ) (hs : s ≤ storage)
    (h : |((J1.roundDown s x : ℚ) : ℝ)| ≤ (normalizedRadius d : ℝ)) :
    Fits (fractionOf (J1.roundDown s x)) (storage + d + 1) := by
  let r := J1.roundDown s x
  have hd : r.den ≤ 2^storage := (dyadicDen_le s x).trans (Nat.pow_le_pow_right (by decide) hs)
  have pos : (0 : ℝ) < r.den := by exact_mod_cast r.den_pos
  have repr : (r.num : ℝ) / r.den = (r : ℝ) := by exact_mod_cast r.num_div_den
  have mag : (r.num.natAbs : ℝ) = |(r.num : ℝ)| := by
    rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
  have hn : r.num.natAbs ≤ (d+1) * r.den := by
    have h' : |(r : ℝ)| ≤ (normalizedRadius d : ℝ) := h
    rw [← repr, abs_div, abs_of_pos pos, ← mag, div_le_iff₀ pos, normalizedRadius] at h'
    exact_mod_cast h'
  have nb : r.num.natAbs ≤ 2^(storage+d) := by
    rw [add_comm, pow_add]
    exact hn.trans (Nat.mul_le_mul Nat.lt_two_pow_self hd)
  change (PEJ3WeightEncode.encode r.num.natAbs).length ≤ _ ∧
    (PEJ3WeightEncode.encode r.den).length ≤ _
  rw [← PEJ3WeightEncode.encode_scans, ← PEJ3WeightEncode.encode_scans]
  exact ⟨PEJ3WeightEncode.encode_scans_le nb,
    PEJ3WeightEncode.encode_scans_le (hd.trans (Nat.pow_le_pow_right (by decide) (by omega)))⟩

theorem layerPlan_grid_le {d L : ℕ} (net : Fin L → LayerWeights d) (R : Fin L → ℚ)
    (j : Fin L) (eps : ℚ) (pe : Bool) (a k0 len dmax n : ℕ) (last : Bool)
    (heps : 0 < eps) (hR : ∀ l, 0 ≤ R l) (hmax : d ≤ dmax) :
    let plan := layerPlan net R j eps pe a k0 len dmax n
    layerGrid last d plan.2 plan.1 ≤ plan.1 := by
  let q := rowPrecision a k0 len (n+1)
  let C := modelEvalConstant net eps R
  let M := modelFactors net eps R
  have hC : 0 < C := zero_lt_one.trans_le (modelEvalConstant_ge_one net eps R)
  have hM : ∀ l, 0 < M l := modelFactors_pos net eps R heps.le hR
  have hMj := hM j
  cases last
  · change vectorBits d (headWritePlan pe q dmax C M j).2 ≤ (headWritePlan pe q dmax C M j).1
    cases pe
    · exact (vectorBits_le_iff d (noPEBudget q C (M j)) _ (by unfold noPEBudget rowUnit; positivity)).2
        (noPEStorageBits_halfBudget q d dmax C M j hmax hC hM)
    · exact (vectorBits_le_iff d (peBudget q C (M j)) _ (by unfold peBudget rowUnit; positivity)).2
        (peStorageBits_halfBudget q d dmax C M j hmax hC hM)
  · exact le_rfl

theorem normalizeWithPlan_fits {d L : ℕ} [NeZero d]
    (net : Fin L → LayerWeights d) (R : Fin L → ℚ) (j : Fin L)
    (eps : ℚ) (pe : Bool) (a k0 len dmax n : ℕ) (last : Bool) (z : Fin d → ℚ)
    (ha : 0 < a) (heps : 0 < eps) (hR : ∀ l, 0 ≤ R l) (hmax : d ≤ dmax) :
    let plan := layerPlan net R j eps pe a k0 len dmax n
    ∀ i, Fits (fractionOf (normalizeWithPlan plan last eps z i)) (plan.1 + d + 1) := by
  let q := rowPrecision a k0 len (n+1)
  let C := modelEvalConstant net eps R
  let M := modelFactors net eps R
  let plan := layerPlan net R j eps pe a k0 len dmax n
  have hq : 1 ≤ q := Nat.mul_pos ha (pow_pos (by omega) _)
  have hC := modelEvalConstant_ge_one net eps R
  have hM : 3 ≤ M j := (net j).factorM_ge_three eps (R j) heps.le (hR j)
  have ht : plan.2 ≤ 1/6 := by
    cases pe
    · exact noPEBudget_le_one_sixth q C (M j) hq hC hM
    · exact peBudget_le_one_sixth q C (M j) hq hC hM
  have hu : (plan.2 : ℝ) ≤ 1 := by exact_mod_cast (ht.trans (by norm_num : (1:ℚ)/6 ≤ 1))
  have err := normalizeWithPlan_error pe a k0 len (n+1) dmax C M j last eps z
    hmax heps (zero_lt_one.trans_le hC) (modelFactors_pos net eps R heps.le hR)
  let y := normalizeWithPlan plan last eps z
  have hy : ‖realVector y‖ ≤ (normalizedRadius d : ℝ) :=
    stored_normalized_norm_le (fun k => (z k : ℝ)) eps (by exact_mod_cast heps) _ (err.trans hu)
  dsimp only
  intro i
  have hi : |(y i : ℝ)| ≤ (normalizedRadius d : ℝ) := by
    rw [← Real.norm_eq_abs]
    exact (PiLp.norm_apply_le (realVector y) i).trans hy
  exact rounded_fraction_fits _ _ d _ (layerPlan_grid_le net R j eps pe a k0 len dmax n last
    heps hR hmax) hi

private theorem afterBind {α β : Type} {a : Option α} {f : α → Option β} {b : β}
    (h : (a >>= f) = some b) : ∃ x, f x = some b := by
  cases a with
  | none => contradiction
  | some x => exact ⟨x, h⟩

theorem runLayer_emitHidden_fits {d L : ℕ} [NeZero d]
    (net : Fin L → LayerWeights d) (R : Fin L → ℚ) (j : Fin L)
    (bias : LayerBiases (net j)) (eps : ℚ) (pe : Bool) (a k0 len dmax n : ℕ)
    (caches : LayerTapes (net j)) (source : Cursor) (out : LayerResult (net j))
    (hrun : runLayer net R j bias eps pe a k0 len dmax n caches source = some out)
    (ha : 0 < a) (heps : 0 < eps) (hR : ∀ l, 0 ≤ R l) (hmax : d ≤ dmax) :
    ∃ y : Fin d → ℚ, out.hidden = emitHidden y ∧
      ∀ i, Fits (fractionOf (y i)) ((layerPlan net R j eps pe a k0 len dmax n).1 + d + 1) := by
  unfold runLayer at hrun
  obtain ⟨hidden, hh⟩ := afterBind hrun
  dsimp only at hh
  split at hh
  · obtain ⟨heads, hh'⟩ := afterBind hh
    cases hh'
    refine ⟨_, rfl, ?_⟩
    exact normalizeWithPlan_fits net R j eps pe a k0 len dmax n _ _ ha heps hR hmax
  · contradiction





end CoconutDecember.PEJ5BirthCacheWidth

namespace CoconutDecember.PEJ5BirthCacheWidth

open I4 I10
open PEJ5WindowMachineTime Schedule145 GeometricClock
open LayerOutputResidual (Fits)
open PEJ5NativeHeadPrepare (born_widths widthFactor prepare_spec record)
open PEJ3CacheBirthWrite (Represents)
open PEJ3CacheValueProjection (CacheRow cacheCells encodeRecord)
open PEJ3ScoreTape (Cursor Cell)
open PEJ3BitSubtract (value)
open PEJ3CacheRoundCodes (RationalWord wordCells)
open PEJ5FramedRowAndCache (CacheAt HiddenAt HeadPrepared prepareHead prepareHead_framed
  HeadResult runHead scaleFromCache_framed scoreFrames layerPlan LayerTapes
  LayerResult runLayer fractionOf fractionOf_positive fractionOf_value emitHidden)

variable {k v n d D : ℕ}

/-- The lengths of the stored words, including padding, with one
cell reserved for the stop after the unary birth field. -/
def RowFits (B : ℕ) (r : CacheRow k v) : Prop :=
  r.birth+1 ≤ B ∧ (∀ a, (r.keys a).2.length ≤ B) ∧
    (∀ a, (r.values a).2.length ≤ B)

def parked (rs : Fin n → CacheRow k v) (tail : List Cell := []) : Cursor :=
  ⟨(cacheCells (List.ofFn rs)).reverse,.endRows::tail⟩

/-- Width alone is independent of the values represented by this tape. -/
def Bounded (k v n B : ℕ) (src : Cursor) : Prop :=
  ∃ rs : Fin n → CacheRow k v, src = parked rs [] ∧ ∀ t, RowFits B (rs t)

theorem prepareHead_cache_width (W : HeadWeights d) (g : ℕ)
    (xs : Fin d → RationalWord) (x : Fin d → ℚ)
    (den : ∀ i, 0 < value (xs i).denominator) (hx : ∀ i, (xs i).getValue = x i)
    (older : Fin n → CacheRow W.qkDim W.valueDim) (tail : List Cell)
    (birth : Fin n → ℕ) (old : Fin n → KV W.qkDim W.valueDim)
    (rep : ∀ t, Represents (older t) (birth t) (old t))
    (A b B : ℕ) (hb : 1 ≤ b) (hg : g ≤ A*b)
    (fit : ∀ i, Fits (xs i) (A*b)) (prev : ∀ t, RowFits B (older t))
    (cap : (widthFactor W A + A + 1)*b ≤ B)
    (p : HeadPrepared W.qkDim W.valueDim)
    (hp : prepareHead W g xs (parked older tail) = some p) :
    let fresh := p.appended.readback.row
    let rows := Fin.snoc (α := fun _ => CacheRow W.qkDim W.valueDim) older fresh
    let born := PEJ3BornWords.writeBirths g birth
    let stored := writeCache g old (projectKV W x)
    p.appended.appended.tape = parked rows (tail.drop (encodeRecord fresh).length) ∧
    (∀ t, Represents (rows t) (born t) (stored t)) ∧
    (∀ t, RowFits B (rows t)) ∧
    (∀ t, (∀ i, ((rows t).keys i).2.length ≤ B) ∧ (rows t).birth+1 ≤ B) ∧
    fresh = record W g xs ∧ p.query = projectQuery W x := by
  obtain ⟨q,hq,hval,tape,hr⟩ := prepareHead_framed W g xs x den hx older birth old rep tail
  obtain rfl : q = p := Option.some.inj (hq.symm.trans hp)
  obtain ⟨r,ok,_,_,freshEq,_⟩ := prepare_spec W g xs x den hx (parked older tail)
    old birth ⟨older,tail,rfl,rep⟩
  obtain rfl : r = q := Option.some.inj (ok.symm.trans hq)
  intro fresh rows born stored
  have rowEq : fresh = record W g xs := freshEq
  have hf : RowFits B fresh := by
    rw [rowEq]
    obtain ⟨e,hk,hv,_⟩ := born_widths W xs den A b g hb hg fit
    refine ⟨?_,fun i => (hk i).trans cap,fun i => (hv i).trans cap⟩
    rw [Nat.add_mul,Nat.one_mul,Nat.add_mul] at cap
    omega
  have good (t : Fin (n+1)) : RowFits B (rows t) := by
    refine Fin.lastCases ?_ (fun i => ?_) t
    · simpa only [rows,Fin.snoc_last] using hf
    · simpa only [rows,Fin.snoc_castSucc] using prev i
  refine ⟨?_,hr,good,fun t => ⟨(good t).2.1,(good t).1⟩,rowEq,hval⟩
  have eq : List.ofFn rows = List.ofFn older ++ [fresh] := by
    rw [List.ofFn_succ_last]; simp [rows]
  rw [parked,eq]
  exact tape

open private completeAtEnd from PEJ5FramedRowAndCache

/-- The second pass leaves the very same cache that was parked just
before the scale scan, including any unused part of its suffix. -/
theorem cache_after_head (W : HeadWeights d) (g : ℕ) (τ V : ℚ)
    (xs : Fin d → RationalWord) (src : Cursor) (o : HeadResult W.qkDim W.valueDim)
    (run : runHead W g n τ V xs src = some o)
    (p : HeadPrepared W.qkDim W.valueDim) (hp : prepareHead W g xs src = some p)
    (rows : Fin (n+1) → CacheRow W.qkDim W.valueDim)
    (birth : Fin (n+1) → ℕ) (stored : Fin (n+1) → KV W.qkDim W.valueDim)
    (tail : List Cell) (e : p.appended.appended.tape = parked rows tail)
    (rep : ∀ t, Represents (rows t) (birth t) (stored t)) :
    o.cache = p.appended.appended.tape := by
  let scale := J3.headScale W.qkDim (J3.scoreTolerance τ V) (J3.dotBound p.query stored)
  have hs := scaleFromCache_framed τ V p.query rows birth stored rep tail
  obtain ⟨result,done,same,_⟩ := completeAtEnd τ V p.query scale stored birth rows rep tail
  dsimp only [scale] at hs done
  rw [e,parked]
  simp only [runHead,hp,bind,Option.bind,e,parked,hs,done] at run
  cases Option.some.inj run
  exact same

end CoconutDecember.PEJ5BirthCacheWidth

namespace CoconutDecember.PEJ5BirthCacheWidth

open I4 I10
open PEJ5WindowMachineTime Schedule145 GeometricClock
open LayerOutputResidual (Fits)
open PEJ5NativeHeadPrepare (born_widths widthFactor prepare_spec record)
open PEJ3CacheBirthWrite (Represents)
open PEJ3CacheValueProjection (CacheRow cacheCells encodeRecord)
open PEJ3ScoreTape (Cursor Cell)
open PEJ3BitSubtract (value)
open PEJ3CacheRoundCodes (RationalWord wordCells)
open PEJ5FramedRowAndCache (CacheAt HiddenAt HeadPrepared prepareHead prepareHead_framed
  HeadResult runHead scaleFromCache_framed scoreFrames layerPlan LayerTapes
  LayerResult runLayer fractionOf fractionOf_positive fractionOf_value emitHidden)

variable {k v n d D : ℕ}

open PEJ5FramedOnlineEvaluator (PositionResult Prepared Input shiftInput shiftInput_counts prepareInput)
open PEJ5FramedRowAndCache (emit_framed)
open private shiftCoordinate shiftCoordinate_spec from PEJ5FramedOnlineEvaluator
open private LayerOutputResidual.fitsMono from PEJ5WindowMachineTime

/-- Literal input of a successful layer read. No coprimality assumption
is made about its numerator and denominator. -/
def InputFrame (d B : ℕ) (s : Cursor) : Prop :=
  ∃ xs : Fin d → RationalWord, s = ⟨[], wordCells xs ++ [Cell.endRows]⟩ ∧
    (∀ i, 0 < value (xs i).denominator) ∧ (∀ i, Fits (xs i) B)

private theorem widenFrame {s : Cursor} {u v : ℕ} (h : InputFrame d u s) (le : u ≤ v) :
    InputFrame d v s := by
  obtain ⟨xs,eq,pos,w⟩ := h
  exact ⟨xs,eq,pos,fun i => LayerOutputResidual.fitsMono (w i) le⟩

private theorem emitted (x : Fin d → ℚ) (b : ℕ) (hw : ∀ i, Fits (fractionOf (x i)) b) :
    InputFrame d b (emitHidden x).input :=
  ⟨fun i => fractionOf (x i),by rw [emitHidden,emit_framed],fun _ => fractionOf_positive _,hw⟩

variable {net : Fin D → LayerWeights d}

def windowBits (cfg : Recognizer net) (w : List Bool) (H : ℕ) :=
  bits (windowLength w H) (peak cfg.encoding w cfg.a H)

theorem windowBits_pos (cfg : Recognizer net) (w : List Bool) (H : ℕ) :
    1 ≤ windowBits cfg w H := by unfold windowBits bits; omega

def embedCoeff (cfg : Recognizer net) :=
  Finset.univ.sup fun t => Finset.univ.sup fun i => PEJ5NativeHeadPrepare.constWidth (cfg.embedding t i)

def sourceCoeff (cfg : Recognizer net) :=
  gridCoeff cfg + (d+1) + embedCoeff cfg + PEJ11ReducedOffsetWidth.coefficient cfg + 1

def inputCoeff (cfg : Recognizer net) := 12*(sourceCoeff cfg+1)

private theorem source_le (cfg : Recognizer net) (w : List Bool) (H : ℕ) :
    let B := windowBits cfg w H
    let M := sourceCoeff cfg * B
    gridCoeff cfg * B + d + 1 ≤ M ∧ embedCoeff cfg ≤ M ∧
      PEJ11ReducedOffsetWidth.coefficient cfg * B ≤ M ∧ 1 ≤ M ∧
      LayerOutputResidual.maxWidth M 1 ≤ inputCoeff cfg * B := by
  intro B M
  have b : 1 ≤ B := windowBits_pos cfg w H
  have h := Nat.le_mul_of_pos_right (d+1) b
  have e := Nat.le_mul_of_pos_right (embedCoeff cfg) b
  have l : M = gridCoeff cfg * B + (d+1)*B + embedCoeff cfg * B +
      PEJ11ReducedOffsetWidth.coefficient cfg * B + B := by
    simp only [M,sourceCoeff,Nat.add_mul,Nat.one_mul]
  have t : inputCoeff cfg * B = 12*(M+B) := by unfold M inputCoeff; ring
  rw [t,LayerOutputResidual.maxWidth,pow_one]
  omega

private theorem source_embedding (cfg : Recognizer net) (w : List Bool) (H : ℕ) (t : Fin 4) :
    InputFrame d (sourceCoeff cfg * windowBits cfg w H) (emitHidden (cfg.embedding t)).input := by
  apply emitted
  intro i
  have e : PEJ5NativeHeadPrepare.constWidth (cfg.embedding t i) ≤ embedCoeff cfg := by
    unfold embedCoeff
    exact (Finset.le_sup (f := fun j => PEJ5NativeHeadPrepare.constWidth (cfg.embedding t j))
      (Finset.mem_univ i)).trans (Finset.le_sup (f := fun t => Finset.univ.sup fun j =>
        PEJ5NativeHeadPrepare.constWidth (cfg.embedding t j)) (Finset.mem_univ t))
  exact max_le_iff.mp (e.trans (source_le cfg w H).2.1)

private theorem input_shifted (cfg : Recognizer net) (valid : cfg.Valid) (w : List Bool)
    (H i : ℕ) (hi : i < windowLength w H) (r : PositionResult)
    (ev : (position cfg w).evaluate cfg.a 1 (lengthArg cfg.encoding w) i = some r)
    (s : Cursor) (frame : InputFrame d (sourceCoeff cfg * windowBits cfg w H) s)
    (out : Prepared) (run : shiftInput d s r.offset = some out) :
    InputFrame d (inputCoeff cfg * windowBits cfg w H) out.tape.input := by
  obtain ⟨xs,rfl,den,fit⟩ := frame
  obtain ⟨p,ok,eq,_⟩ := shiftInput_counts xs r.offset [] [] den
  obtain rfl : p = out := Option.some.inj (ok.symm.trans run)
  rw [eq]
  let M := sourceCoeff cfg * windowBits cfg w H
  obtain ⟨_,_,coef,h1,bound⟩ := source_le cfg w H
  have off : Fits (fractionOf r.offset) M :=
    LayerOutputResidual.fitsMono (PEJ11ReducedOffsetWidth.live cfg valid w H i hi r ev) coef
  have one : Fits (fractionOf 1) M :=
    LayerOutputResidual.fitsMono (show Fits (fractionOf 1) 1 by unfold Fits; decide) h1
  refine ⟨fun j => (shiftCoordinate (xs j) (fractionOf r.offset)).word, rfl, ?_, ?_⟩
  · exact fun j => (shiftCoordinate_spec _ _ (den j) (fractionOf_positive _)).1
  · exact fun j => LayerOutputResidual.fitsMono
      (LayerOutputResidual.affine_scan_bound (n := 1) (fun _ => fractionOf 1)
        (fun _ => xs j) (fractionOf r.offset) M (fun _ => one) (fun _ => fit j) off).1 bound

/-- Every nonempty layer prefix has already emitted and rounded its
last hidden vector. This also bounds the previous row on a feedback call. -/
theorem layer_source_width (cfg : Recognizer net) (valid : cfg.Valid)
    (ha : 1 ≤ cfg.a) (heps : 0 < cfg.eps) (hd : d ≤ cfg.dmax)
    (w : List Bool) (H i : ℕ) (hi : i < windowLength w H)
    (caches : PEJ5FramedRowAndCache.RowTapes net) (s : Cursor)
    (t : ℕ) (ht : t ≤ D) (out : PEJ5FramedRowAndCache.Prefix net t ht)
    (run : PEJ5FramedRowAndCache.runPrefix net (radii cfg w i) cfg.bias cfg.eps
      (position cfg w).pe cfg.a 1 (lengthArg cfg.encoding w) cfg.dmax i caches s t ht = some out)
    (pos : 0 < t) : InputFrame d (sourceCoeff cfg * windowBits cfg w H) out.hidden := by
  let : NeZero d := ⟨Nat.ne_of_gt (Nat.zero_lt_of_lt cfg.coordinate.isLt)⟩
  cases t with
  | zero => omega
  | succ t =>
    rw [PEJ5FramedRowAndCache.runPrefix] at run
    obtain ⟨prev,_,run⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨next,hl,run⟩ := Option.bind_eq_some_iff.mp run
    cases Option.some.inj run
    let j := (Fin.last t).castLE ht
    obtain ⟨y,eq,fit⟩ := runLayer_emitHidden_fits net (radii cfg w i) j (cfg.bias j)
      cfg.eps (position cfg w).pe cfg.a 1 (lengthArg cfg.encoding w) cfg.dmax i (caches j)
      prev.hidden next hl ha heps (radii_nonneg cfg valid w i) hd
    change InputFrame d _ next.hidden.input
    rw [eq]
    refine widenFrame (emitted y _ fit) ?_
    exact (Nat.add_le_add_right (Nat.add_le_add_right
      (layerPlan_storage_le cfg valid w H i hi j) d) 1).trans (source_le cfg w H).1

theorem prepared_input_width (cfg : Recognizer net) (valid : cfg.Valid)
    (ha : 1 ≤ cfg.a) (heps : 0 < cfg.eps) (hd : d ≤ cfg.dmax)
    (w : List Bool) (H i : ℕ) (hi : i < windowLength w H)
    (depth : 0 < D) (state : PEJ5FramedOnlineEvaluator.State net i)
    (live : framed cfg w i = some state)
    (r : PositionResult)
    (ev : (position cfg w).evaluate cfg.a 1 (lengthArg cfg.encoding w) i = some r)
    (p : Prepared) (input : Input (Fin 4))
    (hp : prepareInput cfg.embedding input r.offset state.hidden = some p) :
    InputFrame d (inputCoeff cfg * windowBits cfg w H) p.tape.input := by
  cases input with
  | raw t =>
    simp only [prepareInput] at hp
    obtain ⟨q,hq,rfl⟩ := Option.map_eq_some_iff.mp hp
    exact input_shifted cfg valid w H i hi r ev _ (source_embedding cfg w H t) q hq
  | feedback =>
    obtain ⟨s,hs,run⟩ := Option.bind_eq_some_iff.mp hp
    apply input_shifted cfg valid w H i hi r ev s _ p run
    cases i with
    | zero =>
      change some (PEJ5FramedOnlineEvaluator.empty net) = some state at live
      cases Option.some.inj live
      cases hs
    | succ i =>
      change (framed cfg w i).bind _ = some state at live
      obtain ⟨old,_,st⟩ := Option.bind_eq_some_iff.mp live
      obtain ⟨_,q,row,_,_,rowRun,hid,_⟩ := PEJ5FramedOnlineEvaluator.step_uses_actual net
        (radii cfg w) cfg.bias cfg.eps (position cfg w) cfg.a 1 (lengthArg cfg.encoding w)
        cfg.dmax cfg.embedding old (events w i) st
      rw [hid] at hs
      cases Option.some.inj hs
      exact layer_source_width cfg valid ha heps hd w H i (by omega) old.caches q.tape.input
        D le_rfl row rowRun depth

end CoconutDecember.PEJ5BirthCacheWidth

namespace CoconutDecember.PEJ5BirthCacheWidth

open I4 I10
open PEJ5WindowMachineTime Schedule145 GeometricClock
open LayerOutputResidual (Fits)
open PEJ5NativeHeadPrepare (born_widths widthFactor prepare_spec record)
open PEJ3CacheBirthWrite (Represents)
open PEJ3CacheValueProjection (CacheRow cacheCells encodeRecord)
open PEJ3ScoreTape (Cursor Cell)
open PEJ3BitSubtract (value)
open PEJ3CacheRoundCodes (RationalWord wordCells)
open PEJ5FramedRowAndCache (CacheAt HiddenAt HeadPrepared prepareHead prepareHead_framed
  HeadResult runHead scaleFromCache_framed scoreFrames layerPlan LayerTapes
  LayerResult runLayer fractionOf fractionOf_positive fractionOf_value emitHidden)

variable {k v n d D : ℕ}

open private collect from PEJ5FramedRowAndCache
open private LayerOutputResidual.fromCollect from PEJ5WindowMachineTime

variable {net : Fin D → LayerWeights d}

/-- The coefficient includes every head before choosing a word, number
of feedback rows, or even a particular layer. Empty suprema are allowed. -/
def cacheCoeff (cfg : Recognizer net) :=
  let A := inputCoeff cfg
  (Finset.univ.sup fun j => Finset.univ.sup fun h => widthFactor ((net j).heads h) A) + A + 1

theorem head_cap (cfg : Recognizer net) (j : Fin D) (h : Fin (net j).headCount) :
    widthFactor ((net j).heads h) (inputCoeff cfg) + inputCoeff cfg + 1 ≤ cacheCoeff cfg := by
  have h₁ := Finset.le_sup (f := fun h => widthFactor ((net j).heads h) (inputCoeff cfg))
    (Finset.mem_univ h)
  have h₂ := Finset.le_sup (f := fun j => Finset.univ.sup fun h =>
    widthFactor ((net j).heads h) (inputCoeff cfg)) (Finset.mem_univ j)
  exact Nat.add_le_add_right (Nat.add_le_add_right (h₁.trans h₂) _) _

/-- Match the literal records to the reference witnesses using equality
of the encodings, not equality of their decoded rational values. -/
theorem bounded_records {src : Cursor} {stored : Fin n → KV k v} {birth : Fin n → ℕ}
    {B : ℕ} (physical : Bounded k v n B src) (spec : CacheAt src stored birth) :
    ∃ rs : Fin n → CacheRow k v, src = parked rs [] ∧
      ∀ t, Represents (rs t) (birth t) (stored t) ∧ RowFits B (rs t) := by
  obtain ⟨rs,e,le⟩ := physical
  obtain ⟨ys,tail,eq,rep⟩ := spec
  have same := congrArg Cursor.left (e.symm.trans eq)
  have cells : cacheCells (List.ofFn rs) = cacheCells (List.ofFn ys) :=
    List.reverse_injective same
  obtain rfl := rows_of_cells_eq cells
  exact ⟨rs,e,fun t => ⟨rep t,le t⟩⟩

theorem layer_job (net : Fin D → LayerWeights d) (R : Fin D → ℚ)
    (j : Fin D) (bias : LayerBiases (net j)) (eps : ℚ) (pe : Bool)
    (a k0 len dmax n : ℕ) (caches : LayerTapes (net j))
    (xs : Fin d → RationalWord) (hp : ∀ i, 0 < value (xs i).denominator)
    (out : LayerResult (net j))
    (ok : runLayer net R j bias eps pe a k0 len dmax n caches
      ⟨[], wordCells xs ++ [Cell.endRows]⟩ = some out) (h : Fin (net j).headCount) :
    let W := (net j).heads h
    let plan := layerPlan net R j eps pe a k0 len dmax n
    runHead W plan.1 n plan.2 (W.bounds (R j)).V xs (caches h) = some (out.heads h) := by
  let plan := layerPlan net R j eps pe a k0 len dmax n
  let jobs (i : Fin (net j).headCount) :=
    runHead ((net j).heads i) plan.1 n plan.2 (((net j).heads i).bounds (R j)).V xs (caches i)
  unfold runLayer at ok
  rw [PEJ3AffineToBirthCache.readHidden_framed xs hp [] [Cell.endRows]] at ok
  simp only [bind, Option.bind_some] at ok
  change (collect jobs).bind _ = some out at ok
  obtain ⟨heads,hjobs,answer⟩ := Option.bind_eq_some_iff.mp ok
  have getHead : out.heads = heads := by rw [← Option.some.inj answer]
  rw [getHead]
  exact LayerOutputResidual.fromCollect jobs heads hjobs h

def planAt (cfg : Recognizer net) (w : List Bool) (i : ℕ) (j : Fin D) :=
  layerPlan net (radii cfg w i) j cfg.eps (position cfg w).pe cfg.a 1
    (lengthArg cfg.encoding w) cfg.dmax i

/-- Recover the exact head invocation from the prefix extension, including
the actual stored words at this layer and the scheduler's actual grid. -/
theorem live_head_call (cfg : Recognizer net) (valid : cfg.Valid)
    (ha : 1 ≤ cfg.a) (heps : 0 < cfg.eps) (hd : d ≤ cfg.dmax)
    (w : List Bool) (H i : ℕ) (hi : i < windowLength w H)
    (prev : PEJ5FramedOnlineEvaluator.State net i)
    (next : PEJ5FramedOnlineEvaluator.State net (i+1))
    (hp : framed cfg w i = some prev) (hn : framed cfg w (i+1) = some next)
    (j : Fin D) (h : Fin (net j).headCount) :
    let W := (net j).heads h
    let plan := planAt cfg w i j
    let M := inputCoeff cfg * windowBits cfg w H
    ∃ (xs : Fin d → RationalWord) (head : HeadResult W.qkDim W.valueDim),
      (∀ r, 0 < value (xs r).denominator) ∧ (∀ r, Fits (xs r) M) ∧ plan.1 ≤ M ∧
      runHead W plan.1 i plan.2 (W.bounds (radii cfg w i j)).V xs
        (prev.caches j h) = some head ∧ next.caches j h = head.cache := by
  intro W plan M
  change (framed cfg w i).bind _ = some next at hn
  rw [hp,Option.bind_some] at hn
  obtain ⟨r,p,row,ev,input,full,_,result,_⟩ :=
    PEJ5FramedOnlineEvaluator.step_uses_actual net (radii cfg w) cfg.bias cfg.eps
      (position cfg w) cfg.a 1 (lengthArg cfg.encoding w) cfg.dmax cfg.embedding prev (events w i) hn
  let s := p.tape.input
  obtain ⟨before,o,hpre,layer,kept⟩ := PEJ5FramedRowAndCache.runPrefix_cache_actual
    net (radii cfg w i) cfg.bias cfg.eps (position cfg w).pe cfg.a 1
    (lengthArg cfg.encoding w) cfg.dmax i prev.caches s D le_rfl j full
  have atLayer : InputFrame d M before.hidden := by
    by_cases pos : 0 < j.val
    · have lower := layer_source_width cfg valid ha heps hd w H i hi prev.caches
        s j.val j.isLt.le before hpre pos
      refine widenFrame lower (Nat.mul_le_mul_right _ ?_)
      unfold inputCoeff
      omega
    · have zero : j.val = 0 := by omega
      have eq : before.hidden = s := by
        have first : ∀ (t : ℕ) (ht : t ≤ D) (b : PEJ5FramedRowAndCache.Prefix net t ht),
            t = 0 → PEJ5FramedRowAndCache.runPrefix net (radii cfg w i) cfg.bias cfg.eps
              (position cfg w).pe cfg.a 1 (lengthArg cfg.encoding w) cfg.dmax i prev.caches s t ht =
              some b → b.hidden = s := by
          rintro _ _ _ rfl e
          rw [PEJ5FramedRowAndCache.runPrefix] at e
          cases Option.some.inj e
          rfl
        exact first _ _ before zero hpre
      rw [eq]
      exact prepared_input_width cfg valid ha heps hd w H i hi
        (Nat.zero_lt_of_lt j.isLt) prev hp r ev p (events w i) input
  obtain ⟨xs,eq,den,fit⟩ := atLayer
  rw [eq] at layer
  have job := layer_job net (radii cfg w i) j (cfg.bias j) cfg.eps (position cfg w).pe
    cfg.a 1 (lengthArg cfg.encoding w) cfg.dmax i (prev.caches j) xs den o layer h
  refine ⟨xs,o.heads h,den,fit,?_,job,?_⟩
  · refine (layerPlan_storage_le cfg valid w H i hi j).trans (Nat.mul_le_mul_right _ ?_)
    unfold inputCoeff sourceCoeff
    omega
  · rw [result]
    exact congrFun kept h

end CoconutDecember.PEJ5BirthCacheWidth

namespace CoconutDecember.PEJ5BirthCacheWidth

open I4 I10
open PEJ5WindowMachineTime Schedule145 GeometricClock
open LayerOutputResidual (Fits)
open PEJ5NativeHeadPrepare (born_widths widthFactor prepare_spec record)
open PEJ3CacheBirthWrite (Represents)
open PEJ3CacheValueProjection (CacheRow cacheCells encodeRecord)
open PEJ3ScoreTape (Cursor Cell)
open PEJ3BitSubtract (value)
open PEJ3CacheRoundCodes (RationalWord wordCells)
open PEJ5FramedRowAndCache (CacheAt HiddenAt HeadPrepared prepareHead prepareHead_framed
  HeadResult runHead scaleFromCache_framed scoreFrames layerPlan LayerTapes
  LayerResult runLayer fractionOf fractionOf_positive fractionOf_value emitHidden)

variable {k v n d D : ℕ}

variable {net : Fin D → LayerWeights d}

/-- The physical invariant for a fixed window. The grid and stored
words are taken from each actual birth, never from the end of the window. -/
def History (cfg : Recognizer net) (w : List Bool) (H : ℕ)
    {i : ℕ} (prev : PEJ5FramedOnlineEvaluator.State net i) : Prop :=
  ∀ j h, let W := (net j).heads h
    Bounded W.qkDim W.valueDim i (cacheCoeff cfg * windowBits cfg w H) (prev.caches j h)

theorem start_width (cfg : Recognizer net) (w : List Bool) (H : ℕ) :
    History cfg w H (start (net := net)).live := by
  intro j h
  refine ⟨fun i => Fin.elim0 i,?_,fun t => Fin.elim0 t⟩
  rw [FixedWindow.start_cache_cursor]
  simp [parked,cacheCells]

/-- No scan of old rows changes their encodings. The empty suffix
persists because append drops cells from it, and both reads park back
at precisely the same end cursor. -/
theorem history_step (cfg : Recognizer net) (valid : cfg.Valid)
    (ha : 1 ≤ cfg.a) (heps : 0 < cfg.eps) (hd : d ≤ cfg.dmax)
    (w : List Bool) (H i : ℕ) (hi : i < windowLength w H)
    (prev : PEJ5FramedOnlineEvaluator.State net i)
    (next : PEJ5FramedOnlineEvaluator.State net (i+1))
    (hp : framed cfg w i = some prev) (hn : framed cfg w (i+1) = some next)
    (ref : PEJ5KVOnline.State net i) (old : PEJ5FramedOnlineEvaluator.StateAt prev ref)
    (hist : History cfg w H prev) :
    History cfg w H next := by
  intro j h
  let W := (net j).heads h
  let plan := planAt cfg w i j
  let V := (W.bounds (radii cfg w i j)).V
  obtain ⟨xs,o,den,fit,g,run,post⟩ :=
    live_head_call cfg valid ha heps hd w H i hi prev next hp hn j h
  obtain ⟨rows,eq,rs⟩ := bounded_records (hist j h) (old.2 j h)
  obtain ⟨p,_,_,_,ok,_⟩ := runHead_measured_entry W plan.1 i plan.2 V xs
    (prev.caches j h) ⟨[],[]⟩ run
  have call := ok
  rw [eq] at call
  let b := windowBits cfg w H
  let A := inputCoeff cfg
  let B := cacheCoeff cfg * b
  obtain ⟨dst,rep,wide,_⟩ := prepareHead_cache_width W plan.1 xs (fun l => (xs l).getValue)
    den (fun _ => rfl) rows [] (ref.birth j h) (ref.cache j h) (fun t => (rs t).1)
    A b B (windowBits_pos cfg w H) g fit (fun t => (rs t).2)
    (Nat.mul_le_mul_right _ (head_cap cfg j h)) p call
  rw [List.drop_nil] at dst
  let extended := Fin.snoc (α := fun _ => CacheRow W.qkDim W.valueDim)
    rows p.appended.readback.row
  have endEq := cache_after_head W plan.1 plan.2 V xs (prev.caches j h) o run p ok
    extended _ _ [] dst rep
  exact ⟨extended,post.trans (endEq.trans dst),wide⟩

theorem prefix_history (cfg : Recognizer net) (valid : cfg.Valid)
    (ha : 1 ≤ cfg.a) (heps : 0 < cfg.eps) (hd : d ≤ cfg.dmax)
    (w : List Bool) (H i : ℕ) (hi : i ≤ windowLength w H)
    (x : Prefix net i) (run : prefixRun cfg w i = some x) :
    History cfg w H x.live := by
  induction i with
  | zero =>
    rw [prefixRun] at run
    cases Option.some.inj run
    exact start_width cfg w H
  | succ i ih =>
    obtain ⟨prev,ref,hp,fr,_,atPrev,_⟩ := prefix_spec cfg w valid i
    obtain ⟨next,_,hn,fr',_⟩ := prefix_spec cfg w valid (i+1)
    obtain rfl : next = x := Option.some.inj (hn.symm.trans run)
    exact history_step cfg valid ha heps hd w H i hi prev.live next.live fr fr' ref atPrev
      (ih (Nat.le_of_succ_le hi) prev hp)

/-- A single model constant bounds every head at every prefix, including
the empty prefix, the EOS row, and the last admissible feedback step.
The exponent in the evaluator is literally one on lengthArg in both
modes. The parameter hk connects this choice to the caller. -/
theorem prefix_cache_width (cfg : Recognizer net) (valid : cfg.Valid)
    (_hk : cfg.k0 = 1) (ha : 1 ≤ cfg.a) (heps : 0 < cfg.eps) (hd : d ≤ cfg.dmax) :
    ∃ C : ℕ, ∀ (w : List Bool) (H i : ℕ), i ≤ windowLength w H →
      ∀ (x : Prefix net i) (ref : PEJ5KVOnline.State net i),
      prefixRun cfg w i = some x → Schedule145.reference cfg w i = some ref →
      ∀ (j : Fin D) (h : Fin (net j).headCount),
        let W := (net j).heads h
        let B := C * bits (windowLength w H) (peak cfg.encoding w cfg.a H)
        ∃ rows : Fin i → CacheRow W.qkDim W.valueDim,
          x.live.caches j h = ⟨(cacheCells (List.ofFn rows)).reverse,[Cell.endRows]⟩ ∧
          ∀ t, Represents (rows t) (ref.birth j h t) (ref.cache j h t) ∧
            (rows t).birth+1 ≤ B ∧ (∀ k, ((rows t).keys k).2.length ≤ B) ∧
              (∀ v, ((rows t).values v).2.length ≤ B) := by
  refine ⟨cacheCoeff cfg,?_⟩
  intro w H i hi x ref run referenceRun j h
  obtain ⟨y,r,hy,_,hr,atRow,_⟩ := prefix_spec cfg w valid i
  obtain rfl : y = x := Option.some.inj (hy.symm.trans run)
  obtain rfl : r = ref := Option.some.inj (hr.symm.trans referenceRun)
  exact bounded_records (prefix_history cfg valid ha heps hd w H i hi y hy j h) (atRow.2 j h)

end CoconutDecember.PEJ5BirthCacheWidth

namespace CoconutDecember.PEJ5BirthCacheWidth

open I4 I10
open PEJ5WindowMachineTime Schedule145 GeometricClock
open LayerOutputResidual (Fits)
open PEJ5NativeHeadPrepare (born_widths widthFactor prepare_spec record)
open PEJ3CacheBirthWrite (Represents)
open PEJ3CacheValueProjection (CacheRow cacheCells encodeRecord)
open PEJ3ScoreTape (Cursor Cell)
open PEJ3BitSubtract (value)
open PEJ3CacheRoundCodes (RationalWord wordCells)
open PEJ5FramedRowAndCache (CacheAt HiddenAt HeadPrepared prepareHead prepareHead_framed
  HeadResult runHead scaleFromCache_framed scoreFrames layerPlan LayerTapes
  LayerResult runLayer fractionOf fractionOf_positive fractionOf_value emitHidden)

variable {k v n d D : ℕ}

variable {net : Fin D → LayerWeights d}

/-- Same-call interface to the scale scan. The physical end is both the
output of this preparation and the cache saved at the next prefix.
In particular both reference functions below include the current row. -/
theorem prefix_scale_rows (cfg : Recognizer net) (valid : cfg.Valid)
    (ha : 1 ≤ cfg.a) (heps : 0 < cfg.eps) (hd : d ≤ cfg.dmax)
    (w : List Bool) (H i : ℕ) (hi : i < windowLength w H)
    (x : Prefix net i) (y : Prefix net (i+1)) (ref : PEJ5KVOnline.State net (i+1))
    (prevRun : prefixRun cfg w i = some x) (nextRun : prefixRun cfg w (i+1) = some y)
    (refRun : Schedule145.reference cfg w (i+1) = some ref)
    (j : Fin D) (h : Fin (net j).headCount) :
    let W := (net j).heads h
    let plan := planAt cfg w i j
    let B := cacheCoeff cfg * windowBits cfg w H
    ∃ (xs : Fin d → RationalWord) (p : HeadPrepared W.qkDim W.valueDim)
      (older : Fin i → CacheRow W.qkDim W.valueDim),
      let rows := Fin.snoc (α := fun _ => CacheRow W.qkDim W.valueDim) older p.appended.readback.row
      let q := fun a => fractionOf (p.query a)
      x.live.caches j h = parked older [] ∧
      prepareHead W plan.1 xs (x.live.caches j h) = some p ∧
      p.appended.readback.row = record W plan.1 xs ∧
      p.appended.appended.tape = parked rows [] ∧
      y.live.caches j h = p.appended.appended.tape ∧
      (∀ t, Represents (rows t) (ref.birth j h t) (ref.cache j h t)) ∧
      (∀ t, (∀ a, ((rows t).keys a).2.length ≤ B) ∧ (rows t).birth+1 ≤ B) ∧
      (∀ t a, ((rows t).values a).2.length ≤ B) ∧
      (∀ a, Fits (q a) B) ∧ (∀ a, 0 < value (q a).denominator) ∧
      (∀ a, (q a).getValue = p.query a) := by
  intro W plan B
  obtain ⟨x',r,rx,hx,_,prev,_⟩ := prefix_spec cfg w valid i
  obtain rfl : x' = x := Option.some.inj (rx.symm.trans prevRun)
  obtain ⟨y',r',ry,hy,hr,next,_⟩ := prefix_spec cfg w valid (i+1)
  obtain rfl : y' = y := Option.some.inj (ry.symm.trans nextRun)
  obtain rfl : r' = ref := Option.some.inj (hr.symm.trans refRun)
  have old := prefix_history cfg valid ha heps hd w H i hi.le x' rx
  obtain ⟨older,eq,rs⟩ := bounded_records (old j h) (prev.2 j h)
  obtain ⟨xs,o,den,fit,g,run,post⟩ :=
    live_head_call cfg valid ha heps hd w H i hi x'.live y'.live hx hy j h
  let V := (W.bounds (radii cfg w i j)).V
  obtain ⟨p,_,_,_,ok,_⟩ := runHead_measured_entry W plan.1 i plan.2 V xs
    (x'.live.caches j h) ⟨[],[]⟩ run
  let b := windowBits cfg w H
  let A := inputCoeff cfg
  let z := fun l => (xs l).getValue
  have cap : (widthFactor W A + A + 1)*b ≤ B := Nat.mul_le_mul_right _ (head_cap cfg j h)
  have call := ok
  rw [eq] at call
  obtain ⟨dst,rep,wide,bnd,fresh,_⟩ := prepareHead_cache_width W plan.1 xs z
    den (fun _ => rfl) older [] (r.birth j h) (r.cache j h) (fun t => (rs t).1)
    A b B (windowBits_pos cfg w H) g fit (fun t => (rs t).2) cap p call
  rw [List.drop_nil] at dst
  let rows := Fin.snoc (α := fun _ => CacheRow W.qkDim W.valueDim) older p.appended.readback.row
  have endEq := post.trans (cache_after_head W plan.1 plan.2 V xs (x'.live.caches j h) o run p ok
    rows _ _ [] dst rep)
  have exactRows : ∀ t, Represents (rows t) (r'.birth j h t) (r'.cache j h t) := by
    obtain ⟨ys,tail,e,hs⟩ := next.2 j h
    have c := congrArg Cursor.left ((endEq.trans dst).symm.trans e)
    have same : rows = ys := rows_of_cells_eq (List.reverse_injective c)
    exact same.symm ▸ hs
  refine ⟨xs,p,older,eq,ok,fresh,dst,endEq,exactRows,bnd,fun t => (wide t).2.2,?_,
    fun _ => fractionOf_positive _,fun _ => fractionOf_value _⟩
  obtain ⟨p',hp,_,values,_⟩ :=
    prepare_spec W plan.1 xs z den (fun _ => rfl) (x'.live.caches j h)
      (r.cache j h) (r.birth j h) (prev.2 j h)
  obtain rfl : p' = p := Option.some.inj (hp.symm.trans ok)
  have upper : PEJ5NativeHeadPrepare.outputWidth W (A*b) ≤ B := by
    apply (PEJ5NativeHeadPrepare.width_window W (A*b) A b (windowBits_pos cfg w H) le_rfl).trans
    exact (Nat.mul_le_mul_right _ (by omega : widthFactor W A ≤ widthFactor W A + A + 1)).trans cap
  intro a
  change Fits (fractionOf (p'.query a)) B
  rw [← (values a).2]
  have f := (PEJ5NativeHeadPrepare.word_fits W xs (A*b) fit).1 a
  exact PEJ5NativeHeadPrepare.reduced_fits (values a).1 ⟨f.1.trans upper,f.2.trans upper⟩

end CoconutDecember.PEJ5BirthCacheWidth

namespace CoconutDecember.PEJ5BirthCacheWidth

open I4 I10
open PEJ5WindowMachineTime Schedule145 GeometricClock
open LayerOutputResidual (Fits)
open PEJ5NativeHeadPrepare (born_widths widthFactor prepare_spec record)
open PEJ3CacheBirthWrite (Represents)
open PEJ3CacheValueProjection (CacheRow cacheCells encodeRecord)
open PEJ3ScoreTape (Cursor Cell)
open PEJ3BitSubtract (value)
open PEJ3CacheRoundCodes (RationalWord wordCells)
open PEJ5FramedRowAndCache (CacheAt HiddenAt HeadPrepared prepareHead prepareHead_framed
  HeadResult runHead scaleFromCache_framed scoreFrames layerPlan LayerTapes
  LayerResult runLayer fractionOf fractionOf_positive fractionOf_value emitHidden)

variable {k v n d D : ℕ}


/-- The live two-stack representation, including its unique terminal
cell. Neither the horizon nor a maximum over past precisions is written
back to any record. -/
theorem prefix_cache_cells {net : Fin D → LayerWeights d}
    (cfg : Recognizer net) (valid : cfg.Valid) (ha : 1 ≤ cfg.a)
    (heps : 0 < cfg.eps) (hd : d ≤ cfg.dmax)
    (w : List Bool) (H i : ℕ) (hi : i ≤ windowLength w H)
    (x : Prefix net i) (run : prefixRun cfg w i = some x)
    (j : Fin D) (h : Fin (net j).headCount) :
    let W := (net j).heads h
    let B := cacheCoeff cfg * windowBits cfg w H
    let c := x.live.caches j h
    c.left.length + c.right.length ≤ i*((W.qkDim+W.valueDim+1)*(B+2)) + 1 := by
  intro W B c
  obtain ⟨rs,eq,wide⟩ := prefix_history cfg valid ha heps hd w H i hi x run j h
  have size (r : CacheRow W.qkDim W.valueDim) (mem : r ∈ List.ofFn rs) : RowFits B r := by
    obtain ⟨t,rfl⟩ := List.mem_ofFn.mp mem
    exact wide t
  have le := CacheSpace.cache_wire_le (fun c => c) (List.ofFn rs) [] i B
    (by simp) (fun r m => (Nat.le_succ _).trans (size r m).1)
    (fun r m => (size r m).2.1) (fun r m => (size r m).2.2)
  simpa [c,eq,parked] using le

end CoconutDecember.PEJ5BirthCacheWidth

namespace CoconutDecember.PEJ5BirthCacheWidth.Checks
open I4 PEJ5WindowMachineTime Schedule145 PEJ3ScoreTape
open PEJ3CacheValueProjection (CacheRow cacheCells encodeRecord)
open PEJ5FramedRowAndCache (prepareHead)
open PEJ3CacheRoundCodes (RationalWord)

private def weights : HeadWeights 1 where
  qkDim := 1
  valueDim := 1
  WQ := 0
  WK := 0
  WV := 0
  bQ := 0
  bK := fun _ => -1/2
  bV := fun _ => 1/4

private def layers (_ : Fin 1) : LayerWeights 1 where
  headCount := 1
  heads _ := weights
  ffnDim := 1
  WO := 0
  W1 := 0
  W2 := 0

private def model (enc : PositionalEncoding) : Recognizer layers where
  embedding t _ := if t.val = 3 then -1/2 else 1/2
  bias j := LayerBiases.zero (layers j)
  eps := 1
  a := 1
  k0 := 1
  dmax := 1
  encoding := enc
  coordinate := 0
  threshold := 0

/-- Read the actual unary births from the completed cache after the
last head, checking the returned end and its exact empty suffix. -/
private def readBack (enc : PositionalEncoding) (n : ℕ) : Option Bool := do
  let cfg := model enc
  let state ← prefixRun cfg [] n
  let tape := state.live.caches 0 ⟨0,by decide⟩
  guard (tape.right = [Cell.endRows])
  let (front,_) := PEJ3SourceLayoutCost.rewindToFront tape
  let (keys,after,_) ← PEJ3KeyDotToFirstPass.readCache 1 1 n front
  let grids := (List.range n).map (fun t => (planAt cfg [] t 0).1)
  return after == tape && keys.map Prod.fst == grids && grids.eraseDups.length == n

/-- High zeros, negative zero, a nonempty stale suffix, and an actual
second append at a different grid. Inspect full cells, not just values. -/
private def padding : Option Bool := do
  let row : CacheRow 1 1 := ⟨0,fun _ => (true,[false,false]),fun _ => (false,[true,false])⟩
  let tail := List.replicate 120 Cell.origin ++ [.sign true]
  let src : Cursor := ⟨(cacheCells [row]).reverse,.endRows::tail⟩
  let input : Fin 1 → RationalWord := fun _ => ⟨(true,[false]),[true,false]⟩
  let first ← prepareHead weights 1 input src
  let second ← prepareHead weights 4 input first.appended.appended.tape
  let a := first.appended.readback.row
  let b := second.appended.readback.row
  let expected : Cursor := ⟨(cacheCells [row,a,b]).reverse,
    .endRows::((tail.drop (encodeRecord a).length).drop (encodeRecord b).length)⟩
  return a.birth == 1 && b.birth == 4 && second.appended.appended.tape == expected &&
    expected.right.length > 1

#guard padding == some true
#guard readBack .none 0 == some true
#guard readBack (.geometric 2) 1 == some true
#guard readBack (.geometric 2) 2 == some true
#guard readBack (.geometric 2) 3 == some true

end CoconutDecember.PEJ5BirthCacheWidth.Checks
