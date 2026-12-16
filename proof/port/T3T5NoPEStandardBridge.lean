import NoPEStandardWindowRun433
import T6NoPEEffectiveWindow

/-!
# NoPE on one standard numerical trace

145 pages, e882d36c, §§2, 5–6, I.4–5 and J.1–5. Reindex the constant
parameters once. On every word, compare the certified layer streams of
NoPEStandardWindowRun.run with the actual online state of T5.numerical.
The observation horizon enters only after this comparison.
-/

namespace CoconutDecember.T3T5NoPEStandardBridge

open Coconut Coconut.T7FirstLower Coconut.T7FirstLower.Reached
open Coconut.NoPEStandardWindowRun
open I4 I10 J3 J5 PEJ5KVRow PEJ5KVOnline PEJ5WindowMachineTime
open T5UniformSingleTape (Admissible numerical RecognizesWithin)
open scoped BigOperators

set_option maxHeartbeats 1250000
set_option maxRecDepth 4096

variable {ι : Type} [Fintype ι] {d L a N g n k : ℕ}


section Projection

variable (e : ι ≃ Fin d)

def vec (x : ι → ℚ) (i : Fin d) := x (e.symm i)

def projectHead (h : AffineHead ι k) : HeadWeights d where
  qkDim := k
  valueDim := k
  WQ i := vec e (h.WQ i)
  WK i := vec e (h.WK i)
  WV i := vec e (h.WV i)
  bQ := h.bQ
  bK := h.bK
  bV := h.bV

/-- Each layer retains its own FFN dimension, including the wider cleanup. -/
def project (B : Layer ι) : LayerWeights d where
  headCount := B.H
  heads h := projectHead e (B.heads h)
  ffnDim := B.r
  WO i j := B.WO (e.symm i) ((finSigmaFinEquiv (n := B.width)).symm j)
  W1 i := vec e (B.W1 i)
  W2 i := B.W2 (e.symm i)

def biases (B : Layer ι) : LayerBiases (project e B) :=
  ⟨vec e B.bO, B.b1, vec e B.b2⟩

def network (bs : List (Layer ι)) (j : Fin bs.length) := project e (bs.get j)

def embed (T : Alphabet ι) (t : Fin 4) := vec e (embedding T t)

def cfg (T : Alphabet ι) (bs : List (Layer ι)) (eps : ℚ) (a dmax : ℕ)
    (port : ι) (hi : ℚ) : Recognizer (network e bs) where
  embedding := embed e T
  bias j := biases e (bs.get j)
  eps := eps
  a := a
  k0 := 1
  dmax := dmax
  encoding := .none
  coordinate := e port
  threshold := hi

theorem admissible (T : Alphabet ι) {bs : List (Layer ι)} {eps : ℚ} {dmax : ℕ}
    (hs : Shape bs eps dmax) (ha : 0 < a) (port : ι) (hi : ℚ) :
    Admissible (cfg e T bs eps a dmax port hi) eps := by
  have card : Fintype.card ι = d := (Fintype.card_congr e).trans (Fintype.card_fin d)
  exact ⟨rfl, hs.positive, ha, rfl, trivial, card ▸ hs.hidden,
    fun j h => hs.heads _ (List.get_mem bs j) h, fun j h => hs.heads _ (List.get_mem bs j) h⟩

omit [Fintype ι] in
theorem paper_shape {bs : List (Layer ι)} (zero : ∀ B ∈ bs, B.bO = 0)
    (j : Fin bs.length) :
    (biases e (bs.get j)).bO = 0 ∧ (network e bs j).ffnDim = (bs.get j).r ∧
    ∀ h, 0 < ((network e bs j).heads h).qkDim ∧
      ((network e bs j).heads h).qkDim = ((network e bs j).heads h).valueDim := by
  refine ⟨?_, rfl, fun h => ⟨((bs.get j).heads h).width_pos, rfl⟩⟩
  change vec e (bs.get j).bO = 0
  rw [zero _ (List.get_mem bs j)]
  rfl

omit [Fintype ι] in
theorem vec_apply (x : ι → ℚ) (i : ι) : vec e x (e i) = x i := by simp [vec]

private theorem mat {α β : Type} [Fintype α] [Fintype β] {m n : ℕ}
    (u : α ≃ Fin m) (v : β ≃ Fin n) (W : Matrix α β ℚ) :
    matrixBound (fun i j => W (u.symm i) (v.symm j)) = Fixed.Budget.amp W := by
  unfold matrixBound Fixed.Budget.amp
  rw [← u.sum_comp (fun i => ∑ j : Fin n, |W (u.symm i) (v.symm j)|)]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Equiv.symm_apply_apply]
  exact v.symm.sum_comp (fun j => |W i j|)

private theorem biases_bound (x : ι → ℚ) :
    biasBound (vec e x) = Fixed.Budget.bias x :=
  e.symm.sum_comp (fun i => |x i|)

theorem radius_eq (T : Alphabet ι) (j : Fin L) :
    I4.noPERadius (embed e T) j = radiusAt (ι := ι) (NoPEStandardWindowRun.noPERadius T) j := by
  have hc := (Fintype.card_congr e).trans (Fintype.card_fin d)
  simp only [I4.noPERadius, embed, biases_bound, radiusAt, noPERadius_indexed,
    normalized, hc]
  rfl

theorem head_bounds (h : AffineHead ι k) (R : ℚ) :
    (projectHead e h).bounds R =
      ⟨Fixed.Budget.amp h.WQ, Fixed.Budget.amp h.WK, Fixed.Budget.amp h.WV,
       Q R h, K R h, V R h⟩ := by
  have hm (W : Matrix (Fin k) ι ℚ) :
      matrixBound (fun i => vec e (W i)) = Fixed.Budget.amp W := mat (Equiv.refl _) e W
  simp only [HeadWeights.bounds, projectHead, affineRadius, hm]
  rfl

theorem factors_eq (B : Layer ι) (R : ℚ) :
    (project e B).factorA B.eps R = A R B ∧ (project e B).factorM B.eps R = M R B := by
  have hO : matrixBound (project e B).WO = Fixed.Budget.amp B.WO :=
    mat e (finSigmaFinEquiv (n := B.width)) B.WO
  have h₁ : matrixBound (project e B).W1 = Fixed.Budget.amp B.W1 := mat (Equiv.refl _) e B.W1
  have h₂ : matrixBound (project e B).W2 = Fixed.Budget.amp B.W2 := mat e (Equiv.refl _) B.W2
  simp only [LayerWeights.factorA, LayerWeights.factorM, hO, h₁, h₂]
  simp only [project, head_bounds]
  exact ⟨rfl, rfl⟩

end Projection

section Budgets

variable (e : ι ≃ Fin d) (T : Alphabet ι) {bs : List (Layer ι)}
    {eps : ℚ} {dmax : ℕ} (hs : Shape bs eps dmax)

private theorem scale_eq (f : Fin L → ℚ) :
    I4.layerScale f = NoPEStandardWindowRun.layerScale f := by
  funext i
  induction i with
  | zero => rfl
  | succ i ih => rw [I4.layerScale, NoPEStandardWindowRun.layerScale, ih]

include hs in
theorem factors_model :
    I4.modelFactors (network e bs) eps (I4.noPERadius (embed e T)) =
    NoPEStandardWindowRun.modelFactors (NoPEStandardWindowRun.noPERadius T) bs.get := by
  funext j
  unfold I4.modelFactors NoPEStandardWindowRun.modelFactors network
  rw [radius_eq, ← hs.uniform _ (List.get_mem bs j)]
  exact (factors_eq e _ _).2

include hs in
theorem budget_eq :
    modelEvalConstant (network e bs) eps (I4.noPERadius (embed e T)) = Cev T bs := by
  have hA : (fun j : Fin bs.length =>
      (network e bs j).factorA eps (I4.noPERadius (embed e T) j)) =
      fun j => A (radiusAt (ι := ι) (NoPEStandardWindowRun.noPERadius T) j) (bs.get j) := by
    funext j
    rw [radius_eq, ← hs.uniform _ (List.get_mem bs j)]
    exact (factors_eq e _ _).1
  have h := Cev_indexed T bs.get
  rw [List.ofFn_get] at h
  unfold modelEvalConstant evalConstant
  rw [hA, scale_eq]
  refine Eq.trans ?_ h.symm
  refine congrArg (max _) ?_
  apply congrArg J5.layerMax
  funext j
  unfold gainAt
  apply congrArg J5.layerMax
  funext h
  let H := (bs.get j).heads h
  have hk : matrixBound (projectHead e H).WK = Fixed.Budget.amp H.WK :=
    congrArg HeadBounds.aK (head_bounds e H 0)
  have hv : matrixBound (projectHead e H).WV = Fixed.Budget.amp H.WV :=
    congrArg HeadBounds.aV (head_bounds e H 0)
  exact congrArg₂ max (congrArg (· * _ + 1) hk) (congrArg (· * _ + 1) hv)

include hs in
theorem guard_eq :
    J5.noPEGuard dmax (modelEvalConstant (network e bs) eps (I4.noPERadius (embed e T)))
      (I4.modelFactors (network e bs) eps (I4.noPERadius (embed e T))) =
    NoPEStandardWindowRun.guard T bs dmax := by
  rw [J5.noPEGuard, budget_eq e T hs, factors_model e T hs]
  have hm := peakM_indexed (NoPEStandardWindowRun.noPERadius T) bs.get
  rw [List.ofFn_get] at hm
  unfold NoPEStandardWindowRun.guard NoPEStandardWindowRun.noPEGuard
  rw [hm]
  rfl

end Budgets


section Arithmetic

open Fixed (Rows raw)

/-- Includes initial/narrow intervals and both equality branches. -/
theorem bracket_eq (A δ L U : ℚ) (n : ℕ) :
    J4.sqrtBracket A δ L U n = sqrtBracket A δ L U n := by
  induction n generalizing L U with
  | zero => rfl
  | succ n ih => simp only [J4.sqrtBracket, sqrtBracket, ih]

def kv (z : Entry k) : I10.KV k k := ⟨z.key,z.value⟩

theorem scores_eq (τ v : ℚ) (q : Fin k → ℚ) (z : Fin (n+1) → Entry k) :
    headRationalScores τ v q (fun j => kv (z j)) = scores τ v q z := by
  funext j
  unfold headRationalScores J3.headScale J3.scaleDen scores NoPEStandardWindowRun.scaleDen
  rw [bracket_eq]
  rfl

theorem certified_eq (p : Allocation g) (a N n : ℕ) (hd : 0 < k) (q : Fin k → ℚ)
    (z : Fin (n+1) → Entry k) (v : ℚ) (hv : ∀ j i, |(z j).value i| ≤ v) :
    certifiedHead (p.zeta a N n) v q (fun j => kv (z j)) =
      (NoPEStandardWindowRun.head p a N n hd q z v hv).evaluate.result := by
  funext i
  rw [head_result, certifiedHead, scores_eq]
  rfl

variable (e : ι ≃ Fin d)

theorem affine_eq (W : Matrix (Fin k) ι ℚ) (b : Fin k → ℚ) (x : ι → ℚ) :
    rationalAffine (fun i => vec e (W i)) b (vec e x) = affine W b x := by
  funext i
  exact congrArg (· + b i) (e.symm.sum_comp (fun j => W i j * x j))

theorem query_eq (h : AffineHead ι k) (x : ι → ℚ) :
    projectQuery (projectHead e h) (vec e x) = affine h.WQ h.bQ x :=
  affine_eq e h.WQ h.bQ x

def saved (a N g : ℕ) (h : AffineHead ι k) (x : ℕ → ι → ℚ) (n : ℕ) (j : Fin n) :
    I10.KV k k := kv (born a N g h x j.val)

/-- This array is the whole prefix. The new last slot is included in the read. -/
theorem append_eq (a N g : ℕ) (h : AffineHead ι k) (x : ℕ → ι → ℚ) (n : ℕ) :
    writeCache (a*(N^8+(n+1))+g) (saved a N g h x n)
      (projectKV (projectHead e h) (vec e (x n))) = saved a N g h x (n+1) := by
  funext j
  refine Fin.lastCases ?_ (fun i => ?_) j
  · erw [writeCache_current]
    unfold projectKV
    simp only [projectHead, affine_eq]
    rfl
  · erw [writeCache_old]
    rfl

theorem projected_eq {R : ℚ} (p : Allocation g) (a N n : ℕ) (hr : 0 ≤ R)
    (h : AffineHead ι k) (x : Rows ι R) :
    certifiedHeadStep (a*(N^8+(n+1))+g) (p.zeta a N n) ((projectHead e h).bounds R).V
      (projectQuery (projectHead e h) (vec e (raw x n))) (saved a N g h (raw x) n)
      (projectKV (projectHead e h) (vec e (raw x n))) =
      (saved a N g h (raw x) (n+1), (plan p a N hr h x n).evaluate.result) := by
  unfold certifiedHeadStep
  rw [head_bounds, query_eq]
  erw [append_eq e a N g h (raw x) n]
  exact Prod.ext rfl (certified_eq p a N n h.width_pos _
    (visible a N g h (raw x) n) (V R h) (visible_value hr h x a N g n))

theorem center_eq (x : ι → ℚ) :
    J4.centered (vec e x) = vec e (center x) := by
  have hc := (Fintype.card_congr e).trans (Fintype.card_fin d)
  funext j
  simp only [J4.centered, J4.rationalMean, center, vec, hc, e.symm.sum_comp x]

theorem denominator_eq (eps τ : ℚ) (x : ι → ℚ) :
    let B := I4.centeredBound (vec e x)
    let L := J5.lowerRoot eps
    let U := J5.upperRoot eps B
    let δ := J5.rootTolerance eps B τ
    J4.sharedDenominator eps (vec e x) L U δ (J4.bisectionFuel δ L U) =
      denominator eps τ x := by
  have hc := (Fintype.card_congr e).trans (Fintype.card_fin d)
  have hB : I4.centeredBound (vec e x) = NoPEStandardWindowRun.centeredBound x := by
    rw [I4.centeredBound, center_eq]
    exact e.symm.sum_comp (fun i => |center x i|)
  have hA : J4.radicand eps (vec e x) = radicand x eps := by
    rw [J4.radicand, center_eq, radicand, hc]
    exact congrArg (fun t : ℚ => t / d + eps) (e.symm.sum_comp (fun i => center x i ^ 2))
  dsimp only
  rw [J4.sharedDenominator, bracket_eq, hB, hA]
  rfl

theorem normalize_eq (eps τ : ℚ) (s : ℕ) (last : Bool) (x : ι → ℚ) :
    I4.normalizeWithPlan (s,τ) last eps (vec e x) =
      vec e (NoPEStandardWindowRun.normalizeWithPlan eps τ s last x) := by
  have hc := (Fintype.card_congr e).trans (Fintype.card_fin d)
  have hd := denominator_eq e eps τ x
  dsimp only at hd
  funext i
  unfold I4.normalizeWithPlan normalizeOnGrid J4.normalize
  dsimp only
  rw [hd, center_eq]
  unfold NoPEStandardWindowRun.normalizeWithPlan
  rw [hc]
  rfl

end Arithmetic

section Streams

open Fixed (Rows raw)

def Link (a N g : ℕ) (C R : ℚ) (B : Layer ι) (last : Bool) (x y : ℕ → ι → ℚ)
    [Nonempty ι] : Prop :=
  ∃ (hr : 0 ≤ R) (p : Allocation g) (X : Rows ι R),
    p.Cev = C ∧ p.M = M R B ∧ x = raw X ∧ y = (stage p a N hr B last X).output

variable [Nonempty ι]

/-- Layer-major view of this very execution, indexed by the number of
completed layers. No head plan is inferred from a bare Reached.Graph. -/
theorem streams {C R : ℚ} {bs : List (Layer ι)} {x z : ℕ → ι → ℚ}
    (h : Execution a N g C R bs x z) :
    ∃ Y : ℕ → ℕ → ι → ℚ, Y 0 = x ∧ Y bs.length = z ∧
      ∀ j : Fin bs.length, Link a N g C (radiusAt (ι := ι) R j) (bs.get j)
        (decide (j.val+1 = bs.length)) (Y j.val) (Y (j.val+1)) := by
  induction h with
  | nil _ x => exact ⟨fun _ => x, rfl, rfl, fun j => Fin.elim0 j⟩
  | @cons B bs R z hr x p hc hm rest ih =>
    obtain ⟨Y, h₀, hz, links⟩ := ih
    let Y' : ℕ → ℕ → ι → ℚ := fun j => Nat.casesOn j (raw x) Y
    refine ⟨Y', rfl, hz, ?_⟩
    intro j
    refine Fin.cases ?_ (fun k => ?_) j
    · have last : decide (0+1 = (B::bs).length) = bs.isEmpty := by
        cases bs <;> simp
      change Link a N g C R B (decide (0+1 = (B::bs).length)) (raw x) (Y 0)
      rw [last, h₀]
      exact ⟨hr,p,x,hc,hm,rfl,rfl⟩
    · have htail := links k
      simp only [radiusAt, ite_self] at htail
      simp only [radiusAt, Fin.val_succ, Nat.succ_ne_zero, if_false, List.length_cons, Nat.succ.injEq]
      exact htail

end Streams

section Layer

open Fixed (Rows raw)
variable (e : ι ≃ Fin d)

omit [Fintype ι] in
theorem first_eq (B : Layer ι) (x : ι → ℚ) (o : ∀ j, Fin (B.width j) → ℚ) :
    vec e x + rationalAffine (project e B).WO (biases e B).bO
      (concatHeads B.width o) = vec e (residual₁ B x o) := by
  funext i
  have hd := (finSigmaFinEquiv (n := B.width)).symm.sum_comp
    (fun j => B.WO (e.symm i) j * o j.1 j.2)
  exact congrArg (fun z => vec e x i + (z + B.bO (e.symm i))) hd

theorem second_eq (B : Layer ι) (x : ι → ℚ) :
    ffnResidual (project e B) (biases e B) (vec e x) = vec e (residual₂ B x) := by
  have ha : rationalAffine (project e B).W1 (biases e B).b1 (vec e x) =
      affine B.W1 B.b1 x := affine_eq e B.W1 B.b1 x
  rw [ffnResidual,ha]
  rfl

variable {R : ℚ}

/-- The real trailing block need not have the FFN shape of its predecessors. -/
theorem tail_eq [Nonempty ι] (B : Layer ι) (hr : 0 ≤ R) (p : Allocation g) (a N n : ℕ)
    (last : Bool) (X : Rows ι R) :
    let c := stage p a N hr B last X
    let plan := (a*(N^8+(n+1))+g,p.zeta a N n)
    rationalLayerTail (project e B) (biases e B) B.eps plan last
      (vec e (raw X n) + rationalAffine (project e B).WO (biases e B).bO
        (concatHeads B.width (answers B c.heads n))) = vec e (c.output n) := by
  intro c plan
  let f := I4.normalizeWithPlan (d := d) plan false B.eps
  let z := I4.normalizeWithPlan (d := d) plan last B.eps
  let r := residual₁ B (raw X n) (answers B c.heads n)
  have m : f (vec e (raw X n) + rationalAffine (project e B).WO (biases e B).bO
      (concatHeads B.width (answers B c.heads n))) = vec e (c.mid n) :=
    (congrArg f (first_eq e B (raw X n) (answers B c.heads n))).trans
    (normalize_eq e B.eps (p.zeta a N n) (a*(N^8+(n+1))+g) false r)
  have m' := (congrArg (ffnResidual (project e B) (biases e B)) m).trans
    (second_eq e B (c.mid n))
  exact (congrArg z m').trans (normalize_eq e B.eps (p.zeta a N n)
    (a*(N^8+(n+1))+g) last (residual₂ B (c.mid n)))

variable {bs : List (Layer ι)} {eps : ℚ} {dmax : ℕ} (T : Alphabet ι)

def savedLayer (a N g : ℕ) (B : Layer ι) (x : ℕ → ι → ℚ) (n : ℕ) :
    LayerCache (project e B) n :=
  fun h => saved a N g (B.heads h) x n

/-- Local plan at exactly the zero-based row n, on the physical word w. -/
theorem plan_eq (hs : Shape bs eps dmax) (w : List Bool) (a n : ℕ) (j : Fin bs.length)
    (p : Allocation (NoPEStandardWindowRun.guard T bs dmax)) (hc : p.Cev = Cev T bs)
    (hm : p.M = M (radiusAt (ι := ι) (NoPEStandardWindowRun.noPERadius T) j) (bs.get j)) :
    headWritePlan false (rowPrecision a 1 (Schedule145.lengthArg .none w) (n+1)) dmax
      (modelEvalConstant (network e bs) eps (I4.noPERadius (embed e T)))
      (I4.modelFactors (network e bs) eps (I4.noPERadius (embed e T))) j =
    (a*((w.length+2)^8+(n+1))+NoPEStandardWindowRun.guard T bs dmax,
      p.zeta a (w.length+2) n) := by
  simp only [headWritePlan, Bool.false_eq_true, if_false, noPEStorageBits,
    Schedule145.nope_precision]
  rw [guard_eq e T hs, budget_eq e T hs, factors_model e T hs]
  rw [Allocation.zeta, hc, hm]
  rfl

theorem layer_eq [Nonempty ι] (hs : Shape bs eps dmax) (w : List Bool) (a n : ℕ)
    (j : Fin bs.length) {x y : ℕ → ι → ℚ}
    (hl : Link a (w.length+2) (NoPEStandardWindowRun.guard T bs dmax) (Cev T bs)
      (radiusAt (ι := ι) (NoPEStandardWindowRun.noPERadius T) j) (bs.get j)
      (decide (j.val+1 = bs.length)) x y) :
    let g := NoPEStandardWindowRun.guard T bs dmax
    let B := bs.get j
    rationalLayer (network e bs) (I4.noPERadius (embed e T)) j (biases e B)
      eps false a 1 (Schedule145.lengthArg .none w) dmax
      (savedLayer e a (w.length+2) g B x n) (vec e (x n)) =
      (savedLayer e a (w.length+2) g B x (n+1), vec e (y n)) := by
  obtain ⟨hr,p,X,hc,hm,rfl,rfl⟩ := hl
  intro g B
  have hw := plan_eq e T hs w a n j p hc hm
  have he : eps = B.eps := (hs.uniform _ (List.get_mem bs j)).symm
  dsimp only [rationalLayer]
  have hh (h : Fin (network e bs j).headCount) :
      certifiedProjectedOnline ((network e bs j).heads h) (I4.noPERadius (embed e T) j)
        (vec e (raw X n)) false a 1 (Schedule145.lengthArg .none w) dmax
        (modelEvalConstant (network e bs) eps (I4.noPERadius (embed e T)))
        (I4.modelFactors (network e bs) eps (I4.noPERadius (embed e T))) j
        (savedLayer e a (w.length+2) g B (raw X) n h) =
      (savedLayer e a (w.length+2) g B (raw X) (n+1) h,
        (plan p a (w.length+2) hr (B.heads h) X n).evaluate.result) := by
    unfold certifiedProjectedOnline
    rw [hw,radius_eq]
    exact projected_eq e p a (w.length+2) n hr _ X
  simp only [hh, hw]
  rw [he]
  exact Prod.ext rfl (tail_eq e B hr p a (w.length+2) n _ X)

end Layer

section Prefix

variable (e : ι ≃ Fin d) (T : Alphabet ι) (bs : List (Layer ι))

def past (a dmax : ℕ) (w : List Bool) (Y : ℕ → ℕ → ι → ℚ) (n : ℕ) :
    RowCache (network e bs) n :=
  fun j => savedLayer e a (w.length+2) (NoPEStandardWindowRun.guard T bs dmax)
    (bs.get j) (Y j.val) n

variable [Nonempty ι] {bs} {eps : ℚ} {dmax : ℕ}

def Linked (a dmax : ℕ) (w : List Bool) (Y : ℕ → ℕ → ι → ℚ) : Prop :=
  ∀ j : Fin bs.length, Link a (w.length+2) (NoPEStandardWindowRun.guard T bs dmax)
    (Cev T bs) (radiusAt (ι := ι) (NoPEStandardWindowRun.noPERadius T) j)
    (bs.get j) (decide (j.val+1 = bs.length)) (Y j.val) (Y (j.val+1))

variable (hs : Shape bs eps dmax) (w : List Bool) (Y : ℕ → ℕ → ι → ℚ)
    (links : Linked T (bs := bs) a dmax w Y)

def netBias (bs : List (Layer ι)) (j : Fin bs.length) : LayerBiases (network e bs j) :=
  biases e (bs.get j)

def prefixAt (eps : ℚ) (a dmax : ℕ) (w : List Bool) (Y : ℕ → ℕ → ι → ℚ) (n : ℕ)
    (t : ℕ) (ht : t ≤ bs.length) :=
  referencePrefix (network e bs) (I4.noPERadius (embed e T)) (netBias e bs)
    eps false a 1 (Schedule145.lengthArg .none w) dmax (past e T bs a dmax w Y n)
    (vec e (Y 0 n)) t ht

include hs links in
theorem prefix_hidden (n t : ℕ) (ht : t ≤ bs.length) :
    (prefixAt e T (bs := bs) eps a dmax w Y n t ht).hidden = vec e (Y t n) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    unfold prefixAt at *
    rw [referencePrefix]
    dsimp only
    rw [ih]
    exact congrArg Prod.snd (layer_eq e T hs w a n ⟨t,ht⟩ (links _))

include hs links in
theorem prefix_cache (n : ℕ) :
    (prefixAt e T (bs := bs) eps a dmax w Y n bs.length le_rfl).cache =
      past e T bs a dmax w Y (n+1) := by
  funext j
  unfold prefixAt
  rw [referencePrefix_cache]
  dsimp only
  have hp := prefix_hidden e T hs w Y links n j.val j.isLt.le
  unfold prefixAt at hp
  erw [hp]
  exact congrArg Prod.fst (layer_eq e T hs w a n j (links j))

end Prefix

section Rows

open PET1NoDeadlineRE (rawAt_eq_tokenAt tokenAt)
open PEJ5FramedOnlineEvaluator (referenceInputs referenceInput)
open PEJ6OnlineTrajectoryError (numericInput)

variable (e : ι ≃ Fin d) (T : Alphabet ι) {bs : List (Layer ι)}
  {eps : ℚ} {dmax : ℕ} (w : List Bool)

omit [Fintype ι] in
private theorem token_prompt (i : ℕ) (hi : i ≤ w.length+1) :
    ∃ t, tokenAt w i = some t ∧ embedding T t = T.prompt w i := by
  cases i with
  | zero => exact ⟨0,rfl,rfl⟩
  | succ i =>
    by_cases h : i = w.length
    · subst i
      exact ⟨3,by simp,by simp [Alphabet.prompt,embedding]⟩
    · have hlt : i < w.length := by omega
      refine ⟨if w[i] then 2 else 1,?_,?_⟩
      · simp [tokenAt,h,hlt]
      · simp only [Alphabet.prompt,List.getElem?_eq_getElem hlt]
        cases w[i] <;> rfl

def inputs (a : ℕ) :=
  referenceInputs .none a 1 (Schedule145.lengthArg .none w) (embed e T) (events w)

theorem input_eq {s : ℕ} (r : Run T bs a g w) (last : Option (Fin d → ℚ))
    (prev : ∀ i, s = i+1 → last = some (vec e (r.output i))) :
    (inputs e T w a s).prepare last = some (vec e (r.input s)) := by
  by_cases h : s ≤ w.length+1
  · obtain ⟨tok,ht,he⟩ := token_prompt T w s h
    simp [inputs, referenceInputs, referenceInput, PEJ5FramedOnlineEvaluator.Position.referenceOffset,
      PEJ5FramedOnlineEvaluator.Position.offset, events, rawAt_eq_tokenAt, ht,
      PEJ5FramedOnlineEvaluator.Input.toMode, numericInput, Input.prepare, embed, he, r.prompt _ h]
  · cases s with
    | zero => omega
    | succ i =>
      have ht : eosRow w ≤ i+1 := by unfold eosRow; omega
      simp [inputs, referenceInputs, referenceInput, PEJ5FramedOnlineEvaluator.Position.referenceOffset,
        PEJ5FramedOnlineEvaluator.Position.offset, events_feedback w ht,
        PEJ5FramedOnlineEvaluator.Input.toMode, numericInput, Input.prepare, prev i rfl,
        r.feedback i (by omega)]

theorem birth_eq (hs : Shape bs eps dmax) (a n : ℕ) (j : Fin bs.length) :
    currentBirth (net := network e bs) (I4.noPERadius (embed e T)) eps false a 1
      (Schedule145.lengthArg .none w) dmax n j =
      a*((w.length+2)^8+(n+1)) + NoPEStandardWindowRun.guard T bs dmax := by
  simp only [currentBirth, headWritePlan, Bool.false_eq_true, if_false, noPEStorageBits,
    Schedule145.nope_precision,guard_eq e T hs]

end Rows

section Online

variable [Nonempty ι] (e : ι ≃ Fin d) (T : Alphabet ι) {bs : List (Layer ι)}
  {eps : ℚ} {dmax : ℕ} (hs : Shape bs eps dmax) (a : ℕ) (port : ι) (hi : ℚ) (w : List Bool)

/-- Both views of the same prefix. Index b refers to the record born
at absolute position b+1, independent of the length of this prefix. -/
def Matches (Y : ℕ → ℕ → ι → ℚ) (n : ℕ) (s : State (network e bs) n) : Prop :=
  s.cache = past e T bs a dmax w Y n ∧
  (∀ j h b, s.birth j h b = a*((w.length+2)^8+(b.val+1)) + NoPEStandardWindowRun.guard T bs dmax) ∧
  ∀ i, n = i+1 → s.hidden = some (vec e (Y bs.length i))

theorem online (Y : ℕ → ℕ → ι → ℚ)
    (links : Linked T (bs := bs) a dmax w Y)
    (h₀ : Y 0 = (NoPEStandardWindowRun.run T bs a dmax hs w).input)
    (hz : Y bs.length = (NoPEStandardWindowRun.run T bs a dmax hs w).output) (n : ℕ) :
    ∃ s, numerical (cfg e T bs eps a dmax port hi) w n = some s ∧
      Matches e T (dmax := dmax) a w Y n s := by
  change ∃ s, runOnline (network e bs) (fun _ => I4.noPERadius (embed e T))
    (netBias e bs) eps false a 1 (Schedule145.lengthArg .none w)
    dmax (inputs e T w a) n = some s ∧ _
  rw [PEJ5KVOnline.runOnline_eq_reference]
  induction n with
  | zero =>
    refine ⟨empty _,rfl,?_,fun _ _ b => Fin.elim0 b,fun i h => by omega⟩
    funext j h b
    exact Fin.elim0 b
  | succ n ih =>
    obtain ⟨s,hr,hc,hb,hx⟩ := ih
    have hp : (inputs e T w a n).prepare s.hidden = some (vec e (Y 0 n)) := by
      rw [h₀]
      apply input_eq
      rw [hz] at hx
      exact hx
    rw [referenceOnline,hr]
    simp only [bind, Option.bind_some, referenceStep, hp]
    refine ⟨_,rfl,?_,?_,?_⟩
    · change (referencePrefix (network e bs) (I4.noPERadius (embed e T)) (netBias e bs)
        eps false a 1 (Schedule145.lengthArg .none w) dmax s.cache
        (vec e (Y 0 n)) bs.length le_rfl).cache = _
      rw [hc]
      exact prefix_cache e T hs w Y links n
    · intro j h b
      change PEJ3BornWords.writeBirths (currentBirth (net := network e bs)
        (I4.noPERadius (embed e T)) eps false a 1 (Schedule145.lengthArg .none w) dmax n j)
        (s.birth j h) b = _
      refine Fin.lastCases ?_ (fun i => ?_) b
      · rw [PEJ3BornWords.writeBirths_current, birth_eq e T w hs]
        rfl
      · rw [PEJ3BornWords.writeBirths_old]
        exact hb j h i
    · intro i h
      obtain rfl : n = i := Nat.succ.inj h
      change some (referencePrefix (network e bs) (I4.noPERadius (embed e T)) (netBias e bs)
        eps false a 1 (Schedule145.lengthArg .none w) dmax s.cache
        (vec e (Y 0 n)) bs.length le_rfl).hidden = _
      rw [hc]
      exact congrArg some (prefix_hidden e T hs w Y links n bs.length le_rfl)

end Online


section Results

variable [Nonempty ι] (e : ι ≃ Fin d) (T : Alphabet ι) {bs : List (Layer ι)}
    {eps : ℚ} {dmax : ℕ} (hs : Shape bs eps dmax) (a : ℕ) (port : ι) (hi : ℚ)
    (w : List Bool)

/-- One family of intermediate hidden vectors for the whole run. Every
prefix of the T5 online machine has exactly these stored K/V vectors,
each with its own original grid, and the same terminal hidden vector. -/
theorem same_run :
    let r := NoPEStandardWindowRun.run T bs a dmax hs w
    ∃ Y, Y 0 = r.input ∧ Y bs.length = r.output ∧
      Linked T (bs := bs) a dmax w Y ∧
      ∀ n, ∃ s, numerical (cfg e T bs eps a dmax port hi) w n = some s ∧
        Matches e T (dmax := dmax) a w Y n s := by
  have h := run_exact T bs a dmax hs w
  dsimp only at h
  obtain ⟨Y,h₀,hz,links⟩ := streams h
  exact ⟨Y,h₀,hz,links,online e T hs a port hi w Y links h₀ hz⟩

theorem hidden_eq (i : ℕ) :
    ∃ s, numerical (cfg e T bs eps a dmax port hi) w (i+1) = some s ∧
      s.hidden = some (vec e ((NoPEStandardWindowRun.run T bs a dmax hs w).output i)) := by
  obtain ⟨Y,_,hz,_,rows⟩ := same_run e T hs a port hi w
  obtain ⟨s,hr,_,_,h⟩ := rows (i+1)
  exact ⟨s,hr,by rw [h i rfl,hz]⟩

/-- The zero-based output index on the left of the bridge counts rows
before the current one. For s=0 this is the EOS row on both sides. -/
theorem eos_output (s : ℕ) :
    ∃ u, numerical (cfg e T bs eps a dmax port hi) w (eosRow w+s) = some u ∧
      u.hidden = some (vec e ((NoPEStandardWindowRun.run T bs a dmax hs w).output
        (w.length+1+s))) := by
  rw [show eosRow w+s = (w.length+1+s)+1 by unfold eosRow; omega]
  exact hidden_eq e T hs a port hi w _

theorem observed_iff (s : ℕ) :
    T5UniformSingleTape.Observed (cfg e T bs eps a dmax port hi) w s ↔
      hi ≤ (NoPEStandardWindowRun.run T bs a dmax hs w).output (w.length+1+s) port := by
  obtain ⟨u,hr,hx⟩ := eos_output e T hs a port hi w s
  unfold T5UniformSingleTape.Observed
  have he := vec_apply e ((NoPEStandardWindowRun.run T bs a dmax hs w).output
    (w.length+1+s)) port
  rw [← he]
  constructor
  · rintro ⟨v,x,hv,hxx,h⟩
    obtain rfl := Option.some.inj (hr.symm.trans hv)
    obtain rfl := Option.some.inj (hx.symm.trans hxx)
    exact h
  · exact fun h => ⟨u,_,hr,hx,h⟩

theorem low_iff (lo : ℚ) (s : ℕ) :
    let D := cfg e T bs eps a dmax port hi
    (∀ u x, numerical D w (eosRow w+s) = some u → u.hidden = some x →
      x D.coordinate ≤ lo) ↔
    (NoPEStandardWindowRun.run T bs a dmax hs w).output (w.length+1+s) port ≤ lo := by
  obtain ⟨u,hr,hx⟩ := eos_output e T hs a port hi w s
  intro D
  have he := vec_apply e ((NoPEStandardWindowRun.run T bs a dmax hs w).output
    (w.length+1+s)) port
  rw [← he]
  constructor
  · exact fun h => h u _ hr hx
  · intro h v x hv hxx
    obtain rfl := Option.some.inj (hr.symm.trans hv)
    obtain rfl := Option.some.inj (hx.symm.trans hxx)
    exact h

theorem readAt_eq (s : ℕ) :
    T5UniformSingleTape.readAt (cfg e T bs eps a dmax port hi) w s =
      NoPEStandardWindowRun.readAt T hs a port hi w s := by
  apply Bool.eq_iff_iff.mpr
  rw [T5UniformSingleTape.readAt_iff,observed_iff e T hs,NoPEStandardWindowRun.readAt,
    decide_eq_true_eq]

theorem windowBit_eq (H : ℕ) :
    T5UniformSingleTape.windowBit (cfg e T bs eps a dmax port hi) w H =
      NoPEStandardWindowRun.windowBit T hs a port hi w H := by
  unfold T5UniformSingleTape.windowBit NoPEStandardWindowRun.windowBit
  rw [funext (readAt_eq e T hs a port hi w)]

theorem answer_eq (H : ℕ) :
    Schedule145.answer (cfg e T bs eps a dmax port hi) w H =
      NoPEStandardWindowRun.windowBit T hs a port hi w H :=
  (T6NoPEEffectiveWindow.answer_eq_windowBit _ rfl w H).trans (windowBit_eq e T hs a port hi w H)

end Results


section Languages

open Polynomial
open T6NoPEEffectiveWindow (Recognizes NoDeadlineNoPE)
open T5UniformSingleTape (NoPEPoly)

variable [Nonempty ι] (e : ι ≃ Fin d) (T : Alphabet ι) {bs : List (Layer ι)}
    {eps : ℚ} {dmax : ℕ} (hs : Shape bs eps dmax) (a : ℕ) (port : ι) (hi lo : ℚ)
    (lang : List Bool → Prop)

/-- The optional horizon uses the convention of NoPERecognition145.
Both sides inspect only the designated stored coordinate. -/
def Separated (H : Option ℕ[X]) : Prop :=
  lo < hi ∧
  (∀ w, lang w → ∃ s, (∀ B ∈ H, s ≤ B.eval w.length) ∧
    hi ≤ (NoPEStandardWindowRun.run T bs a dmax hs w).output (w.length+1+s) port) ∧
  ∀ w, ¬ lang w → ∀ s, (∀ B ∈ H, s ≤ B.eval w.length) →
    (NoPEStandardWindowRun.run T bs a dmax hs w).output (w.length+1+s) port ≤ lo

theorem recognizesWithin_iff (H : ℕ[X]) :
    RecognizesWithin (cfg e T bs eps a dmax port hi) lo H lang ↔
      Separated T hs a port hi lo lang (some H) := by
  simp only [RecognizesWithin, observed_iff e T hs, low_iff e T hs, Separated]
  simp [cfg]

theorem recognizes_iff :
    Recognizes (cfg e T bs eps a dmax port hi) lo lang ↔
      Separated T hs a port hi lo lang none := by
  simp only [Recognizes, observed_iff e T hs, low_iff e T hs, Separated]
  simp [cfg]

include e in
theorem bounded (ha : 0 < a) {H : ℕ[X]}
    (h : Separated T hs a port hi lo lang (some H)) : NoPEPoly eps lang :=
  ⟨d, bs.length, network e bs, cfg e T bs eps a dmax port hi, lo, H, rfl,
    admissible e T hs ha port hi, (recognizesWithin_iff e T hs a port hi lo lang H).2 h⟩

include e in
theorem unbounded (ha : 0 < a)
    (h : Separated T hs a port hi lo lang none) : NoDeadlineNoPE eps lang :=
  ⟨d, bs.length, network e bs, cfg e T bs eps a dmax port hi, lo, rfl,
    admissible e T hs ha port hi, (recognizes_iff e T hs a port hi lo lang).2 h⟩

end Languages


section Physical

open Polynomial
open T6NoPEEffectiveWindow (Recognizes)

variable {p : ℕ} [Nonempty (Fin p ⊕ Fin p)] (T : Alphabet (Fin p ⊕ Fin p))
    {bs : List (Layer (Fin p ⊕ Fin p))} {eps : ℚ} (hs : Shape bs eps (2*p)) (a : ℕ)
    (accept : Fin p)

/-- Specialization to the exact dimension and left (unpaired) readout of
NoPEPostload145.standard_readout. The hypothesis on output biases is a
paper restriction, not part of either numerical evaluator. -/
theorem dual_decoder (ha : 0 < a) (zero : ∀ B ∈ bs, B.bO = 0) :
    let D := cfg finSumFinEquiv T bs eps a (2*p) (.inl accept) (1/8)
    D.encoding = .none ∧ Admissible D eps ∧ D.dmax = p+p ∧
    D.coordinate = Fin.castAdd p accept ∧
    (∀ j, (D.bias j).bO = 0 ∧ (network finSumFinEquiv bs j).ffnDim = (bs.get j).r ∧
      ∀ h, 0 < ((network finSumFinEquiv bs j).heads h).qkDim ∧
        ((network finSumFinEquiv bs j).heads h).qkDim =
          ((network finSumFinEquiv bs j).heads h).valueDim) ∧
    ∀ lang : List Bool → Prop,
      (Recognizes D (1/16) lang ↔ Separated T hs a (.inl accept) (1/8) (1/16) lang none) ∧
      ∀ H : ℕ[X], RecognizesWithin D (1/16) H lang ↔
        Separated T hs a (.inl accept) (1/8) (1/16) lang (some H) := by
  exact ⟨rfl,admissible finSumFinEquiv T hs ha _ _,two_mul p,rfl,
    paper_shape finSumFinEquiv zero, fun lang =>
      ⟨recognizes_iff finSumFinEquiv T hs a _ _ _ lang,
       recognizesWithin_iff finSumFinEquiv T hs a _ _ _ lang⟩⟩

/-- Real readout after casting the *stored* rational, at any post-EOS index. -/
theorem dual_observed_iff (w : List Bool) (s : ℕ) :
    T5UniformSingleTape.Observed (cfg finSumFinEquiv T bs eps a (2*p) (.inl accept) (1/8)) w s ↔
      (1:ℝ)/8 ≤ ((NoPEStandardWindowRun.run T bs a (2*p) hs w).output
        (w.length+1+s) (.inl accept) : ℝ) := by
  rw [observed_iff finSumFinEquiv T hs]
  rw [← show ((1/8:ℚ):ℝ) = 1/8 by norm_num, Rat.cast_le]

theorem dual_low_iff (w : List Bool) (s : ℕ) :
    let D := cfg finSumFinEquiv T bs eps a (2*p) (.inl accept) (1/8)
    (∀ u x, numerical D w (eosRow w+s) = some u → u.hidden = some x →
      x D.coordinate ≤ 1/16) ↔
    ((NoPEStandardWindowRun.run T bs a (2*p) hs w).output
      (w.length+1+s) (.inl accept) : ℝ) ≤ 1/16 := by
  dsimp only
  refine (low_iff finSumFinEquiv T hs a (.inl accept) (1/8) w (1/16) s).trans ?_
  rw [← show ((1/16:ℚ):ℝ) = 1/16 by norm_num, Rat.cast_le]

end Physical


end CoconutDecember.T3T5NoPEStandardBridge
