import PET1LinearRecognition
import PET2Polytime

/-!
# Paper decoders and the configuration read from a stored row

§§2 and 4, J.5 and K (145 pages, e882d36c). The two stacks describe a
tape relative to its head. The origin for absolute coordinates comes
from the compiled machine's displacement.
-/

namespace CoconutDecember.PET1T2PaperSimulation

open PET1LinearRecognition PEFixedMachine PEB4CompactRuleWiring
open PERunStack PERunWeighted
open PERunStep (stackRadius)
open PET1StandardRun (RunVec runConfig runStackError)
open PET1StandardRun.RationalRun (epsActive)
open PEJ5KVOnline (State OnBirthGrid)
open I4 J5

section Stacks

variable {m : ℕ}

/-- The detector can be applied at every suffix, since the weighted
error dominates the ordinary error even at the empty suffix. -/
theorem same_top {xs ys : Stack m} {z : ℝ}
    (hx : weightedError xs z ≤ stackRadius m)
    (hy : weightedError ys z ≤ stackRadius m) : top xs = top ys := by
  obtain ⟨ax, ay⟩ := ratios_le_of_maxError_le xs ys z z _ (max_le hx hy)
  have h := (detector_near xs (top xs) z ax).symm.trans (detector_near ys (top xs) z ay)
  by_contra hne
  simp [hne] at h

/-- No length, padding convention or stopping bound is supplied. In
particular a stored blank is distinct from the end of the stack. -/
theorem stack_unique {xs ys : Stack m} {z : ℝ}
    (hx : weightedError xs z ≤ stackRadius m)
    (hy : weightedError ys z ≤ stackRadius m) : xs = ys := by
  induction xs generalizing ys z with
  | nil =>
    cases ys with
    | nil => rfl
    | cons b bs => exact False.elim (by simpa [top] using congrArg Fin.val (same_top hx hy))
  | cons a as ih =>
    cases ys with
    | nil => exact False.elim (by simpa [top] using congrArg Fin.val (same_top hx hy))
    | cons b bs =>
      have hab : a = b := by simpa [top] using same_top hx hy
      subst b
      exact congrArg (List.cons a)
        (ih ((pop_weighted (a::as) z).trans hx) ((pop_weighted (a::bs) z).trans hy))

end Stacks

section Readout

open PERunInductionStep (asReal ratio)
open PEFirstFeedback (positive)

variable {q m n : ℕ}

/-- This test uses just the program's layout and one stored vector.
It has no word, step number, expected control or stack lengths as inputs. -/
def Reads (P : Program q m) (x : RunVec q m) (c : Configuration q m) : Prop :=
  (∀ r, 0 < positive (asReal x) (physicalControl P r).val ↔ r = c.1) ∧
  maxError c.2.1 c.2.2 (ratio (layout P) x (layout P).leftStack)
    (ratio (layout P) x (layout P).rightStack) ≤ stackRadius m

theorem reads_unique {P : Program q m} {x : RunVec q m} {c c' : Configuration q m}
    (hc : Reads P x c) (hc' : Reads P x c') : c = c' := by
  have ctrl := (hc'.1 c.1).mp ((hc.1 c.1).mpr rfl)
  obtain ⟨hl, hr⟩ := max_le_iff.mp hc.2
  obtain ⟨hl', hr'⟩ := max_le_iff.mp hc'.2
  exact Prod.ext ctrl (Prod.ext (stack_unique hl hl') (stack_unique hr hr'))

theorem reads_of_stored (P : Program q m) (a : ℕ) (hm : 2 ≤ m)
    (word : Fin n → Bool) (t : ℕ) (x : RunVec q m)
    (hs : LinearStep.RowStored P a hm word t x)
    (he : runStackError P hm word t x ≤ stackRadius m) :
    Reads P x (P.run (P.start hm word) t) := by
  let c := P.run (P.start hm word) t
  have eq : runConfig P hm word t = physicalConfig P c :=
    PEB4CompactEOSDriver.referenceAt_eq P (P.start hm word) t
  refine ⟨?_, ?_⟩
  · intro r
    have field := hs.fields.control _ (physicalControl P r).property
    rw [eq] at field
    rw [field]
    change (0 < if (physicalControl P r).val = (physicalControl P c.1).val then
      positive (asReal x) (layout P).carrier else 0) ↔ r = c.1
    split
    · next h =>
        have same := congrArg (controlIndex (program := P))
          (show physicalControl P r = physicalControl P c.1 from Subtype.ext h)
        simp only [controlIndex_physicalControl] at same
        exact ⟨fun _ => same, fun _ => (by norm_num : (0 : ℝ) < 1/4).trans_le hs.carrier⟩
    · next h => exact ⟨fun h0 => False.elim ((lt_irrefl _) h0),
        fun e => False.elim (h (congrArg (fun i => (physicalControl P i).val) e))⟩
  · unfold runStackError at he
    rw [eq] at he
    exact he

theorem reads_iff (P : Program q m) (a : ℕ) (hm : 2 ≤ m)
    (word : Fin n → Bool) (t : ℕ) (x : RunVec q m)
    (hs : LinearStep.RowStored P a hm word t x)
    (he : runStackError P hm word t x ≤ stackRadius m) (c : Configuration q m) :
    Reads P x c ↔ c = P.run (P.start hm word) t := by
  have h := reads_of_stored P a hm word t x hs he
  exact ⟨fun hc => reads_unique hc h, fun e => e.symm ▸ h⟩

end Readout

section Shape

open PEJ6StandardOnlineTrajectory
open PEJ6QuadraticWindowGain PEJ6OnlineTrajectoryError PEJ6CertifiedPositionWindow

variable {d L : ℕ} {net : Fin L → LayerWeights d} (D : Decoder net)

/-- Row index k starts at zero. Every current persistent write uses this guard. -/
def guardAt (k : ℕ) : ℕ :=
  peGuard D.dmax (modelEvalConstant net D.eps (radius D k)) (modelFactors net D.eps (radius D k))

def storage (w : Word) (k : ℕ) : ℕ :=
  D.coefficient * (w.length + 2 + (k+1)) + guardAt D k

/-- J.5, p.136. This is the bound with the PE half-budget, using the
row's actual radius. The constant and all layer factors are at least one. -/
def LegalGuard : Prop :=
  ∀ k, let C := modelEvalConstant net D.eps (radius D k)
       let M := modelFactors net D.eps (radius D k)
       1 ≤ C ∧ (∀ j, 1 ≤ M j) ∧
       ∀ g : ℕ, guardAt D k ≤ g ↔ 4 * D.dmax * C * layerMax M ≤ (2 : ℚ)^g

/-- The decoder type already fixes rational data, positive ε and a,
base > 1, a read coordinate, separated thresholds and the three
dimension bounds. Require the maximum of those persistent dimensions. -/
structure PaperDecoder : Prop where
  depth : 0 < L
  output_bias : ∀ j, (D.bias j).bO = 0
  query_pos : ∀ j h, 0 < ((net j).heads h).qkDim
  same_width : ∀ j h, ((net j).heads h).qkDim = ((net j).heads h).valueDim
  largest : D.dmax = d ∨ ∃ j h, D.dmax = ((net j).heads h).valueDim
  guard : LegalGuard D

theorem legal_guard : LegalGuard D := by
  intro k
  refine ⟨modelEvalConstant_ge_one .., ?_, peGuard_le_iff _ _ _⟩
  intro j
  have hb : 0 ≤ standardBaseline (D.model []) D.base j := by
    unfold standardBaseline
    split
    · exact add_nonneg ((by positivity : (0 : ℚ) ≤ (d : ℚ) + 1).trans
        (normalizedRadius_le_noPERadius _ j))
        (mul_nonneg (Nat.cast_nonneg _) (zero_le_one.trans D.base_gt_one.le))
    · unfold normalizedRadius
      positivity
  have hr : 0 ≤ radius D k j := by
    unfold radius standardRadius windowRadius
    split
    · exact mul_nonneg hb (Nat.cast_nonneg _)
    · exact hb
  exact (by norm_num : (1 : ℚ) ≤ 3).trans
    ((net j).factorM_ge_three D.eps _ D.eps_pos.le hr)

theorem forward_paper {q m : ℕ} (P : Program q m) (eps : ℚ) (he : 0 < eps)
    (a : ℕ) (ha : 0 < a) : PaperDecoder (Forward.decoder P eps he a ha) := by
  refine ⟨by decide, fun _ => rfl, ?_, ?_, Or.inl rfl, legal_guard _⟩
  · intro j h
    rw [(PET1RationalEps.head_dimensions P eps j h).1]
    exact lt_of_lt_of_le (by decide : 0 < 5)
      (PEB4FiniteLayout.width_five q m (PEFixedRuleKeys.ruleCount q m))
  · intro j h
    exact (PET1RationalEps.head_dimensions P eps j h).1.trans
      (PET1RationalEps.head_dimensions P eps j h).2.symm

theorem plan_storage (w : Word) (k : ℕ) (j : Fin L) :
    (rowPlan D w k j).1 = storage D w k := by
  change rowPrecision D.coefficient 1 w.length (k+1) + guardAt D k = _
  exact congrArg (· + guardAt D k) (D.precision w (k+1))

end Shape

section Writes

open PEJ6StandardOnlineTrajectory PEJ5KVOnline PEJ5KVRow
variable {d L : ℕ} {net : Fin L → LayerWeights d} (D : Decoder net) (w : Word)

theorem cache_persists {k l : ℕ} (hkl : k ≤ l) {s : State net k} {u : State net l}
    (hs : D.run w k = some s) (hu : D.run w l = some u)
    (j : Fin L) (h : Fin (net j).headCount) (i : Fin k) :
    u.cache j h (i.castLE hkl) = s.cache j h i ∧
      u.birth j h (i.castLE hkl) = s.birth j h i :=
  PEJ5KVSavedError.runOnline_cache_persists net (standardRadius (D.model w) D.base)
    D.bias D.eps true D.coefficient 1 w.length D.dmax (D.input w) hkl hs hu j h i

def WrittenAt (k : ℕ) (x : Fin d → ℚ) : Prop :=
  ∀ i, ∃ z : ℤ, x i = (z : ℚ) / 2^k

private theorem final_grid (plan : ℕ × ℚ) (eps : ℚ) (x : Fin d → ℚ) :
    WrittenAt plan.1 (normalizeWithPlan plan true eps x) := by
  intro i
  unfold normalizeWithPlan normalizeOnGrid J4.normalize
  dsimp only [layerGrid, if_true]
  exact ⟨_, rfl⟩

private theorem prefix_grid {k : ℕ} (hl : 0 < L) (cache : RowCache net k) (x : Fin d → ℚ) :
    WrittenAt (storage D w k)
      (referencePrefix net (standardRadius (D.model w) D.base k) D.bias D.eps true
        D.coefficient 1 w.length D.dmax cache x L le_rfl).hidden := by
  cases L with
  | zero => omega
  | succ l =>
    rw [← plan_storage D w k (Fin.last l)]
    rw [referencePrefix]
    simp only [rationalLayer, rationalLayerTail, Fin.val_castLE, Fin.val_last]
    apply final_grid

/-- One common birth precision for all current K/V records and the
final hidden, on the very same successful call (including BOS). -/
theorem persistent_writes (hp : PaperDecoder D) {k : ℕ} {s : State net (k+1)}
    (hs : D.run w (k+1) = some s) :
    OnBirthGrid s ∧ (∀ j h, s.birth j h (Fin.last k) = storage D w k) ∧
      ∃ x, s.hidden = some x ∧ WrittenAt (storage D w k) x := by
  rw [D.run_succ] at hs
  cases hprev : D.run w k with
  | none => simp [hprev] at hs
  | some prev =>
    simp only [hprev, Option.bind_some, Decoder.advance] at hs
    have hg := runOnline_onGrid net (standardRadius (D.model w) D.base)
      D.bias D.eps true D.coefficient 1 w.length D.dmax (D.input w) k hprev
    obtain ⟨_, birth, grid⟩ := step_cache_spec _ _ _ _ _ _ _ _ hg hs
    refine ⟨grid, fun j h => (birth j h).trans (plan_storage D w k j), ?_⟩
    rw [step_eq_reference _ _ _ _ _ _ _ _ _ _ hg] at hs
    unfold referenceStep at hs
    cases hx : (D.input w k).prepare prev.hidden with
    | none => simp [hx, bind, Option.bind_none] at hs
    | some x =>
      simp only [hx, bind, Option.bind_some, pure, Option.some.injEq] at hs
      subst s
      exact ⟨_, rfl, prefix_grid D w hp.depth prev.cache x⟩

end Writes

section Witness

open PET1RawREEquivalence (raw_machine_of_re)
open PET1RawREEquivalence.Encoding (TapeSymbol)
open PET2Polytime Polynomial

variable {q k : ℕ} {Q Γ : Type*} [DecidableEq Γ]

/-- One choice of weights and precision before any word, time or deadline. -/
def witness (M : Machine Q Γ) (eQ : Q ≃ Fin q) (eΓ : Γ ≃ Fin k)
    (eps : ℚ) (he : 0 < eps) :=
  let P := M.compileWith eQ eΓ
  Forward.decoder P eps he (Forward.coefficient P eps) (Forward.coefficient_pos P eps)

theorem witness_paper (M : Machine Q Γ) (eQ : Q ≃ Fin q) (eΓ : Γ ≃ Fin k)
    (eps : ℚ) (he : 0 < eps) :
    PaperDecoder (witness M eQ eΓ eps he) :=
  forward_paper _ _ _ _ _

theorem language_iff (eps : ℚ) (he : 0 < eps) (L : Language) :
    REPred L ↔ ∃ (d l : ℕ) (net : Fin l → LayerWeights d) (D : Decoder net),
      PaperDecoder D ∧ D.eps = eps ∧ D.Recognizes L := by
  classical
  constructor
  · intro hL
    obtain ⟨Q, hQ, M, hM⟩ := raw_machine_of_re hL
    let _ : Fintype Q := hQ
    let eQ := Fintype.equivFin Q
    let eΓ := Fintype.equivFin TapeSymbol
    have h := Forward.recognizes_machine M eQ eΓ eps he
    refine ⟨_, 5, _, witness M eQ eΓ eps he, witness_paper .., rfl, ?_⟩
    exact ⟨fun w hw => h.positive w ((hM w).mpr hw),
      fun w hw => h.negative w (fun hit => hw ((hM w).mp hit))⟩
  · rintro ⟨_, _, _, D, _, _, hr⟩
    exact language_re D hr

def PaperGeom (eps : ℚ) (t : ℕ → ℝ) (L : Language) : Prop :=
  ∃ (d l : ℕ) (net : Fin l → LayerWeights d) (D : Decoder net) (H : ℕ[X]),
    PaperDecoder D ∧ D.eps = eps ∧ RecognizesBy D L H ∧ Within H.eval t

def PaperGeomPoly (eps : ℚ) (L : Language) : Prop :=
  ∃ (d l : ℕ) (net : Fin l → LayerWeights d) (D : Decoder net) (H : ℕ[X]),
    PaperDecoder D ∧ D.eps = eps ∧ RecognizesBy D L H

theorem to_geom {eps : ℚ} {t : ℕ → ℝ} {L : Language} (h : PaperGeom eps t L) :
    Geom eps t L := by
  obtain ⟨d,l,net,D,H,_,e,hr,b⟩ := h
  exact ⟨d,l,net,D,H,e,hr,b⟩

theorem to_geomPoly {eps : ℚ} {L : Language} (h : PaperGeomPoly eps L) :
    GeomPoly eps L := by
  obtain ⟨d,l,net,D,H,_,e,hr⟩ := h
  exact ⟨d,l,net,D,H,e,hr⟩

theorem witness_deadline (M : Machine (Fin q) (Fin k)) (eps : ℚ) (he : 0 < eps)
    {L : Language} {f : ℕ → ℕ} (dec : Decides M L f) (H : ℕ[X])
    (bound : ∀ n, f n ≤ H.eval n) :
    RecognizesBy (witness M (Equiv.refl _) (Equiv.refl _) eps he) L H :=
  compile_deadline M (Forward.simulates M (Equiv.refl _) (Equiv.refl _) eps he) dec H bound

theorem time1_subset_geom (eps : ℚ) (he : 0 < eps) (p : ℝ[X])
    (hp : PositiveTail (realTime p)) {L : Language} (h : Time1 (realTime p) L) :
    PaperGeom eps (realTime p) L := by
  obtain ⟨q,k,M,_,dec,clock⟩ := h
  obtain ⟨H, bound, order⟩ := deadline_majorant hp clock
  exact ⟨_,5,_,witness M (Equiv.refl _) (Equiv.refl _) eps he,H,witness_paper ..,rfl,
    witness_deadline M eps he dec H bound,order⟩

theorem P_subset_geom (eps : ℚ) (he : 0 < eps) {L : Language} (h : P L) :
    PaperGeomPoly eps L := by
  obtain ⟨q,k,M,H,dec⟩ := h
  exact ⟨_,5,_,witness M (Equiv.refl _) (Equiv.refl _) eps he,H,witness_paper ..,rfl,
    witness_deadline M eps he dec H (fun _ => le_rfl)⟩

end Witness

section Simulation

variable {Q Γ : Type*} [DecidableEq Γ] {q k n : ℕ}
    (M : Machine Q Γ) (eQ : Q ≃ Fin q) (eΓ : Γ ≃ Fin k)
    (eps : ℚ) (he : 0 < eps)

theorem cache_width (q m : ℕ) : 3 ≤ width q m :=
  Nat.le_trans (by decide : 3 ≤ 5)
    (PEB4FiniteLayout.width_five q m (PEFixedRuleKeys.ruleCount q m))

/-- A strengthening of the existing simulation at the same state and
hidden vector. The absolute head position is supplied by the sum of
displacements along the run from the initial origin. -/
theorem theorem1_standard_simulation (word : Fin n → Bool) (t : ℕ) :
    let P := M.compileWith eQ eΓ
    let a := Forward.coefficient P eps
    let c₀ := P.start (by omega) word
    let D := witness M eQ eΓ eps he
    ∃ (s : PET1StandardRun.RationalRun.RunState P eps n t) (x : RunVec q (k+2)),
      Forward.run P eps a word (n+2+t) = some s ∧ s.hidden = some x ∧
      LinearStep.RowStored P a (by omega) word t x ∧
      PERunCachedWrite.Valid (cache_width q (k+2)) (s.cache 0 (epsActive P eps)) ∧
      OnBirthGrid s ∧ runStackError P (by omega) word t x ≤ stackRadius (k+2) ∧
      (∃! c, Reads P x c) ∧
      (∀ c, Reads P x c ↔ c = P.run c₀ t) ∧
      (∀ c, Reads P x c → M.run (M.start word) t = M.decodeWith eQ eΓ (P.heads 0 c₀ t) c) ∧
      (D.high ≤ x D.accept ↔ (M.run (M.start word) t).state ∈ M.accepting) ∧
      ((M.run (M.start word) t).state ∉ M.accepting → x D.accept = D.low) := by
  let P := M.compileWith eQ eΓ
  let a := Forward.coefficient P eps
  let c₀ := P.start (by omega) word
  obtain ⟨s,x,hr,hx,hs,hv,hg,he'⟩ :=
    Forward.theorem1_standard_simulation (a := a) M eQ eΓ eps he n word t
  have iffRead := reads_iff P a (by omega) word t x hs he'
  have acc := PEB4CompactEOSDriver.reference_accepting_iff M eQ eΓ word t
  refine ⟨s,x,hr,hx,hs,hv,hg,he',⟨P.run c₀ t,(iffRead _).mpr rfl,
    fun c hc => (iffRead c).mp hc⟩,iffRead,?_,?_,?_⟩
  · intro c hc
    rw [(iffRead c).mp hc]
    exact M.run_input_decodeWith eQ eΓ word t
  · exact (Forward.runStored_threshold P a (by omega) word hs (1/4)
      (by norm_num) le_rfl).trans acc
  · intro hn
    exact Forward.readout_zero_of_reject (control := (runConfig P (by omega) word t).1.val)
      hs (fun ha => hn (acc.mp ha))

/-- A row of the actual recognizer, expressed using the unencoded word. -/
def AtRow (w : Word) (t : ℕ) (x : RunVec q (k+2)) : Prop :=
  let D := witness M eQ eΓ eps he
  ∃ s, D.run w (Decoder.eos w + t) = some s ∧ s.hidden = some x

theorem atRow_exists (w : Word) (t : ℕ) :
    ∃ x, AtRow M eQ eΓ eps he w t x := by
  obtain ⟨s,x,hr,hx,_⟩ := theorem1_standard_simulation M eQ eΓ eps he w.get t
  exact ⟨x,s,(Forward.run_eq _ _ he _ (Forward.coefficient_pos _ eps) w _).trans hr,hx⟩

theorem atRow_reads (w : Word) (t : ℕ) {x : RunVec q (k+2)}
    (hx : AtRow M eQ eΓ eps he w t x) (c : Configuration q (k+2)) :
    let P := M.compileWith eQ eΓ
    Reads P x c ↔ c = P.run (P.start (by omega) w.get) t := by
  let P := M.compileWith eQ eΓ
  obtain ⟨u,hu,hxu⟩ := hx
  obtain ⟨s,y,hr,hy,_,_,_,_,_,iffRead,_⟩ :=
    theorem1_standard_simulation M eQ eΓ eps he w.get t
  have hs : (witness M eQ eΓ eps he).run w (Decoder.eos w + t) = some s :=
    (Forward.run_eq P eps he _ (Forward.coefficient_pos P eps) w _).trans hr
  have : u = s := Option.some.inj (hu.symm.trans hs)
  subst u
  have : x = y := Option.some.inj (hxu.symm.trans hy)
  subst x
  exact iffRead c

theorem atRow_decode (w : Word) (t : ℕ) {x : RunVec q (k+2)}
    (hx : AtRow M eQ eΓ eps he w t x) :
    let P := M.compileWith eQ eΓ
    let c₀ := P.start (by omega) w.get
    ∃! c, Reads P x c ∧
      M.run (M.start w.get) t = M.decodeWith eQ eΓ (P.heads 0 c₀ t) c := by
  have hf := atRow_reads M eQ eΓ eps he w t hx
  exact ⟨_, ⟨(hf _).mpr rfl,M.run_input_decodeWith eQ eΓ w.get t⟩,
    fun c hc => (hf c).mp hc.1⟩

theorem eos_reads (w : Word) {x : RunVec q (k+2)} (hx : AtRow M eQ eΓ eps he w 0 x)
    (c : Configuration q (k+2)) :
    Reads (M.compileWith eQ eΓ) x c ↔
      c = (eQ M.initial, [], inputStack (by omega) w.get) :=
  atRow_reads M eQ eΓ eps he w 0 hx c

theorem empty_eos {x : RunVec q (k+2)} (hx : AtRow M eQ eΓ eps he [] 0 x)
    (c : Configuration q (k+2)) :
    Reads (M.compileWith eQ eΓ) x c ↔ c = (eQ M.initial, [], []) := by
  simpa [inputStack] using eos_reads M eQ eΓ eps he [] hx c

end Simulation

section Transitions

variable {Q Γ : Type*} [DecidableEq Γ] {q k : ℕ}
    (M : Machine Q Γ) (eQ : Q ≃ Fin q) (eΓ : Γ ≃ Fin k)
    (eps : ℚ) (he : 0 < eps)

/-- One step on the two stacks between consecutive stored output vectors. -/
theorem feedback_step (w : Word) (t : ℕ) {x y : RunVec q (k+2)}
    (hx : AtRow M eQ eΓ eps he w t x) (hy : AtRow M eQ eΓ eps he w (t+1) y)
    {c : Configuration q (k+2)} (hc : Reads (M.compileWith eQ eΓ) x c) :
    let P := M.compileWith eQ eΓ
    ∀ c', Reads P y c' ↔ c' = P.step c := by
  intro P c'
  have ec := (atRow_reads M eQ eΓ eps he w t hx c).mp hc
  subst c
  exact atRow_reads M eQ eΓ eps he w (t+1) hy c'

private theorem step_of_halt (c : Configuration q (k+2)) (z : ℤ)
    (halt : let d := M.decodeWith eQ eΓ z c
            M.transition d.state (d.tape d.head) = none) :
    (M.compileWith eQ eΓ).step c = c := by
  have hzero : contents (symbolCode M eΓ M.blank) c.2.1 c.2.2 0 =
      c.2.2.headD (symbolCode M eΓ M.blank) := by cases c.2.2 <;> rfl
  simp only [Machine.decodeWith, sub_self, hzero] at halt
  simp only [Program.step, Program.active, Machine.compileWith, readTag_top, halt, moveWords]

/-- After an undefined transition the implementation keeps the same
control and both stacks for all subsequent observations. The rounded
vectors themselves need not be equal. -/
theorem halted_reads (w : Word) {t s : ℕ} (ht : t ≤ s)
    (halt : let d := M.run (M.start w.get) t
            M.transition d.state (d.tape d.head) = none)
    {x y : RunVec q (k+2)} (hx : AtRow M eQ eΓ eps he w t x)
    (hy : AtRow M eQ eΓ eps he w s y) (c : Configuration q (k+2)) :
    Reads (M.compileWith eQ eΓ) y c ↔ Reads (M.compileWith eQ eΓ) x c := by
  let P := M.compileWith eQ eΓ
  let c₀ := P.start (by omega) w.get
  have hhalt : P.step (P.run c₀ t) = P.run c₀ t := by
    apply step_of_halt M eQ eΓ _ (P.heads 0 c₀ t)
    have h := M.run_input_decodeWith eQ eΓ w.get t
    rw [h] at halt
    exact halt
  have stable : P.run c₀ s = P.run c₀ t := by
    clear hy
    induction s, ht using Nat.le_induction with
    | base => rfl
    | succ s _ ih => rw [Program.run, ih hhalt, hhalt]
  exact (atRow_reads M eQ eΓ eps he w s hy c).trans
    ((iff_of_eq (congrArg (c = ·) stable)).trans (atRow_reads M eQ eΓ eps he w t hx c).symm)

end Transitions

end CoconutDecember.PET1T2PaperSimulation
