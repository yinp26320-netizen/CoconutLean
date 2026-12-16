import PET1RawREEquivalence
import PEB4LinearPrecision

/-!
# Geometric recognition with the linear precision rule (2.6)

The word, row count and horizon are separate arguments. Row 1 is BOS, row
n+2 is EOS, and every subsequent input uses the entire preceding hidden
vector. The linear rule starts at BOS, including in the offset budget.
-/

namespace CoconutDecember.PET1LinearRecognition

open I4 I10 J5 PEJ6StandardOnlineTrajectory PEJ6OnlineTrajectoryError
open PEJ6CertifiedPositionWindow PEJ6QuadraticWindowGain
open PET1NoDeadlineRE (tokenAt tokenAt_feedback rawAt_eq_tokenAt)
open scoped BigOperators

abbrev Word := List Bool

/-- Fixed data of the recognizer. The precision multiplier, radix, rational
weights and rational threshold are chosen independently of input and time. -/
structure Decoder {d L : ℕ} (net : Fin L → LayerWeights d) where
  embedding : Fin 4 → Fin d → ℚ
  bias : (j : Fin L) → LayerBiases (net j)
  eps : ℚ
  eps_pos : 0 < eps
  base : ℚ
  base_gt_one : 1 < base
  coefficient : ℕ
  coefficient_pos : 0 < coefficient
  dmax : ℕ
  dimension_le : d ≤ dmax
  query_le : ∀ j h, ((net j).heads h).qkDim ≤ dmax
  value_le : ∀ j h, ((net j).heads h).valueDim ≤ dmax
  accept : Fin d
  low : ℚ
  high : ℚ
  gap : low < high

namespace Decoder

variable {d L : ℕ} {net : Fin L → LayerWeights d} (D : Decoder net)

def eos (w : Word) : ℕ := w.length + 2

def model (w : Word) : StandardModel net 4 where
  embedding := D.embedding
  rows := tokenAt w
  bias := D.bias
  eps := D.eps
  a := D.coefficient
  k0 := 1
  len := w.length
  dmax := D.dmax

def input (w : Word) (k : ℕ) : PEJ5KVOnline.Input d :=
  numericInput (standardMode (D.model w) k) (standardOffset (D.model w) D.base D.base_gt_one k)

def run (w : Word) (k : ℕ) : Option (PEJ5KVOnline.State net k) :=
  runStandardOnline (D.model w) D.base D.base_gt_one k

def advance (w : Word) {k : ℕ} (s : PEJ5KVOnline.State net k) :
    Option (PEJ5KVOnline.State net (k+1)) :=
  PEJ5KVOnline.step (standardRadius (D.model w) D.base k) D.bias D.eps true D.coefficient
    1 w.length D.dmax s (D.input w k)

theorem run_succ (w : Word) (k : ℕ) :
    D.run w (k+1) = (D.run w k).bind (D.advance w) := rfl

theorem input_feedback (w : Word) {k : ℕ} (hk : eos w ≤ k) :
    D.input w k = .feedback (standardOffset (D.model w) D.base D.base_gt_one k) := by
  simp [input, numericInput, standardMode, model, tokenAt_feedback w hk]

theorem run_has_hidden (w : Word) (k : ℕ) :
    ∃ state x, D.run w (k+1) = some state ∧ state.hidden = some x := by
  have hraw : D.input w 0 =
      .raw (fun j => D.embedding 0 j + standardOffset (D.model w) D.base D.base_gt_one 0) := rfl
  exact PEJ5KVOnline.runOnline_has_hidden net (standardRadius (D.model w) D.base) D.bias
    D.eps true D.coefficient 1 w.length D.dmax (D.input w) hraw k

/-- An observation is a rational comparison of the value stored by J.5.
A score equal to the upper threshold is an accepting score. -/
def rowHit {k : ℕ} (state : PEJ5KVOnline.State net k) : Bool :=
  match state.hidden with
  | none => false
  | some x => decide (D.high ≤ x D.accept)

def Seen (w : Word) (s : ℕ) : Prop :=
  ∃ (state : PEJ5KVOnline.State net (eos w+s)) (x : Fin d → ℚ),
    D.run w (eos w+s) = some state ∧ state.hidden = some x ∧ D.high ≤ x D.accept

def Accepts (w : Word) : Prop := ∃ s, D.Seen w s

theorem rowHit_iff {w : Word} {s : ℕ} {state : PEJ5KVOnline.State net (eos w+s)}
    (hr : D.run w (eos w+s) = some state) :
    D.rowHit state = true ↔ D.Seen w s := by
  cases hh : state.hidden with
  | none =>
    simp [rowHit, Seen, hh, hr]
  | some x =>
    simp [rowHit, Seen, hh, hr]

theorem reaches_at_equality {k : ℕ} {state : PEJ5KVOnline.State net k} {x : Fin d → ℚ}
    (hx : state.hidden = some x) (heq : x D.accept = D.high) :
    D.rowHit state = true := by
  simp [rowHit, hx, heq]

/-- Definition of recognition in §2.2 for the actual standard rows. -/
structure Recognizes (language : Word → Prop) : Prop where
  positive : ∀ w, language w → D.Accepts w
  negative : ∀ w, ¬ language w →
    ∀ s state x, D.run w (eos w+s) = some state → state.hidden = some x → x D.accept ≤ D.low

theorem accepts_iff_language {language : Word → Prop} (hr : D.Recognizes language) (w : Word) :
    D.Accepts w ↔ language w := by
  classical
  refine ⟨?_, hr.positive w⟩
  rintro ⟨s, state, x, hs, hx, h⟩
  by_contra hno
  exact (not_le_of_gt D.gap) (h.trans (hr.negative w hno s state x hs hx))

end Decoder

namespace Decoder

variable {d L : ℕ} {net : Fin L → LayerWeights d} (D : Decoder net)

theorem precision (w : Word) (i : ℕ) :
    rowPrecision (D.model w).a (D.model w).k0 (D.model w).len i =
      D.coefficient * (w.length + 2 + i) := by
  simp only [model, rowPrecision, pow_one, Nat.add_right_comm w.length i 2]

/-- The window evaluator uses the decoder's exact model and threshold. -/
def windowConfig : PEJ5WindowMachineTime.Recognizer net where
  embedding := D.embedding
  bias := D.bias
  eps := D.eps
  a := D.coefficient
  k0 := 1
  dmax := D.dmax
  encoding := .geometric D.base
  coordinate := D.accept
  threshold := D.high

theorem windowConfig_valid : D.windowConfig.Valid := D.base_gt_one

theorem windowModel_eq (w : Word) :
    PEJ5WindowMachineTime.standardModel D.windowConfig w = D.model w := by
  unfold PEJ5WindowMachineTime.standardModel Decoder.model
  rw [rawAt_eq_tokenAt]; rfl

theorem windowReference_eq_run (w : Word) (i : ℕ) :
    PEJ5WindowMachineTime.reference D.windowConfig w i = D.run w i := by
  rw [PEJ5WindowMachineTime.reference_eq_standard D.windowConfig w D.base D.base_gt_one rfl,
    D.windowModel_eq w]
  rfl

theorem windowReferenceHit_iff_seen (w : Word) (s : ℕ) :
    PEJ5WindowMachineTime.ReferenceHit D.windowConfig w (PEJ5WindowMachineTime.eosRow w + s) ↔
      D.Seen w s := by
  unfold PEJ5WindowMachineTime.ReferenceHit Seen
  rw [D.windowReference_eq_run]; rfl

/-- The actual finite window starts its checks at EOS and includes the row
at the upper endpoint. Its comparison uses the decoder's stored coordinate. -/
theorem finiteWindowHit_iff_seen (w : Word) (H : ℕ) :
    PEJ5WindowMachineTime.finiteWindowHit D.windowConfig w H = true ↔
      ∃ s ≤ H, D.Seen w s := by
  rw [PEJ5WindowMachineTime.finiteWindowHit_iff D.windowConfig w D.windowConfig_valid H]
  simp only [D.windowReferenceHit_iff_seen]

theorem exists_windowHit_iff_accepts (w : Word) :
    (∃ H, PEJ5WindowMachineTime.finiteWindowHit D.windowConfig w H = true) ↔ D.Accepts w := by
  constructor
  · rintro ⟨H, hH⟩
    obtain ⟨s, _, hs⟩ := (D.finiteWindowHit_iff_seen w H).mp hH
    exact ⟨s, hs⟩
  · rintro ⟨s, hs⟩
    exact ⟨s, (D.finiteWindowHit_iff_seen w s).mpr ⟨s, le_rfl, hs⟩⟩

theorem window_search_dom_iff (w : Word) :
    (PET1NoDeadlineRE.Search.runUntilAcceptance (PEJ5WindowMachineTime.finiteWindowHit D.windowConfig) w).Dom ↔
      D.Accepts w :=
  (PET1NoDeadlineRE.Search.accepts_iff_exists_row _ w).trans (D.exists_windowHit_iff_accepts w)

/-- From computability of the exact finite window evaluator, recognition
by the configured standard geometric decoder implies a recursively enumerable language. -/
theorem language_re_of_computable_window {language : Word → Prop}
    (hrec : D.Recognizes language)
    (heff : Computable₂ (PEJ5WindowMachineTime.finiteWindowHit D.windowConfig)) :
    REPred language := by
  have hs : Partrec (PET1NoDeadlineRE.Search.runUntilAcceptance
      (PEJ5WindowMachineTime.finiteWindowHit D.windowConfig)) :=
    Partrec.rfind heff.partrec.to₂
  exact hs.dom_re.of_eq
    (fun w => (D.window_search_dom_iff w).trans (D.accepts_iff_language hrec w))

end Decoder

namespace Forward

open PEB4CompactRuleWiring PEB4StandardEOSHandoff PEFixedMachine

variable {q m n : ℕ}

/-- Change only the precision schedule of the fixed five-layer weights. -/
def model (P : Program q m) (eps : ℚ) (a : ℕ) (word : Fin n → Bool) :
    StandardModel (PET1RationalEps.weights P eps) 4 :=
  { PET1RationalEps.standardModel P eps a word with k0 := 1 }

def run (P : Program q m) (eps : ℚ) (a : ℕ) (word : Fin n → Bool) (k : ℕ) :=
  runStandardOnline (model P eps a word) (compactBase m) (PEFixedBudgets.base_gt_one m) k

def decoder (P : Program q m) (eps : ℚ) (hε : 0 < eps) (a : ℕ) (ha : 0 < a) :
    Decoder (PET1RationalEps.weights P eps) where
  embedding := (PET1RationalEps.standardModel P eps 0 (Fin.elim0 : Fin 0 → Bool)).embedding
  bias := fun j => I4.LayerBiases.zero _
  eps := eps
  eps_pos := hε
  base := compactBase m
  base_gt_one := PEFixedBudgets.base_gt_one m
  coefficient := a
  coefficient_pos := ha
  dmax := width q m + width q m
  dimension_le := le_rfl
  query_le := fun j h => by rw [(PET1RationalEps.head_dimensions P eps j h).1]; exact Nat.le_add_right _ _
  value_le := fun j h => by rw [(PET1RationalEps.head_dimensions P eps j h).2]; exact Nat.le_add_right _ _
  accept := Fin.castAdd _ (layout P).accept
  low := 0
  high := 1/4
  gap := by norm_num

theorem model_eq (P : Program q m) (eps : ℚ) (hε : 0 < eps) (a : ℕ) (ha : 0 < a) (w : Word) :
    (decoder P eps hε a ha).model w = model P eps a w.get := by
  unfold Decoder.model
  rw [PET1EffectiveWindow.Forward.standard_rows P eps a w]
  rfl

theorem run_eq (P : Program q m) (eps : ℚ) (hε : 0 < eps) (a : ℕ) (ha : 0 < a)
    (w : Word) (k : ℕ) :
    (decoder P eps hε a ha).run w k = run P eps a w.get k := by
  unfold Decoder.run run
  rw [model_eq]
  rfl

end Forward

end CoconutDecember.PET1LinearRecognition

namespace CoconutDecember.PET1LinearRecognition.Boundary

open CoconutDecember I4 I10 PEJ6StandardOnlineTrajectory

private def swapLayer : LayerWeights 2 where
  headCount := 0
  heads := Fin.elim0
  ffnDim := 2
  WO := 0
  W1 i j := if i = j then 1 else -1
  W2 i j := if i = j then -1 else 1

private def swapNet : Fin 1 → LayerWeights 2 := fun _ => swapLayer

private def swap (hi : ℚ) : Decoder swapNet where
  embedding _ i := if i = 0 then 1 else -1
  bias _ := LayerBiases.zero _
  eps := 1
  eps_pos := by decide
  base := 1025/1024
  base_gt_one := by norm_num
  coefficient := 1
  coefficient_pos := by decide
  dmax := 2
  dimension_le := le_rfl
  query_le _ h := Fin.elim0 h
  value_le _ h := Fin.elim0 h
  accept := 0
  low := hi-1
  high := hi
  gap := by linarith

private def observed {d L : ℕ} {net : Fin L → LayerWeights d} (D : Decoder net)
    (w : Word) (t : ℕ) : Option ℚ := do
  let state ← D.run w (Decoder.eos w+t)
  let x ← state.hidden
  return x D.accept

#guard (swap 0).windowConfig.k0 == 1
#guard J5.rowPrecision (swap 0).coefficient (swap 0).windowConfig.k0 3 1 == 6
#guard J5.rowPrecision (swap 0).coefficient (swap 0).windowConfig.k0 3 5 == 10
#guard !PEJ5WindowMachineTime.finiteWindowHit (swap 0).windowConfig [] 0
#guard PEJ5WindowMachineTime.finiteWindowHit (swap 0).windowConfig [] 1

end CoconutDecember.PET1LinearRecognition.Boundary

/-! Effective history of a fixed linear decoder. The encodings, integer
comparisons, certified head evaluator and layer tail are schedule-independent.
The row plan, current write, history reconstruction and observation below all
use the new schedule. -/

namespace CoconutDecember.PET1LinearRecognition

open I4 I10 J3 J5 PEJ5KVOnline PEJ5KVRow PEJ5WindowMachineTime PEJ6StandardOnlineTrajectory
open PEJ6QuadraticWindowGain PEJ6CertifiedPositionWindow
open PET1NoDeadlineRE (tokenAt binaryEncodedMachine_dom)
open PET1EffectiveWindow.Arithmetic
open PET1EffectiveWindow (closedScan_computable closedScan_iff layerMax_computable Snapshot blank
  pack unpack record cacheAt RowInput rowIndex rowIndex_comp tokenAt_computable pastKV
  past_key_comp past_value_comp)
open scoped BigOperators
local instance : Primcodable ℚ := rationalPrimcodable

/-- Every successful standard row has one stored vector, also at EOS. -/
def stored {d L : ℕ} {net : Fin L → LayerWeights d} (D : Decoder net)
    (w : Word) (k : ℕ) : Fin d → ℚ :=
  ((D.run w (k+1)).bind (fun s => s.hidden)).getD (fun _ => 0)

theorem stored_eq {d L : ℕ} {net : Fin L → LayerWeights d} (D : Decoder net)
    {w k s x} (hs : D.run w (k+1) = some s) (hx : s.hidden = some x) :
    stored D w k = x := by simp [stored, hs, hx]

private theorem seen_iff {d L : ℕ} {net : Fin L → LayerWeights d} (D : Decoder net)
    (w : Word) (t : ℕ) :
    D.Seen w t ↔ D.high ≤ stored D w (w.length + 1 + t) D.accept := by
  have he : Decoder.eos w + t = w.length + 1 + t + 1 := by unfold Decoder.eos; omega
  unfold Decoder.Seen
  rw [he]
  obtain ⟨s, x, hs, hx⟩ := D.run_has_hidden w (w.length + 1 + t)
  rw [stored_eq D hs hx]
  simp [hs, hx]

theorem window_of_stored {d L : ℕ} {net : Fin L → LayerWeights d} (D : Decoder net)
    (h : Computable₂ fun w k => stored D w k D.accept) :
    Computable₂ (finiteWindowHit D.windowConfig) := by
  let test (w : Word) (t : ℕ) := decide (D.high ≤ stored D w (w.length+1+t) D.accept)
  have hi : Computable (fun x : Word × ℕ => x.1.length + 1 + x.2) :=
    Primrec.nat_add.to_comp.comp (Computable.succ.comp (Computable.list_length.comp Computable.fst))
      Computable.snd
  have ht : Computable₂ test :=
    rationalLE_primrec.decide.to_comp.comp (Computable.const D.high)
      (h.comp Computable.fst hi)
  apply (closedScan_computable test ht).of_eq
  rintro ⟨w,H⟩
  apply Bool.eq_iff_iff.mpr
  rw [closedScan_iff, D.finiteWindowHit_iff_seen]
  simp [test, seen_iff]

variable {d L : ℕ} {net : Fin L → LayerWeights d} (D : Decoder net)

def radius (k : ℕ) (j : Fin L) : ℚ := standardRadius (D.model []) D.base k j

theorem radius_model (w : Word) (k : ℕ) : standardRadius (D.model w) D.base k = radius D k := rfl

theorem radius_computable (j : Fin L) : Computable (fun k => radius D k j) := by
  by_cases hj : j.val = 0
  · simp only [radius, standardRadius, windowRadius, if_pos hj]
    exact rationalMul_primrec.to_comp.comp (Computable.const _)
      (rationalNatCast_primrec.to_comp.comp (Computable.succ.comp Computable.succ))
  · simp only [radius, standardRadius, windowRadius, if_neg hj]
    exact Computable.const _

theorem evalConstant_fixed (k : ℕ) :
    modelEvalConstant net D.eps (radius D k) =
      modelEvalConstant net D.eps (standardBaseline (D.model []) D.base) := by
  apply modelEvalConstant_eq_of_after_first
  intro j hj
  simp [radius, standardRadius, windowRadius, Nat.ne_of_gt hj]

private theorem affineRadius_computable {n m : ℕ} (W : Matrix (Fin m) (Fin n) ℚ)
    (bias : Fin m → ℚ) (margin : ℚ) (j : Fin L) :
    Computable (fun k => affineRadius W bias (radius D k j) margin) :=
  rationalAdd_primrec.to_comp.comp
    (rationalAdd_primrec.to_comp.comp
      (rationalMul_primrec.to_comp.comp (Computable.const _) (radius_computable D j))
      (Computable.const _)) (Computable.const _)

theorem factors_computable (j : Fin L) : Computable (fun k => modelFactors net D.eps (radius D k) j) := by
  have hg (h : Fin (net j).headCount) :
      Computable (fun k => (((net j).heads h).bounds (radius D k j)).G) :=
    rationalAdd_primrec.to_comp.comp (Computable.const 1)
      (rationalMul_primrec.to_comp.comp
        (rationalMul_primrec.to_comp.comp (Computable.const 2)
          (affineRadius_computable D _ _ 1 j))
        (affineRadius_computable D _ _ 0 j))
  unfold modelFactors LayerWeights.factorM upperM
  exact rationalAdd_primrec.to_comp.comp
    (rationalAdd_primrec.to_comp.comp (Computable.const 3)
      (rationalMul_primrec.to_comp.comp (Computable.const _)
        (rationalAdd_primrec.to_comp.comp (finSum_computable hg) (Computable.const _))))
    (Computable.const _)

def rowPlan (w : Word) (k : ℕ) (j : Fin L) : ℕ × ℚ :=
  headWritePlan true (rowPrecision D.coefficient 1 w.length (k+1)) D.dmax
    (modelEvalConstant net D.eps (radius D k)) (modelFactors net D.eps (radius D k)) j

theorem rowPlan_computable (j : Fin L) : Computable₂ (fun w k => rowPlan D w k j) := by
  let C := modelEvalConstant net D.eps (standardBaseline (D.model []) D.base)
  have hQ : Computable (fun z : Word × ℕ => rowPrecision D.coefficient 1 z.1.length (z.2+1)) :=
    (PET1NoDeadlineRE.Effective.rowPrecision_primrec D.coefficient 1).to_comp.comp
      (Computable.list_length.comp Computable.fst) (Computable.succ.comp Computable.snd)
  have hm := layerMax_computable (fun k => modelFactors net D.eps (radius D k)) (factors_computable D)
  have hg : Computable (fun k => peGuard D.dmax C (modelFactors net D.eps (radius D k))) :=
    PET1EffectiveWindow.Tail.guardBits_computable.comp (rationalMul_primrec.to_comp.comp (Computable.const _) hm)
  have hu : Computable (fun z : Word × ℕ => rowUnit (rowPrecision D.coefficient 1 z.1.length (z.2+1))) :=
    rationalDiv_primrec.to_comp.comp (Computable.const 1)
      (rationalPow_primrec.to_comp.comp (Computable.const 2) hQ)
  have hbits := Primrec.nat_add.to_comp.comp hQ (hg.comp Computable.snd)
  have ht := rationalDiv_primrec.to_comp.comp
    (rationalDiv_primrec.to_comp.comp
      (rationalDiv_primrec.to_comp.comp hu (Computable.const 2)) (Computable.const C))
    ((factors_computable D j).comp Computable.snd)
  apply (hbits.pair ht).of_eq
  rintro ⟨w,k⟩
  simp only [rowPlan, evalConstant_fixed, headWritePlan, if_true, peStorageBits, peBudget]
  rfl

private theorem unpack_pack {q v : ℕ} (x : KV q v) : unpack (pack x) = x := by
  cases x with
  | mk key value =>
    unfold unpack pack
    congr 1 <;> funext i <;> simp

def sample (w : Word) (k : ℕ) : Snapshot d L :=
  ((D.run w (k+1)).map record).getD (blank d L)

private theorem sample_record {w : Word} {k : ℕ} {s : State net (k+1)}
    (hr : D.run w (k+1) = some s) : sample D w k = record s := by simp [sample, hr]

def history (w : Word) (k : ℕ) : List (Snapshot d L) := (List.range k).map (sample D w)

private theorem history_get (w : Word) {k i : ℕ} (hi : i < k) :
    (history D w k).getD i (blank d L) = sample D w i := by
  simp [history, hi]

private theorem cacheAt_history (w : Word) {k : ℕ} {s : State net k}
    (hr : D.run w k = some s) : cacheAt k (history D w k) = s.cache := by
  funext j h i
  obtain ⟨old, _, ho, _⟩ := D.run_has_hidden w i.val
  have hp := standard_cache_persists (D.model w) D.base D.base_gt_one
    (Nat.succ_le_of_lt i.isLt) ho hr j h (Fin.last i.val)
  change unpack (((history D w k).getD i.val (blank d L)).2 j |>.getD h.val ([],[])) = _
  rw [history_get D w i.isLt, sample_record D ho]
  simp only [record]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, dif_pos h.isLt, Fin.eta, Option.getD_some, unpack_pack]
  exact hp.1.symm

def prepared (w : Word) (k : ℕ) (hist : List (Snapshot d L)) : Fin d → ℚ :=
  let base := match tokenAt w k with
    | some t => D.embedding t
    | none => (hist.getD (k-1) (blank d L)).1
  fun i => base i + standardOffset (D.model w) D.base D.base_gt_one k

private theorem prepare_history (w : Word) (k : ℕ) {s : State net k}
    (hr : D.run w k = some s) :
    (D.input w k).prepare s.hidden = some (prepared D w k (history D w k)) := by
  cases ht : tokenAt w k with
  | some tok =>
    simp [Decoder.input, standardMode, Decoder.model, ht, prepared, PEJ6OnlineTrajectoryError.numericInput,
      Input.prepare]
  | none =>
    cases k with
    | zero => simp at ht
    | succ k =>
      obtain ⟨s', x, hs, hx⟩ := D.run_has_hidden w k
      rw [hr] at hs
      cases hs
      have hh := history_get D w (Nat.lt_succ_self k)
      rw [sample_record D hr] at hh
      unfold prepared
      simp only [ht, Nat.add_sub_cancel, hh, record, hx, Option.getD_some]
      simp [Decoder.input, standardMode, Decoder.model, ht, PEJ6OnlineTrajectoryError.numericInput, Input.prepare]

def layerPrefix (w : Word) (k : ℕ) (hist : List (Snapshot d L)) (t : ℕ) (ht : t ≤ L) :=
  referencePrefix net (standardRadius (D.model w) D.base k) D.bias D.eps true D.coefficient 1
    w.length D.dmax (cacheAt k hist) (prepared D w k hist) t ht

def nextAt (w : Word) (hist : List (Snapshot d L)) (k : ℕ) : Snapshot d L :=
  let out := layerPrefix D w k hist L le_rfl
  (out.hidden, fun j => List.ofFn (fun h => pack (out.cache j h (Fin.last k))))

def nextSample (w : Word) (hist : List (Snapshot d L)) : Snapshot d L :=
  nextAt D w hist hist.length

theorem nextSample_history (w : Word) (k : ℕ) : nextSample D w (history D w k) = sample D w k := by
  have hlen : (history D w k).length = k := by simp [history]
  unfold nextSample
  rw [hlen]
  unfold nextAt
  have hprev : ∃ s, D.run w k = some s := by
    cases k with
    | zero => exact ⟨PEJ5KVOnline.empty net, rfl⟩
    | succ k => exact (D.run_has_hidden w k).imp fun s h => h.choose_spec.1
  obtain ⟨s, hs⟩ := hprev
  have hgrid := PEJ5KVOnline.runOnline_onGrid net (standardRadius (D.model w) D.base)
    D.bias D.eps true D.coefficient 1 w.length D.dmax (D.input w) k hs
  unfold sample
  rw [D.run_succ, hs]
  simp only [Option.bind_some]
  unfold Decoder.advance
  rw [step_eq_reference _ _ _ _ _ _ _ _ _ _ hgrid]
  unfold referenceStep layerPrefix
  rw [prepare_history D w k hs, cacheAt_history D w hs]
  rfl

theorem sample_computable_of_next (hn : Computable₂ (nextSample D)) :
    Computable₂ (sample D) :=
  Computable.nat_strong_rec _ (Computable.option_some.comp₂ hn)
    (fun w k => congrArg some (nextSample_history D w k))

theorem stored_computable_of_next (hn : Computable₂ (nextSample D)) (j : Fin d) :
    Computable₂ (fun w k => stored D w k j) := by
  have h := Computable.fin_app.comp
    (Computable.fst.comp (sample_computable_of_next D hn)) (Computable.const j)
  apply h.of_eq
  rintro ⟨w,k⟩
  obtain ⟨s,x,hs,hx⟩ := D.run_has_hidden w k
  simp [sample_record D hs, record, hx, stored_eq D hs hx]

theorem offset_computable : Computable₂
    (fun w k => standardOffset (D.model w) D.base D.base_gt_one k) := by
  let C := positionCoefficient net D.eps (standardBaseline (D.model []) D.base)
  have hc := (PET1NoDeadlineRE.Effective.scheduledOffsetCode_computable
    D.base D.base_gt_one C D.coefficient 1).comp
      (Computable.list_length.comp (Computable.fst (α := Word) (β := ℕ))) Computable.snd
  apply (rationalNeg_primrec.to_comp.comp
    (rationalDiv_primrec.to_comp.comp
      (rationalNatCast_primrec.to_comp.comp (Computable.fst.comp hc))
      (rationalNatCast_primrec.to_comp.comp (Computable.snd.comp hc)))).of_eq
  rintro ⟨w,k⟩
  exact (PET1NoDeadlineRE.Effective.standardOffset_decodes (D.model w) D.base D.base_gt_one k).symm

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

private theorem prepared_coordinate_eq (i : Fin d) (z : RowInput d L) :
    prepared D z.1 (rowIndex z) z.2 i =
    baseCoordinate D i z + standardOffset (D.model z.1) D.base D.base_gt_one (rowIndex z) := by
  unfold prepared baseCoordinate
  cases tokenAt z.1 (rowIndex z) <;> rfl

theorem prepared_comp (i : Fin d) :
    Computable (fun z : RowInput d L => prepared D z.1 (rowIndex z) z.2 i) := by
  simp_rw [prepared_coordinate_eq]
  exact rationalAdd_primrec.to_comp.comp (base_comp D i)
    ((offset_computable D).comp Computable.fst rowIndex_comp)

def planAt (j : Fin L) (z : RowInput d L) := rowPlan D z.1 (rowIndex z) j

theorem planAt_comp (j : Fin L) : Computable (planAt D j) :=
  (rowPlan_computable D j).comp Computable.fst rowIndex_comp

def liveKV (j : Fin L) (h : Fin (net j).headCount) (x : RowInput d L → Fin d → ℚ)
    (z : RowInput d L) (i : ℕ) : KV ((net j).heads h).qkDim ((net j).heads h).valueDim :=
  if i = rowIndex z then roundKV (planAt D j z).1 (projectKV ((net j).heads h) (x z)) else pastKV j h z i

theorem live_eq_write (j : Fin L) (h : Fin (net j).headCount) (x : RowInput d L → Fin d → ℚ)
    (z : RowInput d L) (i : Fin (rowIndex z+1)) :
    liveKV D j h x z i.val = writeCache (planAt D j z).1
      (cacheAt (rowIndex z) z.2 j h) (projectKV ((net j).heads h) (x z)) i := by
  refine Fin.lastCases ?_ (fun ix => ?_) i
  · simp [liveKV]
  · simp [liveKV, Nat.ne_of_lt ix.isLt, pastKV, cacheAt]

theorem live_key_comp (j : Fin L) (h : Fin (net j).headCount) {x : RowInput d L → Fin d → ℚ}
    (hx : ∀ c, Computable fun z => x z c) (c : Fin ((net j).heads h).qkDim) :
    Computable₂ (fun z i => (liveKV D j h x z i).key c) := by
  let W := (net j).heads h
  have test : Computable (fun p : RowInput d L × ℕ => decide (p.2 = rowIndex p.1)) := Primrec.eq.decide.to_comp.comp Computable.snd (rowIndex_comp.comp Computable.fst)
  have hf := PET1EffectiveWindow.Tail.roundDown_computable.comp (Computable.fst.comp (planAt_comp D j))
    (PET1EffectiveWindow.Tail.rationalAffine_comp W.WK W.bK hx c)
  apply (Computable.cond test (hf.comp Computable.fst) (past_key_comp j h c)).of_eq
  rintro ⟨z,i⟩
  by_cases he : i = rowIndex z <;> simp [liveKV, he, roundKV, projectKV, W]

theorem live_value_comp (j : Fin L) (h : Fin (net j).headCount) {x : RowInput d L → Fin d → ℚ}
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
  certifiedProjectedOnline ((net j).heads h) (radius D (rowIndex z) j) (x z)
    true D.coefficient 1 z.1.length D.dmax (modelEvalConstant net D.eps (radius D (rowIndex z)))
    (modelFactors net D.eps (radius D (rowIndex z))) j (cacheAt (rowIndex z) z.2 j h)

private theorem projected_comp (j : Fin L) (h : Fin (net j).headCount) {x : RowInput d L → Fin d → ℚ}
    (hx : ∀ c, Computable fun z => x z c) (lane : Fin ((net j).heads h).valueDim) :
    Computable (fun z => (projected D j h x z).2 lane) := by
  let W := (net j).heads h
  have hV : Computable (fun z : RowInput d L => (W.bounds (radius D (rowIndex z) j)).V) :=
    rationalAdd_primrec.to_comp.comp
      (rationalAdd_primrec.to_comp.comp
        (rationalMul_primrec.to_comp.comp (Computable.const _)
          ((radius_computable D j).comp rowIndex_comp)) (Computable.const _)) (Computable.const 1)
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

theorem nextSample_computable : Computable₂ (nextSample D) :=
  (finComputable (before_comp D L le_rfl)).pair
    (finComputable (fun j => Computable.list_ofFn (current_packed_comp D j)))

/-- One fixed standard decoder, all words and rows, and any chosen readout. -/
theorem storedCoordinate_computable (j : Fin d) : Computable₂ (fun w k => stored D w k j) :=
  stored_computable_of_next D (nextSample_computable D) j

/-- The numerator/sign/denominator-minus-one output is available in the
same wire format as the no-deadline threshold reader. -/
theorem storedWire_computable (j : Fin d) :
    Computable₂ (fun w k => PET1NoDeadlineRE.Effective.ratWire (stored D w k j)) :=
  ratWire_primrec.to_comp.comp (storedCoordinate_computable D j)

theorem finiteWindowHit_computable : Computable₂ (finiteWindowHit D.windowConfig) :=
  window_of_stored D (storedCoordinate_computable D D.accept)

theorem language_re {language : Word → Prop} (hr : D.Recognizes language) : REPred language :=
  D.language_re_of_computable_window hr (finiteWindowHit_computable D)

theorem tm_accepts :
    ∃ c : Turing.ToPartrec.Code,
      @Turing.TM2.Supports _ _ _ _ ⟨Turing.PartrecToTM2.trNormal c .halt⟩
        Turing.PartrecToTM2.tr (Turing.PartrecToTM2.codeSupp c .halt) ∧
      ∀ w : Word, (StateTransition.eval (Turing.TM2.step Turing.PartrecToTM2.tr)
        (Turing.PartrecToTM2.init c [Encodable.encode w])).Dom ↔ D.Accepts w := by
  have he := finiteWindowHit_computable D
  obtain ⟨c, hs, hd⟩ := binaryEncodedMachine_dom (Partrec.rfind he.partrec.to₂)
  exact ⟨c, hs, fun w => (hd w).trans (D.window_search_dom_iff w)⟩

end CoconutDecember.PET1LinearRecognition

namespace CoconutDecember.PET1LinearRecognition.Boundary
open CoconutDecember I4 I10 PEJ6StandardOnlineTrajectory PEJ5KVOnline

private theorem one_normalizes (p : ℕ × ℚ) (last : Bool) (eps : ℚ) (x : Fin 1 → ℚ) :
    normalizeWithPlan p last eps x 0 = 0 := by
  have hc : J4.centered x 0 = 0 := by
    simp [J4.centered, J4.rationalMean]
  simp only [normalizeWithPlan, J5.normalizeOnGrid, J4.normalize, hc, zero_div, J1.roundDown_zero]

private theorem every_written_zero {net : Fin 1 → LayerWeights 1} (D : Decoder net)
    (w : Word) (k : ℕ) (s : State net (k+1)) (y : Fin 1 → ℚ)
    (hs : D.run w (k+1) = some s) (hy : s.hidden = some y) : y 0 = 0 := by
  unfold Decoder.run runStandardOnline at hs
  rw [runOnline_eq_reference] at hs
  simp only [referenceOnline] at hs
  obtain ⟨prev, _, hnext⟩ := Option.bind_eq_some_iff.mp hs
  unfold referenceStep at hnext
  obtain ⟨x, _, he⟩ := Option.bind_eq_some_iff.mp hnext
  have h := congrArg (fun t : State net (k+1) => t.hidden) (Option.some.inj he)
  rw [hy] at h
  have hv := congrFun (Option.some.inj h) 0
  exact hv.symm.trans (one_normalizes _ _ _ _)

/-- Every actual final layer in residual dimension 1 writes zero because
the centered vector vanishes, regardless of the attention data or FFN. -/
theorem never_for_positive_threshold {net : Fin 1 → LayerWeights 1} (D : Decoder net)
    (hpos : 0 < D.high) (w : Word) :
    (∀ H, PEJ5WindowMachineTime.finiteWindowHit D.windowConfig w H = false) ∧
    ¬ (PET1NoDeadlineRE.Search.runUntilAcceptance (PEJ5WindowMachineTime.finiteWindowHit D.windowConfig) w).Dom := by
  have miss (t : ℕ) : ¬ D.Seen w t := by
    rintro ⟨s,y,hs,hy,hit⟩
    have he : Decoder.eos w + t = (w.length+1+t)+1 := by unfold Decoder.eos; omega
    generalize hlen : Decoder.eos w+t = n at s hs
    cases n with
    | zero => omega
    | succ k =>
      have hy' : s.hidden = some y := by assumption
      have hz := every_written_zero D w k s y hs hy'
      have hacc : D.accept = 0 := Subsingleton.elim _ _
      rw [hacc, hz] at hit
      exact (not_le_of_gt hpos) hit
  constructor
  · intro H
    apply Bool.eq_false_iff.mpr
    intro hhit
    obtain ⟨t,_,ht⟩ := (D.finiteWindowHit_iff_seen w H).mp hhit
    exact miss t ht
  · rw [D.window_search_dom_iff]
    rintro ⟨t,ht⟩
    exact miss t ht

end CoconutDecember.PET1LinearRecognition.Boundary

namespace CoconutDecember.PET1LinearRecognition.LinearStep

/-! The active head reads the current projected KV together with the
previous cache. Its error constant uses the actual frozen value bound
and the constant query. The row-dependent key radius remains in the
certified head's allocation. -/

section Active
open I4 I10 J3 J5
open PEGeometricNumeric (weights shifted digitSlot bosSlot projectValue_halfDiff Good)
open PERunCachedWrite (SourceZero Valid HeadBirth)
variable {p L N : ℕ}

def firstHead {N : ℕ} (hp : 3 ≤ p) (r : ℕ) (R : ℚ) (y : Fin (p+p) → ℚ) (c : ℚ)
    (a len dmax : ℕ) (C : ℕ → ℚ) (M : ℕ → Fin L → ℚ) (j : Fin L)
    (past : Fin N → KV p p) : (Fin (N+1) → KV p p) × (Fin p → ℚ) :=
  certifiedProjectedOnline (weights hp r) R (shifted y c) true a 1 len dmax
    (C (N+1)) (M (N+1)) j past

theorem firstHead_old {N : ℕ} (hp : 3 ≤ p) (r : ℕ) (R : ℚ) (y : Fin (p+p) → ℚ) (c : ℚ)
    (a len dmax : ℕ) (C : ℕ → ℚ) (M : ℕ → Fin L → ℚ) (j : Fin L)
    (past : Fin N → KV p p) (k : Fin N) :
    (firstHead hp r R y c a len dmax C M j past).1 k.castSucc = past k := by
  unfold firstHead certifiedProjectedOnline certifiedHeadStep
  exact writeCache_old _ _ _ _

theorem firstHead_current {N : ℕ} (hp : 3 ≤ p) (r : ℕ) (R : ℚ) (y : Fin (p+p) → ℚ)
    (c : ℚ) (a len dmax : ℕ) (C : ℕ → ℚ) (M : ℕ → Fin L → ℚ) (j : Fin L)
    (past : Fin N → KV p p) :
    (firstHead hp r R y c a len dmax C M j past).1 (Fin.last N) =
      roundKV (PEOnlineCleanup.rowGrid a 1 len (N+1) dmax C M)
        (projectKV (weights hp r) (shifted y c)) := by
  unfold firstHead certifiedProjectedOnline certifiedHeadStep
  exact writeCache_current _ _ _

theorem firstHead_generated_current_zero {N : ℕ} (hp : 3 ≤ p) (r : ℕ) (R : ℚ)
    (y : Fin (p+p) → ℚ) (c : ℚ) (a len dmax : ℕ) (C : ℕ → ℚ)
    (M : ℕ → Fin L → ℚ) (j : Fin L) (past : Fin N → KV p p)
    (hd : y (Fin.castAdd p (digitSlot hp)) = y (Fin.natAdd p (digitSlot hp)))
    (hb : y (Fin.castAdd p (bosSlot hp)) = y (Fin.natAdd p (bosSlot hp))) (i : Fin p) :
    ((firstHead hp r R y c a len dmax C M j past).1 (Fin.last N)).value i = 0 := by
  rw [firstHead_current]
  change J1.roundDown _ ((projectKV (weights hp r) (shifted y c)).value i) = 0
  rw [projectValue_halfDiff]
  simp [PECleanupQ.halfDiffQ, hd, hb]
theorem firstHead_birth (hp : 3 ≤ p) (r : ℕ) (R : ℚ)
    (x : Fin (p+p) → ℚ) (c : ℚ) (a n dmax : ℕ)
    (C : ℕ → ℚ) (M : ℕ → Fin L → ℚ) (j : Fin L) (past : Fin N → KV p p)
    (hx : SourceZero x) (hpast : Valid hp past) :
    HeadBirth hp past (firstHead hp r R x c a n dmax C M j past).1 := by
  let now := (firstHead hp r R x c a n dmax C M j past).1
  have hold (k : Fin N) : now k.castSucc = past k := firstHead_old hp r R x c a n dmax C M j past k
  have hnew (i : Fin p) : (now (Fin.last N)).value i = 0 :=
    firstHead_generated_current_zero hp r R x c a n dmax C M j past
      (hx.digit_eq hp) (hx.bos_eq hp) i
  refine ⟨hold, hnew, fun k => ?_⟩
  refine Fin.lastCases ?_ (fun i => ?_) k
  · have hz : (now (Fin.last N)).value = 0 := funext hnew
    have hv : realVector (0 : Fin p → ℚ) = 0 := by
      ext i
      exact Rat.cast_zero
    rw [hz, hv, norm_zero]
    exact ⟨by norm_num [Good, PEBirthRange.Good], zero_le_one⟩
  · rw [firstHead_old]
    exact hpast i

end Active

section Layers
open I4 I10 J3 J5 PETargetGroup
open PERunTailStability (tailGain normGain writeGain exactPrefixGain roundPrefixGain
  exactPrefix exactCleanupInput exactCleanupGain roundCleanupGain)
variable {d p L : ℕ}

private theorem tailGain_nonneg (eps : ℚ) (heps : 0 < eps) (W : LayerWeights d) :
    0 ≤ tailGain eps W :=
  twoNormGain_nonneg eps _ _ heps.le (matrixBound_nonneg _) (matrixBound_nonneg _)

private theorem prefixGain_nonneg (eps : ℚ) (heps : 0 < eps) (ws : List (LayerWeights d)) :
    0 ≤ exactPrefixGain eps ws := by
  induction ws with
  | nil => exact zero_le_one
  | cons W ws ih => exact mul_nonneg ih (tailGain_nonneg eps heps W)

private theorem exactNormalize_uniform [NeZero d] (eps : ℚ) (heps : 0 < eps)
    (x y : EuclideanSpace ℝ (Fin d)) :
    dist (exactNormalize eps x) (exactNormalize eps y) ≤ (normGain eps : ℝ) * dist x y := by
  have he : 0 < (eps : ℝ) := by exact_mod_cast heps
  refine (exactNormalize_dist_le _ he x y).trans ?_
  rw [div_eq_inv_mul]
  simpa only [normGain, Rat.cast_max, Rat.cast_one, Rat.cast_div, one_div, Rat.cast_inv] using
    mul_le_mul_of_nonneg_right (invSqrt_le_rational eps he) (dist_nonneg (x := x) (y := y))
def planAtRow (a n i dmax : ℕ) (C : ℚ) (M : Fin L → ℚ) (j : Fin L) : ℕ × ℚ :=
  headWritePlan true (rowPrecision a 1 n i) dmax C M j

/-- Execute the exact rational FFNs between the actual J.5
work-grid normalizations. Layer indices choose the row's plans. -/
def rationalPrefix (eps : ℚ) (a n i dmax : ℕ) (C : ℚ) (M : Fin L → ℚ) :
    List (LayerWeights d × Fin L) → (Fin d → ℚ) → (Fin d → ℚ)
  | [], x => x
  | (W,j) :: ws, x =>
    rationalPrefix eps a n i dmax C M ws
      (rationalLayerTail W (LayerBiases.zero _) eps (planAtRow a n i dmax C M j) false x)

def rationalCleanupInput (eps : ℚ) (a n i dmax : ℕ) (C : ℚ) (M : Fin L → ℚ)
    (ws : List (LayerWeights d × Fin L)) (last : Fin L) (x : Fin d → ℚ) : Fin d → ℚ :=
  normalizeWithPlan (planAtRow a n i dmax C M last) false eps
    (rationalPrefix eps a n i dmax C M ws x)

private theorem budget_le_rowUnit (a n i dmax : ℕ) (C : ℚ) (M : Fin L → ℚ) (j : Fin L)
    (hC : 1 ≤ C) (hM : ∀ j, 1 ≤ M j) :
    ((planAtRow a n i dmax C M j).2 : ℝ) ≤ (rowUnit (rowPrecision a 1 n i) : ℝ) := by
  let q := rowPrecision a 1 n i
  have hC0 : 0 < C := zero_lt_one.trans_le hC
  have hrow : 0 ≤ rowUnit q := by unfold rowUnit; positivity
  have hτ : peBudget q C (M j) ≤ rowUnit q := by
    unfold peBudget
    exact (div_le_self (by positivity : 0 ≤ rowUnit q / 2 / C) (hM j)).trans
      ((div_le_self (by positivity : 0 ≤ rowUnit q / 2) hC).trans
        (div_le_self hrow (by norm_num)))
  exact_mod_cast hτ

private theorem rationalTail_local [NeZero d] (W : LayerWeights d) (eps : ℚ)
    (a n i dmax : ℕ) (C : ℚ) (M : Fin L → ℚ) (j : Fin L) (x : Fin d → ℚ)
    (hdmax : d ≤ dmax) (heps : 0 < eps) (hC : 1 ≤ C) (hM : ∀ j, 1 ≤ M j) :
    dist (realVector (rationalLayerTail W (LayerBiases.zero _) eps
      (planAtRow a n i dmax C M j) false x))
      (exactLayerTail W (LayerBiases.zero _) eps (realVector x)) ≤
      (writeGain eps W : ℝ) * (rowUnit (rowPrecision a 1 n i) : ℝ) := by
  let τ : ℝ := (planAtRow a n i dmax C M j).2
  let δ : ℝ := rowUnit (rowPrecision a 1 n i)
  let G : ℝ := residualGain (matrixBound W.W1) (matrixBound W.W2)
  have he : 0 < (eps : ℝ) := by exact_mod_cast heps
  have hδ : 0 ≤ δ := by dsimp [δ, rowUnit]; positivity
  have hG : 0 ≤ G := by
    have hW1 := matrixBound_nonneg W.W1
    have hW2 := matrixBound_nonneg W.W2
    dsimp only [G]
    exact_mod_cast (show 0 ≤ residualGain (matrixBound W.W1) (matrixBound W.W2) from
      by unfold residualGain; positivity)
  have hτ : τ ≤ δ := budget_le_rowUnit a n i dmax C M j hC hM
  have hlocal := rationalLayerTail_error W (LayerBiases.zero _) true a 1 n i dmax C M j
    false eps x hdmax heps (zero_lt_one.trans_le hC) (fun k => zero_lt_one.trans_le (hM k))
  change _ ≤ τ + G * τ / Real.sqrt eps at hlocal
  have hExtra : G * τ / Real.sqrt eps ≤ G * δ * (normGain eps : ℝ) := by
    rw [div_eq_mul_one_div]
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hτ hG)
      (by positivity : 0 ≤ (1:ℝ) / Real.sqrt eps)).trans ?_
    have hg : (1:ℝ) / Real.sqrt eps ≤ (normGain eps : ℝ) := by
      simpa only [normGain, Rat.cast_max, Rat.cast_one, Rat.cast_div] using
        invSqrt_le_rational eps he
    exact mul_le_mul_of_nonneg_left hg (mul_nonneg hG hδ)
  refine hlocal.trans ((add_le_add hτ hExtra).trans_eq ?_)
  dsimp only [G, δ, writeGain]
  push_cast
  ring

/-- Mixed comparison at an arbitrary row. The first summand propagates the
incoming error and the second collects the new work-grid errors. -/
theorem rationalPrefix_dist_le [NeZero d] (eps : ℚ) (a n i dmax : ℕ)
    (C : ℚ) (M : Fin L → ℚ) (ws : List (LayerWeights d × Fin L))
    (x : Fin d → ℚ) (y : EuclideanSpace ℝ (Fin d))
    (hdmax : d ≤ dmax) (heps : 0 < eps) (hC : 1 ≤ C) (hM : ∀ j, 1 ≤ M j) :
    dist (realVector (rationalPrefix eps a n i dmax C M ws x))
      (exactPrefix eps (ws.map Prod.fst) y) ≤
      (exactPrefixGain eps (ws.map Prod.fst) : ℝ) * dist (realVector x) y +
        (roundPrefixGain eps (ws.map Prod.fst) : ℝ) * (rowUnit (rowPrecision a 1 n i) : ℝ) := by
  induction ws generalizing x y with
  | nil => simp [rationalPrefix, exactPrefix, exactPrefixGain, roundPrefixGain]
  | cons stage ws ih =>
    obtain ⟨W,j⟩ := stage
    let x' := rationalLayerTail W (LayerBiases.zero _) eps (planAtRow a n i dmax C M j) false x
    let y' := exactLayerTail W (LayerBiases.zero _) eps y
    let δ : ℝ := rowUnit (rowPrecision a 1 n i)
    let a' : ℝ := exactPrefixGain eps (ws.map Prod.fst)
    let b' : ℝ := roundPrefixGain eps (ws.map Prod.fst)
    have ha' : 0 ≤ a' := by dsimp only [a']; exact_mod_cast prefixGain_nonneg eps heps _
    have hstep : dist (realVector x') y' ≤
        (writeGain eps W : ℝ) * δ + (tailGain eps W : ℝ) * dist (realVector x) y :=
      (dist_triangle _ (exactLayerTail W (LayerBiases.zero _) eps (realVector x)) _).trans
        (add_le_add (rationalTail_local W eps a n i dmax C M j x hdmax heps hC hM)
          (exactLayerTail_dist_le W (LayerBiases.zero _) eps heps (realVector x) y))
    refine (ih x' y').trans ((add_le_add (mul_le_mul_of_nonneg_left hstep ha') (le_refl (b' * δ))).trans_eq ?_)
    simp only [List.map_cons, exactPrefixGain, roundPrefixGain, Rat.cast_mul, Rat.cast_add]
    dsimp only [δ, a', b']
    ring

/-- Mixed error at the last FFN entrance, including its actual J.5
first normalization at arbitrary generated position i. -/
theorem rationalCleanupInput_dist_le [NeZero d] (eps : ℚ) (a n i dmax : ℕ)
    (C : ℚ) (M : Fin L → ℚ) (ws : List (LayerWeights d × Fin L)) (last : Fin L)
    (x : Fin d → ℚ) (y : EuclideanSpace ℝ (Fin d))
    (hdmax : d ≤ dmax) (heps : 0 < eps) (hC : 1 ≤ C) (hM : ∀ j, 1 ≤ M j) :
    dist (realVector (rationalCleanupInput eps a n i dmax C M ws last x))
      (exactCleanupInput eps (ws.map Prod.fst) y) ≤
      (exactCleanupGain eps (ws.map Prod.fst) : ℝ) * dist (realVector x) y +
        (roundCleanupGain eps (ws.map Prod.fst) : ℝ) * (rowUnit (rowPrecision a 1 n i) : ℝ) := by
  let x' := rationalPrefix eps a n i dmax C M ws x
  let y' := exactPrefix eps (ws.map Prod.fst) y
  let δ : ℝ := rowUnit (rowPrecision a 1 n i)
  have hnorm : (0 : ℝ) ≤ (normGain eps : ℝ) := by
    exact_mod_cast (show 0 ≤ normGain eps from zero_le_one.trans (le_max_left _ _))
  have hLoc := normalizeWithPlan_error true a 1 n i dmax C M last false eps x'
    hdmax heps (zero_lt_one.trans_le hC) (fun k => zero_lt_one.trans_le (hM k))
  have hδ := budget_le_rowUnit a n i dmax C M last hC hM
  have hmix := (exactNormalize_uniform eps heps (realVector x') y').trans
    (mul_le_mul_of_nonneg_left (rationalPrefix_dist_le eps a n i dmax C M ws x y hdmax heps hC hM) hnorm)
  refine (dist_triangle _ (exactNormalize eps (realVector x')) _).trans
    ((add_le_add (hLoc.trans hδ) hmix).trans_eq ?_)
  dsimp only [exactCleanupGain, roundCleanupGain, δ]
  push_cast
  ring

private theorem realVector_shifted (x : Fin (p+p) → ℚ) (c : ℚ) :
    realVector (PEGeometricNumeric.shifted x c) =
      PERunHeadStability.shifted (realVector x) (c : ℝ) := by
  ext i
  exact Rat.cast_add _ _

/-- The actual J.5 head can allocate using the model value radius at
this row. Its fresh write error uses radius one instead, since the
actual raw input lanes are zero and all old values have norm at most one. -/
theorem generatedHead_error {N : ℕ} (hp : 3 ≤ p) (r : ℕ) (R : ℚ)
    (x : Fin (p+p) → ℚ) (c : ℚ) (a n dmax : ℕ)
    (C : ℕ → ℚ) (M : ℕ → Fin L → ℚ) (j : Fin L) (past : Fin N → KV p p)
    (hmax : p ≤ dmax) (hC : 1 ≤ C (N+1)) (hM : ∀ j, 1 ≤ M (N+1) j)
    (hR : 0 ≤ R) (hOld : ∀ t, ‖realVector (past t).value‖ ≤ 1)
    (hd : x (Fin.castAdd p (PEGeometricNumeric.digitSlot hp)) =
      x (Fin.natAdd p (PEGeometricNumeric.digitSlot hp)))
    (hb : x (Fin.castAdd p (PEGeometricNumeric.bosSlot hp)) =
      x (Fin.natAdd p (PEGeometricNumeric.bosSlot hp))) :
    dist (realVector (firstHead hp r R x c a n dmax C M j past).2)
      (PERunHeadStability.activeHead hp r past (realVector x) (c : ℝ)) ≤
      (2 + 2 * (r : ℝ)) * (rowUnit (rowPrecision a 1 n (N+1)) : ℝ) := by
  let W := PEGeometricNumeric.weights hp r
  let z := PEGeometricNumeric.shifted x c
  let qry : Fin p → ℚ := projectQuery W z
  let fresh : KV p p := projectKV W z
  let plan := planAtRow a n (N+1) dmax (C (N+1)) (M (N+1)) j
  let stored := writeCache plan.1 past fresh
  let τ := plan.2
  let σ := 1 / Real.sqrt (p : ℝ)
  let V := (W.bounds R).V
  have hp0 : 0 < p := by omega
  have hτ : 0 < τ := by
    change 0 < peBudget _ _ _
    have hC0 := zero_lt_one.trans_le hC
    have hM0 := zero_lt_one.trans_le (hM j)
    unfold peBudget rowUnit
    positivity
  have hV : (1 : ℝ) ≤ (V : ℝ) := by
    have hprod := mul_nonneg (matrixBound_nonneg W.WV) hR
    have hbias := biasBound_nonneg W.bV
    exact_mod_cast (show (1 : ℚ) ≤ V by
      change 1 ≤ affineRadius W.WV W.bV R 1
      unfold affineRadius
      linarith)
  have hzero : fresh.value = 0 := by
    funext i
    change (projectKV (PEGeometricNumeric.weights hp r) (PEGeometricNumeric.shifted x c)).value i = 0
    rw [PEGeometricNumeric.projectValue_halfDiff]
    simp [PECleanupQ.halfDiffQ, hd, hb]
  have hzero' : (roundKV plan.1 fresh).value = 0 := by
    ext i
    simp [roundKV, hzero]
  have hrealzero : realVector (0 : Fin p → ℚ) = 0 := by
    ext i
    exact Rat.cast_zero
  have hOldExact (t : Fin (N+1)) : ‖realVector (idealCache past fresh t).value‖ ≤ 1 := by
    refine Fin.lastCases ?_ (fun k => ?_) t
    · rw [idealCache_current, hzero, hrealzero, norm_zero]
      exact zero_le_one
    · simpa only [idealCache_old] using hOld k
  have hStored (t : Fin (N+1)) : ‖realVector (stored t).value‖ ≤ (V : ℝ) := by
    refine Fin.lastCases ?_ (fun k => ?_) t
    · rw [show stored = writeCache plan.1 past fresh from rfl, writeCache_current, hzero',
        hrealzero, norm_zero]
      exact zero_le_one.trans hV
    · simpa only [stored, writeCache_old] using (hOld k).trans hV
  have hqry : ‖realVector qry‖ ≤ (r : ℝ) := by
    refine (norm_le_sum_abs (fun k : Fin p => (qry k : ℝ))).trans (le_of_eq ?_)
    have hq (t : Fin p) : qry t = if t = PEGeometricNumeric.digitLane hp then (r : ℚ) else 0 :=
      PEGeometricNumeric.projectQuery_const hp r x c t
    calc
      _ = ∑ t : Fin p, if t = PEGeometricNumeric.digitLane hp then (r : ℝ) else 0 := by
        apply Finset.sum_congr rfl
        intro t _
        by_cases h : t = PEGeometricNumeric.digitLane hp <;> simp [hq, h]
      _ = _ := by simp
  have hσ1 : σ ≤ 1 := (W.scale_bounds hp0).2
  have hGrid : Real.sqrt (p : ℝ) / (2 : ℝ)^plan.1 ≤ (τ : ℝ)/2 :=
    peStorageBits_halfBudget _ _ _ _ _ j hmax (zero_lt_one.trans_le hC)
      (fun t => zero_lt_one.trans_le (hM t))
  have hτ0 : (0 : ℝ) ≤ (τ : ℝ) := by exact_mod_cast hτ.le
  have hRound (u : Fin p → ℚ) :
      dist (realVector (fun t => J1.roundDown plan.1 (u t))) (realVector u) ≤ (τ : ℝ) := by
    change dist (roundedVector plan.1 u) (realVector u) ≤ _
    exact (roundedVector_dist_le _ _).trans (hGrid.trans (by linarith))
  have hWrite := head_error_after_write plan.1 σ r 1 (τ : ℝ) (realVector qry) past fresh
    (by dsimp [σ]; positivity) hqry hOldExact (hRound fresh.key) (hRound fresh.value)
  have hEval := certifiedHead_error τ V qry stored hp0 hτ hStored
  rw [show PERunHeadStability.activeHead hp r past (realVector x) (c : ℝ) =
      readHead σ (realVector qry) (idealCache past fresh) from by
    unfold PERunHeadStability.activeHead
    rw [← realVector_shifted]
    exact exactProjectedHead_realVector W past z]
  have hTotal := (dist_triangle (realVector (certifiedHead τ V qry stored))
    (readHead σ (realVector qry) stored) _).trans (add_le_add hEval hWrite)
  have hg : 1 + 2 * (1 : ℝ) * σ * r ≤ 1 + 2 * (r : ℝ) := by
    have h := mul_le_mul_of_nonneg_right hσ1 (Nat.cast_nonneg r : (0:ℝ) ≤ r)
    linarith only [h]
  have hτδ := budget_le_rowUnit a n (N+1) dmax (C (N+1)) (M (N+1)) j hC hM
  refine hTotal.trans ?_
  calc
    _ ≤ (τ : ℝ) + (1 + 2 * (r : ℝ)) * (τ : ℝ) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_right hg hτ0)
    _ = (2 + 2 * (r : ℝ)) * (τ : ℝ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hτδ (by positivity)

def rationalFirstResidual {N : ℕ} (hp : 5 ≤ p) (r : ℕ) (R : ℚ)
    (x : Fin (p+p) → ℚ) (c : ℚ) (a n dmax : ℕ)
    (C : ℕ → ℚ) (M : ℕ → Fin L → ℚ) (j : Fin L) (past : Fin N → KV p p) : Fin (p+p) → ℚ :=
  let head := (firstHead (by omega) r R x c a n dmax C M j past).2
  PEGeometricLoadQ.attentionResidualQ hp (PEGeometricNumeric.shifted x c)
    (head (PEGeometricNumeric.digitLane (by omega)))
    (head (PEGeometricNumeric.bosLane (by omega)))

/-- B.7 now includes both the actual rational read and the untouched
residual vector. Its numeric gain is independent of the budget radius. -/
theorem rationalFirstResidual_error {N : ℕ} (hp : 5 ≤ p) (r : ℕ) (R : ℚ)
    (x : Fin (p+p) → ℚ) (c : ℚ) (a n dmax : ℕ)
    (C : ℕ → ℚ) (M : ℕ → Fin L → ℚ) (j : Fin L) (past : Fin N → KV p p)
    (hmax : p ≤ dmax) (hC : 1 ≤ C (N+1)) (hM : ∀ j, 1 ≤ M (N+1) j)
    (hR : 0 ≤ R) (hOld : ∀ t, ‖realVector (past t).value‖ ≤ 1)
    (hd : x (Fin.castAdd p (PEGeometricNumeric.digitSlot (by omega))) =
      x (Fin.natAdd p (PEGeometricNumeric.digitSlot (by omega))))
    (hb : x (Fin.castAdd p (PEGeometricNumeric.bosSlot (by omega))) =
      x (Fin.natAdd p (PEGeometricNumeric.bosSlot (by omega)))) :
    dist (realVector (rationalFirstResidual hp r R x c a n dmax C M j past))
      (PERunHeadStability.firstResidual hp r past (realVector x) (c : ℝ)) ≤
      (Real.sqrt ((p+p : ℕ) : ℝ) * 2 * (2 + 2 * (r : ℝ))) *
        (rowUnit (rowPrecision a 1 n (N+1)) : ℝ) := by
  let head := (firstHead (by omega : 3 ≤ p) r R x c a n dmax C M j past).2
  have hcast : realVector (rationalFirstResidual hp r R x c a n dmax C M j past) =
      PERunHeadStability.shifted (realVector x) (c : ℝ) +
        PERunHeadStability.projectObservations hp (realVector head) := by
    unfold rationalFirstResidual realVector
    rw [PEGeometricLoadQ.attentionResidualQ_cast]
    ext i
    exact congrArg (fun z : ℝ => z + _) (Rat.cast_add (x i) c)
  rw [hcast]
  unfold PERunHeadStability.firstResidual
  rw [dist_add_left]
  refine (PERunHeadStability.projectObservations_dist_le hp _ _).trans ?_
  have h := generatedHead_error (by omega : 3 ≤ p) r R x c a n dmax C M j past
    hmax hC hM hR hOld hd hb
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 2))
    (Real.sqrt_nonneg _)).trans_eq (by ring)

/-- Compose the actual numeric head and B.7, four fixed tails and the
cleanup's first J.5 normalization on one generated row. -/
def generatedCleanupInput {N : ℕ} (hp : 5 ≤ p) (r : ℕ) (R eps : ℚ)
    (x : Fin (p+p) → ℚ) (c : ℚ) (a n dmax : ℕ)
    (C : ℕ → ℚ) (M : ℕ → Fin L → ℚ) (j : Fin L) (past : Fin N → KV p p)
    (ws : List (LayerWeights (p+p) × Fin L)) (last : Fin L) : Fin (p+p) → ℚ :=
  rationalCleanupInput eps a n (N+1) dmax (C (N+1)) (M (N+1)) ws last
    (rationalFirstResidual hp r R x c a n dmax C M j past)

/-- A mixed comparison with a clean exact input while retaining the
actual old cache. Both coefficients depend only on fixed matrices and
parameters, with no dependence on position or the key radius. -/
theorem generatedCleanupInput_error {N : ℕ} (hp : 5 ≤ p) (r : ℕ) (R eps : ℚ)
    (x : Fin (p+p) → ℚ) (y : EuclideanSpace ℝ (Fin (p+p))) (c : ℚ) (a n dmax : ℕ)
    (C : ℕ → ℚ) (M : ℕ → Fin L → ℚ) (j : Fin L) (past : Fin N → KV p p)
    (ws : List (LayerWeights (p+p) × Fin L)) (last : Fin L)
    (hr : 0 < r) (hsq : p = r^2) (heps : 0 < eps) (hmax : p+p ≤ dmax)
    (hC : 1 ≤ C (N+1)) (hM : ∀ j, 1 ≤ M (N+1) j)
    (hR : 0 ≤ R) (hOld : ∀ t, ‖realVector (past t).value‖ ≤ 1)
    (hd : x (Fin.castAdd p (PEGeometricNumeric.digitSlot (by omega))) =
      x (Fin.natAdd p (PEGeometricNumeric.digitSlot (by omega))))
    (hb : x (Fin.castAdd p (PEGeometricNumeric.bosSlot (by omega))) =
      x (Fin.natAdd p (PEGeometricNumeric.bosSlot (by omega))))
    (hDigit : A7.halfDiff (WithLp.ofLp y) (PEGeometricNumeric.digitSlot (by omega)) = 0)
    (hBOS : A7.halfDiff (WithLp.ofLp y) (PEGeometricNumeric.bosSlot (by omega)) = 0) :
    let w := ws.map Prod.fst
    let headGain := 1 + 2 * Real.sqrt ((p+p : ℕ) : ℝ) *
      PERunHeadStability.headGain (by omega : 3 ≤ p) r 1
    let headRound := Real.sqrt ((p+p : ℕ) : ℝ) * 2 * (2 + 2 * (r : ℝ))
    dist (realVector (generatedCleanupInput hp r R eps x c a n dmax C M j past ws last))
      (exactCleanupInput eps w (PERunHeadStability.firstResidual hp r past y (c : ℝ))) ≤
      ((exactCleanupGain eps w : ℝ) * headGain) * dist (realVector x) y +
        ((exactCleanupGain eps w : ℝ) * headRound + (roundCleanupGain eps w : ℝ)) *
          (rowUnit (rowPrecision a 1 n (N+1)) : ℝ) := by
  have : NeZero (p+p) := ⟨by omega⟩
  let vQ := rationalFirstResidual hp r R x c a n dmax C M j past
  let vx := PERunHeadStability.firstResidual hp r past (realVector x) (c : ℝ)
  let vy := PERunHeadStability.firstResidual hp r past y (c : ℝ)
  let w := ws.map Prod.fst
  let G : ℝ := exactCleanupGain eps w
  have hG : 0 ≤ G := by
    dsimp only [G]
    exact_mod_cast (show 0 ≤ exactCleanupGain eps w from
      mul_nonneg (zero_le_one.trans (le_max_left _ _)) (prefixGain_nonneg eps heps w))
  have hh := rationalFirstResidual_error hp r R x c a n dmax C M j past
    (show p ≤ dmax by omega) hC hM hR hOld hd hb
  have hi := PERunHeadStability.firstResidual_dist_le hp r hr hsq past
    (realVector x) y (c : ℝ) 1 zero_le_one hOld hDigit hBOS
  have hres := (dist_triangle (realVector vQ) vx vy).trans (add_le_add hh hi)
  dsimp only
  refine (rationalCleanupInput_dist_le eps a n (N+1) dmax (C (N+1)) (M (N+1)) ws last
    vQ vy hmax heps hC hM).trans ?_
  refine (add_le_add (mul_le_mul_of_nonneg_left hres hG) le_rfl).trans_eq ?_
  dsimp only [G, w]
  ring

end Layers

section Write
open A7 PECleanup PEEOSMargins PEFirstFeedback PEOnlineCleanup I4 I10 J5
open PERunFeedback (StoredFields)
variable {p L : ℕ}

def runWrite (l : Layout p) (K eps : ℚ) (z : Fin (p+p) → ℚ)
    (a n i dmax : ℕ) (C : ℕ → ℚ) (M : ℕ → Fin L → ℚ) (last : Fin L) :
    Fin (p+p) → ℚ :=
  cleanupPERow l K eps z a 1 n i dmax C M last

theorem runWrite_fields (l : Layout p) (q : Fin p) (K eps : ℚ)
    (z : Fin (p+p) → ℚ) (a n i dmax : ℕ) (C : ℕ → ℚ) (M : ℕ → Fin L → ℚ)
    (last : Fin L) (ref : V p) (δ : ℝ) (href : Reference l q ref)
    (ha : ¬ kept l l.accept)
    (hc : ∀ k ∈ l.controls, ¬ kept l k ∧ k ≠ l.accept)
    (hlayout : ∀ k, kept l k ∨ k = l.accept ∨ k ∈ l.controls ∨ k = l.run → 5 ≤ k.val)
    (hδ : δ ≤ ref l.carrier / (32 * ((l.controls.card : ℝ) + 1)))
    (he : ∀ k, |(z k : ℝ) - pair ref k| ≤ δ) :
    let y := runWrite l K eps z a n i dmax C M last
    StoredFields l q (fun k => (y k : ℝ)) ∧
      ∀ k : Fin p, k.val < 5 → y (Fin.castAdd p k) = 0 ∧ y (Fin.natAdd p k) = 0 := by
  dsimp only
  let zR : V (p+p) := fun k => (z k : ℝ)
  let s := rowGrid a 1 n i dmax C M
  let y := runWrite l K eps z a n i dmax C M last
  have hp := plateaus_of_physical_error l q zR ref δ href he hδ
  obtain ⟨den, hcast⟩ := cleanupPERow_stored l K eps z a 1 n i dmax C M last
  change (fun k => (y k : ℝ)) = PECleanup.stored l (K : ℝ) zR s den at hcast
  refine ⟨?_, ?_⟩
  · change StoredFields l q (fun k => (y k : ℝ))
    rw [hcast]
    refine ⟨fun k hk => hp.stored_control K s den k (hc k hk).1 (hc k hk).2 hk, ?_, ?_⟩
    · exact stored_boolean l K zR s den l.accept _
        (accept_of_plateau l (halfDiff zR) q ha hp.positive hp.control)
    · intro k hk hka hkc
      have ho := hp.stored_other (K : ℝ) s den k hk hka hkc
      by_cases hrun : k = l.run <;> simpa [base, hrun] using ho
  · intro k hk
    obtain ⟨hpos, hneg⟩ := hp.leading_zero (K : ℝ) s den hlayout k hk
    have hpQ : (y (Fin.castAdd p k) : ℝ) = 0 := (congrFun hcast _).trans hpos
    have hnQ : (y (Fin.natAdd p k) : ℝ) = 0 := (congrFun hcast _).trans hneg
    exact ⟨by exact_mod_cast hpQ, by exact_mod_cast hnQ⟩

theorem runWrite_comparison_error (l : Layout p) (K eps : ℚ)
    (z : Fin (p+p) → ℚ) (a n i dmax : ℕ) (C : ℕ → ℚ) (M : ℕ → Fin L → ℚ)
    (last : Fin L) :
    let y := runWrite l K eps z a n i dmax C M last
    dist (WithLp.toLp 2 (comparison (fun k => (y k : ℝ))) : EuclideanSpace ℝ (Fin (p+p)))
      (realVector y) ≤ Real.sqrt (p+p : ℕ) * (rowUnit (rowPrecision a 1 n i) : ℝ) := by
  dsimp only
  refine PEFirstBlockError.euclidean_le_of_coordinate_le _ _ _ ?_ ?_
  · rw [rowUnit, Rat.cast_div, Rat.cast_one, Rat.cast_pow, Rat.cast_ofNat]
    positivity
  · exact cleanupPERow_comparison_error l K eps z a 1 n i dmax C M last

/-- The final-write error depends on the last-FFN entrance error, at this
row's own precision and norm budget. -/
theorem runWrite_error (l : Layout p) (q : Fin p) (K eps : ℚ)
    (z : Fin (p+p) → ℚ) (a n i dmax : ℕ) (C : ℕ → ℚ) (M : ℕ → Fin L → ℚ)
    (last : Fin L) (ref : V p) (δ : ℝ) (hd : 0 < p+p) (hmax : p+p ≤ dmax)
    (heps : 0 < eps) (hC : 0 < C i) (hM : ∀ k, 0 < M i k)
    (href : Reference l q ref) (ha : ¬ kept l l.accept)
    (haRef : ref l.accept = if q ∈ l.accepting then ref l.carrier else 0)
    (hδ : δ ≤ ref l.carrier / (32 * ((l.controls.card : ℝ) + 1)))
    (he : ∀ k, |(z k : ℝ) - pair ref k| ≤ δ) :
    dist (realVector (runWrite l K eps z a n i dmax C M last))
      (exactNormalize eps (WithLp.toLp 2 ((K : ℝ) • pair ref))) ≤
      (peBudget (rowPrecision a 1 n i) (C i) (M i last) : ℝ) +
        Real.sqrt (p+p : ℕ) * (|(K : ℝ)| * δ) / Real.sqrt eps := by
  have : NeZero (p+p) := ⟨hd.ne'⟩
  let x := residual l (K : ℝ) (fun k => (z k : ℝ))
  let target := (K : ℝ) • pair ref
  have hδ0 := (abs_nonneg _).trans (he (⟨0, hd⟩ : Fin (p+p)))
  have hdist := PEFirstBlockError.euclidean_le_of_coordinate_le x target
    (|(K : ℝ)| * δ) (mul_nonneg (abs_nonneg _) hδ0)
    (PEEOSFinalWriteError.cleanupResidual_error l q _ ref δ K href ha haRef hδ he)
  have hexact := exactNormalize_dist_le (eps : ℝ) (by exact_mod_cast heps)
    (WithLp.toLp 2 x) (WithLp.toLp 2 target)
  have hwrite := cleanupPERow_error l K eps z a 1 n i dmax C M last hd hmax heps hC hM
  exact (dist_triangle _ (exactNormalize eps (WithLp.toLp 2 x)) _).trans
    (add_le_add hwrite (hexact.trans (div_le_div_of_nonneg_right hdist (Real.sqrt_nonneg _))))

/-- Under the exact carrier margin, the same last-FFN entrance certificate
bounds the actual new carrier and both stack ratios relative to the branch. -/
theorem runWrite_ratios [NeZero p] (l : Layout p) (q : Fin p) (K eps : ℚ)
    (z : Fin (p+p) → ℚ) (a n i dmax : ℕ) (C : ℕ → ℚ) (M : ℕ → Fin L → ℚ)
    (last : Fin L) (ref : V p) (δ left right : ℝ) (hmax : p+p ≤ dmax)
    (heps : 0 < eps) (hC : 0 < C i) (hM : ∀ k, 0 < M i k)
    (href : Reference l q ref) (ha : ¬ kept l l.accept)
    (haRef : ref l.accept = if q ∈ l.accepting then ref l.carrier else 0)
    (hleft : ref l.leftStack = ref l.carrier * left)
    (hright : ref l.rightStack = ref l.carrier * right)
    (hl : |left| ≤ 1) (hr : |right| ≤ 1)
    (hδ : δ ≤ ref l.carrier / (32 * ((l.controls.card : ℝ) + 1)))
    (he : ∀ k, |(z k : ℝ) - pair ref k| ≤ δ) :
    let κ := scale eps 1 (K : ℝ) (halfMoment ref) * ref l.carrier
    let η := (peBudget (rowPrecision a 1 n i) (C i) (M i last) : ℝ) +
      Real.sqrt (p+p : ℕ) * (|(K : ℝ)| * δ) / Real.sqrt eps
    let y : V (p+p) := fun k => (runWrite l K eps z a n i dmax C M last k : ℝ)
    1/2 ≤ κ → η ≤ 1/4 →
      1/4 ≤ positive y l.carrier ∧
      |positive y l.leftStack / positive y l.carrier - left| ≤ 8*η ∧
      |positive y l.rightStack / positive y l.carrier - right| ≤ 8*η := by
  dsimp only
  intro hκ hη
  have hd : 0 < p+p := by have := Nat.pos_of_ne_zero (NeZero.ne p); omega
  let γ := scale eps 1 (K : ℝ) (halfMoment ref)
  let η := (peBudget (rowPrecision a 1 n i) (C i) (M i last) : ℝ) +
    Real.sqrt (p+p : ℕ) * (|(K : ℝ)| * δ) / Real.sqrt eps
  let y := runWrite l K eps z a n i dmax C M last
  have hout := runWrite_error l q K eps z a n i dmax C M last ref δ hd hmax heps hC hM
    href ha haRef hδ he
  have hscale : exactNormalize eps (WithLp.toLp 2 ((K : ℝ) • pair ref)) =
      (WithLp.toLp 2 (γ • pair ref) : EuclideanSpace ℝ (Fin (p+p))) :=
    congrArg (WithLp.toLp 2) (paired_layerNorm ref eps 1 (K : ℝ))
  rw [hscale] at hout
  have hcoord (k : Fin p) : |positive (fun j => (y j : ℝ)) k - γ * ref k| ≤ η := by
    have h := (PiLp.dist_apply_le (realVector y)
      (WithLp.toLp 2 (γ • pair ref) : EuclideanSpace ℝ (Fin (p+p))) (Fin.castAdd p k)).trans hout
    simpa only [Real.dist_eq, realVector, PiLp.toLp_apply, Pi.smul_apply, smul_eq_mul,
      pair, Fin.append_left, positive] using h
  exact output_handoff l _ (γ * ref l.carrier) left right η hκ hη hl hr
    (hcoord l.carrier)
    (by simpa only [hleft, ← mul_assoc] using hcoord l.leftStack)
    (by simpa only [hright, ← mul_assoc] using hcoord l.rightStack)

end Write

end CoconutDecember.PET1LinearRecognition.LinearStep

namespace CoconutDecember.PET1LinearRecognition.LinearStep

/-! K.2. The linear row unit is exactly the geometric majorant at
exponent n+i+2. A fixed guard handles the plateau and write margins.
The stack length after t transitions is at most n+2t. -/

open J5 I4 PEB4CompactRuleWiring PEFixedMachine
open PET1StandardRun.StandardGuard (radiusQ radiusQ_pos cast_radiusQ)
open PET1StandardRun.RationalRun (generalInputGain generalRoundGain)
open PET1StandardRun.RationalRun.GeneralGuard (deltaBound etaBound cleanupEnvelope_le
  outputEnvelope_le runCoefficient runCoefficient_pos)
open PERunPrecision (cleanupEnvelope outputEnvelope cleanupEnvelope_nonneg outputEnvelope_nonneg)
open PEB4LinearPrecision (weightedRowUnits_sum_le)

variable {q m : ℕ}

noncomputable section

def rowErrorUnit (a n i : ℕ) : ℝ := (rowUnit (rowPrecision a 1 n i) : ℝ)

theorem rowErrorUnit_eq (a n i : ℕ) :
    rowErrorUnit a n i = 1 / (2 : ℝ) ^ (a * (n+i+2)) := by
  simp only [rowErrorUnit, rowUnit, rowPrecision, Rat.cast_div, Rat.cast_one, Rat.cast_pow,
    Rat.cast_ofNat, pow_one]

theorem rowErrorUnit_nonneg (a n i : ℕ) : 0 ≤ rowErrorUnit a n i := by
  rw [rowErrorUnit_eq]
  positivity

theorem rowErrorUnit_le (a₀ a n i : ℕ) (ha : a₀ ≤ a) :
    rowErrorUnit a n i ≤ 1 / (2 : ℝ)^a₀ := by
  rw [rowErrorUnit_eq]
  apply one_div_le_one_div_of_le (by positivity)
  apply pow_le_pow_right₀ (by norm_num)
  exact ha.trans (by
    have h : 1 ≤ n+i+2 := by omega
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left a h)

def cleanupDelta (A D : ℝ) (p a n i : ℕ) : ℝ :=
  max 0 A * (Real.sqrt (p+p : ℕ) * rowErrorUnit a n (i-1)) +
    max 0 D * rowErrorUnit a n i

/-- Instantiate the first bound with the opposite-pair storage defect of
the preceding row, and the second with the actual J.5 entrance comparison. -/
theorem entrance_error_le (A D r e : ℝ) (p a n i : ℕ) (hr₀ : 0 ≤ r)
    (hr : r ≤ Real.sqrt (p+p : ℕ) * rowErrorUnit a n (i-1))
    (he : e ≤ A*r + D*rowErrorUnit a n i) :
    e ≤ cleanupDelta A D p a n i := by
  unfold cleanupDelta
  exact he.trans (add_le_add
    ((mul_le_mul_of_nonneg_right (le_max_right 0 A) hr₀).trans
      (mul_le_mul_of_nonneg_left hr (le_max_left 0 A)))
    (mul_le_mul_of_nonneg_right (le_max_right 0 D) (rowErrorUnit_nonneg a n i)))

def cleanupEta (p a n i : ℕ) (C M K eps : ℚ) (δ : ℝ) : ℝ :=
  (peBudget (rowPrecision a 1 n i) C M : ℝ) +
    Real.sqrt (p+p : ℕ) * (|(K : ℝ)| * δ) / Real.sqrt eps

theorem cleanup_delta_le (A D : ℝ) (p a n i : ℕ) :
    cleanupDelta A D p a n i ≤
      cleanupEnvelope A D p * (rowErrorUnit a n (i-1) + rowErrorUnit a n i) := by
  have hA : 0 ≤ max 0 A * Real.sqrt (p+p : ℕ) :=
    mul_nonneg (le_max_left _ _) (Real.sqrt_nonneg _)
  have hD : 0 ≤ max 0 D := le_max_left _ _
  have hcross₁ := mul_nonneg hA (rowErrorUnit_nonneg a n i)
  have hcross₂ := mul_nonneg hD (rowErrorUnit_nonneg a n (i-1))
  unfold cleanupDelta cleanupEnvelope
  nlinarith only [hcross₁, hcross₂]

/-- Fixed coefficients suffice even with evaluated row-dependent J.5/J.6 budgets. -/
theorem cleanup_eta_le (A D : ℝ) (p a n i : ℕ) (C M K eps : ℚ)
    (hC : 1 ≤ C) (hM : 1 ≤ M) :
    cleanupEta p a n i C M K eps (cleanupDelta A D p a n i) ≤
      outputEnvelope A D p K eps * (rowErrorUnit a n (i-1) + rowErrorUnit a n i) := by
  let q := rowPrecision a 1 n i
  have hC' : 0 ≤ C := zero_le_one.trans hC
  have hτQ : peBudget q C M ≤ rowUnit q := by
    have hu : 0 ≤ rowUnit q := by unfold rowUnit; positivity
    unfold peBudget
    exact (div_le_self (by positivity : 0 ≤ rowUnit q / 2 / C) hM).trans
      ((div_le_self (by positivity : 0 ≤ rowUnit q / 2) hC).trans
        (div_le_self hu (by norm_num)))
  have hτ : (peBudget q C M : ℝ) ≤ rowErrorUnit a n i := by
    unfold rowErrorUnit
    exact_mod_cast hτQ
  let S := rowErrorUnit a n (i-1) + rowErrorUnit a n i
  let g := Real.sqrt (p+p : ℕ) * |(K : ℝ)| / Real.sqrt eps
  have hg : 0 ≤ g := by dsimp [g]; positivity
  have hτS : (peBudget q C M : ℝ) ≤ S :=
    hτ.trans (by dsimp only [S]; linarith only [rowErrorUnit_nonneg a n (i-1)])
  change (peBudget q C M : ℝ) +
      Real.sqrt (p+p : ℕ) * (|(K : ℝ)| * _) / Real.sqrt eps ≤ _
  calc
    _ = (peBudget q C M : ℝ) + g * cleanupDelta A D p a n i := by
      dsimp only [g]
      ring
    _ ≤ S + g * (cleanupEnvelope A D p * S) :=
      add_le_add hτS (mul_le_mul_of_nonneg_left (cleanup_delta_le A D p a n i) hg)
    _ = _ := by unfold outputEnvelope; dsimp only [g, S]; ring

end

noncomputable def generalDelta (program : PEFixedMachine.Program q m) (eps : ℚ) (a n i : Nat) :=
  cleanupDelta (generalInputGain program eps) (generalRoundGain program eps) (width q m) a n i

noncomputable def generalEta (program : PEFixedMachine.Program q m) (eps : ℚ) (a n i : Nat) (C M : ℚ) :=
  cleanupEta (width q m) a n i C M (PET1RationalEps.gain q m eps) eps (generalDelta program eps a n i)

def GeneralPrecise (program : PEFixedMachine.Program q m) (eps : ℚ) (a : Nat) : Prop :=
  ∀ n i (C M : ℚ), 1 ≤ C → 1 ≤ M → ∀ γ : ℝ, 0 < γ → γ⁻¹^2 ≤ 1 + 3*(eps : ℝ) →
    generalDelta program eps a n i ≤ γ / (32 * (((layout program).controls.card : ℝ) + 1)) ∧
      generalEta program eps a n i C M ≤ 1/4

noncomputable def runCharge (C : ℝ) (m a n t : ℕ) : ℝ :=
  C * ((PETargetDetect.stackBase m : ℝ)^(n+2*(t+1)+2) *
    (rowErrorUnit a n (n+2+t) + rowErrorUnit a n (n+2+t+1)))

private def plateau (program : Program q m) (eps : ℚ) : ℚ :=
  1 / ((2+3*eps) * (32*(((layout program).controls.card : ℚ)+1)))

private theorem plateau_pos (program : Program q m) (eps : ℚ) (he : 0 < eps) :
    0 < plateau program eps := by unfold plateau; positivity

theorem eta_nonneg (program : Program q m) (eps : ℚ) (he : 0 < eps) : 0 ≤ etaBound program eps := by
  have h := (outputEnvelope_nonneg ..).trans (outputEnvelope_le program eps he)
  exact_mod_cast h

theorem run_precise (program : Program q m) (eps : ℚ) (he : 0 < eps) (a : ℕ) (ha : runCoefficient program eps ≤ a) :
    GeneralPrecise program eps a := by
  have hδ : guardBits (2 * deltaBound program eps / plateau program eps) ≤ a :=
    (le_max_left _ _).trans ha
  have hη : guardBits (8 * etaBound program eps) ≤ a :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ha)
  have hδpow : 2 * (deltaBound program eps : ℝ) / (plateau program eps : ℝ) ≤ (2 : ℝ)^a := by
    exact_mod_cast (guardBits_le_iff _ _).mp hδ
  have hηpow : 8 * (etaBound program eps : ℝ) ≤ (2 : ℝ)^a := by
    exact_mod_cast (guardBits_le_iff _ _).mp hη
  have hδpos : 0 < (plateau program eps : ℝ) := by exact_mod_cast plateau_pos program eps he
  have hδnonneg : 0 ≤ (deltaBound program eps : ℝ) := (cleanupEnvelope_nonneg ..).trans (cleanupEnvelope_le program eps)
  have hηnonneg : 0 ≤ (etaBound program eps : ℝ) := by exact_mod_cast eta_nonneg program eps he
  intro n i C M hC hM γ hγ hγsq
  have her : 0 < (eps : ℝ) := by exact_mod_cast he
  have hinv : γ⁻¹ ≤ 2+3*(eps : ℝ) := by nlinarith only [sq_nonneg (γ⁻¹-1/2), hγsq]
  have hscale : 1 / (2+3*(eps : ℝ)) ≤ γ := by
    have h := mul_le_mul_of_nonneg_right hinv hγ.le
    rw [inv_mul_cancel₀ hγ.ne'] at h
    exact (div_le_iff₀ (by positivity)).mpr (by linarith only [h, mul_comm γ (2+3*(eps : ℝ))])
  let S := rowErrorUnit a n (i-1) + rowErrorUnit a n i
  have hS0 : 0 ≤ S := add_nonneg (rowErrorUnit_nonneg ..) (rowErrorUnit_nonneg ..)
  have hS : S ≤ 2 * (1 / (2 : ℝ)^a) := by
    have h := add_le_add (rowErrorUnit_le a a n (i-1) le_rfl) (rowErrorUnit_le a a n i le_rfl)
    dsimp only [S]
    linarith only [h]
  have hmargin : (plateau program eps : ℝ) ≤ γ / (32 * (((layout program).controls.card : ℝ)+1)) := by
    calc
      _ = (1/(2+3*(eps : ℝ))) / (32 * (((layout program).controls.card : ℝ)+1)) := by
        unfold plateau
        push_cast
        rw [div_div]
      _ ≤ _ := div_le_div_of_nonneg_right hscale (by positivity)
  have hbudget := PET1RationalEps.dyadic_mul_le_of_guard hδpos hδpow
  have hwrite : (2 * (etaBound program eps : ℝ)) * (1 / (2 : ℝ)^a) ≤ 1/4 := by
    apply PET1RationalEps.dyadic_mul_le_of_guard (by norm_num)
    linarith only [hηpow]
  change cleanupDelta (generalInputGain program eps) (generalRoundGain program eps) (width q m) a n i ≤ _ ∧
    cleanupEta (width q m) a n i C M (PET1RationalEps.gain q m eps) eps
      (cleanupDelta (generalInputGain program eps) (generalRoundGain program eps) (width q m) a n i) ≤ 1/4
  constructor
  · calc
      _ ≤ cleanupEnvelope (generalInputGain program eps) (generalRoundGain program eps) (width q m) * S :=
        cleanup_delta_le ..
      _ ≤ (deltaBound program eps : ℝ) * S :=
        mul_le_mul_of_nonneg_right (cleanupEnvelope_le program eps) hS0
      _ ≤ (2 * (deltaBound program eps : ℝ)) * (1 / (2 : ℝ)^a) := by
        rw [mul_comm 2 (deltaBound program eps : ℝ), mul_assoc]
        exact mul_le_mul_of_nonneg_left hS hδnonneg
      _ ≤ _ := hbudget.trans hmargin
  · calc
      _ ≤ outputEnvelope (generalInputGain program eps) (generalRoundGain program eps) (width q m)
            (PET1RationalEps.gain q m eps) eps * S :=
        cleanup_eta_le _ _ _ _ _ _ _ _ _ _ hC hM
      _ ≤ (etaBound program eps : ℝ) * S :=
        mul_le_mul_of_nonneg_right (outputEnvelope_le program eps he) hS0
      _ ≤ (2 * (etaBound program eps : ℝ)) * (1 / (2 : ℝ)^a) := by
        rw [mul_comm 2 (etaBound program eps : ℝ), mul_assoc]
        exact mul_le_mul_of_nonneg_left hS hηnonneg
      _ ≤ _ := hwrite

theorem run_charge_sum (program : Program q m) (eps : ℚ) (he : 0 < eps) (a n t : ℕ)
    (ha : runCoefficient program eps ≤ a) :
    (∑ j ∈ Finset.range t, runCharge (8*(etaBound program eps : ℝ)) m a n j) ≤
      PERunStep.stackRadius m / 2 := by
  have hB : 1 ≤ (PETargetDetect.stackBase m : ℚ) := by
    unfold PETargetDetect.stackBase
    linarith [Nat.cast_nonneg (α := ℚ) m]
  have hC : 0 ≤ 8*etaBound program eps := mul_nonneg (by norm_num) (eta_nonneg program eps he)
  have htol : 0 < radiusQ m / 2 := half_pos (radiusQ_pos m)
  have hw := weightedRowUnits_sum_le (PETargetDetect.stackBase m)
    (8*etaBound program eps) (radiusQ m / 2) hB hC htol a n (n+2) t
    ((le_max_right _ _).trans ((le_max_right _ _).trans ha)) le_rfl
  have castB : ((PETargetDetect.stackBase m : ℚ) : ℝ) = PETargetDetect.stackBase m := by
    unfold PETargetDetect.stackBase
    push_cast
    rfl
  have hExp (j : ℕ) : n+2*(j+1)+2 = n+2*j+4 := by omega
  simpa only [runCharge, rowErrorUnit, hExp, castB, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_div,
    cast_radiusQ, Finset.mul_sum] using hw

theorem ratioCharge (program : Program q m) (eps : ℚ) (he : 0 < eps) (a n t : ℕ) (C M : ℚ)
    (hC : 1 ≤ C) (hM : 1 ≤ M) :
    8*generalEta program eps a n (n+2+t+1) C M ≤ 8*(etaBound program eps : ℝ) *
      (rowErrorUnit a n (n+2+t) + rowErrorUnit a n (n+2+t+1)) := by
  have h := cleanup_eta_le (generalInputGain program eps) (generalRoundGain program eps)
    (width q m) a n (n+2+t+1) C M (PET1RationalEps.gain q m eps) eps hC hM
  have hu := add_nonneg (rowErrorUnit_nonneg a n (n+2+t)) (rowErrorUnit_nonneg a n (n+2+t+1))
  calc
    _ ≤ 8 * ((etaBound program eps : ℝ) * (rowErrorUnit a n (n+2+t) + rowErrorUnit a n (n+2+t+1))) :=
      mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_right (outputEnvelope_le program eps he) hu)) (by norm_num)
    _ = _ := by ring

theorem coefficient_spec (program : Program q m) (eps : ℚ) (he : 0 < eps) (a : ℕ)
    (ha : runCoefficient program eps ≤ a) : GeneralPrecise program eps a ∧
      ∀ n t, (∑ j ∈ Finset.range t, runCharge (8*(etaBound program eps : ℝ)) m a n j) ≤ PERunStep.stackRadius m / 2 :=
  ⟨run_precise program eps he a ha, fun n t => run_charge_sum program eps he a n t ha⟩

end CoconutDecember.PET1LinearRecognition.LinearStep

namespace CoconutDecember.PET1LinearRecognition.LinearStep

open I4 I10 J3 J5 PEJ5KVOnline PEJ5KVRow
open A7 PECleanup PEEOSPhase PEEOSMargins PEFirstFeedback
open PEB4StandardEOSHandoff PEB4CompactRuleWiring PEFixedRuleKeys
open PEJ6OnlineTrajectoryError PERunInductionStep PERunStack PERunWeighted
open PERunTailStability (targetStages_weights)
open PET1StandardRun (terminalInput step_hidden_terminal step_current_projectedKV
  rationalLayer_zeroWO standardCleanup_ffn exact_transition_cleanup_input_load RunVec runConfig)
open PET1StandardRun.RationalRun (epsActive eps_tail_zeroWO generalStages generalStages_eq
  generalInputGain generalRoundGain)

variable {q m N n : ℕ}

open PEGeometricLoadQ
open PEGeometricNumeric (shifted digitLane bosLane)

private abbrev hp (q m : Nat) : 5 ≤ width q m :=
  PEB4FiniteLayout.width_five q m (ruleCount q m)

private abbrev radical (q m : Nat) := PEB4FiniteLayout.root q m (ruleCount q m)

private abbrev control (program : PEFixedMachine.Program q m) :=
  PEB4CompactEOSDriver.initialControl program

private abbrev initSlot (q m : Nat) := PEB4CompactEOSDriver.initSlot q m

private abbrev initTag (program : PEFixedMachine.Program q m) :=
  initTagQ (layout program) (control program).val (initSlot q m)

private abbrev rightBasis (program : PEFixedMachine.Program q m) := unitQ (layout program).rightStack

private theorem firstWO_rational {p : Nat} (hp : 5 ≤ p) (r : Nat) (K m : ℚ) (t0 rs : Fin p → ℚ)
    (out : (h : Fin 2) → Fin (PEFirstLayerWeights.heads hp r h).valueDim → ℚ) :
    rationalAffine (PEFirstLayerWeights.weights hp r K m t0 rs).WO 0
      (concatHeads (PEFirstLayerWeights.weights hp r K m t0 rs).valueDims out) =
    pairQ (observedHalfQ hp (out 0 (digitLane (by omega : 3 ≤ p)))
      (out 0 (bosLane (by omega : 3 ≤ p)))) := by
  let W := PEFirstLayerWeights.weights hp r K m t0 rs
  let v := concatHeads W.valueDims out
  have h := firstWO_observations hp r K m t0 rs (fun j => realVector (out j))
  change affineProjection W.WO 0 (fun i => (v i : ℝ)) = _ at h
  rw [← realVector_rationalAffine] at h
  funext i
  apply (Rat.cast_inj (α := ℝ)).mp
  have hi := congrArg (fun x : RealVector (p+p) => x i) h
  change ((rationalAffine W.WO 0 v i : ℚ) : ℝ) = _
  rw [congrFun (pairQ_cast _) i, observedHalfQ_cast]
  exact hi

set_option maxHeartbeats 2500000 in
theorem eps_terminal_eq_generated (program : PEFixedMachine.Program q m)
    (R : Fin 5 → ℚ) (eps : ℚ) (a len dmax : Nat)
    (past : RowCache (PET1RationalEps.weights program eps) N) (x : Fin (width q m + width q m) → ℚ) (c : ℚ) :
    terminalInput (PET1RationalEps.weights program eps) R (fun j => LayerBiases.zero (PET1RationalEps.weights program eps j))
      eps true a 1 len dmax past (shifted x c) =
    generatedCleanupInput (hp q m) (radical q m) (R 0) eps x c a len dmax
      (fun _ => modelEvalConstant (PET1RationalEps.weights program eps) eps R)
      (fun _ => modelFactors (PET1RationalEps.weights program eps) eps R) 0 (past 0 (epsActive program eps))
      (generalStages program eps) 4 := by
  let net := PET1RationalEps.weights program eps
  let b (j : Fin 5) := LayerBiases.zero (net j)
  let C := modelEvalConstant net eps R
  let M := modelFactors net eps R
  let plan := planAtRow a len (N+1) dmax C M
  let z := shifted x c
  let r := rationalFirstResidual (hp q m) (radical q m) (R 0) x c a len dmax (fun _ => C)
    (fun _ => M) 0 (past 0 (epsActive program eps))
  let applyLayer (j : Fin 5) (u : Fin (width q m + width q m) → ℚ) :=
    (rationalLayer net R j (b j) eps true a 1 len dmax (past j) u).2
  have first : applyLayer 0 z = rationalLayerTail (net 0) (b 0) eps (plan 0) false r := by
    let W := PEFirstLayerWeights.weights (hp q m) (radical q m) (PET1RationalEps.gain q m eps) (m : ℚ)
      (initTag program) (rightBasis program)
    let out (h : Fin 2) : Fin (PEFirstLayerWeights.heads (hp q m) (radical q m) h).valueDim → ℚ :=
      (certifiedProjectedOnline (W.heads h) (R 0) z true a 1 len dmax C M 0 (past 0 h)).2
    change rationalLayerTail W (LayerBiases.zero W) eps (plan 0) false
      (z + rationalAffine W.WO 0 (concatHeads W.valueDims out)) = _
    rw [firstWO_rational (hp q m) (radical q m) (PET1RationalEps.gain q m eps) (m : ℚ)
      (initTag program) (rightBasis program) out]
    rfl
  have pureTail (j : Fin 4) (hj : j.val < 3) (u : Fin (width q m + width q m) → ℚ) :
      applyLayer j.succ u = rationalLayerTail (net j.succ) (b j.succ) eps (plan j.succ) false u := by
    unfold applyLayer
    rw [rationalLayer_zeroWO net R b eps true a 1 len dmax j.succ _ _
      (eps_tail_zeroWO program eps j) rfl]
    have h : decide (j.succ.val+1 = 5) = false := by simp; omega
    rw [h]
    rfl
  change normalizeWithPlan (plan 4) false eps (applyLayer 3 (applyLayer 2 (applyLayer 1
    (applyLayer 0 z)))) = _
  rw [first,
    show (3 : Fin 5) = (2 : Fin 4).succ from rfl, pureTail (2 : Fin 4) (by decide),
    show (2 : Fin 5) = (1 : Fin 4).succ from rfl, pureTail (1 : Fin 4) (by decide),
    show (1 : Fin 5) = (0 : Fin 4).succ from rfl, pureTail (0 : Fin 4) (by decide)]
  rfl

theorem eps_step_write (program : PEFixedMachine.Program q m) (R : Fin 5 → ℚ)
    (eps : ℚ) (a n dmax : Nat) {prev : State (PET1RationalEps.weights program eps) N}
    {next : State (PET1RationalEps.weights program eps) (N+1)} {input : Input (width q m + width q m)}
    {x : Fin (width q m + width q m) → ℚ} (hg : OnBirthGrid prev)
    (hx : input.prepare prev.hidden = some x)
    (hs : step R (fun j => LayerBiases.zero (PET1RationalEps.weights program eps j)) eps true a 1 n dmax
      prev input = some next) :
    let C := modelEvalConstant (PET1RationalEps.weights program eps) eps R
    let M := modelFactors (PET1RationalEps.weights program eps) eps R
    let z := terminalInput (PET1RationalEps.weights program eps) R
      (fun j => LayerBiases.zero (PET1RationalEps.weights program eps j)) eps true a 1 n dmax prev.cache x
    next.hidden = some (runWrite (layout program) (PET1RationalEps.gain q m eps) eps z a n (N+1) dmax
      (fun _ => C) (fun _ => M) 4) := by
  have hh := step_hidden_terminal (PET1RationalEps.weights program eps) R
    (fun j => LayerBiases.zero (PET1RationalEps.weights program eps j)) eps true a 1 n dmax hg hx hs
    (eps_tail_zeroWO program eps (3 : Fin 4)) rfl
  let W := (PEFixedBudgets.cleanupCircuit (layout program)).layer (PET1RationalEps.gain q m eps)
  let C := modelEvalConstant (PET1RationalEps.weights program eps) eps R
  let M := modelFactors (PET1RationalEps.weights program eps) eps R
  let plan := headWritePlan true (rowPrecision a 1 n (N+1)) dmax C M (4 : Fin 5)
  let z := terminalInput (PET1RationalEps.weights program eps) R
      (fun j => LayerBiases.zero (PET1RationalEps.weights program eps j)) eps true a 1 n dmax prev.cache x
  change next.hidden = some (normalizeWithPlan plan true eps (ffnResidual W (LayerBiases.zero W) z)) at hh
  rw [standardCleanup_ffn] at hh
  exact hh

/-- The active head appends the actual current input projection, retaining
all older entries in their original order. -/
theorem eps_step_activeCache (program : PEFixedMachine.Program q m) (R : Fin 5 → ℚ)
    (eps : ℚ) (a n dmax : Nat) {prev : State (PET1RationalEps.weights program eps) N}
    {next : State (PET1RationalEps.weights program eps) (N+1)} {input : Input (width q m + width q m)}
    (x : Fin (width q m + width q m) → ℚ) (c : ℚ) (hg : OnBirthGrid prev)
    (hx : input.prepare prev.hidden = some (PEGeometricNumeric.shifted x c))
    (hs : step R (fun j => LayerBiases.zero (PET1RationalEps.weights program eps j)) eps true a 1 n dmax
      prev input = some next) :
    next.cache 0 (epsActive program eps) =
      (firstHead (by have := hp q m; omega) (radical q m) (R 0) x c a n dmax
        (fun _ => modelEvalConstant (PET1RationalEps.weights program eps) eps R)
        (fun _ => modelFactors (PET1RationalEps.weights program eps) eps R) 0 (prev.cache 0 (epsActive program eps))).1 := by
  have hbirth := step_current_projectedKV (PET1RationalEps.weights program eps) R
    (fun j => LayerBiases.zero (PET1RationalEps.weights program eps j)) eps true a 1 n dmax hg hx hs
    0 (epsActive program eps)
  have hkeep := (step_cache_spec R (fun j => LayerBiases.zero (PET1RationalEps.weights program eps j)) eps
    true a 1 n dmax hg hs).1
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · exact hbirth.trans (writeCache_current _ _ _).symm
  · exact (hkeep 0 (epsActive program eps) j).1.trans (writeCache_old _ _ _ _).symm

/-- Completed numerical hidden row, at its own absolute stored precision. -/
structure StoredRow {p : ℕ} (l : PECleanup.Layout p) (a n i : ℕ) (control : Fin p)
    (x : Fin (p+p) → ℚ) : Prop where
  fields : PERunFeedback.StoredFields l control (asReal x)
  carrier : 1/4 ≤ PEFirstFeedback.positive (asReal x) l.carrier
  zeros : PERunCachedWrite.SourceZero x
  paired : dist (WithLp.toLp 2 (PECleanup.comparison (asReal x)) : EuclideanSpace ℝ (Fin (p+p)))
    (I10.realVector x) ≤ Real.sqrt (p+p : ℕ) * rowErrorUnit a n i

abbrev RowStored (P : PEFixedMachine.Program q m) (a : ℕ) (hm : 2 ≤ m)
    (word : Fin n → Bool) (t : ℕ) (x : RunVec q m) :=
  StoredRow (layout P) a n (n+2+t) (runConfig P hm word t).1.val x

private theorem inverse_carrier_bound {κ : ℝ} (hκ : 1/4 ≤ κ) : κ⁻¹^2 ≤ 16 := by
  have hp : 0 < κ := lt_of_lt_of_le (by norm_num) hκ
  have h : κ⁻¹ ≤ 4 := by
    rw [inv_eq_one_div, div_le_iff₀ hp]
    linarith
  nlinarith only [mul_nonneg (sub_nonneg.mpr h)
    (show 0 ≤ 4+κ⁻¹ by positivity)]

private theorem accept_separate {p : Nat} {l : Layout p} {init : Fin p}
    (ok : PhaseLayout l init) : ¬ kept l l.accept := by
  rintro (h | h | h)
  · exact (by decide : (3 : Fin 6) ≠ 0) (ok.fixedDistinct h)
  · exact (by decide : (3 : Fin 6) ≠ 1) (ok.fixedDistinct h)
  · exact (by decide : (3 : Fin 6) ≠ 2) (ok.fixedDistinct h)

private theorem controls_separate {p : Nat} {l : Layout p} {init : Fin p}
    (ok : PhaseLayout l init) : ∀ j ∈ l.controls, ¬ kept l j ∧ j ≠ l.accept := by
  intro j hj
  refine ⟨?_, fun h => ok.controlSeparate j hj 3 h⟩
  rintro (h | h | h)
  · exact ok.controlSeparate j hj 0 h
  · exact ok.controlSeparate j hj 1 h
  · exact ok.controlSeparate j hj 2 h

private theorem reference_smul {p : Nat} {l : Layout p} {q : Fin p} {v : V p}
    (h : Reference l q v) (κ : ℝ) (hκ : 0 < κ) : Reference l q (κ • v) where
  active := h.active
  positive := mul_pos hκ h.positive
  control j hj := by
    simp only [Pi.smul_apply, smul_eq_mul, h.control j hj]
    split_ifs <;> simp
  other j hk ha hj := by
    simp only [Pi.smul_apply, smul_eq_mul, h.other j hk ha hj]
    ring

set_option maxHeartbeats 4000000 in
/-- One arbitrary-epsilon RUN row uses the current rational input and the
same frozen cache, and injects the full previous-pairing and current-write error. -/
theorem eps_run_step (program : PEFixedMachine.Program q m) (eps : ℚ) (he : 0 < eps) (R : Fin 5 → ℚ)
    (a n : Nat) (q₀ : {k : Fin (width q m) // k ∈ (layout program).controls})
    (left right : Stack m) (x : Fin (width q m + width q m) → ℚ) (c : ℚ)
    {prev : State (PET1RationalEps.weights program eps) N} {next : State (PET1RationalEps.weights program eps) (N+1)}
    (hg : OnBirthGrid prev) (hx : prev.hidden = some x) (hR : ∀ j, 0 ≤ R j)
    (hprecision : GeneralPrecise program eps a)
    (hs : StoredRow (layout program) a n N q₀.val x)
    (hcache : PERunCachedWrite.Valid (by have := hp q m; omega : 3 ≤ width q m)
      (prev.cache 0 (epsActive program eps)))
    (hnearL : |ratio (layout program) x (layout program).leftStack - encode left| ≤ PERunStep.stackRadius m)
    (hnearR : |ratio (layout program) x (layout program).rightStack - encode right| ≤ PERunStep.stackRadius m)
    (hstep : step R (fun j => LayerBiases.zero (PET1RationalEps.weights program eps j)) eps true a 1 n
      (width q m + width q m) prev (.feedback c) = some next) :
    let l := layout program
    let r := (PEB4CompactRuleWiring.table program).step q₀ left right
    let η := generalEta program eps a n (N+1) (modelEvalConstant (PET1RationalEps.weights program eps) eps R)
      (modelFactors (PET1RationalEps.weights program eps) eps R 4)
    ∃ y, next.hidden = some y ∧ StoredRow (layout program) a n (N+1) r.1.val y ∧
      PERunCachedWrite.Valid (by have := hp q m; omega : 3 ≤ width q m)
        (next.cache 0 (epsActive program eps)) ∧
      maxError r.2.1 r.2.2 (ratio l y l.leftStack) (ratio l y l.rightStack) ≤
        maxError left right (ratio l x l.leftStack) (ratio l x l.rightStack) +
          (PETargetDetect.stackBase m : ℝ)^(max left.length right.length+2) * (8*η) := by
  let l := layout program
  let w := wiring program
  let tbl := PEB4CompactRuleWiring.table program
  have hv := PEB4CompactEOSDriver.model_valid program
  let net := PET1RationalEps.weights program eps
  let b (j : Fin 5) := LayerBiases.zero (net j)
  let width₂ := width q m + width q m
  let C := modelEvalConstant net eps R
  let M := modelFactors net eps R
  let κ := positive (asReal x) l.carrier
  let u := ratio l x l.leftStack
  let v := ratio l x l.rightStack
  let clean := PERunCommit.runState l q₀.val u v
  let past : Fin N → KV (width q m) (width q m) := prev.cache 0 (epsActive program eps)
  let rule := w.rules (tbl.branch q₀ (top left) (top right))
  let B : ℝ := PETargetDetect.stackBase m
  let left' := PETargetCommit.candidate B w.blank rule 1 u v false
  let right' := PETargetCommit.candidate B w.blank rule 1 u v true
  let refState := PERunCommit.runState l rule.nextControl left' right'
  let z := terminalInput net R b eps true a 1 n width₂ prev.cache (PEGeometricNumeric.shifted x c)
  let y := runWrite l (PET1RationalEps.gain q m eps) eps z a n (N+1) width₂ (fun _ => C) (fun _ => M) 4
  let δ := generalDelta program eps a n (N+1)
  have hwidth := hp q m
  have : NeZero (width q m) := ⟨by omega⟩
  have hC : 1 ≤ C := modelEvalConstant_ge_one net eps R
  have hM (j : Fin 5) : 1 ≤ M j :=
    (by norm_num : (1 : ℚ) ≤ 3).trans ((net j).factorM_ge_three eps (R j) he.le (hR j))
  have hκ : 0 < κ := lt_of_lt_of_le (by norm_num) hs.carrier
  have hcomp : comparison (asReal x) = κ • pair clean :=
    hs.fields.comparison_eq_runState hv.phase q₀.property hκ
  have hbranch : PERunStep.targetLogical w (initSlot q m) clean = refState :=
    (PERunStep.logical_run_near w tbl hv.phase q₀.property (encode left) (encode right) u v
      (top left) (top right) (encode_legal left) (encode_legal right) (encode_bounds left)
      (encode_bounds right) hnearL hnearR).1
  have hleft : |left'| ≤ 1 :=
    PERunStep.selected_candidate_abs_le_one w tbl q₀ left right u v false hnearL hnearR
  have hright : |right'| ≤ 1 :=
    PERunStep.selected_candidate_abs_le_one w tbl q₀ left right u v true hnearL hnearR
  have hmem : rule.nextControl ∈ l.controls := tbl.next_mem _
  have hmoment : halfMoment refState ≤ 1 :=
    PETargetTail.halfMoment_le_one _ (PERunStep.run_state_bounds hv.phase hmem _ _ hleft hright)
  have hK : 0 < PET1RationalEps.gain q m eps :=
    PET1RationalEps.Scale.fixedGainQ_pos (width q m) eps (PEFixedBudgets.base m)
  have hGain := PET1RationalEps.Scale.fixedGainQ_cleanup (width q m) eps (PEFixedBudgets.base m)
  have hstart := exact_transition_cleanup_input_load (hp q m) (radical q m) hv.radical hv.square past
    w tbl hv.phase q₀.property left right u v κ c eps (PET1RationalEps.gain q m eps) (m : ℚ) (initTag program)
    (rightBasis program) hv.reserved (fun j => (hcache j).1) hnearL hnearR
    he hK hκ (inverse_carrier_bound hs.carrier) hGain
  have hstages := (congrArg (List.map Prod.fst) (generalStages_eq program eps)).trans
    (targetStages_weights (hp q m) (radical q m) (PET1RationalEps.gain q m eps) (m : ℚ) (initTag program)
      (rightBasis program) w.detect w.select (w.commit (initSlot q m)) (0 : Fin 5) 1 2 3)
  dsimp only at hstart
  rw [← hstages, hbranch, ← hcomp] at hstart
  obtain ⟨γ, hγ, hγinv, hexact⟩ := hstart
  have hnum := generatedCleanupInput_error (hp q m) (radical q m) (R 0) eps x
    (WithLp.toLp 2 (comparison (asReal x))) c a n width₂ (fun _ => C) (fun _ => M)
    0 past (generalStages program eps) 4 hv.radical hv.square he le_rfl hC hM (hR 0)
    (fun j => (hcache j).2) (hs.zeros.digit_eq (by omega)) (hs.zeros.bos_eq (by omega))
    (hs.zeros.comparison_halfDiff (PEGeometricNumeric.digitSlot (by omega))
      (by norm_num [PEGeometricNumeric.digitSlot]))
    (hs.zeros.comparison_halfDiff (PEGeometricNumeric.bosSlot (by omega))
      (by norm_num [PEGeometricNumeric.bosSlot]))
  dsimp only at hnum
  rw [hexact] at hnum
  have hz := eps_terminal_eq_generated program R eps a n width₂ prev.cache x c
  change z = _ at hz
  rw [← hz] at hnum
  let ref : V (width q m) := γ • refState
  have hpair : pair ref = γ • pair refState := by
    funext j
    refine Fin.addCases (fun k => ?_) (fun k => ?_) j
    · simp only [ref, pair, Fin.append_left, Pi.smul_apply]
    · simp only [ref, pair, Fin.append_right, Pi.smul_apply, smul_eq_mul, mul_neg]
  have hdist : dist (realVector z) (WithLp.toLp 2 (pair ref) : RealVector width₂) ≤ δ := by
    rw [hpair]
    exact entrance_error_le (generalInputGain program eps) (generalRoundGain program eps) _ _
      (width q m) a n (N+1) dist_nonneg
      (by
        have h := hs.paired
        change _ ≤ Real.sqrt (width q m + width q m : Nat) * rowErrorUnit a n N at h
        simpa only [Nat.add_sub_cancel, dist_comm] using h) hnum
  have hcoord (j : Fin width₂) : |(z j : ℝ) - pair ref j| ≤ δ := by
    have h := (PiLp.dist_apply_le (realVector z) (WithLp.toLp 2 (pair ref) : RealVector width₂) j).trans hdist
    simpa only [Real.dist_eq, realVector, PiLp.toLp_apply] using h
  obtain ⟨hH, hL, hR', _, hA⟩ := PERunCommit.runState_fields hv.phase hmem left' right'
  change refState l.carrier = 1 at hH
  change refState l.leftStack = left' at hL
  change refState l.rightStack = right' at hR'
  have hRefH : ref l.carrier = γ := by change γ * refState l.carrier = γ; rw [hH, mul_one]
  have href := reference_smul (PERunCommit.runState_reference hv.phase hmem left' right') γ hγ
  have hrefl : ref l.leftStack = ref l.carrier * left' := by
    rw [hRefH]
    change γ * refState l.leftStack = _
    rw [hL]
  have hrefr : ref l.rightStack = ref l.carrier * right' := by
    rw [hRefH]
    change γ * refState l.rightStack = _
    rw [hR']
  have hrefa : ref l.accept = if rule.nextControl ∈ l.accepting then ref l.carrier else 0 := by
    rw [hRefH]
    change γ * refState l.accept = _
    rw [show refState l.accept = PERunCommit.acceptValue l rule.nextControl from hA,
      PERunCommit.acceptValue]
    split_ifs <;> simp
  obtain ⟨hδ, hη⟩ := hprecision n (N+1) C (M 4) hC (hM 4) γ hγ
    (hγinv.trans (add_le_add hmoment le_rfl))
  change δ ≤ _ at hδ
  rw [← hRefH] at hδ
  obtain ⟨_, _, hκStar⟩ := PERunWriteScale.cleanupScale_margin refState l.carrier
    (eps : ℝ) (PET1RationalEps.gain q m eps) γ (by exact_mod_cast he) (by exact_mod_cast hK)
    hγ hγinv hmoment hH hGain
  obtain ⟨hf, hzero⟩ := runWrite_fields l rule.nextControl (PET1RationalEps.gain q m eps) eps z a n (N+1) width₂
    (fun _ => C) (fun _ => M) 4 ref δ href (accept_separate hv.phase) (controls_separate hv.phase)
    hv.reserved hδ hcoord
  obtain ⟨hc, hl, hr⟩ := runWrite_ratios l rule.nextControl (PET1RationalEps.gain q m eps) eps z a n (N+1) width₂
    (fun _ => C) (fun _ => M) 4 ref δ left' right' le_rfl he (zero_lt_one.trans_le hC)
    (fun j => zero_lt_one.trans_le (hM j)) href (accept_separate hv.phase) hrefa hrefl hrefr
    hleft hright hδ hcoord hκStar hη
  have hprep : (Input.feedback c).prepare prev.hidden = some (PEGeometricNumeric.shifted x c) := by
    rw [hx]
    rfl
  have hy : next.hidden = some y := eps_step_write program R eps a n width₂ hg hprep hstep
  have hactive := eps_step_activeCache program R eps a n width₂ x c hg hprep hstep
  have hnewCache : PERunCachedWrite.Valid (by omega : 3 ≤ width q m)
      (next.cache 0 (epsActive program eps)) := by
    have birth := firstHead_birth (by omega : 3 ≤ width q m) (radical q m) (R 0) x c a n width₂
      (fun _ => C) (fun _ => M) 0 past hs.zeros hcache
    rw [hactive]
    exact birth.valid
  refine ⟨y, hy, ⟨hf, hc, hzero, ?_⟩, hnewCache, ?_⟩
  · exact runWrite_comparison_error l (PET1RationalEps.gain q m eps) eps z a n (N+1) width₂ (fun _ => C) (fun _ => M) 4
  · exact selected_branch_max_injection w tbl q₀ left right u v (ratio l y l.leftStack)
      (ratio l y l.rightStack) (8 * generalEta program eps a n (N+1) C (M 4))
      (max left.length right.length) (le_max_left _ _) (le_max_right _ _) hl hr

end CoconutDecember.PET1LinearRecognition.LinearStep

namespace CoconutDecember.PET1LinearRecognition.Forward

open I4 J5 PEB4CompactRuleWiring PEB4StandardEOSHandoff PEJ6StandardOnlineTrajectory
open PEJ5KVOnline PEJ6OnlineTrajectoryError PERunInductionStep PERunWeighted PERunStack
open PEJ6QuadraticWindowGain PEFixedRuleKeys LinearStep
open PET1StandardRun (RunVec runConfig runStackError)
open PET1StandardRun.RationalRun (RunState epsActive)
open PET1StandardRun.RationalRun.GeneralGuard (runCoefficient runCoefficient_pos etaBound)
open scoped BigOperators

variable {q m n : Nat}

private abbrev wide (q m : ℕ) : 3 ≤ width q m :=
  Nat.le_trans (by decide : 3 ≤ 5) (PEB4FiniteLayout.width_five q m (ruleCount q m))

open PEB4LinearPrecision (linearCoefficient linear_eos_stored)

/-- A single coefficient, chosen before receiving the word or a clock. -/
def coefficient (P : PEFixedMachine.Program q m) (eps : ℚ) : ℕ :=
  max (linearCoefficient P eps) (runCoefficient P eps)

theorem coefficient_pos (P : PEFixedMachine.Program q m) (eps : ℚ) : 0 < coefficient P eps :=
  (runCoefficient_pos P eps).trans_le (le_max_right ..)

theorem run_linear (P : PEFixedMachine.Program q m) (eps : ℚ)
    (a : ℕ) (word : Fin n → Bool) (k : ℕ) :
    run P eps a word k = PEB4LinearPrecision.linearRun P eps a word k := rfl

noncomputable def evaluator (P : PEFixedMachine.Program q m) (eps : ℚ)
    (a : ℕ) (word : Fin n → Bool) :=
  standardProgram (model P eps a word) (compactBase m) (PEFixedBudgets.base_gt_one m)

def feedbackAdvance (P : PEFixedMachine.Program q m) (eps : ℚ) (a : ℕ) (word : Fin n → Bool)
    (t : ℕ) (s : RunState P eps n t) : Option (RunState P eps n (t+1)) :=
  let model := model P eps a word
  PEJ5KVOnline.step (standardRadius model (compactBase m) (n+2+t)) model.bias model.eps true
    model.a model.k0 model.len model.dmax s
    (.feedback (standardOffset model (compactBase m) (PEFixedBudgets.base_gt_one m) (n+2+t)))

theorem feedbackAdvance_run (P : PEFixedMachine.Program q m) (eps : ℚ) (a : ℕ) (word : Fin n → Bool)
    {t : ℕ} {s : RunState P eps n t} (hr : run P eps a word (n+2+t) = some s) :
    run P eps a word (n+2+(t+1)) = feedbackAdvance P eps a word t s := by
  let p := evaluator P eps a word
  let inputs := fun k => numericInput (p.mode k) (p.offset k)
  change (run P eps a word (n+2+t)).bind (fun prev =>
    PEJ5KVOnline.step (p.radii (n+2+t)) p.bias p.eps p.pe p.a p.k0 p.len p.dmax prev (inputs (n+2+t))) = _
  have hi : inputs (n+2+t) = .feedback (p.offset (n+2+t)) := by
    change numericInput (standardMode (PET1RationalEps.standardModel P eps a word) (n+2+t)) _ = _
    rw [PET1RationalEps.mode_feedback P eps a word (by omega)]
    rfl
  rw [hr, Option.bind_some, hi]
  rfl

theorem compactPrefix_grid (P : PEFixedMachine.Program q m) (eps : ℚ) (a : ℕ) (word : Fin n → Bool)
    {i : ℕ} {s : State (PET1RationalEps.weights P eps) i} (hr : run P eps a word i = some s) :
    OnBirthGrid s := by
  let p := evaluator P eps a word
  exact runOnline_onGrid (PET1RationalEps.weights P eps) p.radii p.bias p.eps p.pe p.a p.k0 p.len p.dmax
    (fun k => numericInput (p.mode k) (p.offset k)) i hr

theorem feedbackAdvance_cache (P : PEFixedMachine.Program q m) (eps : ℚ) (a : ℕ) (word : Fin n → Bool)
    {t : ℕ} {s : RunState P eps n t} {next : RunState P eps n (t+1)}
    (hg : OnBirthGrid s) (hs : feedbackAdvance P eps a word t s = some next) :
    (∀ j h i, next.cache j h i.castSucc = s.cache j h i ∧ next.birth j h i.castSucc = s.birth j h i) ∧
      OnBirthGrid next := by
  let p := evaluator P eps a word
  have hx := step_cache_spec (p.radii (n+2+t)) p.bias p.eps p.pe p.a p.k0 p.len p.dmax hg hs
  exact ⟨hx.1, hx.2.2⟩

abbrev Initial (P : PEFixedMachine.Program q m) (eps : ℚ) (a : ℕ) (hm : 2 ≤ m)
    (word : Fin n → Bool) (Good : (t : ℕ) → RunState P eps n t → Prop) : Prop :=
  ∃ (s : RunState P eps n 0) (x : RunVec q m), run P eps a word (n+2) = some s ∧
      s.hidden = some x ∧ RowStored P a hm word 0 x ∧ Good 0 s ∧
      runStackError P hm word 0 x ≤ PERunStep.stackRadius m / 2

abbrev Advance (P : PEFixedMachine.Program q m) (eps : ℚ) (a : ℕ) (hm : 2 ≤ m)
    (word : Fin n → Bool) (C : ℝ) (Good : (t : ℕ) → RunState P eps n t → Prop) : Prop :=
  ∀ t (s : RunState P eps n t) (x : RunVec q m), run P eps a word (n+2+t) = some s →
      s.hidden = some x → RowStored P a hm word t x → Good t s → OnBirthGrid s →
      runStackError P hm word t x ≤ PERunStep.stackRadius m →
      ∃ (next : RunState P eps n (t+1)) (y : RunVec q m), feedbackAdvance P eps a word t s = some next ∧
        next.hidden = some y ∧ RowStored P a hm word (t+1) y ∧ Good (t+1) next ∧
        runStackError P hm word (t+1) y ≤ runStackError P hm word t x + runCharge C m a n t

/-- One transition consumes the complete frozen state, and the hypothesis only has a
local weighted increment. The K.2 sum pays for all later increments. -/
theorem standard_run_prefix (P : PEFixedMachine.Program q m) (eps : ℚ) (a : ℕ) (hm : 2 ≤ m)
    (word : Fin n → Bool) (C : ℝ) (Good : (t : ℕ) → RunState P eps n t → Prop)
    (budget : ∀ t, (∑ j ∈ Finset.range t, runCharge C m a n j) ≤ PERunStep.stackRadius m / 2)
    (base : Initial P eps a hm word Good)
    (advance : Advance P eps a hm word C Good) :
    ∀ t, ∃ (s : RunState P eps n t) (x : RunVec q m), run P eps a word (n+2+t) = some s ∧
      s.hidden = some x ∧ RowStored P a hm word t x ∧ Good t s ∧ OnBirthGrid s ∧
      runStackError P hm word t x ≤ PERunStep.stackRadius m / 2 + ∑ j ∈ Finset.range t, runCharge C m a n j := by
  intro t
  induction t with
  | zero =>
    obtain ⟨s, x, hr, hx, hstore, hg, he⟩ := base
    exact ⟨s, x, hr, hx, hstore, hg, compactPrefix_grid P eps a word hr, by simpa using he⟩
  | succ t ih =>
    obtain ⟨s, x, hr, hx, hstore, hg, hgrid, he⟩ := ih
    have hrad := budget t
    obtain ⟨v, y, hs, hy, hnext, hg', he'⟩ := advance t s x hr hx hstore hg hgrid (by linarith)
    refine ⟨v, y, (feedbackAdvance_run P eps a word hr).trans hs, hy, hnext, hg',
      (feedbackAdvance_cache P eps a word hgrid hs).2, ?_⟩
    rw [Finset.sum_range_succ]
    linarith

theorem runStored_threshold (P : PEFixedMachine.Program q m) (a : ℕ) (hm : 2 ≤ m)
    (word : Fin n → Bool) {t : ℕ} {x : RunVec q m} (hs : RowStored P a hm word t x)
    (high : ℚ) (hpos : 0 < high) (hmax : high ≤ 1/4) :
    high ≤ PEObservation.readout (layout P) x ↔ (runConfig P hm word t).1.val ∈ (layout P).accepting := by
  apply PEObservation.reachesThreshold_iff _ _ _ high hpos
  · have hc := hs.carrier
    change (1/4 : ℝ) ≤ (x (Fin.castAdd _ (layout P).carrier) : ℝ) at hc
    apply hmax.trans
    apply (Rat.cast_le (K := ℝ)).mp
    simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using hc
  · have ha := hs.fields.accept
    change (x (Fin.castAdd _ (layout P).accept) : ℝ) = if (runConfig P hm word t).1.val ∈ (layout P).accepting
      then (x (Fin.castAdd _ (layout P).carrier) : ℝ) else 0 at ha
    unfold PEObservation.readout
    split at ha <;> rename_i h <;> simp only [h, if_true, if_false] <;> exact_mod_cast ha

theorem readout_zero_of_reject {p : ℕ} {l : PECleanup.Layout p} {a n i : ℕ} {control : Fin p}
    {x : Fin (p+p) → ℚ} (hs : StoredRow l a n i control x) (hn : control ∉ l.accepting) :
    PEObservation.readout l x = 0 := by
  have h := hs.fields.accept
  rw [if_neg hn] at h
  change (PEObservation.readout l x : ℝ) = 0 at h
  exact_mod_cast h

private theorem standard_radius_nonneg {d L vocab : Nat} {net : Fin L → LayerWeights d}
    (model : StandardModel net vocab) (B : ℚ) (hB : 1 < B) (i : Nat) (j : Fin L) :
    0 ≤ standardRadius model B i j := by
  have hb : 0 ≤ standardBaseline model B j := by
    unfold standardBaseline
    split
    · exact add_nonneg ((by positivity : (0 : ℚ) ≤ (d : ℚ)+1).trans
        (normalizedRadius_le_noPERadius model.embedding j))
        (mul_nonneg (Nat.cast_nonneg _) (zero_le_one.trans hB.le))
    · unfold normalizedRadius
      positivity
  unfold standardRadius windowRadius
  split
  · exact mul_nonneg hb (Nat.cast_nonneg _)
  · exact hb

private theorem compact_first_token (program : PEFixedMachine.Program q m) (a : Nat)
    (word : Fin n → Bool) : ∃ tok, (compactStandardModel program a word).rows 0 = some tok := by
  have hm := compactMode_prompt program a word (0 : Fin (n+2))
  change standardMode (compactStandardModel program a word) 0 = _ at hm
  cases h : (compactStandardModel program a word).rows 0 with
  | none => simp only [standardMode, h] at hm; cases hm
  | some tok => exact ⟨tok, rfl⟩

private theorem eps_run_hasHidden (program : PEFixedMachine.Program q m) (eps : ℚ)
    (a : Nat) (word : Fin n → Bool) (t : Nat) :
    ∃ s x, run program eps a word (t+1) = some s ∧ s.hidden = some x := by
  let model := model program eps a word
  let p := evaluator program eps a word
  let inputs := fun k => numericInput (p.mode k) (p.offset k)
  obtain ⟨tok, hw⟩ := compact_first_token program a word
  have h : model.rows 0 = some tok := hw
  have hraw : inputs 0 = .raw (fun k => model.embedding tok k + p.offset 0) := by
    change numericInput (standardMode model 0) (p.offset 0) = _
    simp only [standardMode, h, numericInput]
  exact runOnline_has_hidden (PET1RationalEps.weights program eps) p.radii p.bias p.eps p.pe p.a p.k0
    p.len p.dmax inputs hraw t

set_option maxHeartbeats 4000000 in
/-- Geometry, rounding, and K.2 are instantiated on each actual state of
the same standard run, with no observation horizon in the precision plan. -/
theorem rationalRun_all (program : PEFixedMachine.Program q m) (eps : ℚ) (heps : 0 < eps) (a : Nat)
    (ha : coefficient program eps ≤ a) (hm : 2 ≤ m) (word : Fin n → Bool) :
    ∀ t, ∃ (s : RunState program eps n t) (x : RunVec q m),
      run program eps a word (n+2+t) = some s ∧ s.hidden = some x ∧
      RowStored program a hm word t x ∧
      PERunCachedWrite.Valid (wide q m) (s.cache 0 (epsActive program eps)) ∧
      OnBirthGrid s ∧ runStackError program hm word t x ≤ PERunStep.stackRadius m := by
  let A := 8*(etaBound program eps : ℝ)
  let good (t : Nat) (s : RunState program eps n t) :=
    PERunCachedWrite.Valid (wide q m) (s.cache 0 (epsActive program eps))

  obtain ⟨s₀,x₀,hr₀,hx₀,initial,hc₀,hg₀,he₀⟩ :=
    linear_eos_stored program eps heps a word hm ((le_max_left ..).trans ha)
  have start : RowStored program a hm word 0 x₀ :=
    ⟨initial.1, hc₀, initial.2.1, initial.2.2.2⟩
  obtain ⟨precise, budget⟩ :=
    coefficient_spec program eps heps a ((le_max_right ..).trans ha)
  let fixed := model program eps a word
  let l := layout program
  have bounded := standard_run_prefix program eps a hm word A good (budget n)
    ⟨s₀, x₀, hr₀, hx₀, start, hg₀, he₀⟩
    (by
      intro t s x hs hx hstore hgood hg he
      let R := standardRadius fixed (compactBase m) (n+2+t)
      let c := standardOffset fixed (compactBase m) (PEFixedBudgets.base_gt_one m) (n+2+t)
      let cfg := runConfig program hm word t
      have rnon := standard_radius_nonneg fixed (compactBase m) (PEFixedBudgets.base_gt_one m) (n+2+t)
      obtain ⟨hl, hr⟩ := ratios_le_of_maxError_le cfg.2.1 cfg.2.2
        (ratio l x l.leftStack) (ratio l x l.rightStack) _ he
      obtain ⟨next, _, hnext, _⟩ := eps_run_hasHidden program eps a word (n+2+t)
      have hstep : feedbackAdvance program eps a word t s = some next :=
        (feedbackAdvance_run program eps a word hs).symm.trans hnext
      obtain ⟨y, hy, hnow, hgood', herr⟩ :=
        eps_run_step program eps heps R a n cfg.1 cfg.2.1 cfg.2.2 x c hg hx rnon precise hstore hgood hl hr hstep
      refine ⟨next, y, hstep, hy, hnow, hgood', herr.trans (add_le_add le_rfl ?_)⟩
      let C := modelEvalConstant (PET1RationalEps.weights program eps) eps R
      let M := modelFactors (PET1RationalEps.weights program eps) eps R 4
      let B := (PETargetDetect.stackBase m : ℝ)
      have hC : 1 ≤ C := modelEvalConstant_ge_one _ _ _
      have hM : 1 ≤ M := (by norm_num : (1 : ℚ) ≤ 3).trans
        ((PET1RationalEps.weights program eps 4).factorM_ge_three eps (R 4) heps.le (rnon 4))
      have charge := ratioCharge program eps heps a n t C M hC hM
      obtain ⟨hL, hR⟩ := reference_lengths_le (table program) (PEB4CompactEOSDriver.initialControl program)
        [] (inputStack hm word) n (Nat.zero_le _) (by simp [inputStack]) t
      change cfg.2.1.length ≤ n+2*t at hL
      change cfg.2.2.length ≤ n+2*t at hR
      have hlen : max cfg.2.1.length cfg.2.2.length+2 ≤ n+2*(t+1)+2 := by
        have := max_le hL hR
        omega
      have hB : 1 ≤ B := by unfold B PETargetDetect.stackBase; linarith [Nat.cast_nonneg (α := ℝ) m]
      have hA : 0 ≤ A := mul_nonneg (by norm_num) (by exact_mod_cast eta_nonneg program eps heps)
      let U := rowErrorUnit a n (n+2+t) + rowErrorUnit a n (n+2+t+1)
      have hU : 0 ≤ U := add_nonneg (rowErrorUnit_nonneg ..) (rowErrorUnit_nonneg ..)
      change B^(max cfg.2.1.length cfg.2.2.length+2) * (8*generalEta program eps a n (n+2+t+1) C M) ≤ _
      calc
        _ ≤ B^(max cfg.2.1.length cfg.2.2.length+2) * (A*U) :=
          mul_le_mul_of_nonneg_left charge (by positivity)
        _ ≤ B^(n+2*(t+1)+2) * (A*U) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hB hlen) (mul_nonneg hA hU)
        _ = runCharge A m a n t := by unfold runCharge; dsimp only [U, B]; ring)
  intro t
  obtain ⟨s, x, hs, hx, inv, hg, grid, hbound⟩ := bounded t
  have hb := budget n t
  exact ⟨s, x, hs, hx, inv, hg, grid, by linarith⟩

end CoconutDecember.PET1LinearRecognition.Forward

namespace CoconutDecember.PET1LinearRecognition

open I4 PEFixedMachine
open PET1RawREEquivalence (raw_machine_of_re)
open PET1RawREEquivalence.Encoding (TapeSymbol)

namespace Forward

open PEB4CompactRuleWiring PET1StandardRun
variable {Q Γ : Type*} [DecidableEq Γ] {q k m : ℕ}

/-- The actual stored decision at each time, including zero, and the
lower-gap guarantee on every rejecting configuration. -/
def Simulates (M : Machine Q Γ) (eQ : Q ≃ Fin q) (eΓ : Γ ≃ Fin k)
    (eps : ℚ) (hε : 0 < eps) (a : ℕ) (ha : 0 < a) : Prop :=
  let D := decoder (M.compileWith eQ eΓ) eps hε a ha
  ∀ (w : Word) (t : ℕ),
    (D.Seen w t ↔ (M.run (M.start w.get) t).state ∈ M.accepting) ∧
    ((M.run (M.start w.get) t).state ∉ M.accepting →
      ∀ s x, D.run w (Decoder.eos w+t) = some s → s.hidden = some x → x D.accept ≤ D.low)

theorem simulates_of_rows (M : Machine Q Γ) (eQ : Q ≃ Fin q) (eΓ : Γ ≃ Fin k)
    (eps : ℚ) (hε : 0 < eps) (a : ℕ) (ha : 0 < a)
    (hs : coefficient (M.compileWith eQ eΓ) eps ≤ a) :
    Simulates M eQ eΓ eps hε a ha := by
  let P := M.compileWith eQ eΓ
  let D := decoder P eps hε a ha
  intro w t
  obtain ⟨s,x,hr,hx,inv,_⟩ := rationalRun_all P eps hε a hs (by omega) w.get t
  have hd : D.run w (Decoder.eos w+t) = some s := (run_eq P eps hε a ha w _).trans hr
  have htm := PEB4CompactEOSDriver.reference_accepting_iff M eQ eΓ w.get t
  have hhit : D.high ≤ x D.accept ↔ (M.run (M.start w.get) t).state ∈ M.accepting :=
    (runStored_threshold P a (by omega) w.get inv (1/4) (by norm_num) le_rfl).trans htm
  constructor
  · change D.Seen w t ↔ _
    rw [← hhit]
    constructor
    · rintro ⟨u,y,hu,hy,le⟩
      rw [hd] at hu
      cases Option.some.inj hu
      rw [hx] at hy
      cases Option.some.inj hy
      exact le
    · exact fun le => ⟨s,x,hd,hx,le⟩
  · intro hno u y hu hy
    change D.run w _ = _ at hu
    rw [hd] at hu
    cases Option.some.inj hu
    rw [hx] at hy
    cases Option.some.inj hy
    exact le_of_eq (readout_zero_of_reject inv (fun hm => hno (htm.mp hm)))

variable {M : Machine Q Γ} {eQ : Q ≃ Fin q} {eΓ : Γ ≃ Fin k}
  {eps : ℚ} {hε : 0 < eps} {a : ℕ} {ha : 0 < a}

theorem Simulates.recognizes (h : Simulates M eQ eΓ eps hε a ha) :
    (decoder (M.compileWith eQ eΓ) eps hε a ha).Recognizes
      (fun w => ∃ t, (M.run (M.start w.get) t).state ∈ M.accepting) := by
  constructor
  · rintro w ⟨t,ht⟩
    exact ⟨t,(h w t).1.mpr ht⟩
  · intro w hw t
    exact (h w t).2 fun ht => hw ⟨t,ht⟩

theorem Simulates.window (h : Simulates M eQ eΓ eps hε a ha) (w : Word) (H : ℕ) :
    PEJ5WindowMachineTime.finiteWindowHit
      (decoder (M.compileWith eQ eΓ) eps hε a ha).windowConfig w H = true ↔
    ∃ t ≤ H, (M.run (M.start w.get) t).state ∈ M.accepting := by
  rw [Decoder.finiteWindowHit_iff_seen]
  exact exists_congr fun t => and_congr_right fun _ => (h w t).1

open PEJ5KVOnline
open PET1StandardRun.RationalRun (epsActive)

/-- The same five-layer run carries the stored fields, frozen cache and
weighted stack invariant through every finite observation from EOS. -/
theorem theorem1_standard_simulation (M : Machine Q Γ) (eQ : Q ≃ Fin q) (eΓ : Γ ≃ Fin k)
    (eps : ℚ) (hε : 0 < eps) :
    let P := M.compileWith eQ eΓ
    let a := coefficient P eps
    ∀ (n : ℕ) (word : Fin n → Bool) (t : ℕ),
      ∃ (s : PET1StandardRun.RationalRun.RunState P eps n t) (x : RunVec q (k+2)),
        run P eps a word (n+2+t) = some s ∧ s.hidden = some x ∧
        LinearStep.RowStored P a (by omega) word t x ∧
        PERunCachedWrite.Valid (wide q (k+2)) (s.cache 0 (epsActive P eps)) ∧
        OnBirthGrid s ∧ runStackError P (by omega) word t x ≤ PERunStep.stackRadius (k+2) := by
  let P := M.compileWith eQ eΓ
  let a := coefficient P eps
  dsimp only
  intro n word
  exact rationalRun_all P eps hε a le_rfl (by omega) word

theorem simulates (M : Machine Q Γ) (eQ : Q ≃ Fin q) (eΓ : Γ ≃ Fin k)
    (eps : ℚ) (hε : 0 < eps) :
    let P := M.compileWith eQ eΓ
    Simulates M eQ eΓ eps hε (coefficient P eps) (coefficient_pos P eps) := by
  exact simulates_of_rows M eQ eΓ eps hε _ _ le_rfl

/-- The step contract used by Theorem 2, with no time bound on the source. -/
theorem simulation (M : Machine Q Γ) (eQ : Q ≃ Fin q) (eΓ : Γ ≃ Fin k)
    (eps : ℚ) (hε : 0 < eps) :
    ∃ a, ∃ ha : 0 < a, Simulates M eQ eΓ eps hε a ha :=
  ⟨_, _, simulates M eQ eΓ eps hε⟩

theorem recognizes_machine (M : Machine Q Γ) (eQ : Q ≃ Fin q) (eΓ : Γ ≃ Fin k)
    (eps : ℚ) (hε : 0 < eps) :
    let P := M.compileWith eQ eΓ
    (decoder P eps hε (coefficient P eps) (coefficient_pos P eps)).Recognizes
      (fun w => ∃ t, (M.run (M.start w.get) t).state ∈ M.accepting) :=
  (simulates M eQ eΓ eps hε).recognizes

end Forward

/-- Theorem 1 and Corollary 6, geometric case. Both directions use the
same raw binary language and the prescribed positive rational stabilizer. -/
theorem language_iff (eps : ℚ) (hε : 0 < eps)
    (L : List Bool → Prop) :
    REPred L ↔ ∃ (d depth : ℕ) (net : Fin depth → LayerWeights d)
      (D : Decoder net), D.eps = eps ∧ D.Recognizes L := by
  classical
  constructor
  · intro hL
    obtain ⟨Q, hQ, M, hM⟩ := raw_machine_of_re hL
    let _ : Fintype Q := hQ
    let eQ := Fintype.equivFin Q
    let eΓ := Fintype.equivFin TapeSymbol
    obtain ⟨a,ha,sim⟩ := Forward.simulation M eQ eΓ eps hε
    let D := Forward.decoder (M.compileWith eQ eΓ) eps hε a ha
    refine ⟨_,5,_,D,rfl,?_⟩
    exact ⟨fun w hw => sim.recognizes.positive w ((hM w).mpr hw),
      fun w hw => sim.recognizes.negative w (fun h => hw ((hM w).mp h))⟩
  · rintro ⟨_,_,_,D,_,hr⟩
    exact language_re D hr

end CoconutDecember.PET1LinearRecognition

namespace CoconutDecember.PET1LinearRecognition.Decoder

open I4 PEJ5WindowMachineTime PET1NoDeadlineRE.Search
variable {d L : ℕ} {net : Fin L → LayerWeights d} (D : Decoder net)

/-- The scheduler and the numerical trajectory request the same grid. -/
theorem schedule145 (w : Word) (i : ℕ) :
    J5.rowPrecision (D.model w).a (D.model w).k0 (D.model w).len i =
      Schedule145.precision D.windowConfig.encoding w D.windowConfig.a i :=
  Schedule145.geom_precision w D.base D.coefficient i

/-- The lower threshold is inclusive and separated from a hit. -/
theorem rejects_at_low {k : ℕ} {state : PEJ5KVOnline.State net k} {x : Fin d → ℚ}
    (hx : state.hidden = some x) (hlo : x D.accept ≤ D.low) :
    D.rowHit state = false := by
  simp [rowHit, hx, not_le.mpr (hlo.trans_lt D.gap)]

/-- Increasing the inclusive horizon until the first successful window
finds the first accepting row itself, counted from EOS. -/
theorem first_hit (w : Word) (t : ℕ) :
    t ∈ runUntilAcceptance (finiteWindowHit D.windowConfig) w ↔
      D.Seen w t ∧ ∀ j < t, ¬ D.Seen w j := by
  rw [finds_first, D.finiteWindowHit_iff_seen]
  constructor
  · rintro ⟨⟨i,hit,hi⟩,prior⟩
    have miss (j : ℕ) (hj : j < t) (h : D.Seen w j) : False := by
      have yes := (D.finiteWindowHit_iff_seen w j).mpr ⟨j, le_rfl, h⟩
      rw [prior j hj] at yes
      contradiction
    have eq := le_antisymm hit (le_of_not_gt (fun h => miss i h hi))
    exact ⟨eq ▸ hi,miss⟩
  · rintro ⟨ht,hprior⟩
    refine ⟨⟨t,le_rfl,ht⟩,fun j hj => Bool.eq_false_iff.mpr ?_⟩
    intro yes
    obtain ⟨i,hij,hi⟩ := (D.finiteWindowHit_iff_seen w j).mp yes
    exact hprior i (hij.trans_lt hj) hi

theorem search_partrec : Partrec (runUntilAcceptance (finiteWindowHit D.windowConfig)) :=
  Partrec.rfind (finiteWindowHit_computable D).partrec.to₂

end CoconutDecember.PET1LinearRecognition.Decoder

namespace CoconutDecember.PET1LinearRecognition.Boundary

open PEJ5WindowMachineTime PET1RawREEquivalence.Encoding
private def eosValue : ℚ := -1183 / 2048

#guard observed (swap eosValue) [] 0 == some eosValue
#guard observed (swap eosValue) [] 1 == some (229 / 512)
#guard finiteWindowHit (swap eosValue).windowConfig [] 0
#guard !finiteWindowHit (swap (eosValue + 1/2048)).windowConfig [] 0
#guard !finiteWindowHit (swap (eosValue + 1)).windowConfig [] 0
#guard finiteWindowHit (swap (229 / 512)).windowConfig [] 1
#guard decodeWord (wordCode []) == []
#guard decodeWord (wordCode [false,false,true]) == [false,false,true]
#guard wordCode [false,false,true] != wordCode [true]

end CoconutDecember.PET1LinearRecognition.Boundary
