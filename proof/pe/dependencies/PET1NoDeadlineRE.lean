import PEJ5FramedOnlineEvaluator
import PEJ5WindowMachineTime
import PEJ6StandardOnlineTrajectory
import Mathlib.Computability.RE
import Mathlib.Computability.TuringMachine.ToPartrec
import PEJ11RowOffset

/-! No-deadline observation of the fixed rational geometric decoder.
The check at zero is the EOS row, and all later checks retain the actual
standard evaluator's saved hidden vector and the per-head KV history. -/

namespace CoconutDecember.PET1NoDeadlineRE

open I4 I10 J5 PEJ6StandardOnlineTrajectory PEJ6OnlineTrajectoryError
open PEJ6CertifiedPositionWindow PEJ6QuadraticWindowGain
open scoped BigOperators

abbrev Word := List Bool

/-- The order of the four rational embeddings is BOS, zero, one, EOS. -/
def tokenAt (w : Word) : ℕ → Option (Fin 4)
  | 0 => some 0
  | j+1 => if j = w.length then some 3 else
      w[j]?.map (fun bit => if bit then 2 else 1)

@[simp] theorem tokenAt_bos (w : Word) : tokenAt w 0 = some 0 := rfl

theorem tokenAt_word (w : Word) (j : Fin w.length) :
    tokenAt w (j.val+1) = some (if w[j] then 2 else 1) := by
  simp [tokenAt, Nat.ne_of_lt j.isLt, j.isLt]

@[simp] theorem tokenAt_eos (w : Word) : tokenAt w (w.length+1) = some 3 := by
  simp [tokenAt]

theorem tokenAt_feedback (w : Word) {i : ℕ} (h : w.length+2 ≤ i) :
    tokenAt w i = none := by
  cases i with
  | zero => omega
  | succ j =>
    have hj : w.length < j := by omega
    simp [tokenAt, Nat.ne_of_gt hj, List.getElem?_eq_none (Nat.le_of_lt hj)]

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
  k0 := 2
  len := w.length
  dmax := D.dmax

def input (w : Word) (k : ℕ) : PEJ5KVOnline.Input d :=
  numericInput (standardMode (D.model w) k) (standardOffset (D.model w) D.base D.base_gt_one k)

def run (w : Word) (k : ℕ) : Option (PEJ5KVOnline.State net k) :=
  runStandardOnline (D.model w) D.base D.base_gt_one k

def advance (w : Word) {k : ℕ} (s : PEJ5KVOnline.State net k) :
    Option (PEJ5KVOnline.State net (k+1)) :=
  PEJ5KVOnline.step (standardRadius (D.model w) D.base k) D.bias D.eps true D.coefficient
    2 w.length D.dmax s (D.input w k)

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
    D.eps true D.coefficient 2 w.length D.dmax (D.input w) hraw k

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

private theorem run_at_observation (w : Word) (s : ℕ) :
    ∃ state x, D.run w (eos w+s) = some state ∧ state.hidden = some x := by
  rw [show eos w+s = w.length+1+s+1 by unfold eos; omega]
  exact D.run_has_hidden w (w.length+1+s)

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
/-! The framed implementation uses the same J.11 coefficient as the
standard program. The position index is zero-based internally. -/

namespace Decoder

open PEJ5FramedOnlineEvaluator (Position)

variable {d L : ℕ} {net : Fin L → LayerWeights d} (D : Decoder net)

abbrev positionBudget : ℚ :=
  positionCoefficient net D.eps (standardBaseline (D.model []) D.base)

def framedPosition : Position := .geometric D.base D.positionBudget

theorem framedPosition_valid : D.framedPosition.Valid :=
  ⟨D.base_gt_one, by
    exact_mod_cast positionCoefficient_pos net D.eps (standardBaseline (D.model []) D.base)⟩

private def windowModel (w : Word) : WindowModel net where
  bias := D.bias
  eps := D.eps
  baseline := standardBaseline (D.model w) D.base
  a := D.coefficient
  k0 := 2
  len := w.length
  dmax := D.dmax
  mode := standardMode (D.model w)

/-- J.11 returns a scalar for every actual row. This is the same rational
value used by J.6, including at BOS, EOS, and after EOS. -/
theorem position_returns (w : Word) (i : ℕ) :
    D.framedPosition.offset D.coefficient 2 w.length i =
      some (standardOffset (D.model w) D.base D.base_gt_one i) := by
  let model := D.windowModel w
  change (PEJ11CertifiedReturn.certifiedReturn D.base
      (certifiedWindow_logBits model (i+1) i)).map (fun L => -((((i+1)-1 : ℕ) : ℚ) * L)) =
    some (certifiedWindow_offset model D.base D.base_gt_one (i+1) i)
  rw [certifiedWindow_log_returns model D.base D.base_gt_one]
  simp only [Nat.add_sub_cancel, Option.map_some, certifiedWindow_offset]

def framedInput (w : Word) (i : ℕ) : PEJ5FramedOnlineEvaluator.Input (Fin 4) :=
  match tokenAt w i with
  | some tok => .raw tok
  | none => .feedback

theorem framedReferenceInput (w : Word) (i : ℕ) :
    PEJ5FramedOnlineEvaluator.referenceInputs D.framedPosition D.coefficient 2 w.length
        D.embedding (framedInput w) i = D.input w i := by
  unfold PEJ5FramedOnlineEvaluator.referenceInputs PEJ5FramedOnlineEvaluator.referenceInput
    Position.referenceOffset input framedInput standardMode
  rw [D.position_returns w i]
  cases h : tokenAt w i <;> simp only [model, h] <;> rfl

def framedRun (w : Word) (k : ℕ) : Option (PEJ5FramedOnlineEvaluator.State net k) :=
  PEJ5FramedOnlineEvaluator.runOnline net (standardRadius (D.model w) D.base) D.bias
    D.eps D.framedPosition D.coefficient 2 w.length D.dmax D.embedding (framedInput w) k

theorem framedRun_ref (w : Word) (k : ℕ) :
    Option.Rel PEJ5FramedOnlineEvaluator.StateAt (D.framedRun w k) (D.run w k) := by
  have hin : PEJ5FramedOnlineEvaluator.referenceInputs D.framedPosition D.coefficient 2 w.length
      D.embedding (framedInput w) = D.input w := funext (D.framedReferenceInput w)
  have h := PEJ5FramedOnlineEvaluator.runOnline_eq_reference net
    (standardRadius (D.model w) D.base) D.bias D.eps D.framedPosition D.coefficient 2
    w.length D.dmax D.embedding (framedInput w) D.framedPosition_valid k
  rw [hin] at h
  exact h

def framedAdvance (w : Word) {k : ℕ} (s : PEJ5FramedOnlineEvaluator.State net k) :
    Option (PEJ5FramedOnlineEvaluator.State net (k+1)) :=
  PEJ5FramedOnlineEvaluator.step net (standardRadius (D.model w) D.base) D.bias D.eps
    D.framedPosition D.coefficient 2 w.length D.dmax D.embedding s (framedInput w k)

private theorem weakenRel {α β : Type} {r q : α → β → Prop} {xs : Option α} {ys : Option β}
    (h : Option.Rel r xs ys) (hq : ∀ x y, r x y → q x y) : Option.Rel q xs ys := by
  cases h with
  | none => exact .none
  | some h => exact .some (hq _ _ h)

theorem framedAdvance_ref (w : Word) {k : ℕ}
    {a : PEJ5FramedOnlineEvaluator.State net k} {r : PEJ5KVOnline.State net k}
    (h : PEJ5FramedOnlineEvaluator.StateAt a r) :
    Option.Rel PEJ5FramedOnlineEvaluator.StateAt (D.framedAdvance w a) (D.advance w r) := by
  have hs := (PEJ5FramedOnlineEvaluator.Position.evaluate_offset
    D.framedPosition D.coefficient 2 w.length k).trans (D.position_returns w k)
  obtain ⟨pos, hp, hv⟩ := Option.map_eq_some_iff.mp hs
  have hf := PEJ5FramedOnlineEvaluator.step_framed net (standardRadius (D.model w) D.base)
    D.bias D.eps D.framedPosition D.coefficient 2 w.length D.dmax D.embedding a
    (framedInput w k) h pos hp
  have hi : PEJ5FramedOnlineEvaluator.referenceInput D.embedding (framedInput w k) pos.offset =
      D.input w k := by
    rw [hv]
    simpa only [PEJ5FramedOnlineEvaluator.referenceInputs, Position.referenceOffset, D.position_returns w k, Option.getD_some]
      using D.framedReferenceInput w k
  rw [hi] at hf
  change Option.Rel _ (D.framedAdvance w a) (D.advance w r) at hf
  exact weakenRel hf (fun _ _ h => h.1)

/-- The cursor belongs to the just-saved hidden frame. Reading is pure
and the same cursor remains available to the next feedback pass. -/
def framedHit {k : ℕ} (s : PEJ5FramedOnlineEvaluator.State net k) : Bool :=
  (do
    let input ← s.hidden
    let row ← PEJ3AffineToBirthCache.readHidden d input
    return decide (D.high ≤ (row.input D.accept).getValue)).getD false

theorem framedHit_eq {k : ℕ} {a : PEJ5FramedOnlineEvaluator.State net k}
    {r : PEJ5KVOnline.State net k} (h : PEJ5FramedOnlineEvaluator.StateAt a r) :
    D.framedHit a = D.rowHit r := by
  have hh := h.1
  cases ha : a.hidden with
  | none =>
    cases hr : r.hidden with
    | none => simp [framedHit, rowHit, ha, hr]
    | some y =>
      rw [ha, hr] at hh
      cases hh
  | some cursor =>
    cases hr : r.hidden with
    | none =>
      rw [ha, hr] at hh
      cases hh
    | some y =>
      rw [ha, hr] at hh
      cases hh with
      | some rep =>
        obtain ⟨words, past, tail, hc, hw, hx⟩ := rep
        have hh := PEJ3AffineToBirthCache.readHidden_framed words hw past (PEJ3ScoreTape.Cell.endRows :: tail)
        simp [framedHit, rowHit, ha, hr, hc, hh, hx]

def framedScan (w : Word) :
    (s : ℕ) → Option (PEJ5FramedOnlineEvaluator.State net (eos w+s) × Bool)
  | 0 => (D.framedRun w (eos w)).map (fun state => (state, D.framedHit state))
  | s+1 => do
    let (old, found) ← framedScan w s
    let next ← D.framedAdvance w old
    return (next, found || D.framedHit next)

end Decoder

end CoconutDecember.PET1NoDeadlineRE

namespace CoconutDecember.PET1NoDeadlineRE.Search

variable {α : Type}

/-- Test observation 0 first, then successive observations until a test succeeds.
The partial result is the first successful observation index. -/
def runUntilAcceptance (test : α → ℕ → Bool) (a : α) : Part ℕ :=
  Nat.rfind (test a : ℕ →. Bool)

theorem accepts_iff_exists_row (test : α → ℕ → Bool) (a : α) :
    (runUntilAcceptance test a).Dom ↔ ∃ s, test a s = true := by
  change (Nat.rfind (test a : ℕ →. Bool)).Dom ↔ _
  constructor
  · intro h
    obtain ⟨s, hs, _⟩ := (Nat.rfind_dom (p := (test a : ℕ →. Bool))).mp h
    exact ⟨s, (Part.mem_some_iff.mp hs).symm⟩
  · rintro ⟨s, hs⟩
    exact (Nat.rfind_dom (p := (test a : ℕ →. Bool))).mpr
      ⟨s, Part.mem_some_iff.mpr hs.symm, fun {_} _ => Part.some_dom _⟩

theorem finds_first (test : α → ℕ → Bool) (a : α) (s : ℕ) :
    s ∈ runUntilAcceptance test a ↔
      test a s = true ∧ ∀ j < s, test a j = false := by
  change s ∈ Nat.rfind (test a : ℕ →. Bool) ↔ _
  constructor
  · intro h
    obtain ⟨hs, hprior⟩ := (Nat.mem_rfind (p := (test a : ℕ →. Bool))).mp h
    exact ⟨(Part.mem_some_iff.mp hs).symm, fun j hj => (Part.mem_some_iff.mp (hprior hj)).symm⟩
  · rintro ⟨hs, hprior⟩
    exact (Nat.mem_rfind (p := (test a : ℕ →. Bool))).mpr
      ⟨Part.mem_some_iff.mpr hs.symm, fun {j} hj => Part.mem_some_iff.mpr (hprior j hj).symm⟩

/-- The state at observation s uses exactly s transitions from the initial
observation state. -/
def stateAt {σ : Type} (initial : α → σ) (step : α → ℕ × σ → σ) (a : α) :
    ℕ → σ
  | 0 => initial a
  | s + 1 => step a (s, stateAt initial step a s)

theorem stateAt_computable {σ : Type} [Primcodable α] [Primcodable σ]
    {initial : α → σ} {step : α → ℕ × σ → σ}
    (hinit : Computable initial) (hstep : Computable₂ step) :
    Computable₂ (stateAt initial step) := by
  have hstep' : Computable₂ (fun (p : α × ℕ) (ys : ℕ × σ) => step p.1 ys) :=
    hstep.comp₂ (Computable.fst.comp Computable.fst) Computable.snd
  have h := Computable.nat_rec Computable.snd (hinit.comp Computable.fst) hstep'
  refine h.of_eq ?_
  rintro ⟨a, s⟩
  induction s with
  | zero => rfl
  | succ s ih => exact congrArg (fun v => step a (s, v)) ih

end CoconutDecember.PET1NoDeadlineRE.Search

namespace CoconutDecember.PET1NoDeadlineRE.Search

variable {α σ : Type}

private abbrev Cursor (α σ : Type) := α × ℕ × σ

/-- Check the current row; only a negative check advances the row state. -/
private def advanceOrAccept (step : α → ℕ × σ → σ)
    (hit : α → ℕ × σ → Bool) (c : Cursor α σ) : ℕ ⊕ Cursor α σ :=
  bif hit c.1 c.2 then .inl c.2.1 else .inr (c.1, c.2.1 + 1, step c.1 c.2)

private def cursorAt (initial : α → σ) (step : α → ℕ × σ → σ)
    (a : α) (i : ℕ) : Cursor α σ :=
  (a, i, stateAt initial step a i)

/-- The continuation stores the current encoded state and advances it once
after each negative observation. Observation zero uses the initial state. -/
def runSerial (initial : α → σ) (step : α → ℕ × σ → σ)
    (hit : α → ℕ × σ → Bool) (a : α) : Part ℕ :=
  PFun.fix (advanceOrAccept step hit : Cursor α σ →. ℕ ⊕ Cursor α σ)
    (cursorAt initial step a 0)

private theorem fix_from_hit (initial : α → σ) (step : α → ℕ × σ → σ)
    (hit : α → ℕ × σ → Bool) (a : α) (i : ℕ)
    (h : hit a (i, stateAt initial step a i) = true) :
    i ∈ PFun.fix (advanceOrAccept step hit : Cursor α σ →. ℕ ⊕ Cursor α σ)
      (cursorAt initial step a i) := by
  apply PFun.fix_stop
  exact Part.mem_some_iff.mpr (by simp [advanceOrAccept, cursorAt, h])

private theorem step_from_miss (initial : α → σ) (step : α → ℕ × σ → σ)
    (hit : α → ℕ × σ → Bool) (a : α) (i : ℕ)
    (h : hit a (i, stateAt initial step a i) = false) :
    Sum.inr (cursorAt initial step a (i + 1)) ∈
      (advanceOrAccept step hit : Cursor α σ →. ℕ ⊕ Cursor α σ)
        (cursorAt initial step a i) := by
  exact Part.mem_some_iff.mpr (by simp [advanceOrAccept, cursorAt, stateAt, h])

theorem runSerial_eq_search (initial : α → σ) (step : α → ℕ × σ → σ)
    (hit : α → ℕ × σ → Bool) (a : α) :
    runSerial initial step hit a =
      runUntilAcceptance (fun b i => hit b (i, stateAt initial step b i)) a := by
  let f : Cursor α σ →. ℕ ⊕ Cursor α σ := advanceOrAccept step hit
  let atRow := cursorAt initial step a
  let test := fun i => hit a (i, stateAt initial step a i)
  ext result
  change result ∈ PFun.fix f (atRow 0) ↔
    result ∈ runUntilAcceptance (fun b i => hit b (i, stateAt initial step b i)) a
  rw [finds_first]
  constructor
  · intro hrun
    let C := fun c : Cursor α σ =>
      ∀ i, c = atRow i → i ≤ result ∧ test result = true ∧
        ∀ j, i ≤ j → j < result → test j = false
    have hf : C (atRow 0) := PFun.fixInduction (C := C) hrun (fun c hc ih => by
      intro i hei
      subst c
      cases hti : test i with
      | true =>
          have hstop : Sum.inl i ∈ f (atRow i) :=
            Part.mem_some_iff.mpr (by simp [advanceOrAccept, atRow, cursorAt, test, hti])
          have heq : result = i :=
            Part.mem_unique hc (PFun.fix_stop hstop)
          subst result
          exact ⟨le_rfl, hti, fun _ hlo hhi => (Nat.not_lt_of_ge hlo hhi).elim⟩
      | false =>
          have hnext := step_from_miss initial step hit a i hti
          obtain ⟨hlo, hok, hprior⟩ := ih (atRow (i + 1)) hnext (i + 1) rfl
          refine ⟨by omega, hok, ?_⟩
          intro j hj hjr
          by_cases hji : j = i
          · exact hji.symm ▸ hti
          · exact hprior j (by omega) hjr)
    obtain ⟨_, hfirst, hprior⟩ := hf 0 rfl
    exact ⟨hfirst, fun j hj => hprior j (Nat.zero_le j) hj⟩
  · rintro ⟨hfirst, hprior⟩
    have hreach : ∀ distance i, i + distance = result → result ∈ PFun.fix f (atRow i) := by
      intro distance
      induction distance with
      | zero =>
          intro i hi
          have h : i = result := by omega
          subst i
          exact fix_from_hit initial step hit a result hfirst
      | succ distance ih =>
          intro i hi
          have hmiss := hprior i (by omega)
          have hnext := step_from_miss initial step hit a i hmiss
          rw [PFun.fix_fwd_eq (f := f) hnext]
          exact ih (i + 1) (by omega)
    exact hreach result 0 (Nat.zero_add _)

theorem runSerial_dom_iff (initial : α → σ) (step : α → ℕ × σ → σ)
    (hit : α → ℕ × σ → Bool) (a : α) :
    (runSerial initial step hit a).Dom ↔
      ∃ s, hit a (s, stateAt initial step a s) = true := by
  rw [runSerial_eq_search, accepts_iff_exists_row]

section Computability

variable [Primcodable α] [Primcodable σ]

theorem runSerial_partrec {initial : α → σ} {step : α → ℕ × σ → σ}
    {hit : α → ℕ × σ → Bool} (hinit : Computable initial)
    (hstep : Computable₂ step) (hhit : Computable₂ hit) :
    Partrec (runSerial initial step hit) := by
  have hindex : Computable (fun c : Cursor α σ => c.2.1) :=
    Computable.fst.comp Computable.snd
  have hstate : Computable (advanceOrAccept step hit) := by
    exact Computable.cond (hhit.comp Computable.fst Computable.snd)
      (Computable.sumInl.comp hindex)
      (Computable.sumInr.comp (Computable.fst.pair
        ((Computable.succ.comp hindex).pair (hstep.comp Computable.fst Computable.snd))))
  exact (Partrec.fix hstate.partrec).comp
    (Computable.id.pair ((Computable.const 0).pair hinit))

theorem runSerial_language_re {initial : α → σ} {step : α → ℕ × σ → σ}
    {hit : α → ℕ × σ → Bool} (hinit : Computable initial)
    (hstep : Computable₂ step) (hhit : Computable₂ hit) :
    REPred (fun a => ∃ s, hit a (s, stateAt initial step a s) = true) :=
  (runSerial_partrec hinit hstep hhit).dom_re.of_eq (runSerial_dom_iff initial step hit)

end Computability
end CoconutDecember.PET1NoDeadlineRE.Search

namespace CoconutDecember.PET1NoDeadlineRE

open I4 I10 PEJ3ScoreTape

namespace Coding

/-- Six distinguishable cell cases with a finite, explicit natural code. -/
def cellCode : Cell → ℕ
  | .origin => 0
  | .sign false => 1
  | .sign true => 2
  | .bit false => 3
  | .bit true => 4
  | .stop => 5
  | .endRows => 6

def cellOf : ℕ → Cell
  | 0 => .origin
  | 1 => .sign false
  | 2 => .sign true
  | 3 => .bit false
  | 4 => .bit true
  | 5 => .stop
  | 6 => .endRows
  | _ => .origin

@[simp] theorem cellOf_code (c : Cell) : cellOf (cellCode c) = c := by
  cases c with
  | origin => rfl
  | sign b => cases b <;> rfl
  | bit b => cases b <;> rfl
  | stop => rfl
  | endRows => rfl

abbrev TapeCode := List ℕ × List ℕ

def tapeCode (x : Cursor) : TapeCode := (x.left.map cellCode, x.right.map cellCode)

def tapeOf (x : TapeCode) : Cursor := ⟨x.1.map cellOf, x.2.map cellOf⟩

@[simp] theorem tapeOf_code (c : Cursor) : tapeOf (tapeCode c) = c := by
  cases c
  simp [tapeOf, tapeCode, List.map_map, Function.comp_def]

abbrev TrafficCode := ℕ × ℕ × ℕ × ℕ
abbrev PositionCode := ℕ × ℕ

/-- One list per layer, one cursor per head, the actual hidden cursor,
and the finite counters. Fixed dimensions are supplied by the decoder. -/
abbrev Packed := List (List TapeCode) × Option TapeCode × TrafficCode × PositionCode

/-- The flag is computed by reading the stored frame at the step that saves it. -/
abbrev SavedCode := Bool × Option Packed

private def trafficCode (t : PEJ5FramedRowAndCache.Traffic) : TrafficCode :=
  (t.chargedReads, t.chargedWrites, t.headMoves, t.booleanScans)

private def trafficOf : TrafficCode → PEJ5FramedRowAndCache.Traffic
  | (r, w, m, s) => ⟨r, w, m, s⟩

private def positionCode (p : PEJ5FramedOnlineEvaluator.PositionWork) : PositionCode :=
  (p.tailChecks, p.seriesTerms)

private def positionOf : PositionCode → PEJ5FramedOnlineEvaluator.PositionWork
  | (c, t) => ⟨c, t⟩

def pack {d L k : ℕ} {net : Fin L → LayerWeights d}
    (s : PEJ5FramedOnlineEvaluator.State net k) : Packed :=
  (List.ofFn (fun j => List.ofFn (fun h => tapeCode (s.caches j h))),
    s.hidden.map tapeCode, trafficCode s.work, positionCode s.positionWork)

private def unpackCache {d L : ℕ} (net : Fin L → LayerWeights d) (lanes : List (List TapeCode)) :
    PEJ5FramedRowAndCache.RowTapes net :=
  fun j h => tapeOf ((((lanes[j.val]?).getD [])[h.val]?).getD ([], []))

def unpack {d L k : ℕ} (net : Fin L → LayerWeights d) :
    Packed → PEJ5FramedOnlineEvaluator.State net k
  | (lanes, hidden, work, position) =>
    ⟨unpackCache net lanes, hidden.map tapeOf, trafficOf work, positionOf position⟩

@[simp] theorem unpack_pack {d L k : ℕ} {net : Fin L → LayerWeights d}
    (s : PEJ5FramedOnlineEvaluator.State net k) : unpack net (pack s) = s := by
  cases s with
  | mk caches hidden work position =>
    have hc :
        unpackCache net (List.ofFn (fun j => List.ofFn (fun h => tapeCode (caches j h)))) = caches := by
      funext j h
      simp [unpackCache, j.isLt, h.isLt]
    have hh : (hidden.map tapeCode).map tapeOf = hidden := by
      cases hidden <;> simp
    rw [pack, unpack, hc, hh]
    cases work
    cases position
    rfl

end Coding

namespace Decoder

open Coding

variable {d L : ℕ} {net : Fin L → LayerWeights d} (D : Decoder net)

def saveCode {k : ℕ} (s : Option (PEJ5FramedOnlineEvaluator.State net k)) : SavedCode :=
  match s with
  | none => (false, none)
  | some st => (D.framedHit st, some (pack st))

def initialCode (_ : Word) : SavedCode :=
  D.saveCode (some (PEJ5FramedOnlineEvaluator.empty net))

/-- One complete framed update on its actual coded buffers, with the
position taken from the counter. An invalid update yields an empty
result. Well-formed reachable prefixes always follow the successful arm. -/
def encodedAdvance (w : Word) (atRow : ℕ × SavedCode) : SavedCode :=
  match atRow.2.2 with
  | none => (false, none)
  | some code =>
    D.saveCode (D.framedAdvance w (unpack (k := atRow.1) net code))

def codeAt (w : Word) (k : ℕ) : SavedCode :=
  Search.stateAt D.initialCode D.encodedAdvance w k

theorem codeAt_eq (w : Word) (k : ℕ) : D.codeAt w k = D.saveCode (D.framedRun w k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change D.encodedAdvance w (k, D.codeAt w k) = _
    rw [ih]
    change D.encodedAdvance w (k, D.saveCode (D.framedRun w k)) =
      D.saveCode ((D.framedRun w k).bind (D.framedAdvance w))
    cases h : D.framedRun w k with
    | none => rfl
    | some s => simp [encodedAdvance, saveCode]

def eosCode (w : Word) : SavedCode :=
  D.codeAt w (eos w)

def feedbackCode (w : Word) (atRow : ℕ × SavedCode) : SavedCode :=
  D.encodedAdvance w (eos w+atRow.1, atRow.2)

def thresholdCode (_ : Word) (atRow : ℕ × SavedCode) : Bool :=
  atRow.2.1

theorem feedback_states (w : Word) (s : ℕ) :
    Search.stateAt D.eosCode D.feedbackCode w s = D.codeAt w (eos w+s) := by
  induction s with
  | zero => rfl
  | succ s ih =>
    change D.encodedAdvance w (eos w+s, Search.stateAt D.eosCode D.feedbackCode w s) =
      D.encodedAdvance w (eos w+s, D.codeAt w (eos w+s))
    rw [ih]

private theorem related_some_right {α β : Type} {R : α → β → Prop}
    {x : Option α} {b : β} (h : Option.Rel R x (some b)) :
    ∃ a, x = some a ∧ R a b := by
  cases h with
  | some h => exact ⟨_, rfl, h⟩

theorem encoded_threshold_iff (w : Word) (s : ℕ) :
    thresholdCode w (s, Search.stateAt D.eosCode D.feedbackCode w s) = true ↔ D.Seen w s := by
  rw [D.feedback_states w s, D.codeAt_eq w (eos w+s)]
  obtain ⟨r, _, hr, _⟩ := D.run_at_observation w s
  have hruns := D.framedRun_ref w (eos w+s)
  rw [hr] at hruns
  obtain ⟨a, ha, h⟩ := related_some_right hruns
  rw [ha]
  change D.framedHit a = true ↔ D.Seen w s
  rw [D.framedHit_eq h, D.rowHit_iff hr]

/-- The stateful partial search begins at the saved EOS state. It reads
one flag and, on a miss, takes exactly one feedback step. -/
def runUntilAcceptance (w : Word) : Part ℕ :=
  Search.runSerial D.eosCode D.feedbackCode thresholdCode w

theorem accepts_iff_exists_row (w : Word) :
    (D.runUntilAcceptance w).Dom ↔ D.Accepts w := by
  rw [runUntilAcceptance, Search.runSerial_dom_iff]
  exact exists_congr (D.encoded_threshold_iff w)

theorem recognizer_first (w : Word) (s : ℕ) :
    s ∈ D.runUntilAcceptance w ↔ D.Seen w s ∧ ∀ j < s, ¬ D.Seen w j := by
  rw [runUntilAcceptance, Search.runSerial_eq_search, Search.finds_first]
  constructor
  · rintro ⟨hs, hpre⟩
    refine ⟨(D.encoded_threshold_iff w s).mp hs, fun j hj hj' => ?_⟩
    have hh := (D.encoded_threshold_iff w j).mpr hj'
    rw [hpre j hj] at hh
    contradiction
  · rintro ⟨hs, hpre⟩
    refine ⟨(D.encoded_threshold_iff w s).mpr hs, fun j hj => ?_⟩
    cases hb : thresholdCode w (j, Search.stateAt D.eosCode D.feedbackCode w j) with
    | false => rfl
    | true => exact (hpre j hj ((D.encoded_threshold_iff w j).mp hb)).elim

theorem recognizer_undefined (w : Word) (h : ∀ s, ¬ D.Seen w s) : ¬ (D.runUntilAcceptance w).Dom := by
  rintro hd
  obtain ⟨s, hs⟩ := (D.accepts_iff_exists_row w).mp hd
  exact h s hs

theorem eos_computable : Computable eos :=
  Primrec.nat_add.to_comp.comp Computable.list_length (Computable.const 2)

/-- The remaining effectiveness premise is for one specific executable
coded framed row, including the flag extraction. There is no assumed
decision procedure for membership, or time bound on the recognizer. -/
theorem recognizer_partrec (hstep : Computable₂ D.encodedAdvance) :
    Partrec D.runUntilAcceptance := by
  have hinit : Computable D.initialCode := Computable.const _
  have heos : Computable D.eosCode :=
    (Search.stateAt_computable hinit hstep).comp Computable.id eos_computable
  have hoff : Computable (fun t : Word × (ℕ × SavedCode) => eos t.1 + t.2.1) :=
    Primrec.nat_add.to_comp.comp (eos_computable.comp Computable.fst) (Computable.fst.comp Computable.snd)
  have hnext : Computable₂ D.feedbackCode :=
    hstep.comp₂ Computable.fst (hoff.pair (Computable.snd.comp Computable.snd))
  have hhit : Computable₂ thresholdCode :=
    Computable.fst.comp (Computable.snd.comp Computable.snd)
  exact Search.runSerial_partrec heos hnext hhit

theorem language_re {language : Word → Prop} (h : D.Recognizes language)
    (hstep : Computable₂ D.encodedAdvance) : REPred language := by
  apply (D.recognizer_partrec hstep).dom_re.of_eq
  intro w
  exact (D.accepts_iff_exists_row w).trans (D.accepts_iff_language h w)

end Decoder
end CoconutDecember.PET1NoDeadlineRE

namespace CoconutDecember.PET1NoDeadlineRE.Effective

open J5 PEJ11RowOffset

private theorem natPow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) :=
  Primrec₂.unpaired'.1 Nat.Primrec.pow

theorem rowPrecision_primrec (a k : ℕ) : Primrec₂ (rowPrecision a k) := by
  unfold rowPrecision
  exact Primrec.nat_mul.comp (Primrec.const a)
    (natPow.comp (Primrec.nat_add.comp (Primrec.nat_add.comp Primrec.fst Primrec.snd)
      (Primrec.const 2)) (Primrec.const k))

/-- Dynamic sensitivity with positive numerator and denominator, followed by
the requested row precision and its one-based absolute position. -/
abbrev OffsetParameters := ℕ × ℕ × ℕ × ℕ

def offsetSensitivity (x : OffsetParameters) : ℚ :=
  ((x.1 : ℚ) + 1) / ((x.2.1 : ℚ) + 1)

private theorem offsetSensitivity_pos (x : OffsetParameters) : 0 < offsetSensitivity x := by
  unfold offsetSensitivity
  positivity

private def need (x : OffsetParameters) : ℕ :=
  2^x.2.2.1 * (2 * (x.1+1) * (x.2.2.2+1)^3)

private theorem need_primrec : Primrec need := by
  unfold need
  have hq : Primrec (fun x : OffsetParameters => x.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hi : Primrec (fun x : OffsetParameters => x.2.2.2 + 1) :=
    Primrec.nat_add.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)) (Primrec.const 1)
  have hnum : Primrec (fun x : OffsetParameters => 2 * (x.1+1)) :=
    Primrec.nat_mul.comp (Primrec.const 2) (Primrec.nat_add.comp Primrec.fst (Primrec.const 1))
  exact Primrec.nat_mul.comp (natPow.comp (Primrec.const 2) hq)
    (Primrec.nat_mul.comp hnum (natPow.comp hi (Primrec.const 3)))

private def precisionTest (x : OffsetParameters) (b : ℕ) : Prop :=
  need x ≤ 2^b * (x.2.1+1)

private instance (x : OffsetParameters) (b : ℕ) : Decidable (precisionTest x b) :=
  inferInstanceAs (Decidable (need x ≤ 2^b * (x.2.1+1)))

private theorem precisionTest_primrec : PrimrecRel precisionTest := by
  unfold precisionTest
  have hden : Primrec (fun z : OffsetParameters × ℕ => z.1.2.1 + 1) :=
    Primrec.nat_add.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)) (Primrec.const 1)
  exact Primrec.nat_le.comp (need_primrec.comp Primrec.fst)
    (Primrec.nat_mul.comp (natPow.comp (Primrec.const 2) Primrec.snd) hden)

private theorem precisionTest_iff (x : OffsetParameters) (b : ℕ) :
    peLogBits x.2.2.1 x.2.2.2 (offsetSensitivity x) ≤ b ↔ precisionTest x b := by
  have hC := offsetSensitivity_pos x
  rw [peLogBits_le_iff _ _ _ _ hC]
  unfold peLogTolerance rowUnit
  rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
  change (1:ℚ) * (2^x.2.2.1 * (2 * offsetSensitivity x * ((x.2.2.2 : ℚ)+1)^3))
      ≤ 1 * (2:ℚ)^b ↔ precisionTest x b
  unfold offsetSensitivity
  rw [one_mul, one_mul]
  have heq : (2:ℚ)^x.2.2.1 * (2 * (((x.1:ℚ)+1) / ((x.2.1:ℚ)+1)) *
      ((x.2.2.2:ℚ)+1)^3) = (need x : ℚ) / ((x.2.1:ℚ)+1) := by
    push_cast [need]
    ring
  rw [heq, div_le_iff₀ (by positivity)]
  unfold precisionTest
  exact_mod_cast iff_of_eq rfl

private theorem precisionTest_exists (x : OffsetParameters) : ∃ b, precisionTest x b :=
  ⟨_, (precisionTest_iff x _).1 le_rfl⟩

theorem peLogBits_computable :
    Computable (fun x : OffsetParameters => peLogBits x.2.2.1 x.2.2.2 (offsetSensitivity x)) := by
  apply (Computable.find precisionTest_primrec.decide.to_comp.computablePred precisionTest_exists).of_eq
  intro x
  apply le_antisymm
  · exact Nat.find_min' (precisionTest_exists x) ((precisionTest_iff x _).1 le_rfl)
  · exact (precisionTest_iff x _).2 (Nat.find_spec (precisionTest_exists x))

private theorem integerTail_primrec (u v : ℕ) :
    PrimrecRel fun bits r => PEJ11TailTest.accept (2^bits) (u^2) (v^2)
        (PEJ11TailTest.cursor u v r) = true := by
  apply PrimrecRel.of_eq (r := fun bits r =>
    (2 * u ^ (2*r+1) * v^2) * 2^bits ≤ (2*r+1) * v^(2*r+1) * (v^2-u^2))
  · change PrimrecPred (fun x : ℕ × ℕ =>
      (2 * u ^ (2*x.2+1) * v^2) * 2^x.1 ≤ (2*x.2+1) * v^(2*x.2+1) * (v^2-u^2))
    have hodd : Primrec (fun x : ℕ × ℕ => 2*x.2+1) :=
      Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd) (Primrec.const 1)
    have hu := natPow.comp (Primrec.const u) hodd
    have hv := natPow.comp (Primrec.const v) hodd
    have hb : Primrec (fun x : ℕ × ℕ => 2^x.1) := natPow.comp (Primrec.const 2) Primrec.fst
    exact Primrec.nat_le.comp
      (Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.const 2) hu)
        (Primrec.const (v^2))) hb)
      (Primrec.nat_mul.comp (Primrec.nat_mul.comp hodd hv) (Primrec.const (v^2-u^2)))
  · intro bits r
    rw [PEJ11TailTest.cursor_at]
    simp [PEJ11TailTest.accept]

/-- The first index returned by the executable J.11 finite search is
itself a total computable function of the requested precision. -/
theorem terms_computable (B : ℚ) (hB : 1 < B) :
    Computable (PELogSeries.terms B hB) := by
  have hp : ComputablePred (fun x : ℕ × ℕ => PELogSeries.tailBound B x.2 ≤ rowUnit x.1) :=
    (integerTail_primrec (PELogSeries.argument B).num.toNat (PELogSeries.argument B).den).decide.to_comp.computablePred.of_eq
      (fun x => PEJ11FirstStop.cursorAccept_iff B hB x.1 x.2)
  have he (bits : ℕ) : ∃ r, PELogSeries.tailBound B r ≤ rowUnit bits :=
    ⟨PELogSeries.terms B hB bits, (PELogSeries.terms_spec B hB bits).1⟩
  apply (Computable.find hp he).of_eq
  intro bits
  apply Nat.le_antisymm
  · exact Nat.find_min' (he bits) (PELogSeries.terms_spec B hB bits).1
  · exact Nat.le_of_not_gt fun h =>
      (not_le_of_gt ((PELogSeries.terms_spec B hB bits).2 _ h))
        (Nat.find_spec (he bits))

private abbrev AccEncoding := ℕ × ℕ × ℕ

private def advanceCode (u v n : ℕ) (s : AccEncoding) : AccEncoding :=
  (s.1 * (v^2 * (2*n+3)) + 2*s.2.2*u^2, s.2.1 * (v^2 * (2*n+3)), s.2.2 * (u^2 * (2*n+3)))

private theorem advanceCode_primrec (u v : ℕ) : Primrec₂ (advanceCode u v) := by
  unfold advanceCode
  have hodd : Primrec (fun z : ℕ × AccEncoding => 2*z.1+3) :=
    Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.fst) (Primrec.const 3)
  have h1 : Primrec (fun z : ℕ × AccEncoding => z.2.1) := Primrec.fst.comp Primrec.snd
  have h2 : Primrec (fun z : ℕ × AccEncoding => z.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have h3 : Primrec (fun z : ℕ × AccEncoding => z.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have hv := Primrec.nat_mul.comp (Primrec.const (v^2)) hodd
  have hu := Primrec.nat_mul.comp (Primrec.const (u^2)) hodd
  exact (Primrec.nat_add.comp (Primrec.nat_mul.comp h1 hv) (Primrec.nat_mul.comp
    (Primrec.nat_mul.comp (Primrec.const 2) h3) (Primrec.const (u^2)))).pair
    ((Primrec.nat_mul.comp h2 hv).pair (Primrec.nat_mul.comp h3 hu))

private def accCode (u v r : ℕ) : AccEncoding :=
  r.rec (2*u,v,u) (advanceCode u v)

private theorem accCode_spec (u v r : ℕ) :
    let s := PEJ11ProductSum.nonempty u v r
    accCode u v r = (s.num,s.den,s.weight) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    change advanceCode u v r (accCode u v r) = _
    rw [ih]
    rfl

theorem productSum_primrec (u v : ℕ) : Primrec (PEJ11ProductSum.productSum u v) := by
  have hacc : Primrec (accCode u v) := Primrec.nat_rec₁ _ (advanceCode_primrec u v)
  refine (Primrec.nat_casesOn₁ (0,1)
    ((Primrec.fst.comp hacc).pair (Primrec.fst.comp (Primrec.snd.comp hacc)))).of_eq ?_
  intro r
  cases r with
  | zero => rfl
  | succ r =>
    change ((accCode u v r).1, (accCode u v r).2.1) = _
    rw [accCode_spec]
    rfl

/-- On the admissible geometric base the signed offset is represented as
the negation of the ratio of two computed naturals, without reduction. -/
def stepOffsetCode (B : ℚ) (hB : 1 < B) (x : OffsetParameters) : ℕ × ℕ :=
  let z := PELogSeries.argument B
  let b := peLogBits x.2.2.1 x.2.2.2 (offsetSensitivity x)
  let p := PEJ11ProductSum.productSum z.num.toNat z.den (PELogSeries.terms B hB b)
  ((x.2.2.2 - 1) * p.1, p.2)

theorem stepOffsetCode_computable (B : ℚ) (hB : 1 < B) : Computable (stepOffsetCode B hB) := by
  let z := PELogSeries.argument B
  have hsum := (productSum_primrec z.num.toNat z.den).to_comp.comp
    ((terms_computable B hB).comp peLogBits_computable)
  have hi : Primrec (fun x : OffsetParameters => x.2.2.2 - 1) :=
    Primrec.nat_sub.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)) (Primrec.const 1)
  exact (Primrec.nat_mul.to_comp.comp hi.to_comp (Computable.fst.comp hsum)).pair
    (Computable.snd.comp hsum)

theorem stepOffsetCode_decodes (B : ℚ) (hB : 1 < B) (x : OffsetParameters) :
    let code := stepOffsetCode B hB x
    rowOffset B (offsetSensitivity x) x.2.2.1 x.2.2.2 =
      some (-((code.1 : ℚ) / (code.2 : ℚ))) := by
  dsimp only [stepOffsetCode]
  unfold rowOffset PEJ11CertifiedReturn.certifiedReturn
  rw [PEJ11FirstStop.firstStop_eq_terms B hB]
  simp only [Option.map_some, Nat.cast_mul, Option.some.injEq]
  ring

theorem stepOffsetCode_den_pos (B : ℚ) (hB : 1 < B) (x : OffsetParameters) :
    0 < (stepOffsetCode B hB x).2 := by
  have hodd (r : ℕ) : 0 < PEJ11ProductSum.oddProduct r := by
    induction r with
    | zero => decide
    | succ r ih => exact Nat.mul_pos ih (by omega)
  unfold stepOffsetCode
  rw [PEJ11ProductSum.productSum_denominator]
  exact Nat.mul_pos (Nat.pow_pos (PELogSeries.argument B).den_pos) (hodd _)

open I4 PEJ6CertifiedPositionWindow PEJ6StandardOnlineTrajectory

private theorem natSensitivity (C q i : ℕ) (hC : 0 < C) :
    offsetSensitivity (C-1,0,q,i) = (C : ℚ) := by
  change (((C-1 : ℕ) : ℚ)+1) / ((0 : ℚ) + 1) = (C : ℚ)
  simp only [zero_add, div_one]
  exact_mod_cast (Nat.sub_add_cancel (by omega : 1 ≤ C))

/-- An actual J.11 offset code with input length and observation index both
variable. The base, schedule coefficients, and sensitivity are fixed. -/
def scheduledOffsetCode (B : ℚ) (hB : 1 < B) (C a k n i : ℕ) : ℕ × ℕ :=
  stepOffsetCode B hB (C-1,0,rowPrecision a k n (i+1),i+1)

theorem scheduledOffsetCode_computable (B : ℚ) (hB : 1 < B) (C a k : ℕ) :
    Computable₂ (scheduledOffsetCode B hB C a k) := by
  change Computable (fun x : ℕ × ℕ => stepOffsetCode B hB
    (C-1,0,rowPrecision a k x.1 (x.2+1),x.2+1))
  have hi : Primrec (fun x : ℕ × ℕ => x.2+1) :=
    Primrec.nat_add.comp Primrec.snd (Primrec.const 1)
  have hq := (rowPrecision_primrec a k).comp Primrec.fst hi
  exact (stepOffsetCode_computable B hB).comp
    (((Primrec.const (C-1)).pair ((Primrec.const 0).pair (hq.pair hi))).to_comp)

private theorem rowOffset_eq_window {d L : Nat} {net : Fin L → LayerWeights d}
    (wm : WindowModel net) (B : ℚ) (hB : 1 < B) (i : ℕ) :
    rowOffset B (positionCoefficient net wm.eps wm.baseline : ℚ)
        (windowRowPrecision wm i) (i+1) =
      some (certifiedWindow_offset wm B hB (i+1) i) := by
  unfold rowOffset certifiedWindow_offset
  change (PEJ11CertifiedReturn.certifiedReturn B (certifiedWindow_logBits wm (i+1) i)).map _ = _
  rw [certifiedWindow_log_returns wm B hB]
  simp

set_option maxHeartbeats 600000 in
/-- The computable offset code decodes to the offset actually consumed by
the numerical J.6 online evaluator, including its current-row precision. -/
theorem standardOffset_decodes {d L vocab : Nat} {net : Fin L → LayerWeights d}
    (model : StandardModel net vocab) (B : ℚ) (hB : 1 < B) (i : ℕ) :
    let code := scheduledOffsetCode B hB
      (positionCoefficient net model.eps (standardBaseline model B)) model.a model.k0 model.len i
    standardOffset model B hB i = -((code.1 : ℚ) / (code.2 : ℚ)) := by
  let C := positionCoefficient net model.eps (standardBaseline model B)
  let q := rowPrecision model.a model.k0 model.len (i+1)
  have he := stepOffsetCode_decodes B hB (C-1,0,q,i+1)
  rw [natSensitivity C q (i+1) (positionCoefficient_pos ..)] at he
  let wm : WindowModel net := ⟨model.bias, model.eps, standardBaseline model B,
    model.a, model.k0, model.len, model.dmax, standardMode model⟩
  have hw : rowOffset B (C : ℚ) q (i+1) = some (standardOffset model B hB i) :=
    rowOffset_eq_window wm B hB i
  exact Option.some.inj (hw.symm.trans he)

theorem standardOffset_encoded_computable {d L vocab : Nat} {net : Fin L → LayerWeights d}
    (model : StandardModel net vocab) (B : ℚ) (hB : 1 < B) :
    ∃ code : ℕ → ℕ × ℕ, Computable code ∧
      ∀ i, 0 < (code i).2 ∧ standardOffset model B hB i =
        -(((code i).1 : ℚ) / ((code i).2 : ℚ)) := by
  let C := positionCoefficient net model.eps (standardBaseline model B)
  exact ⟨scheduledOffsetCode B hB C model.a model.k0 model.len,
    (scheduledOffsetCode_computable B hB C model.a model.k0).comp
      (Computable.const _) Computable.id,
    fun i => ⟨stepOffsetCode_den_pos B hB _, standardOffset_decodes model B hB i⟩⟩

end CoconutDecember.PET1NoDeadlineRE.Effective

namespace CoconutDecember.PET1NoDeadlineRE.Effective

/-- Finite signed numerator and denominator-minus-one. Both signs of
zero decode as zero, and every wire has a positive denominator. -/
abbrev RatWire := Bool × ℕ × ℕ

def wireRat (x : RatWire) : ℚ :=
  (if x.1 then -(x.2.1 : ℚ) else (x.2.1 : ℚ)) / ((x.2.2 : ℚ) + 1)

def ratWire (x : ℚ) : RatWire :=
  (decide (x.num < 0), x.num.natAbs, x.den - 1)

@[simp] theorem wireRat_ratWire (x : ℚ) : wireRat (ratWire x) = x := by
  have hd : (x.den - 1) + 1 = x.den := Nat.sub_add_cancel x.den_pos
  have hdq : (((x.den - 1 : ℕ) : ℚ) + 1) = (x.den : ℚ) := by exact_mod_cast hd
  unfold wireRat ratWire
  simp only [decide_eq_true_eq, hdq]
  have hn : (if x.num < 0 then -(x.num.natAbs : ℚ) else (x.num.natAbs : ℚ)) = x.num := by
    split
    · rename_i h
      exact_mod_cast (Int.eq_neg_natAbs_of_nonpos h.le).symm
    · rename_i h
      have e : (x.num.natAbs : ℤ) = x.num := Int.ofNat_natAbs_of_nonneg (le_of_not_gt h)
      exact congrArg (fun y : ℤ => (y : ℚ)) e
  rw [hn]
  exact Rat.num_div_den x

private def unsignedPos (x : RatWire) : ℕ := if x.1 then 0 else x.2.1
private def unsignedNeg (x : RatWire) : ℕ := if x.1 then x.2.1 else 0
private def denominator (x : RatWire) : ℕ := x.2.2+1

private theorem unsignedPos_primrec : Primrec unsignedPos := by
  unfold unsignedPos
  exact Primrec.ite (Primrec.eq.comp Primrec.fst (Primrec.const true))
    (Primrec.const 0) (Primrec.fst.comp Primrec.snd)

private theorem unsignedNeg_primrec : Primrec unsignedNeg := by
  unfold unsignedNeg
  exact Primrec.ite (Primrec.eq.comp Primrec.fst (Primrec.const true))
    (Primrec.fst.comp Primrec.snd) (Primrec.const 0)

private theorem denominator_primrec : Primrec denominator :=
  Primrec.nat_add.comp (Primrec.snd.comp Primrec.snd) (Primrec.const 1)

private def leftMass (threshold output : RatWire) : ℕ :=
  unsignedPos threshold * denominator output + unsignedNeg output * denominator threshold

private def rightMass (threshold output : RatWire) : ℕ :=
  unsignedPos output * denominator threshold + unsignedNeg threshold * denominator output

/-- The executable inclusive threshold test uses only natural number
products, additions, and order. -/
def thresholdTest (threshold output : RatWire) : Bool :=
  decide (leftMass threshold output ≤ rightMass threshold output)

theorem thresholdTest_primrec : Primrec₂ thresholdTest := by
  unfold thresholdTest
  apply PrimrecPred.decide
  apply Primrec.nat_le.comp
  · unfold leftMass
    exact Primrec.nat_add.comp
      (Primrec.nat_mul.comp (unsignedPos_primrec.comp Primrec.fst) (denominator_primrec.comp Primrec.snd))
      (Primrec.nat_mul.comp (unsignedNeg_primrec.comp Primrec.snd) (denominator_primrec.comp Primrec.fst))
  · unfold rightMass
    exact Primrec.nat_add.comp
      (Primrec.nat_mul.comp (unsignedPos_primrec.comp Primrec.snd) (denominator_primrec.comp Primrec.fst))
      (Primrec.nat_mul.comp (unsignedNeg_primrec.comp Primrec.fst) (denominator_primrec.comp Primrec.snd))

theorem thresholdTest_iff (threshold output : RatWire) :
    thresholdTest threshold output = true ↔ wireRat threshold ≤ wireRat output := by
  simp only [thresholdTest, decide_eq_true_eq]
  unfold wireRat
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have pos (x : RatWire) :
      (unsignedPos x : ℚ) - unsignedNeg x = (if x.1 then -(x.2.1 : ℚ) else (x.2.1 : ℚ)) := by
    rcases x with ⟨b,n,d⟩
    cases b <;> simp [unsignedPos, unsignedNeg]
  have hd (x : RatWire) : (denominator x : ℚ) = (x.2.2 : ℚ) + 1 := by
    simp [denominator]
  have hx : ((leftMass threshold output : ℚ) - rightMass threshold output) =
      ((unsignedPos threshold : ℚ) - unsignedNeg threshold) * ((output.2.2 : ℚ)+1) -
      ((unsignedPos output : ℚ) - unsignedNeg output) * ((threshold.2.2 : ℚ)+1) := by
    unfold leftMass rightMass
    push_cast
    rw [hd, hd]
    ring
  rw [pos, pos] at hx
  constructor
  · intro h
    have hq : (leftMass threshold output : ℚ) ≤ rightMass threshold output := by exact_mod_cast h
    linarith
  · intro h
    have hq : (leftMass threshold output : ℚ) ≤ rightMass threshold output := by linarith
    exact_mod_cast hq

/-- Turn an effective stored-coordinate reader into the computable
predicate needed by the no-deadline partial search. -/
theorem threshold_computable_of_code {α : Type} [Primcodable α]
    (upper : ℚ) (code : α → RatWire) (hcode : Computable code) :
    ComputablePred (fun x => upper ≤ wireRat (code x)) := by
  have t := (thresholdTest_primrec.to_comp.comp (Computable.const (ratWire upper)) hcode).computablePred
  apply t.of_eq
  intro x
  simpa only [thresholdTest, decide_eq_true_eq, wireRat_ratWire] using
    thresholdTest_iff (ratWire upper) (code x)

end CoconutDecember.PET1NoDeadlineRE.Effective

namespace CoconutDecember.PET1NoDeadlineRE

open Encodable I4 PEJ6StandardOnlineTrajectory PEJ6CertifiedPositionWindow

/-- Compile a partial recursive recognizer to a machine on finite encodings. -/
theorem encodedMachine_eval {α β : Type} [Primcodable α] [Primcodable β]
    {f : α →. β} (hf : Partrec f) :
    ∃ c : Turing.ToPartrec.Code, ∀ a : α,
      StateTransition.eval (Turing.TM2.step Turing.PartrecToTM2.tr)
          (Turing.PartrecToTM2.init c [encode a]) =
        (fun b : β => Turing.PartrecToTM2.halt [encode b]) <$> f a := by
  let g : ℕ →. ℕ := fun n => Part.bind (decode (α := α) n) fun a => (f a).map encode
  have hg : Nat.Partrec g := hf
  obtain ⟨c, hc⟩ := Turing.ToPartrec.Code.exists_code (Nat.Partrec'.part_iff₁.mpr (Partrec.nat_iff.mpr hg))
  refine ⟨c, fun a => ?_⟩
  rw [Turing.PartrecToTM2.tr_eval]
  let v : List.Vector ℕ 1 := ⟨[encode a], rfl⟩
  have hcode : c.eval [encode a] = (fun n : ℕ => [n]) <$> g (encode a) := hc v
  rw [hcode]
  simp [g, Encodable.encodek, Part.map_map, Function.comp_def]
  rfl

theorem encodedMachine_dom {α β : Type} [Primcodable α] [Primcodable β]
    {f : α →. β} (hf : Partrec f) :
    ∃ c : Turing.ToPartrec.Code, ∀ a : α,
      (StateTransition.eval (Turing.TM2.step Turing.PartrecToTM2.tr)
          (Turing.PartrecToTM2.init c [encode a])).Dom ↔ (f a).Dom := by
  obtain ⟨c, hc⟩ := encodedMachine_eval hf
  exact ⟨c, fun a => by rw [hc]; rfl⟩

theorem binaryEncodedMachine_dom {β : Type} [Primcodable β] {f : List Bool →. β}
    (hf : Partrec f) :
    ∃ c : Turing.ToPartrec.Code,
      @Turing.TM2.Supports _ _ _ _ ⟨Turing.PartrecToTM2.trNormal c .halt⟩
        Turing.PartrecToTM2.tr (Turing.PartrecToTM2.codeSupp c .halt) ∧
      ∀ w : List Bool,
        (StateTransition.eval (Turing.TM2.step Turing.PartrecToTM2.tr)
            (Turing.PartrecToTM2.init c [Encodable.encode w])).Dom ↔ (f w).Dom := by
  obtain ⟨c, hc⟩ := encodedMachine_dom hf
  exact ⟨c, Turing.PartrecToTM2.tr_supports c .halt, hc⟩

namespace Decoder

variable {d L : ℕ} {net : Fin L → LayerWeights d} (D : Decoder net)

/-- The same J.11 operation used by the framed row has a total coded
implementation for every input word and row index. -/
theorem framedPosition_encoded_computable :
    ∃ code : Word → ℕ → ℕ × ℕ, Computable₂ code ∧
      ∀ w i, 0 < (code w i).2 ∧
        D.framedPosition.offset D.coefficient 2 w.length i =
          some (-(((code w i).1 : ℚ) / ((code w i).2 : ℚ))) := by
  let C := positionCoefficient net D.eps (standardBaseline (D.model []) D.base)
  let code := fun (w : Word) i =>
    Effective.scheduledOffsetCode D.base D.base_gt_one C D.coefficient 2 w.length i
  refine ⟨code, ?_, fun w i => ?_⟩
  · exact (Effective.scheduledOffsetCode_computable D.base D.base_gt_one
      C D.coefficient 2).comp (Computable.list_length.comp Computable.fst) Computable.snd
  · refine ⟨Effective.stepOffsetCode_den_pos D.base D.base_gt_one _, ?_⟩
    rw [D.position_returns, Effective.standardOffset_decodes (D.model w) D.base D.base_gt_one i]
    rfl
/-- Given an effective framed row operation, one finite-control TM halts
exactly on inputs with an accepting standard hidden row. -/
theorem tm_accepts (hstep : Computable₂ D.encodedAdvance) :
    ∃ c : Turing.ToPartrec.Code,
      @Turing.TM2.Supports _ _ _ _ ⟨Turing.PartrecToTM2.trNormal c .halt⟩
        Turing.PartrecToTM2.tr (Turing.PartrecToTM2.codeSupp c .halt) ∧
      ∀ w : Word,
        (StateTransition.eval (Turing.TM2.step Turing.PartrecToTM2.tr)
          (Turing.PartrecToTM2.init c [Encodable.encode w])).Dom ↔ D.Accepts w := by
  obtain ⟨c, hs, hc⟩ := binaryEncodedMachine_dom (D.recognizer_partrec hstep)
  exact ⟨c, hs, fun w => (hc w).trans (D.accepts_iff_exists_row w)⟩

end Decoder
end CoconutDecember.PET1NoDeadlineRE

namespace CoconutDecember.PET1NoDeadlineRE

open I4

private def testNet : Fin 0 → LayerWeights 1 := Fin.elim0

private def testDecoder : Decoder testNet where
  embedding _ _ := 4
  bias j := Fin.elim0 j
  eps := 1
  eps_pos := by decide
  base := 3/2
  base_gt_one := by norm_num
  coefficient := 1
  coefficient_pos := by decide
  dmax := 1
  dimension_le := le_rfl
  query_le j := Fin.elim0 j
  value_le j := Fin.elim0 j
  accept := 0
  low := 0
  high := 1
  gap := by decide

-- Execute the actual framed BOS/EOS path for the empty word.
#guard !(testDecoder.codeAt [] 0).1
#guard (testDecoder.eosCode []).1

end CoconutDecember.PET1NoDeadlineRE

namespace CoconutDecember.PET1NoDeadlineRE

open I4

theorem rawAt_eq_tokenAt (w : Word) :
    PEJ5WindowMachineTime.rawAt w = tokenAt w := by
  funext i
  cases i with
  | zero => rfl
  | succ i =>
    change ((w.map (fun bit => if bit then (2 : Fin 4) else 1)) ++ [3])[i]? =
      (if i = w.length then some 3 else w[i]?.map (fun bit => if bit then 2 else 1))
    by_cases hi : i < w.length
    · rw [List.getElem?_append_left (by simpa only [List.length_map] using hi)]
      rw [List.getElem?_map, if_neg (Nat.ne_of_lt hi)]
    · rw [List.getElem?_append_right (by simpa only [List.length_map] using Nat.le_of_not_gt hi)]
      rw [List.length_map]
      by_cases he : i = w.length
      · simp [he]
      · have hlen : w.length ≤ i := Nat.le_of_not_gt hi
        have hdiff : 1 ≤ i - w.length := by omega
        simp [he, List.getElem?_eq_none hlen,
          List.getElem?_eq_none (show ([3] : List (Fin 4)).length ≤ i - w.length from hdiff)]

namespace Decoder

variable {d L : ℕ} {net : Fin L → LayerWeights d} (D : Decoder net)

/-- The window evaluator uses the decoder's exact model and threshold. -/
def windowConfig : PEJ5WindowMachineTime.Recognizer net where
  embedding := D.embedding
  bias := D.bias
  eps := D.eps
  a := D.coefficient
  k0 := 2
  dmax := D.dmax
  encoding := .geometric D.base
  coordinate := D.accept
  threshold := D.high

private theorem windowConfig_valid : D.windowConfig.Valid := D.base_gt_one

private theorem windowModel_eq (w : Word) :
    PEJ5WindowMachineTime.standardModel D.windowConfig w = D.model w := by
  unfold PEJ5WindowMachineTime.standardModel Decoder.model
  rw [rawAt_eq_tokenAt]; rfl

private theorem windowReference_eq_run (w : Word) (i : ℕ) :
    PEJ5WindowMachineTime.reference D.windowConfig w i = D.run w i := by
  rw [PEJ5WindowMachineTime.reference_eq_standard D.windowConfig w D.base D.base_gt_one rfl,
    D.windowModel_eq w]
  rfl

private theorem windowReferenceHit_iff_seen (w : Word) (s : ℕ) :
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
    (Search.runUntilAcceptance (PEJ5WindowMachineTime.finiteWindowHit D.windowConfig) w).Dom ↔
      D.Accepts w :=
  (Search.accepts_iff_exists_row _ w).trans (D.exists_windowHit_iff_accepts w)

/-- From computability of the exact finite window evaluator, recognition
by the configured standard geometric decoder implies a recursively enumerable language. -/
theorem language_re_of_computable_window {language : Word → Prop}
    (hrec : D.Recognizes language)
    (heff : Computable₂ (PEJ5WindowMachineTime.finiteWindowHit D.windowConfig)) :
    REPred language := by
  have hs : Partrec (Search.runUntilAcceptance
      (PEJ5WindowMachineTime.finiteWindowHit D.windowConfig)) :=
    Partrec.rfind heff.partrec.to₂
  exact hs.dom_re.of_eq
    (fun w => (D.window_search_dom_iff w).trans (D.accepts_iff_language hrec w))

end Decoder
end CoconutDecember.PET1NoDeadlineRE
