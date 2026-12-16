import Coconut.BootParserFeedbackEntry
import Coconut.FixedWidthBootParser
import Coconut.GeneratedMomentWeightRecord
import Coconut.LengthSplit
import Coconut.F4HornerReplay

/-! C.6–C.7: recover the inclusive BOS/word/EOS length from the saved
fingerprint, write the two integer records and read the new word-length
record at the F.4 digital consumer. The reference index in BosRead is
zero based, hence f_N = fingerprint (N-1).

The pure search obtains its next trial from its own endpoints. Its
termination bound is a theorem, not an algorithm parameter carrying N.
The comparison uses a computed lower dyadic, including the construction
of the exp(1) interval, and an amplified analog difference. The physical
comparison segment reads its threshold from a register. Actually loading
that register from the digital trial word, dispatching the clip countdown
and returning through the fixed controller remain integration obligations. -/

namespace Coconut.C7RecoveredLengthRecords

/-- Long branch of the length search. The threshold is not a state component. -/
inductive State where
  | grow (left right : Nat)
  | bisect (left right : Nat)
  | done (answer : Nat)
  deriving DecidableEq, Repr

def initial : State := .grow 3 4

def trial : State → Option Nat
  | .grow _ r => some r
  | .bisect l r => some ((l+r)/2)
  | .done _ => none

def narrow (l r : Nat) : State :=
  if r ≤ l+1 then .done r else .bisect l r

/-- Consume exactly the observed Boolean at the current trial. -/
def advance : State → Bool → State
  | .grow l r, answer => if answer then narrow l r else .grow r (2*r)
  | .bisect l r, answer =>
    let m := (l+r)/2
    if answer then narrow l m else narrow m r
  | .done value, _ => .done value

abbrev Transcript := List (Nat × Bool)

/-- A finite complete run of the oracle-driven loop, with one record per call.
The final constructor makes no query. -/
inductive Run (ask : Nat → Bool) : State → Transcript → Nat → Prop where
  | stop (value : Nat) : Run ask (.done value) [] value
  | step {s : State} {t value : Nat} {tail : Transcript}
      (query : trial s = some t) (rest : Run ask (advance s (ask t)) tail value) :
      Run ask s ((t, ask t) :: tail) value

theorem run_unique {ask : Nat → Bool} {s : State} {tr tr' : Transcript} {v v' : Nat}
    (h : Run ask s tr v) (h' : Run ask s tr' v') : tr = tr' ∧ v = v' := by
  induction h generalizing tr' v' with
  | stop v =>
    cases h' with
    | stop => exact ⟨rfl,rfl⟩
    | step q _ => cases q
  | step q _ ih =>
    cases h' with
    | stop => cases q
    | step q' rest' =>
      rw [q] at q'
      cases q'
      obtain ⟨rfl,rfl⟩ := ih rest'
      exact ⟨rfl,rfl⟩

/-- Crossing the endpoints by the midpoint loses at least half the possible
width (rounded upwards). This bound counts Boolean comparisons. -/
theorem bisect_run (ask : Nat → Bool) (N : Nat)
    (oracle : ∀ t, 4 ≤ t → ask t = decide (N ≤ t))
    (k l r : Nat) (hl : 3 ≤ l) (hlo : l < N) (hhi : N ≤ r) (width : r-l ≤ 2^k) :
    ∃ tr, Run ask (narrow l r) tr N ∧ tr.length ≤ k := by
  induction k generalizing l r with
  | zero =>
    simp only [Nat.pow_zero] at width
    have hr : r = N := by omega
    have hadj : r ≤ l+1 := by omega
    exact ⟨[], by rw [narrow, if_pos hadj, hr]; exact Run.stop N, Nat.le_refl _⟩
  | succ k ih =>
    by_cases hadj : r ≤ l+1
    · have hr : r = N := by omega
      exact ⟨[], by rw [narrow, if_pos hadj, hr]; exact Run.stop N, Nat.zero_le _⟩
    · let m := (l+r)/2
      have hmid : l < m ∧ m < r := by dsimp [m]; omega
      have hwidth : m-l ≤ 2^k ∧ r-m ≤ 2^k := by
        rw [Nat.pow_succ] at width
        dsimp [m]; omega
      have legal : 4 ≤ m := by omega
      by_cases h : N ≤ m
      · have observed : ask m = true := by simp [oracle m legal,h]
        obtain ⟨tr,hr,hlen⟩ := ih l m hl hlo h hwidth.1
        refine ⟨(m,ask m)::tr, ?_, by simp; omega⟩
        rw [narrow,if_neg hadj]
        apply Run.step (t := m) rfl
        rw [observed]; exact hr
      · have observed : ask m = false := by simp [oracle m legal,h]
        obtain ⟨tr,hr,hlen⟩ := ih m r (by omega) (by omega) hhi hwidth.2
        refine ⟨(m,ask m)::tr, ?_, by simp; omega⟩
        rw [narrow,if_neg hadj]
        apply Run.step (t := m) rfl
        rw [observed]; exact hr

theorem grow_run (ask : Nat → Bool) (N : Nat)
    (oracle : ∀ t, 4 ≤ t → ask t = decide (N ≤ t))
    (k l r : Nat) (hl : 3 ≤ l) (hlo : l < N) (hp : l < r) (ratio : r ≤ 2*l)
    (cap : N ≤ r * 2^k) :
    ∃ tr, Run ask (.grow l r) tr N ∧ tr.length ≤ k + 1 + (N.log2+1) := by
  induction k generalizing l r with
  | zero =>
    simp only [Nat.pow_zero,Nat.mul_one] at cap
    have h := Nat.lt_log2_self (n := N)
    obtain ⟨tr,hr,hlen⟩ := bisect_run ask N oracle (N.log2+1) l r hl hlo cap (by omega)
    have observed : ask r = true := by simp [oracle r (by omega),cap]
    refine ⟨(r,ask r)::tr,Run.step rfl ?_, by simp; omega⟩
    simpa [advance,observed] using hr
  | succ k ih =>
    by_cases hit : N ≤ r
    · have h := Nat.lt_log2_self (n := N)
      obtain ⟨tr,hr,hlen⟩ := bisect_run ask N oracle (N.log2+1) l r hl hlo hit (by omega)
      have observed : ask r = true := by simp [oracle r (by omega),hit]
      refine ⟨(r,ask r)::tr,Run.step rfl ?_, by simp; omega⟩
      simpa [advance,observed] using hr
    · have observed : ask r = false := by simp [oracle r (by omega),hit]
      have cap' : N ≤ 2*r * 2^k := by
        simpa [Nat.pow_succ, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using cap
      obtain ⟨tr,hr,hlen⟩ := ih r (2*r) (by omega) (by omega) (by omega) (by omega) cap'
      refine ⟨(r,ask r)::tr,Run.step rfl ?_, by simp; omega⟩
      simpa [advance,observed] using hr

/-- From the paper's long-branch initial endpoints, the unique complete run
returns N using at most 2⌊log₂ N⌋+3 observations. -/
theorem search_correct (ask : Nat → Bool) (N : Nat) (hN : 4 ≤ N)
    (oracle : ∀ t, 4 ≤ t → ask t = decide (N ≤ t)) :
    ∃ tr, Run ask initial tr N ∧ tr.length ≤ 2*N.log2+3 := by
  have h := Nat.lt_log2_self (n := N)
  obtain ⟨tr,hr,hlen⟩ := grow_run ask N oracle (N.log2+1) 3 4 (by decide) (by omega)
    (by decide) (by decide) (by omega)
  exact ⟨tr,hr,by omega⟩

/-- Mixed doubling and bisection, including both observations at interior trials. -/
theorem seven_run :
    Run (fun t => decide (7 ≤ t)) initial [(4,false),(8,true),(6,false),(7,true)] 7 := by
  exact .step rfl (.step rfl (.step rfl (.step rfl (.stop 7))))

end Coconut.C7RecoveredLengthRecords

namespace Coconut.C7RecoveredLengthRecords

/-- Observe up to `budget` comparisons. A completed state reports its result
even when the remaining observation budget is zero. -/
def observe (ask : Nat → Bool) : (budget : Nat) → State → Option Nat
  | _, .done value => some value
  | 0, _ => none
  | k+1, .grow l r => observe ask k (advance (.grow l r) (ask r))
  | k+1, .bisect l r => observe ask k (advance (.bisect l r) (ask ((l+r)/2)))

/-- On each terminating run, the length of its record list is the exact
comparison budget needed by the executable observer. -/
theorem observe_run {ask : Nat → Bool} {s : State} {tr : Transcript} {v : Nat}
    (h : Run ask s tr v) (budget : Nat) :
    observe ask budget s = if tr.length ≤ budget then some v else none := by
  induction h generalizing budget with
  | stop v => cases budget <;> rfl
  | @step s t value tail q rest ih =>
    cases s with
    | done v => cases q
    | grow l r =>
      cases q
      cases budget with
      | zero => rfl
      | succ k => simpa only [observe, List.length_cons, Nat.succ_le_succ_iff] using ih k
    | bisect l r =>
      cases q
      cases budget with
      | zero => rfl
      | succ k => simpa only [observe, List.length_cons, Nat.succ_le_succ_iff] using ih k

theorem observe_sufficient {ask : Nat → Bool} {s : State} {tr : Transcript} {v budget : Nat}
    (h : Run ask s tr v) (hb : tr.length ≤ budget) : observe ask budget s = some v := by
  rw [observe_run h, if_pos hb]

theorem observe_search (ask : Nat → Bool) (N : Nat) (hN : 4 ≤ N)
    (oracle : ∀ t, 4 ≤ t → ask t = decide (N ≤ t))
    (budget : Nat) (hb : 2*N.log2+3 ≤ budget) : observe ask budget initial = some N := by
  obtain ⟨_,run,bound⟩ := search_correct ask N hN oracle
  exact observe_sufficient run (Nat.le_trans bound hb)

theorem seven_observe :
    observe (fun t => decide (7 ≤ t)) 3 initial = none ∧
    observe (fun t => decide (7 ≤ t)) 4 initial = some 7 := ⟨rfl,rfl⟩

end Coconut.C7RecoveredLengthRecords

namespace Coconut.C7RecoveredLengthRecords

open F4ReciprocalBitStream

/-- The paper's nonnegative signed integers use the MSB-first payload.
For zero the payload has one zero digit. -/
def payload (k : Nat) : List Bool :=
  ((List.range (k.log2 + 1)).map k.testBit).reverse

@[simp] theorem payload_length (k : Nat) : (payload k).length = k.log2 + 1 := by
  simp [payload]

@[simp] theorem payload_value (k : Nat) : valueLE (payload k).reverse = k := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [valueLE_testBit]
  by_cases hi : i < k.log2 + 1
  · simp [payload, hi]
  · have hs : k.testBit i = false := by
      by_cases hz : k = 0
      · simp [hz]
      · exact Nat.testBit_lt_two_pow ((Nat.log2_lt hz).mp (by omega))
    have hn : (List.range (k.log2+1))[i]? = none := List.getElem?_eq_none (by simpa using Nat.le_of_not_gt hi)
    simp [payload, List.getElem?_map, hn, hs]

structure Saved where
  total : List Glyph
  f4 : Records
  deriving DecidableEq, Repr

/-- Place arbitrary previously framed budgets and arbitrary suffixes beneath
their existing heads. Only the length tape is changed by save. -/
def budgets (b t : List Bool) (tail : Records) : Records :=
  ⟨tail.length, frame b ++ tail.anchor, frame t ++ tail.iteration⟩

end Coconut.C7RecoveredLengthRecords

namespace Coconut.C7RecoveredLengthRecords.TapeSearch

open Coconut.F4ReciprocalBitStream
abbrev Word := List Bool

def wordValue (w : Word) := valueLE w.reverse

private theorem append_false (w : Word) : valueLE (w ++ [false]) = valueLE w := by
  induction w with
  | nil => rfl
  | cons b w ih => simp only [List.cons_append, valueLE, ih]

/-- Discard leading zeroes when an arithmetic scratch word becomes an endpoint. -/
def trim : Word → Word
  | [] => []
  | false::w => trim w
  | true::w => true::w

theorem trim_value (w : Word) : wordValue (trim w) = wordValue w := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    cases b
    · simp only [trim, wordValue, List.reverse_cons, append_false]; exact ih
    · rfl

theorem trim_shape (w : Word) : trim w = [] ∨ ∃ tail, trim w = true::tail := by
  induction w with
  | nil => exact Or.inl rfl
  | cons b w ih => cases b <;> first | exact ih | exact Or.inr ⟨_,rfl⟩

private def pad (xs ys : Word) := xs ++ List.replicate ys.length false

private theorem pad_value (xs ys : Word) : valueLE (pad xs ys) = valueLE xs := by
  unfold pad
  induction ys with
  | nil => simp
  | cons b ys ih =>
    rw [List.length_cons, List.replicate_succ', ← List.append_assoc, append_false, ih]

private theorem pad_length (xs ys : Word) : (pad xs ys).length = (pad ys xs).length := by
  simp [pad,Nat.add_comm]

private def carryOut (a b c : Bool) : Bool := (a && b) || (c && (a || b))

/-- Little-endian full adder for equal-width scratch tapes. -/
private def addCell : Word → Word → Bool → Word
  | a::as, b::bs, c => xor (xor a b) c :: addCell as bs (carryOut a b c)
  | _, _, c => if c then [true] else []

private theorem addCell_value (xs ys : Word) (c : Bool) (h : xs.length = ys.length) :
    valueLE (addCell xs ys c) = valueLE xs + valueLE ys + c.toNat := by
  induction xs generalizing ys c with
  | nil =>
    cases ys <;> simp_all
    cases c <;> rfl
  | cons a xs ih =>
    cases ys with
    | nil => cases h
    | cons b ys =>
      have ht : xs.length = ys.length := Nat.succ.inj h
      simp only [addCell,valueLE,ih _ _ ht]
      cases a <;> cases b <;> cases c <;> simp [carryOut,Bool.toNat] <;> omega

private def addLE (xs ys : Word) : Word := addCell (pad xs ys) (pad ys xs) false

private theorem addLE_value (xs ys : Word) : valueLE (addLE xs ys) = valueLE xs + valueLE ys := by
  simp only [addLE, addCell_value _ _ _ (pad_length _ _),pad_value,Bool.toNat_false,Nat.add_zero]

private theorem tail_half (xs : Word) : valueLE xs.tail = valueLE xs / 2 := by
  cases xs with
  | nil => rfl
  | cons b xs =>
    cases b <;> simp [valueLE]
    omega

def shift (w : Word) : Word := w ++ [false]

theorem shift_value (w : Word) : wordValue (shift w) = 2*wordValue w := by
  simp [wordValue,shift,List.reverse_append,valueLE]

/-- Add the endpoint words with carry, then drop the least-significant bit. -/
def midpoint (l r : Word) : Word := trim (addLE l.reverse r.reverse).tail.reverse

theorem midpoint_value (l r : Word) : wordValue (midpoint l r) = (wordValue l + wordValue r)/2 := by
  rw [midpoint,trim_value]
  simp only [wordValue,List.reverse_reverse,tail_half,addLE_value]

/-- Width at most one iff the ripple subtraction (left+1) minus right
finishes without a borrow. -/
def adjacent (l r : Word) : Bool :=
  let a := addLE l.reverse [true]
  let b := r.reverse
  !(subtract (pad a b) (pad b a)).1

theorem adjacent_spec (l r : Word) : adjacent l r = decide (wordValue r ≤ wordValue l + 1) := by
  let a := addLE l.reverse [true]
  let b := r.reverse
  have hb := subtract_borrow_iff (pad a b) (pad b a) (pad_length a b)
  simp only [pad_value] at hb
  change Bool.not ((subtract (pad a b) (pad b a)).1) = _
  change (subtract (pad a b) (pad b a)).1 = true ↔ valueLE a < valueLE b at hb
  simp only [a,b,addLE_value] at hb
  change (subtract _ _).1 = true ↔ wordValue l + 1 < wordValue r at hb
  change (subtract (pad a b) (pad b a)).1 = true ↔ wordValue l + 1 < wordValue r at hb
  cases h : (subtract (pad a b) (pad b a)).1 <;> rw [h] at hb <;> simp_all

inductive State where
  | grow (left right : Word)
  | bisect (left right : Word)
  | done (result : Word)
  deriving DecidableEq, Repr

def initial : State := .grow (payload 3) (payload 4)

def decode : State → C7RecoveredLengthRecords.State
  | .grow l r => .grow (wordValue l) (wordValue r)
  | .bisect l r => .bisect (wordValue l) (wordValue r)
  | .done w => .done (wordValue w)

theorem decode_initial : decode initial = C7RecoveredLengthRecords.initial := by
  simp [decode,initial,wordValue,C7RecoveredLengthRecords.initial]

def narrow (l r : Word) : State :=
  if adjacent l r then .done (trim r) else .bisect l r

theorem decode_narrow (l r : Word) :
    decode (narrow l r) = C7RecoveredLengthRecords.narrow (wordValue l) (wordValue r) := by
  simp only [narrow,adjacent_spec,decide_eq_true_eq,C7RecoveredLengthRecords.narrow]
  split <;> simp [decode,trim_value]

/-- A trial word can be copied onto a comparison tape with an arbitrary old suffix. -/
def trialWord : State → Option Word
  | .grow _ r => some r
  | .bisect l r => some (midpoint l r)
  | .done _ => none

def trialRecord (s : State) (tail : List Glyph) : Option (List Glyph) :=
  (trialWord s).map (fun w => frame w ++ tail)

theorem read_trial {s : State} {w : Word} (tail : List Glyph) (h : trialWord s = some w) :
    (trialRecord s tail).bind readRecord = some ⟨w.reverse,tail,w.length+2⟩ := by
  simp [trialRecord,h,readRecord_framed]

theorem decode_trial (s : State) :
    (trialWord s).map wordValue = C7RecoveredLengthRecords.trial (decode s) := by
  cases s <;> simp [trialWord,decode,C7RecoveredLengthRecords.trial,midpoint_value]

def advance : State → Bool → State
  | .grow l r, a => if a then narrow l r else .grow r (shift r)
  | .bisect l r, a =>
    let m := midpoint l r
    if a then narrow l m else narrow m r
  | .done w, _ => .done w

theorem decode_advance (s : State) (a : Bool) :
    decode (advance s a) = C7RecoveredLengthRecords.advance (decode s) a := by
  cases s <;> cases a <;>
    simp only [advance,Bool.false_eq_true,if_true,if_false,decode_narrow] <;>
    simp [C7RecoveredLengthRecords.advance,decode,shift_value,midpoint_value]

def observeWords (ask : Word → Bool) : Nat → State → Option Word
  | _, .done w => some w
  | 0, _ => none
  | k+1, .grow l r => observeWords ask k (advance (.grow l r) (ask r))
  | k+1, .bisect l r => observeWords ask k (advance (.bisect l r) (ask (midpoint l r)))

theorem observe_refine (ask : Nat → Bool) (budget : Nat) (s : State) :
    (observeWords (fun w => ask (wordValue w)) budget s).map wordValue =
      observe ask budget (decode s) := by
  induction budget generalizing s with
  | zero => cases s <;> rfl
  | succ k ih =>
    cases s with
    | done w => rfl
    | grow l r =>
      simp only [observeWords,ih,decode_advance]
      simp only [decode,observe]
    | bisect l r =>
      simp only [observeWords,ih,decode_advance]
      simp only [decode,observe,midpoint_value]

theorem search_words (ask : Nat → Bool) (N : Nat) (hN : 4 ≤ N)
    (oracle : ∀ t, 4 ≤ t → ask t = decide (N ≤ t))
    (budget : Nat) (hb : 2*N.log2+3 ≤ budget) :
    ∃ w, observeWords (fun w => ask (wordValue w)) budget initial = some w ∧ wordValue w = N := by
  have h := observe_refine ask budget initial
  rw [decode_initial,observe_search ask N hN oracle budget hb] at h
  cases he : observeWords (fun w => ask (wordValue w)) budget initial with
  | none => simp [he] at h
  | some w => exact ⟨w, rfl, by simpa [he] using h⟩

/-- The comparator receives the little-endian digits obtained by parsing the
newly framed candidate copy, including its terminator. -/
def observeRecords (compareBits : List Bool → Bool) (tail : List Glyph)
    (budget : Nat) (s : State) : Option Word :=
  observeWords (fun w => match readRecord (frame w ++ tail) with
    | some rec => compareBits rec.bitsLE
    | none => false) budget s

theorem observe_records_eq (compareBits : List Bool → Bool) (tail : List Glyph)
    (budget : Nat) (s : State) :
    observeRecords compareBits tail budget s = observeWords (fun w => compareBits w.reverse) budget s := by
  simp [observeRecords,readRecord_framed]

theorem search_records (ask : Nat → Bool) (N : Nat) (hN : 4 ≤ N)
    (oracle : ∀ t, 4 ≤ t → ask t = decide (N ≤ t))
    (tail : List Glyph) (budget : Nat) (hb : 2*N.log2+3 ≤ budget) :
    ∃ w, observeRecords (fun bits => ask (valueLE bits)) tail budget initial = some w ∧ wordValue w = N := by
  rw [observe_records_eq]
  exact search_words ask N hN oracle budget hb

/-- All returns manufactured by the transitions use the trimmed upper endpoint. -/
private def clean : State → Prop
  | .done w => w = [] ∨ ∃ tail, w = true::tail
  | _ => True

private theorem narrow_clean (l r : Word) : clean (narrow l r) := by
  unfold narrow
  split
  · exact trim_shape _
  · trivial

private theorem advance_clean (s : State) (a : Bool) (h : clean s) : clean (advance s a) := by
  cases s <;> cases a
  all_goals first | exact h | exact narrow_clean _ _

theorem search_shape (ask : Word → Bool) (budget : Nat) {w : Word}
    (run : observeWords ask budget initial = some w) : w = [] ∨ ∃ tail, w = true::tail := by
  have aux (k : Nat) (s : State) (hs : clean s) (h : observeWords ask k s = some w) :
      w = [] ∨ ∃ tail, w = true::tail := by
    induction k generalizing s with
    | zero =>
      cases s with
      | done v => cases h; exact hs
      | grow | bisect => cases h
    | succ k ih =>
      cases s with
      | done v => cases h; exact hs
      | grow l r => exact ih _ (advance_clean _ _ hs) h
      | bisect l r => exact ih _ (advance_clean _ _ hs) h
  exact aux budget initial (by trivial) run

theorem seven_word :
    observeWords (fun w => decide (7 ≤ wordValue w)) 4 initial = some [true,true,true] := by
  have hl : payload 3 = [true,true] := by simp [payload,Nat.log2]; decide
  have hr : payload 4 = [true,false,false] := by simp [payload,Nat.log2]; decide
  rw [initial,hl,hr]
  decide +kernel

end Coconut.C7RecoveredLengthRecords.TapeSearch

namespace Coconut.C7RecoveredLengthRecords.TapeSearch

open Coconut.F4ReciprocalBitStream

theorem seven_records_from_answers (ask : Nat → Bool) (tail : List Glyph)
    (h4 : ask 4 = false) (h8 : ask 8 = true) (h6 : ask 6 = false) (h7 : ask 7 = true) :
    observeRecords (fun bs => ask (valueLE bs)) tail 4 initial = some [true,true,true] := by
  rw [observe_records_eq]
  have hl : payload 3 = [true,true] := by simp [payload,Nat.log2]; decide
  have hr : payload 4 = [true,false,false] := by simp [payload,Nat.log2]; decide
  rw [initial,hl,hr]
  let query := fun w : Word => ask (valueLE w.reverse)
  change observeWords query 3 (advance (.grow [true,true] [true,false,false]) (ask 4)) = _
  rw [h4]
  change observeWords query 2 (advance (.grow [true,false,false] [true,false,false,false]) (ask 8)) = _
  rw [h8]
  change observeWords query 1 (advance (.bisect [true,false,false] [true,false,false,false]) (ask 6)) = _
  rw [h6]
  change observeWords query 0 (advance (.bisect [true,true,false] [true,false,false,false]) (ask 7)) = _
  rw [h7]
  rfl

end Coconut.C7RecoveredLengthRecords.TapeSearch

namespace Coconut.C7RecoveredLengthRecords.TapeSearch

open Coconut.F4ReciprocalBitStream

theorem observeWords_stable (ask : Word → Bool) {k budget : Nat} {s : State} {w : Word}
    (run : observeWords ask k s = some w) (enough : k ≤ budget) :
    observeWords ask budget s = some w := by
  induction k generalizing budget s with
  | zero =>
    cases s with
    | done v => cases budget <;> exact run
    | grow | bisect => cases run
  | succ k ih =>
    cases budget with
    | zero => cases enough
    | succ b =>
      have hb := Nat.le_of_succ_le_succ enough
      cases s with
      | done v => exact run
      | grow l r => exact ih (s := advance (.grow l r) (ask r)) run hb
      | bisect l r => exact ih (s := advance (.bisect l r) (ask (midpoint l r))) run hb

theorem observeRecords_stable (compareBits : List Bool → Bool) (tail : List Glyph)
    {k budget : Nat} {s : State} {w : Word}
    (run : observeRecords compareBits tail k s = some w) (enough : k ≤ budget) :
    observeRecords compareBits tail budget s = some w := by
  rw [observe_records_eq] at run ⊢
  exact observeWords_stable _ run enough

end Coconut.C7RecoveredLengthRecords.TapeSearch

namespace Coconut.C7RecoveredLengthRecords

open F4ReciprocalBitStream

/-- Subtract one at the low end. An outstanding borrow past the high end
returns none. The successful result keeps the original width. -/
private def borrowOne : List Bool → Option (List Bool)
  | [] => none
  | true :: hi => some (false :: hi)
  | false :: hi => (borrowOne hi).map (true :: ·)

private theorem borrowOne_spec (hi : List Bool) :
    match borrowOne hi with
    | none => valueLE hi = 0
    | some r => valueLE hi = valueLE r + 1 ∧ r.length = hi.length := by
  induction hi with
  | nil => rfl
  | cons b hi ih =>
    cases b with
    | true => simp [borrowOne,valueLE,Nat.add_comm]
    | false =>
      cases h : borrowOne hi with
      | none => simp [borrowOne,h,valueLE] at ih ⊢; omega
      | some r =>
        simp only [h] at ih
        simp [borrowOne,h,valueLE,ih.2]
        omega

private def canonicalWord (w : List Bool) : List Bool :=
  match TapeSearch.trim w with
  | [] => [false]
  | b :: bs => b :: bs

private theorem canonical_value (w : List Bool) : valueLE (canonicalWord w).reverse = valueLE w.reverse := by
  change _ = TapeSearch.wordValue w
  rw [← TapeSearch.trim_value w]
  cases e : TapeSearch.trim w <;> simp [canonicalWord,e,TapeSearch.wordValue,valueLE]

private theorem canonical_head (w : List Bool) :
    canonicalWord w = [false] ∨ ∃ bs, canonicalWord w = true :: bs := by
  rcases TapeSearch.trim_shape w with h | ⟨bs,h⟩ <;> simp [canonicalWord,h]

/-- Copy the low bit, borrow once at the next bit, then strip high zeros
on the MSB-first output tape. If the borrow underflows the output is zero. -/
def subtractTwoWord (w : List Bool) : List Bool :=
  match w.reverse with
  | [] => [false]
  | lo :: hi =>
    match borrowOne hi with
    | none => [false]
    | some r => canonicalWord ((lo :: r).reverse)

theorem subtractTwo_value (w : List Bool) :
    valueLE (subtractTwoWord w).reverse = valueLE w.reverse - 2 := by
  unfold subtractTwoWord
  cases h : w.reverse with
  | nil => rfl
  | cons b hi =>
    dsimp only
    have hc := borrowOne_spec hi
    cases e : borrowOne hi with
    | none =>
      simp only [e] at hc
      cases b <;> simp [valueLE,hc]
    | some r =>
      simp only [e] at hc
      rw [canonical_value,List.reverse_reverse]
      cases b <;> simp [valueLE,hc.1] <;> omega

theorem subtractTwo_shape (w : List Bool) :
    subtractTwoWord w = [false] ∨ ∃ bs, subtractTwoWord w = true :: bs := by
  unfold subtractTwoWord
  cases w.reverse with
  | nil => exact Or.inl rfl
  | cons b hi =>
    dsimp only
    cases borrowOne hi with
    | none => exact Or.inl rfl
    | some r => exact canonical_head _

/-- Copy the search's actual MSB-first right endpoint into the total tape
and feed its bitwise subtraction result to the F.4 length head. -/
def saveWord (right : List Bool) (totalTail : List Glyph) (old : Records) : Saved :=
  ⟨frame right ++ totalTail, {old with length := frame (subtractTwoWord right) ++ old.length}⟩

theorem word_reads (right : List Bool) (totalTail : List Glyph) (old : Records) :
    let s := saveWord right totalTail old
    ∃ Nrec nrec : ReadResult, readRecord s.total = some Nrec ∧ readRecord s.f4.length = some nrec ∧
      Nrec.bitsLE = right.reverse ∧ nrec.bitsLE = (subtractTwoWord right).reverse ∧
      valueLE nrec.bitsLE = valueLE Nrec.bitsLE - 2 ∧
      Nrec.tail = totalTail ∧ nrec.tail = old.length ∧
      Nrec.reads = right.length+2 ∧ nrec.reads = (subtractTwoWord right).length+2 ∧
      s.f4.anchor = old.anchor ∧ s.f4.iteration = old.iteration := by
  dsimp only [saveWord]
  rw [readRecord_framed,readRecord_framed]
  exact ⟨_,_,rfl,rfl,rfl,rfl,subtractTwo_value right,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem word_zero_rejected (right : List Bool) (h : valueLE right.reverse = 2)
    (totalTail : List Glyph) (old : Records) :
    run (saveWord right totalTail old).f4 = none := by
  simp only [saveWord,run,readRecord_framed]
  cases readRecord old.anchor <;> cases readRecord old.iteration <;> simp [subtractTwo_value,h]

theorem word_one_direct (right : List Bool) (h : valueLE right.reverse = 3)
    (totalTail : List Glyph) (b t : List Bool) (tail : Records) :
    run (saveWord right totalTail (budgets b t tail)).f4 = some .directA :=
  run_directA _ b t tail (by rw [subtractTwo_value,h])

theorem word_run_long (right : List Bool) (h : 4 ≤ valueLE right.reverse)
    (totalTail : List Glyph) (b t : List Bool) (tail : Records) :
    let n := valueLE right.reverse - 2
    let u := digitBudget n (valueLE b.reverse) (valueLE t.reverse)
    ∃ out : Stream, run (saveWord right totalTail (budgets b t tail)).f4 = some (.reciprocal out) ∧
      out.precision = precision (valueLE b.reverse) (valueLE t.reverse) ∧ out.budget = u ∧
      out.bits.length = u ∧ out.remainder.length = (subtractTwoWord right).length ∧
      valueLE out.bits = 2^u/n ∧ valueLE out.remainder = 2^u%n ∧
      out.unread = tail ∧ out.inputReads = (subtractTwoWord right).length + b.length + t.length + 6 ∧
      (∀ j < u, pop (popPrefix j out.bits).2 =
        some ((2^u / n : Nat).testBit j, out.bits.drop (j+1))) ∧
      (∀ j, pop (popPrefix j out.bits).2 = none ↔ u ≤ j) ∧ popPrefix u out.bits = (out.bits, []) := by
  dsimp only
  have hn : 1 < valueLE (subtractTwoWord right).reverse := by rw [subtractTwo_value]; omega
  obtain ⟨out,hr,hp,hb,hl,hw,hq,hm,hi,ht⟩ := run_framed (subtractTwoWord right) b t tail hn
  simp only [subtractTwo_value] at hb hl hq hm
  refine ⟨out,hr,hp,hb,hl,hw,hq,hm,ht,hi,?_,?_,?_⟩
  · intro j hj
    rw [← hq]
    exact popPrefix_digit _ _ (hl.symm ▸ hj)
  · intro j; rw [pop_exit_iff,hl]
  · rw [← hl,popPrefix_spec,List.take_length,List.drop_length]

end Coconut.C7RecoveredLengthRecords

namespace Coconut.C7RecoveredLengthRecords.Dyadic

open DyadicFingerprintEvaluation (DyadicInterval)

/-- In the paper's numbering these are the fingerprints at t and t+1. -/
noncomputable def idealTrialMid (t : ℕ) : ℝ :=
  (BosRead.fingerprint (t-1) + BosRead.fingerprint t) / 2

private def fpLower (m s : ℕ) : ℚ :=
  (DyadicFingerprintEvaluation.evaluate m (GeneratedMomentWeightRecord.expOne s) s).lower

private theorem fpLower_spec (m s : ℕ) :
    0 ≤ fpLower m s ∧ (fpLower m s : ℝ) ≤ BosRead.fingerprint m ∧
      BosRead.fingerprint m - (fpLower m s : ℝ) ≤ 3 / (2:ℝ)^s := by
  let e := GeneratedMomentWeightRecord.expOne s
  obtain ⟨_, heL, heU, heW⟩ := GeneratedMomentWeightRecord.expOne_spec s
  have hw : e.upper - e.lower ≤ 1/(2:ℚ)^s := calc
    _ = 1/(2:ℚ)^(s+3) := heW
    _ ≤ 1/(2:ℚ)^s := by
      apply one_div_le_one_div_of_le (by positivity)
      rw [pow_add]
      norm_num
  let out := DyadicFingerprintEvaluation.evaluate m e s
  obtain ⟨_, ⟨hl, _⟩, ⟨hfL, hfU⟩, hd⟩ :=
    DyadicFingerprintEvaluation.evaluate_spec m e s heL heU hw
  have hd' : (out.upper:ℝ) - (out.lower:ℝ) ≤ 3/(2:ℝ)^s := by
    simpa only [out, Rat.cast_sub, Rat.cast_div, Rat.cast_ofNat, Rat.cast_pow] using
      ((Rat.cast_le (K := ℝ)).2 hd)
  exact ⟨hl, hfL, (sub_le_sub_right hfU _).trans hd'⟩

private def lowerMid (r t : ℕ) : ℚ :=
  (fpLower (t-1) (r+2) + fpLower t (r+2)) / 2

private theorem lowerMid_spec (r t : ℕ) :
    0 ≤ lowerMid r t ∧ 0 ≤ idealTrialMid t - (lowerMid r t : ℝ) ∧
      idealTrialMid t - (lowerMid r t : ℝ) ≤ 1/(2:ℝ)^r := by
  obtain ⟨hx, hxL, hxW⟩ := fpLower_spec (t-1) (r+2)
  obtain ⟨hy, hyL, hyW⟩ := fpLower_spec t (r+2)
  have hg : 3/(2:ℝ)^(r+2) ≤ 1/(2:ℝ)^r := by
    rw [pow_add]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    have hp : 0 < (2:ℝ)^r := by positivity
    nlinarith only [hp]
  refine ⟨div_nonneg (add_nonneg hx hy) (by norm_num), ?_, ?_⟩
  · simp only [idealTrialMid, lowerMid, Rat.cast_div, Rat.cast_add, Rat.cast_ofNat]
    linarith only [hxL, hyL]
  · simp only [idealTrialMid, lowerMid, Rat.cast_div, Rat.cast_add, Rat.cast_ofNat]
    linarith only [hxW, hyW, hg]

/-- The integer stored at the requested grid r=b+12. The lower endpoint
for each position uses a D.2 exponential evaluation and two guard bits. -/
def thetaNumerator (b t : ℕ) : ℤ :=
  ⌊lowerMid (b+12) t * (2:ℚ)^(b+12)⌋

def thetaHat (b t : ℕ) : ℚ :=
  (thetaNumerator b t : ℚ) / (2:ℚ)^(b+12)

theorem thetaHat_grid (b t : ℕ) :
    thetaHat b t = (thetaNumerator b t : ℚ)/(2:ℚ)^(b+12) := rfl

private theorem floor_error (b t : ℕ) :
    0 ≤ lowerMid (b+12) t - thetaHat b t ∧
      lowerMid (b+12) t - thetaHat b t ≤ 1/(2:ℚ)^(b+12) := by
  let q := lowerMid (b+12) t
  let g := (2:ℚ)^(b+12)
  have hg : 0 < g := by dsimp [g]; positivity
  have hlo : (⌊q*g⌋:ℚ)/g ≤ q := (div_le_iff₀ hg).2 (Int.floor_le _)
  have hhi : q < (⌊q*g⌋:ℚ)/g + 1/g := by
    rw [← add_div, lt_div_iff₀ hg]
    exact Int.lt_floor_add_one _
  change 0 ≤ q - (⌊q*g⌋:ℚ)/g ∧ q - (⌊q*g⌋:ℚ)/g ≤ 1/g
  exact ⟨sub_nonneg.mpr hlo, by linarith only [hhi]⟩

/-- Error relative to the ideal trial threshold, with no position bound
or supplied transcendental-number certificate. -/
theorem thetaHat_error (b t : ℕ) :
    0 ≤ idealTrialMid t - (thetaHat b t : ℝ) ∧
      idealTrialMid t - (thetaHat b t : ℝ) ≤ 2/(2:ℝ)^(b+12) := by
  obtain ⟨_, heL, heU⟩ := lowerMid_spec (b+12) t
  have hf := floor_error b t
  have hfL : 0 ≤ (lowerMid (b+12) t : ℝ) - (thetaHat b t : ℝ) := by exact_mod_cast hf.1
  have hfU : (lowerMid (b+12) t : ℝ) - (thetaHat b t : ℝ) ≤ 1/(2:ℝ)^(b+12) := by
    simpa only [Rat.cast_sub, Rat.cast_div, Rat.cast_pow, Rat.cast_one, Rat.cast_ofNat] using
      ((Rat.cast_le (K := ℝ)).2 hf.2)
  have hg : 2/(2:ℝ)^(b+12) = 1/(2:ℝ)^(b+12) + 1/(2:ℝ)^(b+12) := by ring
  rw [hg]
  constructor <;> linarith only [heL, heU, hfL, hfU]

theorem thetaHat_range (b t : ℕ) : 0 ≤ thetaHat b t ∧ thetaHat b t ≤ 1 := by
  have hmid := lowerMid_spec (b+12) t
  have hnum : 0 ≤ thetaNumerator b t :=
    Int.floor_nonneg.mpr (mul_nonneg hmid.1 (by positivity))
  have h0 : 0 ≤ thetaHat b t :=
    div_nonneg (Int.cast_nonneg hnum) (by positivity)
  have hle := (thetaHat_error b t).1
  have hi : idealTrialMid t ≤ 1 := by
    unfold idealTrialMid
    linarith only [BosBounds.fingerprint_lt_quarter (t-1), BosBounds.fingerprint_lt_quarter t]
  have hr : (thetaHat b t : ℝ) ≤ 1 := by linarith only [hle, hi]
  exact ⟨h0, by exact_mod_cast hr⟩

theorem thetaHat_abs (b t : ℕ) :
    |(thetaHat b t : ℝ) - idealTrialMid t| ≤ 2/(2:ℝ)^(b+12) := by
  obtain ⟨hlo,hhi⟩ := thetaHat_error b t
  rw [abs_of_nonpos (by linarith only [hlo])]
  linarith only [hhi]

end Coconut.C7RecoveredLengthRecords.Dyadic

namespace Coconut.C7RecoveredLengthRecords.Dyadic

open F4ReciprocalBitStream F4HornerReplay

/-- The floor numerator is a nonnegative integer strictly below the grid
denominator, so exactly r=b+12 bits suffice even for a zero numerator. -/
theorem thetaNumerator_bounds (b t : ℕ) :
    0 ≤ thetaNumerator b t ∧ (thetaNumerator b t).toNat < 2^(b+12) := by
  have hg : 0 < (2:ℚ)^(b+12) := by positivity
  have h0 := (thetaHat_range b t).1
  rw [thetaHat_grid] at h0
  have h0q : (0:ℚ) ≤ thetaNumerator b t := by simpa using (le_div_iff₀ hg).mp h0
  have h0z : 0 ≤ thetaNumerator b t := by exact_mod_cast h0q
  have hle := (thetaHat_error b t).1
  have hmid : idealTrialMid t < 1/4 := by
    unfold idealTrialMid
    linarith only [BosBounds.fingerprint_lt_quarter (t-1), BosBounds.fingerprint_lt_quarter t]
  have hxr : (thetaHat b t : ℝ) < 1 := by linarith only [hle,hmid]
  have hx : thetaHat b t < 1 := by exact_mod_cast hxr
  rw [thetaHat_grid] at hx
  have hltq : (thetaNumerator b t : ℚ) < (2:ℚ)^(b+12) := by
    simpa using (div_lt_iff₀ hg).mp hx
  have hltz : thetaNumerator b t < ((2^(b+12) : ℕ):ℤ) := by exact_mod_cast hltq
  have hn : ((thetaNumerator b t).toNat : ℤ) < ((2^(b+12) : ℕ):ℤ) := by
    rwa [Int.toNat_of_nonneg h0z]
  exact ⟨h0z, by exact_mod_cast hn⟩

/-- Little-endian threshold stack, including its leading (last-popped)
zeros up to the requested width. -/
def thresholdWord (b t : ℕ) : List Bool :=
  (List.range (b+12)).map (thetaNumerator b t).toNat.testBit

@[simp] theorem thresholdWord_length (b t : ℕ) : (thresholdWord b t).length = b+12 := by
  simp [thresholdWord]

theorem thresholdWord_value (b t : ℕ) :
    valueLE (thresholdWord b t) = (thetaNumerator b t).toNat := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [valueLE_testBit]
  by_cases hi : i < b+12
  · simp [thresholdWord, hi]
  · have hpow : (2:ℕ)^(b+12) ≤ 2^i :=
      Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt hi)
    have hz := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (thetaNumerator_bounds b t).2 hpow)
    have hn : (List.range (b+12))[i]? = none :=
      List.getElem?_eq_none (by simpa using Nat.le_of_not_gt hi)
    simp [thresholdWord,List.getElem?_map,hn,hz]

/-- The coefficient produced by one actual digital recurrence per bit,
starting at zero and unit denominator. -/
theorem thresholdWord_replay (b t : ℕ) :
    consume ⟨0,1,0⟩ (thresholdWord b t) =
      ⟨(thetaNumerator b t).toNat, 2^(b+12), b+12⟩ := by
  simp [consume_spec,thresholdWord_value]

theorem thresholdWord_ratio (b t : ℕ) :
    let s := consume ⟨0,1,0⟩ (thresholdWord b t)
    (s.num : ℚ)/(s.den : ℚ) = thetaHat b t ∧ s.updates = b+12 := by
  dsimp only
  rw [thresholdWord_replay]
  have he : ((thetaNumerator b t).toNat : ℚ) = (thetaNumerator b t : ℚ) := by
    exact_mod_cast Int.toNat_of_nonneg (thetaNumerator_bounds b t).1
  change ((thetaNumerator b t).toNat : ℚ) / ((2^(b+12):ℕ):ℚ) = thetaHat b t ∧ b+12 = b+12
  rw [he,thetaHat_grid]
  simp

end Coconut.C7RecoveredLengthRecords.Dyadic

namespace Coconut.C7RecoveredLengthRecords

open FixedWidthBootParser (Layout parserAddr parserView)
open LengthCompare (groups resultSlot)
open CausalNetwork (pass Caches)
variable {p n : ℕ}

noncomputable abbrev firstLength (L : Layout p) (v : Vec p) :=
  Groups.run (groups L.base.base (23/100)) v

noncomputable abbrev secondLength (L : Layout p) (v : Vec p) :=
  Groups.run (groups L.base.base (47/200)) (firstLength L v)

/-- Includes the carrier, the BOS fingerprint U, the six idle-mode
coordinates, the digital stacks and the entire encoded parser bank. -/
structure ComparisonFrame (L : Layout p) (v w : Vec p) : Prop where
  front : ∀ j : Fin 17, w (SampleSlots.reg L.base j) = v (SampleSlots.reg L.base j)
  digital : ∀ j, w (NoPELayout.digital L.base.base j) = v (NoPELayout.digital L.base.base j)
  parser : parserView L w = parserView L v

private theorem comparison_frame (L : Layout p) (q : ℚ) (v : Vec p) :
    ComparisonFrame L v (Groups.run (groups L.base.base q) v) := by
  constructor
  · intro j
    apply LengthSplit.run_before_analog
    have h := LengthCompare.vlen_high L.base.base
    rw [NoPELayout.vlen_index] at h
    change j.val < NoPELayout.analogStart L.base.base
    have := j.isLt
    omega
  · exact LengthSplit.run_digital L.base.base q v
  · funext j
    have hi := FixedWidthBootParser.parserAddr_after_work L j
    have disj (i : Fin p) (hb : i.val < NoPELayout.workStart L.base.base) : parserAddr L j ≠ i := by
      intro e
      rw [← e] at hb
      omega
    exact LengthCompare.run_keeps L.base.base q v _
      (disj _ (SampleSlots.value_before L.base)) (disj _ (SampleSlots.bit_before L.base))

private theorem frame_comp (L : Layout p) {x y z : Vec p}
    (h : ComparisonFrame L x y) (k : ComparisonFrame L y z) : ComparisonFrame L x z :=
  ⟨fun i => (k.front i).trans (h.front i),fun i => (k.digital i).trans (h.digital i),
    k.parser.trans h.parser⟩

/-- Both threshold results use the same U. The second comparison's input
is exactly the first comparison's output. -/
theorem firstTwo_thresholds (L : Layout p) (n : ℕ) (hn : 1 ≤ n) (v : Vec p)
    (hc : v (SampleSlots.reg L.base 0) = 1)
    (hU : v (SampleSlots.reg L.base 7) = BosRead.fingerprint n) :
    firstLength L v (resultSlot L.base.base) = (if n ≤ 2 then 1 else 0) ∧
    secondLength L v (resultSlot L.base.base) = (if n = 2 then 1 else 0) ∧
    ComparisonFrame L v (firstLength L v) ∧ ComparisonFrame L v (secondLength L v) := by
  have h := comparison_frame L (23/100) v
  exact ⟨LengthSplit.source_first L.base.base hn v hc hU,
    LengthSplit.source_second L.base.base hn _ ((h.front 0).trans hc) ((h.front 7).trans hU),
    h,frame_comp L h (comparison_frame L (47/200) (firstLength L v))⟩

/-- One actual fixed tail contains the two standard comparison segments.
The intermediate observation is its first subpass, and the final physical
state is obtained by feeding that full vector to the second subpass. -/
theorem firstTwo_tail {t : ℕ} (L : Layout p) (eps K : ℚ) (heps : 0 < eps) (hK : 0 < K)
    (v : Vec p) {a : ℝ} (ha : 0 < a)
    (past₁ : Caches (BootNetwork.tail L.base.base eps K heps (groups L.base.base (23/100))) t)
    (past₂ : Caches (BootNetwork.tail L.base.base eps K heps (groups L.base.base (47/200))) t)
    (past : Caches (BootNetwork.tail L.base.base eps K heps
      (groups L.base.base (23/100) ++ groups L.base.base (47/200))) t) :
    let x := (pass _ past₁ (a • pair v)).1
    let y := (pass _ past₂ x).1
    ∃ b c : ℝ, 0 < b ∧ 0 < c ∧ x = b • pair (firstLength L v) ∧
      y = c • pair (secondLength L v) ∧ (pass _ past (a • pair v)).1 = y := by
  let gs := groups L.base.base (23/100)
  let hs := groups L.base.base (47/200)
  let b := Groups.runScale eps K gs a v
  let u := firstLength L v
  let c := Groups.runScale eps K hs b u
  have hp : 0 < p := by have := L.base.base.base.room; omega
  have hb : 0 < b := Groups.runScale_pos eps K heps hK gs ha v
  have hc : 0 < c := Groups.runScale_pos eps K heps hK hs hb u
  have first : (pass _ past₁ (a • pair v)).1 = b • pair u :=
    (BootNetwork.tail_pass _ _ _ _ _ _ _).trans (Groups.runBlocks_pair hp eps K heps hK gs ha v)
  refine ⟨b,c,hb,hc,first,?_,?_⟩
  · rw [first,BootNetwork.tail_pass]
    exact Groups.runBlocks_pair hp eps K heps hK hs hb u
  · rw [BootNetwork.tail_pass,BootNetwork.tail_pass,BootNetwork.tail_pass,Groups.runBlocks_append]

/-- The first subnetwork is literally a layer prefix of the full comparison
network. Both consume the same exogenous prompt through EOS. -/
theorem threshold_prefix (L : Layout p) (eps K c : ℚ) (heps : 0 < eps) :
    BootSampleNetwork.withTail L.base eps K c heps
      (BootTransition.groups L.base.base ++ groups L.base.base (23/100)) ++
      BootNetwork.tail L.base.base eps K heps (groups L.base.base (47/200)) =
    BootSampleNetwork.withTail L.base eps K c heps
      (BootTransition.groups L.base.base ++ (groups L.base.base (23/100) ++ groups L.base.base (47/200))) := by
  simp [BootSampleNetwork.withTail,BootNetwork.tail,List.append_assoc]

private theorem boot_comparison_prefill (L : Layout p) (eps K c : ℚ)
    (heps : 0 < eps) (hK : 0 < K) (gs : List (Groups.Group p 2))
    (seed : Phys p) (bits : Fin n → Bool) :
    let x := fun j => BosProtocol.embed L.base.base.base.reader.base (BootSampleInput.prompt bits j)
    let v := BootTransition.profile L.base.base c (BosRead.fingerprint (n+1)) true
    ∃ b : ℝ, 0 < b ∧
      (Prefill.prefill (BootSampleNetwork.withTail L.base eps K c heps
        (BootTransition.groups L.base.base ++ gs)) seed x).hidden = b • pair (Groups.run gs v) := by
  have h := BootSampleNetwork.prefill_tail L.base eps K c heps hK (BootTransition.groups L.base.base ++ gs)
    seed (BootSampleInput.prompt bits) (BootSampleInput.prompt_bos bits)
  dsimp only at h
  rw [Groups.run_append,BootTransition.run_profile] at h
  refine ⟨_,?_,h⟩
  exact Groups.runScale_pos eps K heps hK _
    (nextScale_pos heps hK _ _ _ (BosBounds.kappa_pos heps hK (n+1)) _) _

/-- From a literal BOS/word/EOS prompt, the same fixed comparison
network gives the first result after twelve comparison layers and the
second after twenty-four. The tail classification is unconditional. -/
theorem raw_firstTwo (L : Layout p) (eps K c : ℚ) (heps : 0 < eps) (hK : 0 < K)
    (seed : Phys p) (bits : Fin n → Bool) :
    let gs := groups L.base.base (23/100)
    let hs := groups L.base.base (47/200)
    let pre := fun rows => BootSampleNetwork.withTail L.base eps K c heps (BootTransition.groups L.base.base ++ rows)
    let x := fun j => BosProtocol.embed L.base.base.base.reader.base (BootSampleInput.prompt bits j)
    let v := BootTransition.profile L.base.base c (BosRead.fingerprint (n+1)) true
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧
      (Prefill.prefill (pre gs) seed x).hidden = a • pair (firstLength L v) ∧
      (Prefill.prefill (pre (gs ++ hs)) seed x).hidden = b • pair (secondLength L v) ∧
      firstLength L v (resultSlot L.base.base) = (if n+1 ≤ 2 then 1 else 0) ∧
      secondLength L v (resultSlot L.base.base) = (if n+1 = 2 then 1 else 0) ∧
      ComparisonFrame L v (firstLength L v) ∧ ComparisonFrame L v (secondLength L v) := by
  let gs := groups L.base.base (23/100)
  let hs := groups L.base.base (47/200)
  let v := BootTransition.profile L.base.base c (BosRead.fingerprint (n+1)) true
  obtain ⟨a,ha,first⟩ := boot_comparison_prefill L eps K c heps hK gs seed bits
  obtain ⟨b,hb,both⟩ := boot_comparison_prefill L eps K c heps hK (gs ++ hs) seed bits
  rw [Groups.run_append] at both
  refine ⟨a,b,ha,hb,first,both,firstTwo_thresholds L (n+1) (by omega) v ?_ ?_⟩
  · simpa [v] using! BootTransition.profile_front L.base.base c (BosRead.fingerprint (n+1)) true 0
  · simpa [v] using! BootTransition.profile_front L.base.base c (BosRead.fingerprint (n+1)) true 7

end Coconut.C7RecoveredLengthRecords

namespace Coconut.C7RecoveredLengthRecords

open FiniteCircuit NoPELayout SignedAmplify LengthCompare

variable {p : ℕ}

def portDifference (L : NoPELayout.Layout p) (hd : Fin p) : Groups.Group p 2 where
  A i := if i = vlen L then basis (Initialization.slot L.base 7) - basis hd else basis i
  C := 0
  D := 0

def compareFromPort (L : NoPELayout.Layout p) (hd : Fin p) (b : ℕ) : List (Groups.Group p 2) :=
  portDifference L hd :: List.replicate b (doubleClip L) ++ [sampleArgument L]

theorem portDifference_eval (L : NoPELayout.Layout p) (hd : Fin p) (v : Vec p) (i : Fin p) :
    Groups.eval (portDifference L hd) v i =
      if i = vlen L then v (Initialization.slot L.base 7) - v hd else v i := by
  change dot ((portDifference L hd).A i) v + dot ((portDifference L hd).D i)
    (fun j => relu (dot ((portDifference L hd).C j) v)) = _
  have hz (j : Fin p) : (0 : Matrix (Fin p) (Fin 2) ℚ) j = (0 : Fin 2 → ℚ) := rfl
  by_cases h : i = vlen L <;> simp [portDifference,h,hz]

theorem compareFromPort_result (L : NoPELayout.Layout p) (hd : Fin p) (b : ℕ)
    (v : Vec p) (hv : v (Initialization.slot L.base 0) = 1) :
    Groups.run (compareFromPort L hd b) v (resultSlot L) =
      (amplify b (v (Initialization.slot L.base 7) - v hd) + 1) / 2 := by
  have h0 : Groups.eval (portDifference L hd) v (Initialization.slot L.base 0) = 1 := by
    rw [portDifference_eval,if_neg (vlen_ne_carrier L).symm,hv]
  have hs := run_doubles L (Groups.eval (portDifference L hd) v) h0 b
  simp only [compareFromPort,Groups.run,Groups.run_append,sample_eval]
  rw [hs.1,hs.2,portDifference_eval,if_pos rfl]

/-- A sufficient amplification margin yields an exact sampled sign. -/
theorem saturatedPortSign (b : ℕ) (x : ℝ) (hlo : -1 ≤ x) (hhi : x ≤ 1)
    (hm : 1 ≤ (2 : ℝ)^b * |x|) :
    (amplify b x + 1)/2 = if 0 < x then 1 else 0 := by
  by_cases hx : 0 < x
  · rw [abs_of_nonneg hx.le] at hm
    rw [if_pos hx,amplify_nonneg b hx.le hhi,min_eq_right hm]
    norm_num
  · have hn : x ≤ 0 := le_of_not_gt hx
    rw [abs_of_nonpos hn] at hm
    have ha : amplify b (-x) = 1 :=
      (amplify_nonneg b (neg_nonneg.mpr hn) (by linarith)).trans (min_eq_right hm)
    rw [amplify_neg] at ha
    rw [if_neg hx]
    linarith

theorem compareFromPort_bool (L : NoPELayout.Layout p) (hd : Fin p) (b : ℕ)
    (v : Vec p) (hv : v (Initialization.slot L.base 0) = 1)
    (hU : 0 ≤ v (Initialization.slot L.base 7) ∧ v (Initialization.slot L.base 7) ≤ 1)
    (hH : 0 ≤ v hd ∧ v hd ≤ 1)
    (hm : 1 ≤ (2 : ℝ)^b * |v (Initialization.slot L.base 7) - v hd|) :
    Groups.run (compareFromPort L hd b) v (resultSlot L) =
      if v hd < v (Initialization.slot L.base 7) then 1 else 0 := by
  rw [compareFromPort_result L hd b v hv,
    saturatedPortSign b _ (by linarith [hU.1,hH.2]) (by linarith [hU.2,hH.1]) hm]
  simp only [sub_pos]

theorem compareFromPort_frame (L : NoPELayout.Layout p) (hd : Fin p) (b : ℕ)
    (v : Vec p) (i : Fin p) (hv : i ≠ vlen L) (hr : i ≠ resultSlot L) :
    Groups.run (compareFromPort L hd b) v i = v i := by
  simp only [compareFromPort,Groups.run,Groups.run_append]
  rw [sample_keeps L _ i hr,doubles_keep L _ b i hv,portDifference_eval,if_neg hv]

theorem compareFromPort_before (L : NoPELayout.Layout p) (hd : Fin p) (b : ℕ)
    (v : Vec p) (i : Fin p) (h : i.val < analogStart L) :
    Groups.run (compareFromPort L hd b) v i = v i := by
  apply compareFromPort_frame
  · intro he
    have hh := congrArg Fin.val he
    rw [vlen_index] at hh
    omega
  · intro he
    have hh := congrArg Fin.val he
    have hr := analog_range L (⟨24, by have := L.analog_ge; omega⟩ : Fin L.analogCount)
    change analogStart L ≤ (resultSlot L).val ∧ _ at hr
    omega

theorem compareFromPort_ready (L : NoPELayout.Layout p) (hd : Fin p) (b : ℕ)
    (v : Vec p) (hv : Initialization.Ready L.base v) :
    Initialization.Ready L.base (Groups.run (compareFromPort L hd b) v) := by
  have hb : 35 ≤ analogStart L := by simpa only [vlen_index] using vlen_high L
  refine ⟨?_,?_⟩
  · intro i hi
    rw [compareFromPort_before L hd b v i (by omega)]
    exact hv.1 i hi
  · rw [compareFromPort_before L hd b v (Initialization.slot L.base 6)
      (by norm_num [Initialization.slot,EosRead.slot]; omega),
      compareFromPort_before L hd b v (Initialization.slot L.base 0)
      (by norm_num [Initialization.slot,EosRead.slot]; omega)]
    exact hv.2

/-- The output and all protected physical coordinates use this traversal's
own positive carrier, for arbitrary initial per-layer histories. -/
theorem compareFromPort_pass {t : ℕ} (L : NoPELayout.Layout p) (hd : Fin p) (b : ℕ)
    (eps K : ℚ) (heps : 0 < eps) (hK : 0 < K)
    (past : CausalNetwork.Caches (BootNetwork.tail L eps K heps (compareFromPort L hd b)) t)
    {a : ℝ} (ha : 0 < a) (v : Vec p) (hv : v (Initialization.slot L.base 0) = 1) :
    let out := (CausalNetwork.pass (BootNetwork.tail L eps K heps (compareFromPort L hd b))
      past (a • pair v)).1
    ∃ c : ℝ, 0 < c ∧ out (.inl (Initialization.slot L.base 0)) = c ∧
      out (.inl (resultSlot L)) = c * ((amplify b (v (Initialization.slot L.base 7) - v hd) + 1) / 2) ∧
      ∀ i : Fin p, i ≠ vlen L → i ≠ resultSlot L → out (.inl i) = c * v i := by
  dsimp only
  let gs := compareFromPort L hd b
  let c := Groups.runScale eps K gs a v
  have out (i : Fin p) :
      (CausalNetwork.pass (BootNetwork.tail L eps K heps gs) past (a • pair v)).1 (.inl i) =
        c * Groups.run gs v i := by
    rw [BootNetwork.tail_pass, Groups.runBlocks_pair (by have := L.base.room; omega) eps K heps hK _ ha]
    rfl
  have keep (i : Fin p) (h1 : i ≠ vlen L) (h2 : i ≠ resultSlot L) :
      (CausalNetwork.pass (BootNetwork.tail L eps K heps gs) past (a • pair v)).1 (.inl i) = c * v i :=
    (out i).trans (congrArg (c * ·) (compareFromPort_frame L hd b v i h1 h2))
  refine ⟨c,Groups.runScale_pos eps K heps hK gs ha v,?_,?_,keep⟩
  · simpa only [hv,mul_one] using keep _ (vlen_ne_carrier L).symm (result_ne_carrier L).symm
  · exact (out _).trans (congrArg (c * ·) (compareFromPort_result L hd b v hv))

/-- On a separated input, the last physical result is exactly zero or the
current output carrier. The sign is calculated from the incoming U and Hd. -/
theorem compareFromPort_sampled {t : ℕ} (L : NoPELayout.Layout p) (hd : Fin p) (b : ℕ)
    (eps K : ℚ) (heps : 0 < eps) (hK : 0 < K)
    (past : CausalNetwork.Caches (BootNetwork.tail L eps K heps (compareFromPort L hd b)) t)
    {a : ℝ} (ha : 0 < a) (v : Vec p) (hv : v (Initialization.slot L.base 0) = 1)
    (hU : 0 ≤ v (Initialization.slot L.base 7) ∧ v (Initialization.slot L.base 7) ≤ 1)
    (hH : 0 ≤ v hd ∧ v hd ≤ 1)
    (hm : 1 ≤ (2 : ℝ)^b * |v (Initialization.slot L.base 7) - v hd|) :
    let out := (CausalNetwork.pass (BootNetwork.tail L eps K heps (compareFromPort L hd b))
      past (a • pair v)).1
    ∃ c : ℝ, 0 < c ∧ out (.inl (Initialization.slot L.base 0)) = c ∧
      out (.inl (resultSlot L)) = if v hd < v (Initialization.slot L.base 7) then c else 0 := by
  obtain ⟨c,hc,carrier,result,_⟩ := compareFromPort_pass L hd b eps K heps hK past ha v hv
  refine ⟨c,hc,carrier,?_⟩
  rw [result,← compareFromPort_result L hd b v hv,compareFromPort_bool L hd b v hv hU hH hm]
  split <;> simp

/-- Every coordinate before the analog bank (including the U reading and
digital mode) survives on one common positive scale. Initialized inputs also
retain the ready flags on the actual positive half of the outgoing vector. -/
theorem compareFromPort_pass_before {t : ℕ} (L : NoPELayout.Layout p) (hd : Fin p) (b : ℕ)
    (eps K : ℚ) (heps : 0 < eps) (hK : 0 < K)
    (past : CausalNetwork.Caches (BootNetwork.tail L eps K heps (compareFromPort L hd b)) t)
    {a : ℝ} (ha : 0 < a) (v : Vec p) (hr : Initialization.Ready L.base v) :
    let out := (CausalNetwork.pass (BootNetwork.tail L eps K heps (compareFromPort L hd b))
      past (a • pair v)).1
    ∃ c : ℝ, 0 < c ∧
      (∀ i : Fin p, i.val < analogStart L → out (.inl i) = c * v i) ∧
      Initialization.Ready L.base (fun i => out (.inl i)) := by
  dsimp only
  rw [BootNetwork.tail_pass, Groups.runBlocks_pair (by have := L.base.room; omega) eps K heps hK _ ha]
  let c := Groups.runScale eps K (compareFromPort L hd b) a v
  refine ⟨c,Groups.runScale_pos eps K heps hK _ ha v,?_,?_⟩
  · intro i hi
    exact congrArg (c * ·) (compareFromPort_before L hd b v i hi)
  · exact Initialization.ready_smul L.base c _ (compareFromPort_ready L hd b v hr)

end Coconut.C7RecoveredLengthRecords

namespace Coconut.C7RecoveredLengthRecords

/-- All the same protected coordinates survive a long comparison from
Hd. This covers the saved U, the mode coordinates, digital stacks and
the encoded six-field parser bank at the comparison segment interface. -/
theorem long_comparison_frame {p : ℕ} (L : FixedWidthBootParser.Layout p) (hd : Fin p)
    (b : ℕ) (v : Vec p) :
    ComparisonFrame L v (Groups.run (compareFromPort L.base.base hd b) v) := by
  constructor
  · intro j
    apply compareFromPort_before
    have h := LengthCompare.vlen_high L.base.base
    rw [NoPELayout.vlen_index] at h
    change j.val < NoPELayout.analogStart L.base.base
    have := j.isLt
    omega
  · intro j
    exact compareFromPort_frame _ _ _ _ _
      (NoPELayout.digital_ne_analog L.base.base j _) (NoPELayout.digital_ne_analog L.base.base j _)
  · funext j
    have hi := FixedWidthBootParser.parserAddr_after_work L j
    have disj (i : Fin p) (hb : i.val < NoPELayout.workStart L.base.base) :
        FixedWidthBootParser.parserAddr L j ≠ i := by
      intro e
      rw [← e] at hb
      omega
    exact compareFromPort_frame _ _ _ _ _
      (disj _ (SampleSlots.value_before L.base)) (disj _ (SampleSlots.bit_before L.base))

end Coconut.C7RecoveredLengthRecords

namespace Coconut.C7RecoveredLengthRecords

open BosRead

/-- Number of doubling/clipping rounds at the candidate actually on the work tape. -/
def trialBits (t : ℕ) := 2 * F4ReciprocalBitStream.ceilLog2 (t+1) + 8

private theorem tail_antitone {i j : ℕ} (hi : 2 ≤ i) (hij : i ≤ j) :
    fingerprint j ≤ fingerprint i := by
  induction j, hij using Nat.le_induction with
  | base => rfl
  | succ j hj ih => exact (LengthGap.fingerprint_decreasing (by omega)).le.trans ih

/-- Adjacent legal fingerprints have a gap that a trial-dependent dyadic
approximation can resolve. Here m is the zero-based EOS index, i.e. t-1. -/
theorem adjacent_gap (m : ℕ) (hm : 3 ≤ m) :
    1 / (8 * ((m : ℝ)+2)^2) < fingerprint m - fingerprint (m+1) := by
  rw [LengthGap.fingerprint_difference]
  have hx : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have he := LengthGap.exp_interval
  let e := Real.exp 1
  let x : ℝ := m
  change 1 / (8*(x+2)^2) < (e-1) * (x*(x+1)-e) /
    ((e+x)*(e+x+1)*(x+1)*(x+2))
  have hx' : 3 ≤ x := hx
  have he₀ : 5/2 < e := by dsimp [e]; linarith
  have he₁ : e < 3 := by dsimp [e]; linarith
  have hy : (x+2)^2 / 3 < x*(x+1)-e := by
    nlinarith [mul_nonneg (show 0 ≤ x-3 by linarith) (show 0 ≤ 2*x+5 by linarith)]
  have hn : (x+2)^2/2 < (e-1)*(x*(x+1)-e) := by
    calc
      (x+2)^2/2 = (3/2)*((x+2)^2/3) := by ring
      _ < (e-1)*((x+2)^2/3) := mul_lt_mul_of_pos_right (by linarith) (by positivity)
      _ < (e-1)*(x*(x+1)-e) := mul_lt_mul_of_pos_left hy (by linarith)
  have ha : e+x ≤ 2*(x+2) := by linarith
  have hb : e+x+1 ≤ 2*(x+2) := by linarith
  have hprod := mul_le_mul ha hb (by linarith : 0 ≤ e+x+1) (by linarith : 0 ≤ 2*(x+2))
  have hd : (e+x)*(e+x+1)*(x+1)*(x+2) ≤ 4*(x+2)^4 := by
    calc
      _ ≤ (2*(x+2))*(2*(x+2))*(x+2)*(x+2) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul hprod (by linarith) (by linarith) (by positivity)) (by linarith)
      _ = _ := by ring
  have hp : 0 < (e+x)*(e+x+1)*(x+1)*(x+2) :=
    mul_pos (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)) (by linarith)
  apply (div_lt_div_iff₀ (by positivity) hp).2
  have h := mul_lt_mul_of_pos_right hn (show 0 < 8*(x+2)^2 by positivity)
  linarith only [hd, show 4*(x+2)^4 < (e-1)*(x*(x+1)-e)*(8*(x+2)^2) by
    convert! h using 1; ring]

private theorem trial_scale (t : ℕ) :
    256 * ((t:ℝ)+1)^2 ≤ (2:ℝ)^trialBits t := by
  let ell := F4ReciprocalBitStream.ceilLog2 (t+1)
  have hnat : t+1 ≤ 2^ell := (F4ReciprocalBitStream.ceilLog2_le_iff _ _).mp le_rfl
  have h : (t:ℝ)+1 ≤ (2:ℝ)^ell := by exact_mod_cast hnat
  have hh := mul_self_le_mul_self (by positivity) h
  change _ ≤ (2:ℝ)^(2*ell+8)
  rw [pow_add, Nat.mul_comm 2 ell, pow_mul]
  norm_num
  nlinarith only [hh]

/-- The midpoint's distance on either side of the true answer; the strict
constants refer to the actual candidate width, independent of the hidden N. -/
theorem trial_separation (N t : ℕ) (hN : 4 ≤ N) (ht : 4 ≤ t) :
    let U := fingerprint (N-1)
    let mid := (fingerprint (t-1)+fingerprint t)/2
    if N ≤ t then 16/(2:ℝ)^trialBits t < U-mid
    else 16/(2:ℝ)^trialBits t < mid-U := by
  dsimp only
  have hgap := adjacent_gap (t-1) (by omega)
  have hsucc : t-1+1=t := by omega
  rw [hsucc] at hgap
  have hcast : ((t-1:ℕ):ℝ)+2 = (t:ℝ)+1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ t)]; push_cast; ring
  rw [hcast] at hgap
  have hsmall : 16 / (2:ℝ)^trialBits t ≤ (1 / (8*((t:ℝ)+1)^2))/2 := by
    rw [div_div]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    linarith only [trial_scale t]
  split_ifs with h
  · have hmono := tail_antitone (i:=N-1) (j:=t-1) (by omega) (by omega)
    linarith
  · have hmono := tail_antitone (i:=t) (j:=N-1) (by omega) (by omega)
    linarith

end Coconut.C7RecoveredLengthRecords

namespace Coconut.C7RecoveredLengthRecords

open BosRead SignedAmplify F4ReciprocalBitStream

/-- SAMPLE reads the positive endpoint of the saturated signed comparison. -/
noncomputable def trialSignal (U : ℝ) (t : ℕ) : ℝ :=
  let b := trialBits t
  let replay := F4HornerReplay.consume ⟨0,1,0⟩ (Dyadic.thresholdWord b t)
  let H : ℚ := (replay.num : ℚ) / (replay.den : ℚ)
  (amplify b (U - (H : ℝ))+1)/2

theorem trialSignal_eq (U : ℝ) (t : ℕ) :
    trialSignal U t = (amplify (trialBits t) (U - (Dyadic.thetaHat (trialBits t) t : ℝ))+1)/2 := by
  dsimp only [trialSignal]
  rw [(Dyadic.thresholdWord_ratio (trialBits t) t).1]

noncomputable def askFingerprint (U : ℝ) (t : ℕ) : Bool :=
  decide (trialSignal U t = 1)

private theorem saturates (b : ℕ) {x : ℝ} (hx : x ≤ 1)
    (h : 1 / (2:ℝ)^b < x) : amplify b x = 1 := by
  have hg : 0 < (2:ℝ)^b := by positivity
  have hs := (div_lt_iff₀ hg).mp h
  rw [amplify_nonneg b (le_trans (by positivity) h.le) hx, min_eq_right]
  linarith [mul_comm x ((2:ℝ)^b)]

/-- The C.6 margin for the actually computed dyadic at r=b+12. -/
theorem trial_margin (N t : ℕ) (hN : 4 ≤ N) (ht : 4 ≤ t) :
    let b := trialBits t
    let U := fingerprint (N-1)
    let q : ℝ := Dyadic.thetaHat b t
    if N ≤ t then 15/(2:ℝ)^b < U-q else 15/(2:ℝ)^b < q-U := by
  let b := trialBits t
  let U := fingerprint (N-1)
  let q : ℝ := Dyadic.thetaHat b t
  have herr := Dyadic.thetaHat_error b t
  change 0 ≤ Dyadic.idealTrialMid t-q ∧ Dyadic.idealTrialMid t-q ≤ 2/(2:ℝ)^(b+12) at herr
  have hgap := trial_separation N t hN ht
  change (if N ≤ t then 16/(2:ℝ)^b < U - Dyadic.idealTrialMid t
    else 16/(2:ℝ)^b < Dyadic.idealTrialMid t - U) at hgap
  have hg : 0 < (2:ℝ)^b := by positivity
  have invpos : 0 < 1/(2:ℝ)^b := by positivity
  have herr' : Dyadic.idealTrialMid t-q ≤ 1/(2:ℝ)^b := by
    apply herr.2.trans
    rw [pow_add]
    apply (div_le_div_iff₀ (by positivity) hg).mpr
    norm_num
    linarith
  change if N ≤ t then 15/(2:ℝ)^b < U-q else 15/(2:ℝ)^b < q-U
  rw [show 16/(2:ℝ)^b = 16*(1/(2:ℝ)^b) by ring] at hgap
  rw [show 15/(2:ℝ)^b = 15*(1/(2:ℝ)^b) by ring]
  split_ifs with h
  · rw [if_pos h] at hgap
    linarith only [hgap,herr.1,invpos]
  · rw [if_neg h] at hgap
    linarith only [hgap,herr',invpos]

/-- The comparator computes its own dyadic from the trial. N is used only
in the specification. No externally supplied correct comparison is needed. -/
theorem trialSignal_spec (N t : ℕ) (hN : 4 ≤ N) (ht : 4 ≤ t) :
    trialSignal (fingerprint (N-1)) t = if N ≤ t then 1 else 0 := by
  let b := trialBits t
  let U := fingerprint (N-1)
  let q : ℝ := Dyadic.thetaHat b t
  have hq₀ : 0 ≤ q := by
    dsimp only [q]
    exact_mod_cast (Dyadic.thetaHat_range b t).1
  have hq₁ : q ≤ 1 := by
    dsimp only [q]
    exact_mod_cast (Dyadic.thetaHat_range b t).2
  have hU₀ : 0 ≤ U := BosBounds.fingerprint_nonneg _
  have hU₁ : U < 1/4 := BosBounds.fingerprint_lt_quarter _
  have hgap := trial_margin N t hN ht
  change (if N ≤ t then 15/(2:ℝ)^b < U-q else 15/(2:ℝ)^b < q-U) at hgap
  rw [show 15/(2:ℝ)^b = 15*(1/(2:ℝ)^b) by ring] at hgap
  have invpos : 0 < 1/(2:ℝ)^b := by positivity
  rw [trialSignal_eq]
  change (amplify b (U-q)+1)/2 = _
  by_cases h : N ≤ t
  · rw [if_pos h] at hgap ⊢
    have hs : 1/(2:ℝ)^b < U-q := by linarith only [hgap,invpos]
    rw [saturates b (by linarith) hs]
    norm_num
  · rw [if_neg h] at hgap ⊢
    have hs : 1/(2:ℝ)^b < -(U-q) := by linarith only [hgap,invpos]
    have hn := saturates b (show -(U-q) ≤ 1 by linarith) hs
    rw [amplify_neg] at hn
    linarith

theorem askFingerprint_spec (N t : ℕ) (hN : 4 ≤ N) (ht : 4 ≤ t) :
    askFingerprint (fingerprint (N-1)) t = decide (N ≤ t) := by
  unfold askFingerprint
  rw [trialSignal_spec N t hN ht]
  split_ifs <;> simp_all

/-- The large-branch search makes exactly the decisions computed from U.
No ideal comparison oracle is passed to this theorem. -/
theorem fingerprint_search (N : ℕ) (hN : 4 ≤ N) :
    ∃ tr, Run (askFingerprint (fingerprint (N-1))) initial tr N ∧
      tr.length+1 ≤ 2*N.log2+4 := by
  obtain ⟨tr,hr,hb⟩ := search_correct _ N hN (fun t ht => askFingerprint_spec N t hN ht)
  exact ⟨tr,hr,by omega⟩

noncomputable def shortGate (U θ : ℝ) : Bool :=
  decide ((amplify 10 (U-θ)+1)/2 = 1)

private theorem first_gate (m : ℕ) (hm : 1 ≤ m) :
    shortGate (fingerprint m) (23/100) = decide (m ≤ 2) := by
  unfold shortGate
  rw [LengthSplit.first_sign hm]
  by_cases h : m ≤ 2 <;> norm_num [h]

private theorem second_gate (m : ℕ) (hm : 1 ≤ m) :
    shortGate (fingerprint m) (47/200) = decide (m = 2) := by
  unfold shortGate
  rw [LengthSplit.second_sign hm]
  by_cases h : m = 2 <;> norm_num [h]

/-- N=7 with the dyadic comparisons of this file at the four actual trials. -/
theorem seven_fingerprint :
    Run (askFingerprint (fingerprint 6)) initial [(4,false),(8,true),(6,false),(7,true)] 7 := by
  let a := askFingerprint (fingerprint 6)
  have h4 : a 4 = false := askFingerprint_spec 7 4 (by decide) (by decide)
  have h8 : a 8 = true := askFingerprint_spec 7 8 (by decide) (by decide)
  have h6 : a 6 = false := askFingerprint_spec 7 6 (by decide) (by decide)
  have h7 : a 7 = true := askFingerprint_spec 7 7 (by decide) (by decide)
  have stepper (s : State) (t v : ℕ) (x : Bool) (tail : Transcript)
      (q : trial s = some t) (ha : a t = x) (r : Run a (advance s x) tail v) :
      Run a s ((t,x)::tail) v := by
    subst x
    exact .step q r
  exact stepper _ 4 _ false _ rfl h4
    (stepper _ 8 _ true _ rfl h8
      (stepper _ 6 _ false _ rfl h6 (stepper _ 7 _ true _ rfl h7 (.stop 7))))

/-- At a trial cut the local rational rows + POST-LN return the correct
bit at their actual result port. This is a conditional physical segment:
the caller must have delivered the computed dyadic to hd, and must lower
the trial-dependent number of clips to the fixed program's counter loop. -/
theorem trial_pass_from_resident {p k : ℕ} (L : NoPELayout.Layout p) (hd : Fin p)
    (N t : ℕ) (hN : 4 ≤ N) (ht : 4 ≤ t) (eps K : ℚ) (heps : 0 < eps) (hK : 0 < K)
    (past : CausalNetwork.Caches (BootNetwork.tail L eps K heps (compareFromPort L hd (trialBits t))) k)
    {a : ℝ} (ha : 0 < a) (v : Vec p) (hv : v (Initialization.slot L.base 0) = 1)
    (hU : v (Initialization.slot L.base 7) = BosRead.fingerprint (N-1))
    (hport : v hd = (Dyadic.thetaHat (trialBits t) t : ℝ)) :
    let out := (CausalNetwork.pass (BootNetwork.tail L eps K heps (compareFromPort L hd (trialBits t)))
      past (a • pair v)).1
    ∃ c : ℝ, 0 < c ∧ out (.inl (Initialization.slot L.base 0)) = c ∧
      out (.inl (LengthCompare.resultSlot L)) = if N ≤ t then c else 0 := by
  obtain ⟨c,hc,hcarrier,hresult,_⟩ := compareFromPort_pass L hd (trialBits t) eps K heps hK past ha v hv
  refine ⟨c,hc,hcarrier,?_⟩
  rw [hresult,hU,hport,← trialSignal_eq,trialSignal_spec N t hN ht]
  split <;> simp

end Coconut.C7RecoveredLengthRecords

namespace Coconut.C7RecoveredLengthRecords

open BosRead F4ReciprocalBitStream

/-- At the two short exits the returned word is literal; on the long path
it is the right endpoint word of the machine at termination. The analog
predicate decodes only the candidate offered to it by the search. -/
noncomputable def recoverWord (U : ℝ) (budget : ℕ) : Option TapeSearch.Word :=
  if shortGate U (23/100) then
    some (if shortGate U (47/200) then [true,true] else [true,false])
  else TapeSearch.observeRecords (fun bits => askFingerprint U (valueLE bits))
    [] budget TapeSearch.initial

theorem recoverWord_two (budget : ℕ) :
    recoverWord (fingerprint 1) budget = some [true,false] := by
  simp [recoverWord, first_gate 1 (by decide), second_gate 1 (by decide)]

theorem recoverWord_three (budget : ℕ) :
    recoverWord (fingerprint 2) budget = some [true,true] := by
  simp [recoverWord, first_gate 2 (by decide), second_gate 2 (by decide)]

theorem recoverWord_correct (N : ℕ) (hN : 2 ≤ N) (budget : ℕ)
    (hb : 4 ≤ N → 2*N.log2+3 ≤ budget) :
    ∃ w, recoverWord (fingerprint (N-1)) budget = some w ∧ TapeSearch.wordValue w = N := by
  rcases (show N=2 ∨ N=3 ∨ 4≤N by omega) with rfl | rfl | hl
  · exact ⟨_,recoverWord_two _,rfl⟩
  · exact ⟨_,recoverWord_three _,rfl⟩
  · have hfirst := first_gate (N-1) (by omega)
    rw [recoverWord,hfirst]
    simp only [decide_eq_true_eq, if_neg (show ¬N-1 ≤ 2 by omega)]
    exact TapeSearch.search_records _ N hl (fun t ht => askFingerprint_spec N t hl ht) [] budget (hb hl)

theorem recoverWord_stable (U : ℝ) {k budget : ℕ} {w : List Bool}
    (h : recoverWord U k = some w) (hk : k ≤ budget) : recoverWord U budget = some w := by
  unfold recoverWord at h ⊢
  split at h <;> rename_i hfirst
  · rw [if_pos hfirst]; exact h
  · rw [if_neg hfirst]
    exact TapeSearch.observeRecords_stable _ [] h hk

/-- Completion of the register-driven machine, without an observation
budget or hidden length as an input. An arbitrary successful observation
suffices and all later observations give the same bit string. -/
def ReturnsWord (U : ℝ) (w : List Bool) : Prop :=
  ∃ k, recoverWord U k = some w

theorem autonomous_return (N : ℕ) (hN : 2 ≤ N) :
    ∃ w, ReturnsWord (fingerprint (N-1)) w ∧ TapeSearch.wordValue w = N ∧
      ∀ w', ReturnsWord (fingerprint (N-1)) w' → w'=w := by
  let k := 2*N.log2+3
  obtain ⟨w,hr,hv⟩ := recoverWord_correct N hN k (fun _ => le_rfl)
  refine ⟨w, ⟨k,hr⟩, hv, ?_⟩
  intro w' ⟨k',hr'⟩
  have left := recoverWord_stable _ hr' (Nat.le_max_left k' k)
  have right := recoverWord_stable _ hr (Nat.le_max_right k' k)
  exact Option.some.inj (left.symm.trans right)

/-- Short-branch dispatch on the two computed result coordinates. The
second port belongs to the continuation of the first threshold segment. -/
noncomputable def recoverFromPorts {p : ℕ} (L : FixedWidthBootParser.Layout p)
    (v : Vec p) (budget : ℕ) : Option TapeSearch.Word :=
  if firstLength L v (LengthCompare.resultSlot L.base.base) = 1 then
    some (if secondLength L v (LengthCompare.resultSlot L.base.base) = 1
      then [true,true] else [true,false])
  else TapeSearch.observeRecords
    (fun bs => askFingerprint (v (SampleSlots.reg L.base 7)) (valueLE bs)) [] budget TapeSearch.initial

theorem recoverFromPorts_eq {p : ℕ} (L : FixedWidthBootParser.Layout p)
    (m budget : ℕ) (hm : 1 ≤ m) (v : Vec p) (hc : v (SampleSlots.reg L.base 0) = 1)
    (hU : v (SampleSlots.reg L.base 7) = fingerprint m) :
    recoverFromPorts L v budget = recoverWord (v (SampleSlots.reg L.base 7)) budget := by
  obtain ⟨first,second,_,_⟩ := firstTwo_thresholds L m hm v hc hU
  unfold recoverFromPorts recoverWord
  rw [first,second,hU,first_gate m hm,second_gate m hm]
  by_cases h : m ≤ 2 <;> by_cases h' : m = 2 <;> simp [h,h']

/-- Preserve the actual terminal word as the N record; subtract two on
its bits for the n record. No numeric N is supplied to the writer. -/
noncomputable def writeLengths (U : ℝ) (budget : ℕ) (totalTail : List Glyph)
    (old : Records) : Option Saved := (recoverWord U budget).map (fun w => saveWord w totalTail old)

noncomputable def consume (U : ℝ) (budget : ℕ) (totalTail : List Glyph)
    (old : Records) : Option Entry :=
  (writeLengths U budget totalTail old).bind fun saved => run saved.f4

/-- No long-branch trial is needed for BOS/EOS or BOS/bit/EOS. Both
zero and one are written with one payload digit. -/
theorem short_records (totalTail : List Glyph) (old : Records) :
    writeLengths (fingerprint 1) 0 totalTail old =
      some ⟨frame [true,false] ++ totalTail, {old with length := frame [false] ++ old.length}⟩ ∧
    writeLengths (fingerprint 2) 0 totalTail old =
      some ⟨frame [true,true] ++ totalTail, {old with length := frame [true] ++ old.length}⟩ := by
  constructor
  · rw [writeLengths,recoverWord_two]; rfl
  · rw [writeLengths,recoverWord_three]; rfl

/-- Page 68 example. The first comparison takes the long branch and
the four record-fed trials leave the literal +111# and +101# records. -/
theorem seven_writes (totalTail : List Glyph) (old : Records) :
    writeLengths (fingerprint 6) 4 totalTail old =
      some ⟨frame [true,true,true] ++ totalTail,
        {old with length := frame [true,false,true] ++ old.length}⟩ := by
  have h0 : shortGate (fingerprint 6) (23/100) = false := first_gate 6 (by decide)
  have hr := TapeSearch.seven_records_from_answers (askFingerprint (fingerprint 6)) []
    (askFingerprint_spec 7 4 (by decide) (by decide))
    (askFingerprint_spec 7 8 (by decide) (by decide))
    (askFingerprint_spec 7 6 (by decide) (by decide))
    (askFingerprint_spec 7 7 (by decide) (by decide))
  rw [writeLengths,recoverWord,h0]
  simp only [Bool.false_eq_true, if_false]
  rw [hr]
  rfl

theorem consume_empty (budget : ℕ) (totalTail : List Glyph) (old : Records) :
    consume (fingerprint 1) budget totalTail old = none := by
  simpa only [consume,writeLengths,recoverWord_two,Option.map_some,Option.bind_some] using
    word_zero_rejected [true,false] (by decide) totalTail old

theorem consume_singleton (budget : ℕ) (totalTail : List Glyph) (b t : List Bool) (tail : Records) :
    consume (fingerprint 2) budget totalTail (budgets b t tail) = some .directA := by
  simpa only [consume,writeLengths,recoverWord_three,Option.map_some,Option.bind_some] using
    word_one_direct [true,true] (by decide) totalTail b t tail

/-- A completed six-field BOS/bits/EOS parser supplies U from its actual
output register. Its other registers have their independently proved
parsed values. Both new tape heads decode to the requested lengths. -/
theorem bootWord_to_records {p n : ℕ} (L : BootTransition.Layout p) (eps K : ℚ)
    (heps : 0 < eps) (hK : 0 < K) (seed : Phys p) (bits : Fin n → Bool)
    (fields : List (List Bool)) (h6 : fields.length=6) (ticks budget : ℕ)
    (hticks : ConstantParserPrefixCost.parserTicks fields ≤ ticks)
    (hb : 4≤n+2 → 2*(n+2).log2+3 ≤ budget) (totalTail : List Glyph) (old : Records) :
    let physical := (EncodedParserFeedbackRun.runFeedback eps K
      (BootParserFeedbackEntry.bootWord_frame L eps K heps seed bits (ConstantParserPrefixCost.packed fields))
      ticks).hidden
    let regs := EncodedParserFeedbackRun.readRegister physical
    (∀ i, regs i = EncodedParserFeedbackRun.finishedValue (fingerprint (n+1)) fields h6 i) ∧
      ∃ saved Nrec nrec,
        writeLengths (regs .fingerprint) budget totalTail old = some saved ∧
        readRecord saved.total = some Nrec ∧ readRecord saved.f4.length = some nrec ∧
        valueLE Nrec.bitsLE = n+2 ∧ valueLE nrec.bitsLE = n ∧
        Nrec.tail = totalTail ∧ nrec.tail = old.length ∧
        saved.f4.anchor = old.anchor ∧ saved.f4.iteration = old.iteration := by
  dsimp only
  have h := (BootParserFeedbackEntry.bootWord_six L eps K heps hK seed bits fields h6 ticks).2 hticks
  refine ⟨h, ?_⟩
  obtain ⟨w,hr,hw⟩ := recoverWord_correct (n+2) (by omega) budget hb
  obtain ⟨R,S,hR,hS,hbits,_,hnS,hTail,hOld,_,_,hB,hT⟩ := word_reads w totalTail old
  have he : valueLE w.reverse = n+2 := hw
  have hNR : valueLE R.bitsLE = n+2 := (congrArg valueLE hbits).trans he
  refine ⟨saveWord w totalTail old,R,S,?_,hR,hS,hNR,?_,hTail,hOld,hB,hT⟩
  · rw [h .fingerprint]
    change (recoverWord (fingerprint (n+1)) budget).map _ = _
    rw [show n+1=n+2-1 by omega,hr]
    rfl
  · omega

/-- End-to-end at the exact comparison + digital tape semantics. The two
precision records are supplied by the F.4 caller; the divisor record is
generated by the length search. No length-record hypothesis is needed. -/
theorem bootWord_to_f4 {p n : ℕ} (L : BootTransition.Layout p) (eps K : ℚ)
    (heps : 0 < eps) (hK : 0 < K) (seed : Phys p) (bits : Fin n → Bool) (hn : 2 ≤ n)
    (fields : List (List Bool)) (h6 : fields.length = 6) (ticks budget : ℕ)
    (hticks : ConstantParserPrefixCost.parserTicks fields ≤ ticks)
    (hb : 2*(n+2).log2+3 ≤ budget) (totalTail : List Glyph)
    (b t : List Bool) (tail : Records) :
    let physical := (EncodedParserFeedbackRun.runFeedback eps K
      (BootParserFeedbackEntry.bootWord_frame L eps K heps seed bits (ConstantParserPrefixCost.packed fields))
      ticks).hidden
    let regs := EncodedParserFeedbackRun.readRegister physical
    let u := digitBudget n (valueLE b.reverse) (valueLE t.reverse)
    ∃ out, consume (regs .fingerprint) budget totalTail (budgets b t tail) = some (.reciprocal out) ∧
      out.budget = u ∧ valueLE out.bits = 2^u/n ∧ valueLE out.remainder = 2^u%n ∧
      out.unread = tail ∧ (∀ j < u, pop (popPrefix j out.bits).2 =
        some ((2^u/n : ℕ).testBit j, out.bits.drop (j+1))) := by
  dsimp only
  have h := (BootParserFeedbackEntry.bootWord_six L eps K heps hK seed bits fields h6 ticks).2 hticks
  obtain ⟨w,hr,hw⟩ := recoverWord_correct (n+2) (by omega) budget (fun _ => hb)
  have he : valueLE w.reverse = n+2 := hw
  obtain ⟨out,hout,_,hu,_,_,hq,hm,hrest,_,hpop,_,_⟩ :=
    word_run_long w (by omega) totalTail b t tail
  simp only [he,Nat.add_sub_cancel] at hu hq hm hpop
  refine ⟨out,?_,hu,hq,hm,hrest,hpop⟩
  rw [h .fingerprint]
  change ((recoverWord (fingerprint (n+1)) budget).map _).bind _ = _
  rw [show n+1=n+2-1 by omega,hr]
  exact hout

end Coconut.C7RecoveredLengthRecords

namespace Coconut.C7RecoveredLengthRecords

/-- Every completed run on a legal fingerprint writes a normalized positive
total. Bitwise subtraction writes a single zero or a normalized positive
word on the divisor tape. This also holds at the first successful observation. -/
theorem returned_words_canonical (N : ℕ) (hN : 2 ≤ N) {w : TapeSearch.Word}
    (h : ReturnsWord (BosRead.fingerprint (N-1)) w) :
    (∃ ds, w = true :: ds) ∧
    (subtractTwoWord w = [false] ∨ ∃ ds, subtractTwoWord w = true :: ds) := by
  obtain ⟨v,_,hval,hu⟩ := autonomous_return N hN
  obtain rfl := hu w h
  refine ⟨?_, subtractTwo_shape _⟩
  obtain ⟨k,hk⟩ := h
  unfold recoverWord at hk
  split at hk
  · split at hk <;> cases hk <;> exact ⟨_,rfl⟩
  · rw [TapeSearch.observe_records_eq] at hk
    rcases TapeSearch.search_shape _ k hk with hempty | hhead
    · rw [hempty] at hval
      change 0 = N at hval
      omega
    · exact hhead

end Coconut.C7RecoveredLengthRecords

namespace Coconut.C7RecoveredLengthRecords

open F4ReciprocalBitStream
open FixedWidthBootParser (Layout)
open LengthCompare (groups resultSlot)

noncomputable def observedCoordinate {p : ℕ} (L : Layout p) (x : Phys p) (i : Fin p) : ℝ :=
  x (.inl i) / x (.inl (SampleSlots.reg L.base 0))

/-- Two depth cuts of one fixed raw-prompt network, through the first and
second twelve-layer comparisons. The prefix identity is threshold_prefix. -/
noncomputable def rawPortCuts {p n : ℕ} (L : Layout p) (eps K c : ℚ) (heps : 0 < eps)
    (seed : Phys p) (bits : Fin n → Bool) : Phys p × Phys p :=
  let first := groups L.base.base (23/100)
  let second := groups L.base.base (47/200)
  let run := fun rows => (Prefill.prefill (BootSampleNetwork.withTail L.base eps K c heps
    (BootTransition.groups L.base.base ++ rows)) seed
    (fun j => BosProtocol.embed L.base.base.base.reader.base (BootSampleInput.prompt bits j))).hidden
  (run first, run (first ++ second))

/-- The digital consumer observes both physical threshold cuts. Its long
branch passes the retained fingerprint to the comparison of each candidate
record supplied by the digital search. -/
noncomputable def observedWord {p : ℕ} (L : Layout p) (cuts : Phys p × Phys p)
    (budget : ℕ) : Option TapeSearch.Word :=
  if observedCoordinate L cuts.1 (resultSlot L.base.base) = 1 then
    some (if observedCoordinate L cuts.2 (resultSlot L.base.base) = 1
      then [true,true] else [true,false])
  else TapeSearch.observeRecords (fun bs =>
    askFingerprint (observedCoordinate L cuts.1 (SampleSlots.reg L.base 7)) (valueLE bs)) [] budget TapeSearch.initial

private theorem scaled_observation {p : ℕ} (L : Layout p) (x : Phys p) (v : Vec p)
    (a : ℝ) (ha : 0 < a) (hx : x = a • pair v) (hv : v (SampleSlots.reg L.base 0) = 1)
    (i : Fin p) : observedCoordinate L x i = v i := by
  rw [observedCoordinate,hx]
  change (a * v i) / (a * v (SampleSlots.reg L.base 0)) = v i
  rw [hv,mul_one,mul_div_cancel_left₀ _ ha.ne']

private theorem raw_observations {p n : ℕ} (L : Layout p) (eps K c : ℚ)
    (heps : 0 < eps) (hK : 0 < K) (seed : Phys p) (bits : Fin n → Bool) :
    let cuts := rawPortCuts L eps K c heps seed bits
    observedCoordinate L cuts.1 (resultSlot L.base.base) = (if n+1 ≤ 2 then 1 else 0) ∧
    observedCoordinate L cuts.2 (resultSlot L.base.base) = (if n+1 = 2 then 1 else 0) ∧
    observedCoordinate L cuts.1 (SampleSlots.reg L.base 7) = BosRead.fingerprint (n+1) := by
  let v := BootTransition.profile L.base.base c (BosRead.fingerprint (n+1)) true
  let cuts := rawPortCuts L eps K c heps seed bits
  obtain ⟨a,b,ha,hb,pre,whole,hit₁,hit₂,f₁,f₂⟩ :=
    raw_firstTwo L eps K c heps hK seed bits
  have h0 : v (SampleSlots.reg L.base 0) = 1 := by
    simpa [v] using! BootTransition.profile_front L.base.base c (BosRead.fingerprint (n+1)) true 0
  have h7 : v (SampleSlots.reg L.base 7) = BosRead.fingerprint (n+1) := by
    simpa [v] using! BootTransition.profile_front L.base.base c (BosRead.fingerprint (n+1)) true 7
  have r₁ := scaled_observation L cuts.1 (firstLength L v) a ha pre ((f₁.front 0).trans h0)
  have r₂ := scaled_observation L cuts.2 (secondLength L v) b hb whole ((f₂.front 0).trans h0)
  exact ⟨(r₁ _).trans hit₁,(r₂ _).trans hit₂,(r₁ _).trans ((f₁.front 7).trans h7)⟩

private theorem observations_word {p m : ℕ} (L : Layout p) (cuts : Phys p × Phys p)
    (budget : ℕ) (hm : 1 ≤ m)
    (f : observedCoordinate L cuts.1 (resultSlot L.base.base) = if m ≤ 2 then 1 else 0)
    (s : observedCoordinate L cuts.2 (resultSlot L.base.base) = if m = 2 then 1 else 0)
    (u : observedCoordinate L cuts.1 (SampleSlots.reg L.base 7) = BosRead.fingerprint m) :
    observedWord L cuts budget = recoverWord (observedCoordinate L cuts.1 (SampleSlots.reg L.base 7)) budget := by
  unfold observedWord recoverWord shortGate
  rw [f,s,u,LengthSplit.first_sign hm,LengthSplit.second_sign hm]
  by_cases h : m ≤ 2 <;> by_cases h' : m = 2 <;> norm_num [h,h']

/-- On a raw BOS/word/EOS run the two depth cuts feed an exact digital
consumer whose terminal word produces the signed length records. -/
theorem raw_ports_to_records {p n : ℕ} (L : Layout p) (eps K c : ℚ) (heps : 0 < eps)
    (hK : 0 < K) (seed : Phys p) (bits : Fin n → Bool) (budget : ℕ)
    (hbudget : 4 ≤ n+2 → 2*(n+2).log2+3 ≤ budget)
    (totalTail : List Glyph) (old : Records) :
    let cuts := rawPortCuts L eps K c heps seed bits
    let U := observedCoordinate L cuts.1 (SampleSlots.reg L.base 7)
    let answer := observedWord L cuts budget
    U = BosRead.fingerprint (n+1) ∧ answer = recoverWord U budget ∧
      (2 ≤ n → answer = TapeSearch.observeRecords (fun bs => askFingerprint U (valueLE bs))
        [] budget TapeSearch.initial) ∧
      ∃ w Nrec nrec, answer = some w ∧
        readRecord (saveWord w totalTail old).total = some Nrec ∧
        readRecord (saveWord w totalTail old).f4.length = some nrec ∧
        valueLE Nrec.bitsLE = n+2 ∧ valueLE nrec.bitsLE = n ∧
        Nrec.tail = totalTail ∧ nrec.tail = old.length ∧
        (saveWord w totalTail old).f4.anchor = old.anchor ∧
        (saveWord w totalTail old).f4.iteration = old.iteration := by
  let cuts := rawPortCuts L eps K c heps seed bits
  let U := observedCoordinate L cuts.1 (SampleSlots.reg L.base 7)
  obtain ⟨f,s,u⟩ := raw_observations L eps K c heps hK seed bits
  change observedCoordinate L cuts.1 _ = _ at f
  change observedCoordinate L cuts.2 _ = _ at s
  change U = _ at u
  have eqn := observations_word L cuts budget (m := n+1) (by omega) f s u
  refine ⟨u,eqn,?_,?_⟩
  · intro hn
    change observedWord L cuts budget = TapeSearch.observeRecords (fun bs => askFingerprint U (valueLE bs)) [] budget TapeSearch.initial
    simp [observedWord,f,show ¬ n+1 ≤ 2 by omega,U]
  · obtain ⟨w,hr,hw⟩ := recoverWord_correct (n+2) (by omega) budget hbudget
    have ua : U = BosRead.fingerprint (n+2-1) := u
    obtain ⟨R,S,hR,hS,hbits,_,hsub,hT,hL,_,_,hB,hI⟩ := word_reads w totalTail old
    have count : valueLE R.bitsLE = n+2 := (congrArg valueLE hbits).trans hw
    exact ⟨w,R,S,eqn.trans ((congrArg (fun z => recoverWord z budget) ua).trans hr),
      hR,hS,count,by omega,hT,hL,hB,hI⟩

end Coconut.C7RecoveredLengthRecords

#print axioms Coconut.C7RecoveredLengthRecords.raw_firstTwo
#print axioms Coconut.C7RecoveredLengthRecords.trial_margin
#print axioms Coconut.C7RecoveredLengthRecords.Dyadic.thresholdWord_ratio
#print axioms Coconut.C7RecoveredLengthRecords.trial_pass_from_resident
#print axioms Coconut.C7RecoveredLengthRecords.long_comparison_frame
#print axioms Coconut.C7RecoveredLengthRecords.fingerprint_search
#print axioms Coconut.C7RecoveredLengthRecords.autonomous_return
#print axioms Coconut.C7RecoveredLengthRecords.seven_writes
#print axioms Coconut.C7RecoveredLengthRecords.bootWord_to_records
#print axioms Coconut.C7RecoveredLengthRecords.consume_empty
#print axioms Coconut.C7RecoveredLengthRecords.consume_singleton
#print axioms Coconut.C7RecoveredLengthRecords.bootWord_to_f4
#print axioms Coconut.C7RecoveredLengthRecords.returned_words_canonical
#print axioms Coconut.C7RecoveredLengthRecords.raw_ports_to_records
