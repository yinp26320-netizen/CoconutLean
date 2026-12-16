import Coconut.ReferenceLoaderCost
import Mathlib.Data.Nat.Bits

/-! C.5 (139-page manuscript, pp. 63–64). The input copy and unary
counter use only their right stacks. The six output tapes are represented
by the reverse list of completed right stacks, the active pair, and the
remaining empty pairs. All tests and assignments in an action use the old
state. One tick denotes one table transition on the cleared workspace. -/
namespace Coconut.ConstantParserPrefixCost

inductive Phase
  | entry | len | bit | rev | done | invalid
  deriving DecidableEq, Repr

inductive Symbol
  | plus | digit (value : Bool) | stop
  deriving DecidableEq, Repr

structure State (α : Type) where
  constant : List Bool
  fingerprint : α
  phase : Phase
  unread : List Bool
  markers : List Unit
  left : List Bool
  right : List Symbol
  completedRev : List (List Symbol)
  ticks : Nat
  deriving Repr

def start {α : Type} (u : α) (raw : List Bool) : State α :=
  ⟨raw, u, .entry, [], [], [], [], [], 0⟩

def fieldMode (done : List (List Symbol)) : Phase :=
  if done.length = 6 then .done else .len

def step {α : Type} (s : State α) : State α :=
  let next := { s with ticks := s.ticks + 1 }
  match s.phase with
  | .entry => { next with phase := .len, unread := s.constant, markers := [], left := [], right := [], completedRev := [] }
  | .len =>
    match s.unread with
    | true :: rest => { next with unread := rest, markers := () :: s.markers }
    | false :: rest => { next with phase := .bit, unread := rest }
    | [] => { next with phase := .invalid }
  | .bit =>
    match s.markers, s.unread with
    | [], _ => { next with phase := .rev, right := [.stop] }
    | _ :: ms, b :: rest => { next with unread := rest, markers := ms, left := b :: s.left }
    | _ :: _, [] => { next with phase := .invalid }
  | .rev =>
    match s.left with
    | b :: left => { next with left := left, right := .digit b :: s.right }
    | [] =>
      let fields := (.plus :: s.right) :: s.completedRev
      { next with phase := fieldMode fields, right := [], completedRev := fields }
  | .done | .invalid => s

/-- The completed outputs, in the order of the six reserved tapes. -/
def outputs {α : Type} (s : State α) : List (List Symbol) := s.completedRev.reverse

def framed (bits : List Bool) : List Bool := List.replicate bits.length true ++ false :: bits

def packed (payloads : List (List Bool)) : List Bool := payloads.flatMap framed

def signedRecord (bits : List Bool) : List Symbol := .plus :: (bits.map Symbol.digit ++ [.stop])

def fieldTicks (bits : List Bool) : Nat := 3 * bits.length + 3

def parserTicks (payloads : List (List Bool)) : Nat := 1 + (payloads.map fieldTicks).sum

private def advance {S : Type} (step : S → S) : Nat → S → S
  | 0, s => s
  | n+1, s => advance step n (step s)

private theorem advance_add {S : Type} (step : S → S) (n m : Nat) (s : S) :
    advance step (n+m) s = advance step m (advance step n s) := by
  induction n generalizing s with
  | zero => simp [advance]
  | succ n ih => simpa only [Nat.succ_add, advance] using ih (step s)

private theorem advance_fixed {S : Type} (step : S → S) {s : S} (hs : step s = s) (n : Nat) :
    advance step n s = s := by
  induction n with
  | zero => rfl
  | succ n ih => simpa only [advance, hs] using ih

private theorem advance_ticks_le {S : Type} (step : S → S) (ticks : S → Nat)
    (hle : ∀ s, ticks (step s) ≤ ticks s + 1) (n : Nat) (s : S) :
    ticks (advance step n s) ≤ ticks s + n := by
  induction n generalizing s with
  | zero => simp [advance]
  | succ n ih =>
    change ticks (advance step n (step s)) ≤ ticks s + (n+1)
    have := ih (step s)
    have := hle s
    omega

private theorem bounded_from_terminal {S : Type} (step : S → S) (ticks : S → Nat)
    (hle : ∀ s, ticks (step s) ≤ ticks s + 1) (s : S) (budget fuel : Nat)
    (hzero : ticks s = 0) (hfull : ticks (advance step budget s) = budget)
    (hterminal : step (advance step budget s) = advance step budget s) :
    ticks (advance step fuel s) = min fuel budget := by
  by_cases hf : fuel ≤ budget
  · have hu := advance_ticks_le step ticks hle fuel s
    have hl := advance_ticks_le step ticks hle (budget-fuel) (advance step fuel s)
    rw [← advance_add, Nat.add_sub_of_le hf, hfull] at hl
    omega
  · rw [Nat.min_eq_right (by omega : budget ≤ fuel)]
    calc
      ticks (advance step fuel s)
          = ticks (advance step (budget + (fuel-budget)) s) := by
            rw [Nat.add_sub_of_le (by omega : budget ≤ fuel)]
      _ = budget := by rw [advance_add, advance_fixed step hterminal, hfull]

private theorem initCost_embed (cParser cOther σ n : Nat) :
    cParser*(σ+1) + cOther*(σ+1)^2*(n+2)^6 ≤
      (cParser+cOther)*(σ+1)^2*(n+2)^6 := by
  have hsize : σ+1 ≤ (σ+1)^2 * (n+2)^6 := by
    calc
      σ+1 ≤ (σ+1) * (σ+1) := Nat.le_mul_of_pos_right _ (by omega)
      _ = (σ+1)^2 := by simp [Nat.pow_succ]
      _ ≤ (σ+1)^2 * (n+2)^6 := Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega))
  have h := Nat.add_le_add_right (Nat.mul_le_mul_left cParser hsize)
    (cOther*((σ+1)^2*(n+2)^6))
  simpa only [Nat.add_mul, Nat.mul_assoc] using h

private def walk {α : Type} (n : Nat) (s : State α) : State α := advance step n s

private theorem walk_add {α : Type} (m n : Nat) (s : State α) :
    walk (m+n) s = walk n (walk m s) := advance_add step m n s

private theorem run_len {α : Type} (u : α) (src tail : List Bool)
    (done : List (List Symbol)) (l marked used : Nat) :
    walk l ⟨src, u, .len, List.replicate l true ++ tail,
      List.replicate marked (), [], [], done, used⟩ =
      ⟨src, u, .len, tail, List.replicate (marked+l) (), [], [], done, used+l⟩ := by
  induction l generalizing marked used with
  | zero => simp [walk, advance]
  | succ l ih =>
    simp only [walk, advance, List.replicate_succ, List.cons_append, step]
    have h := ih (marked+1) (used+1)
    simp only [walk, List.replicate_succ] at h
    rw [show marked + 1 + l = marked + (l+1) by omega,
      show used+1+l = used+(l+1) by omega] at h
    exact h

private theorem run_bit {α : Type} (u : α) (src bits tail sofar : List Bool)
    (done : List (List Symbol)) (used : Nat) :
    walk bits.length ⟨src, u, .bit, bits ++ tail, List.replicate bits.length (),
      sofar, [], done, used⟩ =
      ⟨src, u, .bit, tail, [], bits.reverse ++ sofar, [], done, used+bits.length⟩ := by
  induction bits generalizing sofar used with
  | nil => simp [walk, advance]
  | cons b bs ih =>
    simp only [List.length_cons, walk, advance, List.cons_append, List.replicate_succ, step]
    have h := ih (b :: sofar) (used+1)
    simp only [walk, List.reverse_cons, List.append_assoc, List.singleton_append] at h ⊢
    rw [show used+1+bs.length = used+(bs.length+1) by omega] at h
    exact h

private theorem run_rev {α : Type} (u : α) (src tail : List Bool)
    (left : List Bool) (right : List Symbol) (done : List (List Symbol)) (used : Nat) :
    walk left.length ⟨src, u, .rev, tail, [], left, right, done, used⟩ =
      ⟨src, u, .rev, tail, [], [], left.reverse.map Symbol.digit ++ right, done, used+left.length⟩ := by
  induction left generalizing right used with
  | nil => simp [walk, advance]
  | cons b bs ih =>
    simp only [List.length_cons, walk, advance, step]
    have h := ih (Symbol.digit b :: right) (used+1)
    simp only [walk, List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
      List.append_assoc, List.singleton_append] at h ⊢
    rw [show used+1+bs.length = used+(bs.length+1) by omega] at h
    exact h

private theorem run_field {α : Type} (u : α) (src bits tail : List Bool)
    (done : List (List Symbol)) (used : Nat) :
    walk (fieldTicks bits) ⟨src, u, .len, framed bits ++ tail, [], [], [], done, used⟩ =
      ⟨src, u, fieldMode (signedRecord bits :: done), tail, [], [], [],
        signedRecord bits :: done, used + fieldTicks bits⟩ := by
  let l := bits.length
  have hcost : fieldTicks bits = l+1+l+1+l+1 := by simp [fieldTicks, l]; omega
  rw [hcost]
  simp only [walk_add, framed, List.append_assoc, List.cons_append]
  rw [show walk l ⟨src, u, .len, List.replicate l true ++ (false :: (bits ++ tail)),
      [], [], [], done, used⟩ =
      ⟨src, u, .len, false :: (bits ++ tail), List.replicate l (), [], [], done, used+l⟩ by
    simpa using run_len u src (false :: (bits ++ tail)) done l 0 used]
  simp only [show ∀ st : State α, walk 1 st = step st from fun _ => rfl, step]
  rw [run_bit]
  simp only [List.append_nil]
  change step (walk l ⟨src, u, .rev, tail, [], bits.reverse, [.stop], done,
    used+l+1+l+1⟩) = _
  have hrev := run_rev u src tail bits.reverse [.stop] done (used+l+1+l+1)
  simp only [List.reverse_reverse, List.length_reverse] at hrev
  rw [hrev]
  simp [step, signedRecord, Nat.add_assoc, l]

private theorem run_fields {α : Type} (u : α) (src : List Bool)
    (payloads : List (List Bool)) (done : List (List Symbol)) (used : Nat)
    (hsix : done.length + payloads.length = 6) :
    walk (payloads.map fieldTicks).sum
      ⟨src, u, fieldMode done, packed payloads, [], [], [], done, used⟩ =
      ⟨src, u, .done, [], [], [], [], (payloads.map signedRecord).reverse ++ done,
        used + (payloads.map fieldTicks).sum⟩ := by
  induction payloads generalizing done used with
  | nil =>
    have h : done.length = 6 := by simpa using hsix
    simp [walk, advance, packed, fieldMode, h]
  | cons bits rest ih =>
    have hl : done.length ≠ 6 := by simp only [List.length_cons] at hsix; omega
    simp only [packed, List.flatMap_cons, fieldMode, if_neg hl, List.map_cons, List.sum_cons,
      walk_add]
    rw [run_field]
    have hi := ih (signedRecord bits :: done) (used + fieldTicks bits) (by
      simp only [List.length_cons] at hsix ⊢
      omega)
    simpa [packed, List.reverse_cons, List.append_assoc, Nat.add_assoc] using hi

/-- The real step is run from a cleared LENGTH entry; the fixed fuel
depends only on the raw string length. -/
def parseSix {α : Type} (u : α) (raw : List Bool) : State α :=
  walk (2*raw.length+7) (start u raw)

private theorem exact_run {α : Type} (u : α) (payloads : List (List Bool))
    (h : payloads.length = 6) :
    walk (parserTicks payloads) (start u (packed payloads)) =
      ⟨packed payloads, u, .done, [], [], [], [], (payloads.map signedRecord).reverse,
        parserTicks payloads⟩ := by
  unfold parserTicks
  rw [walk_add]
  simpa [walk, advance, step, start, fieldMode] using
    run_fields u (packed payloads) payloads [] 1 (by simp [h])

private theorem done_stays {α : Type} (s : State α) (h : s.phase = .done) (n : Nat) :
    walk n s = s := by
  exact advance_fixed step (by simp [step, h]) n

private theorem fuel_sufficient (payloads : List (List Bool)) (h : payloads.length ≤ 6) :
    parserTicks payloads ≤ 2*(packed payloads).length+7 := by
  have aux (ps : List (List Bool)) :
      (ps.map fieldTicks).sum ≤ 2*(packed ps).length + ps.length := by
    induction ps with
    | nil => decide
    | cons bits ps ih =>
      simp only [List.map_cons, List.sum_cons, packed, List.flatMap_cons, framed,
        List.length_append, List.length_replicate, List.length_cons, fieldTicks] at ih ⊢
      omega
  unfold parserTicks
  have ha := aux payloads
  omega

/-- All six right stacks hold +payload#, the active and reserved left
stacks are empty, and the original constant and fingerprint are unchanged. -/
theorem parseSix_spec {α : Type} (u : α) (payloads : List (List Bool))
    (h : payloads.length = 6) :
    let out := parseSix u (packed payloads)
    out.phase = .done ∧ out.constant = packed payloads ∧ out.fingerprint = u ∧
    out.unread = [] ∧ out.markers = [] ∧ out.left = [] ∧ out.right = [] ∧
    outputs out = payloads.map signedRecord ∧ out.ticks = parserTicks payloads := by
  have hfull := exact_run u payloads h
  have hf := fuel_sufficient payloads h.le
  dsimp only [parseSix]
  rw [show 2*(packed payloads).length+7 =
      parserTicks payloads + (2*(packed payloads).length+7-parserTicks payloads) by omega,
    walk_add, hfull, done_stays _ rfl]
  simp [outputs]

def binary (z : ℕ) : List Bool := if z = 0 then [false] else z.bits.reverse

private theorem bits_length (z : ℕ) (hz : z ≠ 0) : z.bits.length = z.log2 + 1 := by
  induction z using Nat.strong_induction_on with
  | h z ih =>
    by_cases h : 2 ≤ z
    · have hhalf : z.div2 ≠ 0 := by rw [Nat.div2_val]; omega
      have hlt : z.div2 < z := by rw [Nat.div2_val]; exact Nat.log2_terminates z h
      have hbits : z.bits = z.bodd :: z.div2.bits := calc
        z.bits = (Nat.bit z.bodd z.div2).bits := congrArg Nat.bits (Nat.bit_bodd_div2 z).symm
        _ = _ := Nat.bits_append_bit _ _ (fun he => (hhalf he).elim)
      have hlog : z.log2 = (z / 2).log2 + 1 := by
        apply Nat.log2_eq_succ_log2_shiftRight
        exact hhalf
      rw [hbits, List.length_cons, ih _ hlt hhalf, Nat.div2_val, hlog]
    · have h1 : z = 1 := by omega
      subst z
      rw [Nat.one_bits, Nat.log2]
      rfl

theorem binary_length (z : ℕ) : (binary z).length = z.log2 + 1 := by
  by_cases hz : z = 0
  · subst z; rw [Nat.log2_zero]; rfl
  · simp [binary, hz, bits_length z hz]

private theorem log2_succ_le (σ : ℕ) : σ.log2 + 1 ≤ σ + 1 :=
  Nat.succ_le_succ (Nat.log2_le_self σ)

example : binary 0 = [false] := by decide
example : binary 4 = [true, false, false] := by
  change (4 : ℕ).bits.reverse = _
  rw [Nat.bit0_bits 2 (by decide), Nat.bit0_bits 1 (by decide), Nat.one_bits]
  rfl
example : binary 19 = [true, false, false, true, true] := by
  change (19 : ℕ).bits.reverse = _
  rw [Nat.bit1_bits 9, Nat.bit1_bits 4, Nat.bit0_bits 2 (by decide), Nat.bit0_bits 1 (by decide), Nat.one_bits]
  rfl


private theorem step_receipt {α : Type} (s : State α) :
    (step s).constant = s.constant ∧ (step s).fingerprint = s.fingerprint ∧
    (step s).ticks ≤ s.ticks+1 := by
  rcases s with ⟨src,u,phase,r,t,l,o,done,k⟩
  cases phase with
  | entry => simp [step]
  | len => cases r with
    | nil => simp [step]
    | cons b r => cases b <;> simp [step]
  | bit => cases t <;> cases r <;> simp [step]
  | rev => cases l <;> simp [step]
  | done => simp [step]
  | invalid => simp [step]

/-- Refinement of a nonempty tape's selected symbol to the existing
digital stack read, pop, and push equations. A fixed glyph assignment
can be used by each of the eight tapes. -/
theorem encoded_stack_actions {m : Nat} (glyph : Symbol → Fin m) (b : Symbol) (rest : List Symbol) :
    let top := glyph b
    let tail := Stack.encode (rest.map glyph)
    let tape := Stack.encode ((b :: rest).map glyph)
    Stack.detector m (top.val+1) tape = 1 ∧
    Stack.base m * tape - Stack.digit top = tail ∧
    Stack.base m * tape = Stack.digit top + tail := by
  exact ⟨by simp [Stack.detector_encode, Stack.top], Stack.pop_cons _ _, Stack.encode_cons _ _⟩

/-- Expose the actual machine state at an arbitrary pass budget. -/
def parsePrefix {α : Type} (u : α) (raw : List Bool) (fuel : Nat) : State α :=
  walk fuel (start u raw)

/-- Any cut in a valid six-field execution has the exact elapsed counter,
including cuts during the final field. Once q_out is reached, it stays
at the full count. -/
theorem parsePrefix_bound {α : Type} (u : α) (payloads : List (List Bool))
    (h : payloads.length = 6) (fuel : Nat) :
    (parsePrefix u (packed payloads) fuel).ticks = min fuel (parserTicks payloads) := by
  have hfull := exact_run u payloads h
  apply bounded_from_terminal step State.ticks (fun s => (step_receipt s).2.2)
    (start u (packed payloads)) (parserTicks payloads) fuel rfl
  · exact congrArg State.ticks hfull
  · change step (walk (parserTicks payloads) (start u (packed payloads))) =
      walk (parserTicks payloads) (start u (packed payloads))
    rw [hfull]
    rfl

theorem parsePrefix_preserved {α : Type} (u : α) (raw : List Bool) (fuel : Nat) :
    (parsePrefix u raw fuel).constant = raw ∧ (parsePrefix u raw fuel).fingerprint = u := by
  have frame (k : Nat) (s : State α) :
      (walk k s).constant = s.constant ∧ (walk k s).fingerprint = s.fingerprint := by
    induction k generalizing s with
    | zero => exact ⟨rfl, rfl⟩
    | succ k ih =>
      obtain ⟨hd, hu⟩ := ih (step s)
      exact ⟨hd.trans (step_receipt s).1, hu.trans (step_receipt s).2.1⟩
  exact frame fuel (start u raw)

/-- C.5 charges three passes per payload bit and three transitions per
field, plus the initial copy. -/
theorem parserTicks_eq (payloads : List (List Bool)) :
    parserTicks payloads =
      1 + 3*(payloads.map List.length).sum + 3*payloads.length := by
  have h (ps : List (List Bool)) : (ps.map fieldTicks).sum =
      3*(ps.map List.length).sum + 3*ps.length := by
    induction ps with
    | nil => decide
    | cons bs ps ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, fieldTicks]
      omega
  rw [parserTicks, h]
  omega

structure FixedFields where
  width : Nat
  gain : Nat
  comparison : Nat
  epsilonNumerator : Nat
  epsilonDenominator : Nat

def fixedPayloads (f : FixedFields) : List (List Bool) :=
  [binary f.width, binary f.gain, binary f.comparison,
    binary f.epsilonNumerator, binary f.epsilonDenominator]

def sixPayloads (f : FixedFields) (σ : Nat) : List (List Bool) :=
  fixedPayloads f ++ [binary σ]

def parserBase (f : FixedFields) : Nat :=
  22 + 3*((fixedPayloads f).map List.length).sum

/-- The sixth field contributes three passes per additional binary
digit. This cost excludes the later shift by σ used to write V. -/
theorem sigma_cost (f : FixedFields) (σ : Nat) :
    (parseSix () (packed (sixPayloads f σ))).ticks = parserBase f + 3*σ.log2 := by
  obtain ⟨_, _, _, _, _, _, _, _, ht⟩ :=
    parseSix_spec () (sixPayloads f σ) (by simp [sixPayloads, fixedPayloads])
  rw [ht, parserTicks_eq]
  simp only [sixPayloads, List.map_append, List.sum_append, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, List.length_append, List.length_cons, List.length_nil,
    binary_length, parserBase]
  have hlen : (fixedPayloads f).length = 5 := by rfl
  omega

private theorem parser_linear (f : FixedFields) (σ : Nat) :
    (parseSix () (packed (sixPayloads f σ))).ticks ≤ parserBase f * (σ+1) := by
  have hb : 3 ≤ parserBase f := by unfold parserBase; omega
  rw [sigma_cost, Nat.mul_succ]
  have h := Nat.mul_le_mul (show 3 ≤ parserBase f from hb) (Nat.log2_le_self σ)
  omega

/-- Charge the actual cleared parser clock at rowCost per logical table
transition, plus the concrete scan/cleanup allowance for a reused workspace.
When the network implements each row in a single pass, rowCost is one. -/
def withParserBudget {n : Nat} (c : ReferenceLoaderCost.Timing n)
    (f : FixedFields) (σ rowCost oldCleanup : Nat) : ReferenceLoaderCost.Timing n :=
  { c with parseConstants := oldCleanup +
      rowCost * (parseSix () (packed (sixPayloads f σ))).ticks }

/-- Insert the parser into the actual G.4 initialization field. The
remaining terms are the prompt, length recovery, budget write (if any),
and any previous-work scan and cleanup. -/
theorem initialization_parser_budget {n : Nat} (p precisionBits : Nat)
    (nodes : Fin n → Int) (c : ReferenceLoaderCost.Timing n)
    (f : FixedFields) (σ rowCost oldCleanup cOther : Nat)
    (hOther : n+2 + c.recoverLength + (if n = 0 then 0 else c.writeBudget) + oldCleanup ≤
      cOther * (σ+1)^2 * (n+2)^6) :
    ReferenceLoaderCost.elapsed
      (ReferenceLoaderCost.referenceSchedule p precisionBits nodes
        (withParserBudget c f σ rowCost oldCleanup)).init ≤
        (rowCost * parserBase f + cOther) * (σ+1)^2 * (n+2)^6 := by
  let ticks := (parseSix () (packed (sixPayloads f σ))).ticks
  have hparser : rowCost * ticks ≤ (rowCost * parserBase f)*(σ+1) := by
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (parser_linear f σ)
  have hcost := initCost_embed (rowCost * parserBase f) cOther σ n
  have hplus := Nat.add_le_add hparser hOther
  have hform : ReferenceLoaderCost.elapsed
      (ReferenceLoaderCost.referenceSchedule p precisionBits nodes
        (withParserBudget c f σ rowCost oldCleanup)).init =
      rowCost * ticks + (n+2 + c.recoverLength +
        (if n = 0 then 0 else c.writeBudget) + oldCleanup) := by
    by_cases hn : n = 0 <;>
      simp [ReferenceLoaderCost.elapsed, ReferenceLoaderCost.referenceSchedule,
        withParserBudget, hn, ticks, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
  rw [hform]
  exact hplus.trans hcost

private def zeroFields : FixedFields := ⟨0, 0, 0, 0, 0⟩
private def testRaw : List Bool := packed (sixPayloads zeroFields 19)

-- Six one-bit fields, including σ = 0, each take six transitions.
#guard (parseSix 51 (packed (sixPayloads zeroFields 0))).ticks == 37

-- A cut after the first two bits of the sixth payload (10011).
#guard (parsePrefix 51 testRaw 39).phase == .bit
#guard (parsePrefix 51 testRaw 39).markers.length == 3
#guard (parsePrefix 51 testRaw 39).left == [false, true]
#guard (parsePrefix 51 testRaw 39).completedRev.length == 5
#guard (parseSix 51 testRaw).ticks == 49
#guard ((parseSix 51 testRaw).completedRev.head?).map List.length == some 7
#guard (parseSix 51 testRaw).fingerprint == 51

#print axioms encoded_stack_actions
#print axioms binary_length
#print axioms parserTicks_eq
#print axioms parseSix_spec
#print axioms parsePrefix_bound
#print axioms parsePrefix_preserved
#print axioms sigma_cost
#print axioms initialization_parser_budget
end Coconut.ConstantParserPrefixCost
