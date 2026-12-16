import Coconut.NoPECoefficientNumeratorShift
import Coconut.NoPECoefficientMultiplyOuter
import Coconut.NoPECoefficientChargeBridge
import Coconut.GeneratedLoaderMomentRecords
import Coconut.F1ReturnToNextRequest
import Coconut.ReferenceLoaderCost
import Coconut.D3MomentRecordTape
import Coconut.NoPECoefficientFactorCopy
import Coconut.C7FixedTrialToRecords
import Coconut.NativeParallelStore

/-! Query-time coefficient pipeline, F.3 (145 pp., 104–105, 107, 116–117).
The producer boundary is a live shift/division machine with operand stacks.
No list of quotients or externally computed sum is read by the controller.
The integer and polynomial functions below occur only in specifications.
-/

namespace Coconut.F3CoefficientRun

open Turing
open NoPECoefficientDivisionTM2Cursor (Port Reg)
open NoPECoefficientDivisionTM2Writeback (Sym)
open NoPECoefficientDivisionWriteback (num decode)
open NoPECoefficientDivisionSweep (bit)
open NoPECoefficientMultiplyCarry (digit carry num_cons digit_carry)
open NoPECoefficientAccumulatorWidth (executedTerm)

namespace Shift
export NoPECoefficientNumeratorShift
  (PC Cfg atPC runs code wholeClock clock_cap f3_row live_of_endpoint)
end Shift

/-- The implicit infinite extension is the sign bit. Both empty words
are meaningful. One excess high digit is retained after each addition. -/
def signed (s : Bool) : List Bool → ℤ
  | [] => -(bit s : ℤ)
  | d :: ds => (bit d : ℤ) + 2 * signed s ds

def top (sign : Bool) (x : List Bool) := x.head?.getD sign

theorem signed_split (s : Bool) (x : List Bool) :
    signed s x = (bit (top s x) : ℤ) + 2 * signed s x.tail := by
  cases x with
  | nil => cases s <;> decide
  | cons => rfl

theorem decode_split (s d : Bool) (q : List Bool) :
    decode s (d :: q) = (bit (xor d s) : ℤ) - bit s + 2 * decode s q := by
  cases s <;> cases d <;> simp [decode, bit]
  omega

def highSign (s neg c : Bool) := carry s neg (!c)

theorem high_column (s neg c : Bool) :
    signed (highSign s neg c) [digit s neg c] =
      signed s [] + decode neg [] + bit c - bit neg := by
  cases s <;> cases neg <;> cases c <;> decide

/-- The accumulator reads the divider's actual Sym cells. The writer's
sign flag selects complement and supplies the initial carry. -/
inductive Add where
  | scan (s neg c : Bool) (x : List Bool) (q : List Sym) (tmp : List Bool)
  | rewind (s : Bool) (tmp dst : List Bool)
  | done (s : Bool) (dst : List Bool)

def qbit : List Sym → Bool
  | .digit d :: _ => d
  | _ => false

def addStep : Add → Add
  | .scan s neg c x q tmp =>
    let a := top s x
    let b := xor (qbit q) neg
    let t := digit a b c :: tmp
    if x.isEmpty && q.isEmpty then .rewind (highSign s neg c) t []
    else .scan s neg (carry a b c) x.tail q.tail t
  | .rewind s (d :: ds) dst => .rewind s ds (d :: dst)
  | .rewind s [] dst => .done s dst
  | .done s dst => .done s dst

theorem rewind_run (s : Bool) (tmp dst : List Bool) :
    addStep^[tmp.length + 1] (.rewind s tmp dst) = .done s (tmp.reverse ++ dst) := by
  induction tmp generalizing dst with
  | nil => rfl
  | cons b t ih =>
    rw [List.length_cons, Function.iterate_succ_apply]
    simpa only [List.reverse_cons, List.append_assoc, List.singleton_append] using! ih (b :: dst)

theorem scan_run (s neg c : Bool) (x q tmp : List Bool) (w : ℕ)
    (hw : max x.length q.length = w) :
    ∃ z y, addStep^[w + 1] (.scan s neg c x (q.map Sym.digit) tmp) =
        .rewind z (y.reverse ++ tmp) [] ∧
      y.length = w + 1 ∧ signed z y = signed s x + decode neg q + bit c - bit neg := by
  induction w generalizing x q tmp c with
  | zero =>
    have hx : x = [] := List.length_eq_zero_iff.mp (by omega)
    have hq : q = [] := List.length_eq_zero_iff.mp (by omega)
    subst x q
    refine ⟨highSign s neg c, [digit s neg c], ?_, rfl, high_column s neg c⟩
    cases neg <;> rfl
  | succ w ih =>
    let a := top s x
    let b := xor (top false q) neg
    let d := digit a b c
    let c' := carry a b c
    have hs : addStep (.scan s neg c x (q.map Sym.digit) tmp) =
        .scan s neg c' x.tail (q.tail.map Sym.digit) (d :: tmp) := by
      cases x <;> cases q <;> first | rfl | simp at hw
    obtain ⟨z, y, h, hl, hv⟩ := ih c' x.tail q.tail (d :: tmp)
      (NoPECoefficientMultiplyCarry.max_tails hw)
    refine ⟨z, d :: y, ?_, by simp [hl], ?_⟩
    · rw [Function.iterate_succ_apply, hs, h, List.reverse_cons, List.append_assoc]
      rfl
    · have hq : decode neg q = (bit b : ℤ) - bit neg + 2 * decode neg q.tail := by
        cases q with
        | nil => cases neg <;> rfl
        | cons u q => exact decode_split neg u q
      have hd : bit d + 2 * bit c' = bit a + bit b + bit c := digit_carry a b c
      have hx : signed s x = (bit a : ℤ) + 2 * signed s x.tail := signed_split s x
      rw [signed, hv, hx, hq]
      omega

def addTicks (x q : List Bool) := 2 * max x.length q.length + 3

theorem add_run (s neg : Bool) (x q : List Bool) :
    ∃ z y, addStep^[addTicks x q] (.scan s neg neg x (q.map Sym.digit) []) = .done z y ∧
      y.length = max x.length q.length + 1 ∧ signed z y = signed s x + decode neg q := by
  obtain ⟨z, y, h, hl, hv⟩ := scan_run s neg neg x q [] _ rfl
  refine ⟨z, y, ?_, hl, by omega⟩
  have hc : addTicks x q = (y.reverse.length + 1) + (max x.length q.length + 1) := by
    rw [List.length_reverse, hl, addTicks]
    omega
  rw [hc, Function.iterate_add_apply, h, List.append_nil, rewind_run,
    List.reverse_reverse, List.append_nil]

/-- Physical rescaling by 4^n. A stack of n pairs of marks is built by
the row loop. Popping low bits of a sign-extended word rounds down. -/
inductive Finish where
  | drop (s : Bool) (x marks : List Bool)
  | convert (s c : Bool) (x tmp : List Bool)
  | trim (s : Bool) (tmp : List Bool)
  | restore (s : Bool) (tmp dst : List Bool)
  | ready (s : Bool) (dst : List Bool)

def finishStep : Finish → Finish
  | .drop s x (_ :: k) => .drop s x.tail k
  | .drop s x [] => .convert s s x []
  | .convert s c (d :: x) tmp =>
      .convert s (carry false (xor d s) c) x (digit false (xor d s) c :: tmp)
  | .convert s c [] tmp => .trim s (c :: tmp)
  | .trim s (false :: tmp) => .trim s tmp
  | .trim s (true :: tmp) => .restore s tmp [true]
  | .trim _ [] => .ready false []
  | .restore s (d :: tmp) dst => .restore s tmp (d :: dst)
  | .restore s [] dst => .ready s dst
  | .ready s dst => .ready s dst

theorem pop_floor (s : Bool) (x : List Bool) :
    signed s x.tail = signed s x / 2 := by
  have h := signed_split s x
  cases he : top s x <;> rw [he] at h <;> simp only [bit] at h <;> omega

theorem floor_run (s : Bool) (x marks : List Bool) :
    ∃ y, finishStep^[marks.length + 1] (.drop s x marks) = .convert s s y [] ∧
      y.length = x.length - marks.length ∧
      signed s y = signed s x / (2 : ℤ)^marks.length := by
  induction marks generalizing x with
  | nil => exact ⟨x, rfl, rfl, by simp⟩
  | cons b m ih =>
    obtain ⟨y, h, hl, hv⟩ := ih x.tail
    refine ⟨y, ?_, ?_, ?_⟩
    · rw [List.length_cons, Function.iterate_succ_apply]
      exact h
    · rw [hl, List.length_tail, List.length_cons]
      omega
    · rw [hv, pop_floor, List.length_cons, pow_succ', Int.ediv_ediv_of_nonneg (by decide : (0 : ℤ) ≤ 2)]

theorem convert_run (s c : Bool) (x tmp : List Bool) :
    ∃ y, finishStep^[x.length + 1] (.convert s c x tmp) = .trim s (y.reverse ++ tmp) ∧
      y.length = x.length + 1 ∧
      (num y : ℤ) = (if s then -signed s x - 1 else signed s x) + bit c := by
  induction x generalizing c tmp with
  | nil => exact ⟨[c], rfl, rfl, by cases s <;> cases c <;> decide⟩
  | cons d x ih =>
    let u := xor d s
    let z := digit false u c
    let a := carry false u c
    obtain ⟨y, h, hl, hv⟩ := ih a (z :: tmp)
    refine ⟨z :: y, ?_, by simp [hl], ?_⟩
    · rw [List.length_cons, Function.iterate_succ_apply, List.reverse_cons,
        List.append_assoc, List.singleton_append]
      exact h
    · have hc : bit z + 2 * bit a = bit false + bit u + bit c := digit_carry _ _ _
      rw [signed, num_cons]
      cases s <;> cases d <;> simp [u, bit] at hc hv ⊢ <;> omega

theorem restore_run (s : Bool) (tmp dst : List Bool) :
    finishStep^[tmp.length + 1] (.restore s tmp dst) = .ready s (tmp.reverse ++ dst) := by
  induction tmp generalizing dst with
  | nil => rfl
  | cons d t ih =>
    rw [List.length_cons, Function.iterate_succ_apply]
    simpa only [List.reverse_cons, List.append_assoc, List.singleton_append] using! ih (d :: dst)

theorem snoc_num (x : List Bool) (b : Bool) :
    num (x ++ [b]) = num x + 2^x.length * bit b := by
  induction x with
  | nil => cases b <;> rfl
  | cons d ds ih =>
    rw [List.cons_append, num_cons, ih, num_cons, List.length_cons, pow_succ]
    ring

theorem trim_run (s : Bool) (t : List Bool) :
    ∃ z y, finishStep^[t.length + 1] (.trim s t) = .ready z y ∧
      y.length ≤ t.length ∧ decode z y = decode s t.reverse ∧
      (y = [] ∧ z = false ∨ y.getLast? = some true) := by
  induction t with
  | nil => exact ⟨false, [], rfl, by simp, by cases s <;> decide, Or.inl ⟨rfl,rfl⟩⟩
  | cons d t ih =>
    rw [List.length_cons, Function.iterate_succ_apply]
    cases d with
    | false =>
      obtain ⟨z, y, h, hl, hv, hc⟩ := ih
      exact ⟨z, y, h, by omega, by rw [hv, List.reverse_cons]; simp [decode, snoc_num, bit], hc⟩
    | true =>
      exact ⟨s, t.reverse ++ [true], restore_run s t [true], by simp, by rw [List.reverse_cons],
        Or.inr (by simp)⟩

/-- Sign and canonical LSB word for the dyadic output, with no retained
scratch. The empty output has a positive sign. -/
def finishTicks (width pairs : ℕ) := 2*pairs + 2*(width - 2*pairs) + 4

theorem finish_run (s : Bool) (x marks : List Bool) (n : ℕ) (hm : marks.length = 2*n) :
    ∃ z y, finishStep^[finishTicks x.length n] (.drop s x marks) = .ready z y ∧
      y.length ≤ x.length - 2*n + 1 ∧
      decode z y = (signed s x).fdiv (4^n) ∧
      (y = [] ∧ z = false ∨ y.getLast? = some true) := by
  obtain ⟨u, hu, lu, vu⟩ := floor_run s x marks
  obtain ⟨v, hv, lv, vv⟩ := convert_run s s u []
  obtain ⟨z, y, hy, ly, vy, cy⟩ := trim_run s v.reverse
  rw [List.length_reverse] at ly
  refine ⟨z, y, ?_, by omega, ?_, cy⟩
  · have t : finishTicks x.length n =
        v.reverse.length + 1 + (u.length+1) + (marks.length+1) := by
      rw [List.length_reverse, finishTicks]
      omega
    rw [t, Function.iterate_add_apply, hu, Function.iterate_add_apply, hv, List.append_nil]
    exact hy
  · rw [vy, List.reverse_reverse, Int.fdiv_eq_ediv_of_nonneg _ (by positivity)]
    rw [hm, pow_mul] at vu
    change signed s u = signed s x / (4:ℤ)^n at vu
    rw [← vu, decode]
    cases s <;> simp [bit] at vv ⊢ <;> omega

/-- The ready-to-publish division digit is prepaid when the next input
cell is popped. Shifts reserve two cells for each as-yet uncopied bit.
This potential counts cells, independently of the divider's elapsed time. -/
def reserve (pc : Option Shift.PC) (l r i j u v : ℕ) : ℕ :=
  let base := l + r + i + 2*j + u + v
  match pc with
  | some (.inl _) => base + l + i + 1
  | some (.inr (.inl .boot)) => base + 1
  | some (.inr (.inr (.inl .forward)))
  | some (.inr (.inr (.inl .rewind)))
  | some (.inr (.inr (.inl .publish))) => base + 1
  | _ => base

def space (a : Shift.Cfg) : ℕ :=
  reserve a.l (a.stk .rl).length (a.stk .rr).length (a.stk .il).length
    (a.stk .ir).length (a.stk .ql).length (a.stk .qr).length

open NoPECoefficientDivisionTM2Cursor (A)

def sixPorts (l r i j u v : List Sym) : ∀ k, List (A k)
  | .rl => l
  | .rr => r
  | .il => i
  | .ir => j
  | .ql => u
  | .qr => v

set_option maxHeartbeats 1200000 in
theorem space_step (p : Shift.PC) (a : Reg) (t : ∀ k, List (A k)) :
    space (TM2.stepAux (Shift.code p) a t) ≤ space ⟨some p, a, t⟩ := by
  have h : t = sixPorts (t .rl) (t .rr) (t .il) (t .ir) (t .ql) (t .qr) := by
    funext k
    cases k <;> rfl
  rw [h]
  generalize t .rl = l, t .rr = r, t .il = i, t .ir = j, t .ql = u, t .qr = v
  rcases p with (_ | nz | _) | (( _ | _) | (( _ | _ | _ | _) | ( _ | _ | _ | _)))
  · cases l <;> exact le_rfl
  · cases nz <;> cases i
    all_goals simp [space, reserve, sixPorts, Shift.code, TM2.stepAux,
      NoPECoefficientNumeratorShift.clear, Function.update] <;> omega
  · cases l
    all_goals simp [space, reserve, sixPorts, Shift.code, TM2.stepAux,
      NoPECoefficientNumeratorShift.clear, Function.update] <;> omega
  cases j
  rotate_left 2
  cases u
  rotate_left 2
  cases j
  rotate_left 2
  cases r
  rotate_left 2
  cases l
  rotate_left 3
  cases r
  rotate_left 2
  cases l
  rotate_left 2
  cases v
  rotate_left 2
  cases u
  all_goals
    simp [space, reserve, sixPorts, Shift.code, NoPECoefficientNumeratorShift.lift,
      NoPECoefficientDivisionTM2Prep.code, NoPECoefficientDivisionTM2Prep.lift,
      NoPECoefficientDivisionTM2Signed.code, NoPECoefficientDivisionTM2Signed.liftMag,
      NoPECoefficientDivisionTM2Signed.liftSign, NoPECoefficientDivisionTM2Signed.signPort,
      NoPECoefficientDivisionTM2Signed.toCommon, NoPECoefficientDivisionTM2Signed.toWriteback,
      NoPECoefficientDivisionTM2Cursor.code, NoPECoefficientDivisionTM2Cursor.popInto,
      NoPECoefficientDivisionTM2Cursor.putBack, NoPECoefficientDivisionTM2Cursor.clearGoto,
      NoPECoefficientDivisionTM2Writeback.code, NoPECoefficientDivisionTM2Writeback.popInto,
      NoPECoefficientDivisionTM2Writeback.putBack, NoPECoefficientDivisionTM2Writeback.clearGoto,
      TM2.stepAux, Function.update]
    <;> omega

theorem space_run (a b : Shift.Cfg) (k : ℕ) (h : Shift.runs k a = some b) :
    space b ≤ space a := by
  induction k generalizing a with
  | zero => cases Option.some.inj h; exact le_rfl
  | succ k ih =>
    rcases a with ⟨_ | p, v, t⟩
    · simp [Shift.runs, TM2.step] at h
    · exact (ih _ h).trans (space_step p v t)

/-- A single stack transition per call. No controller receives fuel, a
length, a table index, or a decoded quotient as part of its state. -/
inductive Row where
  | native (a : Shift.Cfg) (s : Bool) (x marks : List Bool)
  | clear (s neg : Bool) (x marks : List Bool) (q l r i j u : List Sym)
  | align (s neg : Bool) (x marks moved : List Bool) (q : List Sym)
  | add (marks : List Bool) (a : Add)

def rowStep : Row → Row
  | .native a s x k =>
    match TM2.step Shift.code a with
    | some b => .native b s x k
    | none => .clear s a.var.a x k (a.stk .qr) (a.stk .rl) (a.stk .rr)
        (a.stk .il) (a.stk .ir) (a.stk .ql)
  | .clear s b x k q (_ :: l) r i j u => .clear s b x k q l r i j u
  | .clear s b x k q [] (_ :: r) i j u => .clear s b x k q [] r i j u
  | .clear s b x k q [] [] (_ :: i) j u => .clear s b x k q [] [] i j u
  | .clear s b x k q [] [] [] (_ :: j) u => .clear s b x k q [] [] [] j u
  | .clear s b x k q [] [] [] [] (_ :: u) => .clear s b x k q [] [] [] [] u
  | .clear s b x k q [] [] [] [] [] => .align s b x k [] q
  | .align s b x (d :: ds) m q => .align s b x ds (d :: m) (.digit false :: q)
  | .align s b x [] m q => .add (false :: false :: m) (.scan s b b x q [])
  | .add m a => .add m (addStep a)

theorem native_run (s : Bool) (x k : List Bool) (a b : Shift.Cfg) (n : ℕ)
    (h : Shift.runs n a = some b) :
    rowStep^[n] (.native a s x k) = .native b s x k := by
  induction n generalizing a with
  | zero => cases Option.some.inj h; rfl
  | succ n ih =>
    rw [Shift.runs] at h
    cases e : TM2.step Shift.code a with
    | none => simp [e] at h
    | some c =>
      rw [Function.iterate_succ_apply, rowStep, e]
      exact ih c (by simpa [e] using h)

theorem clean_run (s b : Bool) (x k : List Bool) (q l r i j u : List Sym) :
    rowStep^[l.length+r.length+i.length+j.length+u.length+1] (.clear s b x k q l r i j u) =
      .align s b x k [] q := by
  induction l with
  | cons d l ih =>
    rw [List.length_cons, Nat.succ_add, Nat.succ_add, Nat.succ_add, Nat.succ_add,
      Nat.succ_add, Function.iterate_succ_apply]
    exact ih
  | nil =>
    simp only [List.length_nil, Nat.zero_add]
    induction r with
    | cons d r ih =>
      rw [List.length_cons, Nat.succ_add, Nat.succ_add, Nat.succ_add, Nat.succ_add,
        Function.iterate_succ_apply]
      exact ih
    | nil =>
      simp only [List.length_nil, Nat.zero_add]
      induction i with
      | cons d i ih =>
        rw [List.length_cons, Nat.succ_add, Nat.succ_add, Nat.succ_add, Function.iterate_succ_apply]
        exact ih
      | nil =>
        simp only [List.length_nil, Nat.zero_add]
        induction j with
        | cons d j ih =>
          rw [List.length_cons, Nat.succ_add, Nat.succ_add, Function.iterate_succ_apply]
          exact ih
        | nil =>
          simp only [List.length_nil, Nat.zero_add]
          induction u with
          | nil => rfl
          | cons d u ih =>
            rw [List.length_cons, Function.iterate_succ_apply]
            exact ih

theorem align_run (s b : Bool) (x k m q : List Bool) :
    rowStep^[k.length + 1] (.align s b x k m (q.map Sym.digit)) =
      .add (false :: false :: (k.reverse ++ m))
        (.scan s b b x ((List.replicate k.length false ++ q).map Sym.digit) []) := by
  induction k generalizing q m with
  | nil => rfl
  | cons d k ih =>
    rw [List.length_cons, Function.iterate_succ_apply, List.reverse_cons, List.append_assoc,
      List.singleton_append, List.replicate_succ', List.append_assoc, List.singleton_append]
    exact ih (d :: m) (false :: q)

theorem add_lift (k : List Bool) (a : Add) (n : ℕ) :
    rowStep^[n] (.add k a) = .add k (addStep^[n] a) := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply addStep]
    exact ih _

def scratch (a : Shift.Cfg) : ℕ :=
  (a.stk .rl).length + (a.stk .rr).length + (a.stk .il).length +
  (a.stk .ir).length + (a.stk .ql).length

def nextMarks (k : List Bool) := false :: false :: k.reverse

theorem next_length (k : List Bool) : (nextMarks k).length = k.length + 2 := by
  simp [nextMarks]

/-- This expression is evaluated on the actual stopped machine, for
accounting only. Empty-stack transitions control all five erasures. -/
def rowTicks (nativeTicks width offset : ℕ) (out : Shift.Cfg) : ℕ :=
  (2 * max width (offset + (out.stk .qr).length) + 3) + (offset + 1) +
    (scratch out + 1) + 1 + nativeTicks

theorem row_join (a out : Shift.Cfg) (n : ℕ) (hn : Shift.runs n a = some out)
    (stop : out.l = none) (q : List Bool) (hq : out.stk .qr = q.map Sym.digit)
    (s : Bool) (x k : List Bool) :
    ∃ z y, rowStep^[rowTicks n x.length k.length out] (.native a s x k) =
        .add (nextMarks k) (.done z y) ∧
      y.length = max x.length (k.length + q.length) + 1 ∧
      signed z y = signed s x + 2^k.length * decode out.var.a q := by
  let padded := List.replicate k.length false ++ q
  obtain ⟨z, y, h, hl, hv⟩ := add_run s out.var.a x padded
  have pl : padded.length = k.length + q.length := by simp [padded]
  refine ⟨z, y, ?_, by rw [hl, pl], ?_⟩
  · have dispatch : rowStep (.native out s x k) = .clear s out.var.a x k
        (q.map Sym.digit) (out.stk .rl) (out.stk .rr) (out.stk .il) (out.stk .ir) (out.stk .ql) := by
      have ht : TM2.step Shift.code out = none := by
        rcases out with ⟨pc, v, w⟩
        change pc = none at stop
        subst pc
        rfl
      rw [rowStep, ht, hq]
    have ht : rowTicks n x.length k.length out =
        addTicks x padded + (k.length+1) + (scratch out+1) + 1 + n := by
      simp [rowTicks, addTicks, pl, hq]
    rw [ht, Function.iterate_add_apply, native_run s x k a out n hn,
      Function.iterate_add_apply, Function.iterate_one, dispatch,
      Function.iterate_add_apply, scratch, clean_run,
      Function.iterate_add_apply, align_run, List.append_nil, add_lift, h]
    rfl
  · have hd : decode out.var.a padded = 2^k.length * decode out.var.a q := by
      unfold padded decode
      rw [NoPECoefficientNumeratorShift.num_pad]
      split <;> push_cast <;> ring
    rw [hv, hd]

open ComputedMomentAccumulator (Records)

def rowTerm {m : ℕ} (R : Records (m+1)) (ell r : ℕ) :=
  executedTerm R.nodeBits ell r R.nodes R.weightNumerators R.weightBits

/-- A port-level obligation on the producer only. The quotient and the
next accumulator are absent. The same stored polynomial is specified for
all positions, including the singleton. -/
def Operands {m : ℕ} (R : Records (m+1)) (ell r : ℕ) (j : Fin (m+1)) (a : Shift.Cfg) : Prop :=
  let table := IntegerProductTable.read (IntegerProductTable.execute R.nodeBits (Array.ofFn R.nodes)).2.1
  let coeff := MomentSyntheticQuotient.quotientCoeff table R.nodeBits (R.nodes j) (m+1) r
  let p := ((m+1 : ℕ) : ℤ) * coeff
  let d := MomentSyntheticQuotient.denominator R.nodes j * (R.weightNumerators j : ℤ)
  ∃ l k y : List Bool,
    a = Shift.atPC .start l k [] y (decide (p < 0)) (decide (d < 0)) ∧
    k.length = ell + R.weightBits j ∧ num l = p.natAbs ∧
    num y.reverse = d.natAbs ∧ (p = 0 → l = [])

/-- A polynomial-time allowance in *actual* live input cells. -/
def portion (b : ℕ) := b+b+3 + (2*b*b + 8*b + 3*b + 9)

def rowCap (b n : ℕ) := 2*(b+3*n) + 3 + (2*n+1) + (b+1) + 1 + portion b

theorem row_run {m : ℕ} (R : Records (m+1)) (ell r : ℕ) (j : Fin (m+1))
    (inj : Function.Injective R.nodes) (pos : 0 < R.weightNumerators j)
    (a : Shift.Cfg) (ha : Operands R ell r j a)
    (s : Bool) (x k : List Bool) (hk : k.length = 2*j.val)
    (b : ℕ) (hspace : space a ≤ b) (hw : x.length ≤ b + 3*j.val) :
    ∃ t z y, rowStep^[t] (.native a s x k) = .add (nextMarks k) (.done z y) ∧
      signed z y = signed s x + 4^j.val * rowTerm R ell r j ∧
      y.length ≤ b + 3*(j.val+1) ∧ t ≤ rowCap b (m+1) := by
  obtain ⟨l, u, d, rfl, hu, hl, hd, hz⟩ := ha
  obtain ⟨out, q, h, stop, hq, val⟩ :=
    Shift.f3_row R.nodeBits ell r R.nodes inj R.weightNumerators R.weightBits j pos l u d hu hl hd hz
  obtain ⟨z, y, run, width, value⟩ := row_join _ out _ h stop q hq s x k
  have bound := (space_run _ _ _ h).trans hspace
  have rest : scratch out + q.length ≤ b := by
    simp only [space, stop, reserve, hq, List.length_map] at bound
    unfold scratch
    omega
  refine ⟨_, z, y, run, ?_, by omega, ?_⟩
  · rw [value, val, hk, pow_mul]
    rfl
  · have hsize : l.length + u.length ≤ b ∧ d.length ≤ b := by
      simp [space, Shift.atPC, reserve, NoPECoefficientNumeratorShift.ports] at hspace
      omega
    have hc : Shift.wholeClock l u d ≤ portion b := by
      apply (Shift.clock_cap l u d).trans
      unfold portion
      gcongr <;> omega
    have qlen : (out.stk .qr).length = q.length := by rw [hq, List.length_map]
    unfold rowTicks rowCap
    omega

/-! The producer owns persistent records and the row-generation PC.
During division its private tapes are idle. The borrowed ports are
returned empty by the row controller. -/
inductive Signal (α : Type) where
  | tick (a : α)
  | enter (a : α) (ports : Shift.Cfg)
  | close (a : α)

inductive Control (α : Type) where
  | call (a : α) (s : Bool) (x marks : List Bool)
  | row (a : α) (w : Row)
  | finish (a : α) (w : Finish)

variable {α : Type}

def step (issue : α → Signal α) : Control α → Control α
  | .call a s x k =>
    match issue a with
    | .tick a' => .call a' s x k
    | .enter a' ports => .row a' (.native ports s x k)
    | .close a' => .finish a' (.drop s x k)
  | .row a (.add k (.done s x)) => .call a s x k
  | .row a w => .row a (rowStep w)
  | .finish a w => .finish a (finishStep w)

/-- The caller dispatches immediately when the postpass is done. Its
duration is derived from the actual run, never an argument of step. -/
theorem return_run (issue : α → Signal α) (a : α) (w : Row) (n : ℕ)
    (k : List Bool) (s : Bool) (x : List Bool)
    (h : rowStep^[n] w = .add k (.done s x)) :
    ∃ t ≤ n+1, (step issue)^[t] (.row a w) = .call a s x k := by
  induction n generalizing w with
  | zero =>
    change w = _ at h
    subst w
    exact ⟨1, le_rfl, rfl⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply] at h
    by_cases endRow : ∃ m z y, w = .add m (.done z y)
    · obtain ⟨m, z, y, rfl⟩ := endRow
      have fixed : rowStep (.add m (.done z y)) = .add m (.done z y) := rfl
      rw [fixed, Function.iterate_fixed fixed] at h
      cases h
      exact ⟨1, by omega, rfl⟩
    · obtain ⟨t, ht, he⟩ := ih _ h
      have hs : step issue (.row a w) = .row a (rowStep w) := by
        cases w with
        | add m st =>
          cases st with
          | done z y => exact (endRow ⟨m, z, y, rfl⟩).elim
          | _ => rfl
        | _ => rfl
      exact ⟨t+1, by omega, by rw [Function.iterate_succ_apply, hs, he]⟩

theorem finish_lift (issue : α → Signal α) (a : α) (w : Finish) (n : ℕ) :
    (step issue)^[n] (.finish a w) = .finish a (finishStep^[n] w) := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply finishStep]
    exact ih _

/-- An event emitted by the *same* producer following exactly t ordinary
ticks. The event itself consumes one more transition. -/
inductive Emits (issue : α → Signal α) : α → ℕ → Signal α → Prop where
  | now {a : α} : Emits issue a 0 (issue a)
  | later {a b : α} {t : ℕ} {e : Signal α} :
      issue a = .tick b → Emits issue b t e → Emits issue a (t+1) e

def eventState (e : Signal α) (s : Bool) (x k : List Bool) : Control α :=
  match e with
  | .tick b => .call b s x k
  | .enter b u => .row b (.native u s x k)
  | .close b => .finish b (.drop s x k)

theorem emit_run {issue : α → Signal α} {a : α} {t : ℕ} {e : Signal α}
    (h : Emits issue a t e) (s : Bool) (x k : List Bool) :
    (step issue)^[t+1] (.call a s x k) = eventState e s x k := by
  induction h with
  | now => rfl
  | later h _ ih =>
    rw [Function.iterate_succ_apply, step, h]
    exact ih

open ComputedMomentAccumulator (computedCoeff coefficientTolerance RecordBounds nodeGap)
open DecodePrecisionSchedule (coefficientBits)

def ellOf (n : ℕ) := coefficientBits n + 3

theorem precision_eq (n : ℕ) :
    MomentCoefficientProgram.precision (coefficientTolerance n) = ellOf n := by
  unfold MomentCoefficientProgram.precision coefficientTolerance ellOf
  have h : (8 : ℚ) / (1 / 2 ^ coefficientBits n) = ((2 ^ (coefficientBits n + 3) : ℕ) : ℚ) := by
    push_cast
    rw [pow_add, div_div_eq_mul_div]
    ring
  rw [h, Nat.ceil_natCast, Nat.clog_pow _ _ (by decide)]

theorem records_valid {p m : ℕ} (hp : 0 < p) {R : Records (m+1)}
    {x ω : Fin (m+1) → ℝ} {ζ τ : ℝ} (B : RecordBounds p R x ω ζ τ) :
    Function.Injective R.nodes ∧ ∀ j, 0 < R.weightNumerators j := by
  constructor
  · intro i j he
    by_cases hm : 0 < m
    · have hg : 0 < nodeGap p (m+1) := by unfold nodeGap; positivity
      have hy := (MomentNodePerturbation.approx_separation x
        (fun k => (MomentSyntheticQuotient.approximateNode R.nodeBits R.nodes k : ℝ))
        _ _ hg B.separation (B.nodeError hm)
        ((B.nodeBudget hm).trans (min_le_left _ _))).2
      apply hy
      simp only [MomentSyntheticQuotient.approximateNode, he]
    · apply Fin.ext
      omega
  · intro j
    apply Nat.pos_of_ne_zero
    intro hz
    have hb := B.weightLower j
    norm_num [MomentSignedRounding.dyadic, hz] at hb

/-- The remaining caller obligations are local and refer only to its
own tapes. The index is a proof variable, not a machine input. -/
structure Source {m : ℕ} (R : Records (m+1)) (r b cost : ℕ)
    (issue : α → Signal α) (I : ℕ → α → Prop) (released : α → Prop) : Prop where
  supply : ∀ (j : Fin (m+1)) (a : α), I j.val a →
    ∃ t a' ports, Emits issue a t (.enter a' ports) ∧
      Operands R (ellOf (m+1)) r j ports ∧ space ports ≤ b ∧
      I (j.val+1) a' ∧ t ≤ cost
  release : ∀ a, I (m+1) a → ∃ t a', Emits issue a t (.close a') ∧ released a' ∧ t ≤ cost

def partialSum {n : ℕ} (f : Fin n → ℤ) (j : ℕ) : ℤ :=
  ∑ i ∈ Finset.range j, if h : i < n then (4 : ℤ)^i * f ⟨i,h⟩ else 0

theorem full_sum {n : ℕ} (f : Fin n → ℤ) :
    partialSum f n = MomentSignedRounding.accumulate f := by
  unfold MomentSignedRounding.accumulate
  rw [Finset.sum_fin_eq_sum_range]
  rfl

def rowAllowance (b n cost : ℕ) := cost + 1 + (rowCap b n + 1)

theorem prefix_run {m r b cost : ℕ} {R : Records (m+1)} {issue : α → Signal α}
    {I : ℕ → α → Prop} {released : α → Prop} (src : Source R r b cost issue I released)
    (inj : Function.Injective R.nodes) (pos : ∀ j, 0 < R.weightNumerators j)
    {a : α} (ha : I 0 a) (j : ℕ) (hj : j ≤ m+1) :
    ∃ t a' s x k, (step issue)^[t] (.call a false [] []) = .call a' s x k ∧
      I j a' ∧ k.length = 2*j ∧ x.length ≤ b + 3*j ∧
      signed s x = partialSum (rowTerm R (ellOf (m+1)) r) j ∧
      t ≤ j * rowAllowance b (m+1) cost := by
  induction j with
  | zero =>
    exact ⟨0, a, false, [], [], rfl, ha, rfl, Nat.zero_le _, by simp [signed, bit, partialSum],
      Nat.zero_le _⟩
  | succ j ih =>
    obtain ⟨t, u, s, x, k, run, hu, hk, hw, hv, ht⟩ := ih (by omega)
    let i : Fin (m+1) := ⟨j, hj⟩
    obtain ⟨d, v, ports, hd, hop, hs, hi, bd⟩ := src.supply i u hu
    obtain ⟨e, z, y, he, hy, wy, be⟩ :=
      row_run R _ r i inj (pos i) ports hop s x k hk b hs hw
    obtain ⟨c, hc, exit⟩ := return_run issue v _ _ _ _ _ he
    refine ⟨c + (d+1) + t, v, z, y, nextMarks k, ?_, hi, ?_, wy, ?_, ?_⟩
    · rw [Function.iterate_add_apply, run, Function.iterate_add_apply, emit_run hd]
      exact exit
    · rw [next_length, hk]; omega
    · rw [hy, hv, partialSum, partialSum, Finset.sum_range_succ, dif_pos (show j < m+1 from hj)]
    · rw [Nat.succ_mul]
      unfold rowAllowance at *
      omega

def allowance (b n cost : ℕ) :=
  n * rowAllowance b n cost + (cost+1) + (2*n + 2*(b+n) + 4)

/-- Canonical sign/magnitude stream. The last two arguments are the
actual cells left by the machine. -/
def readWord (ell : ℕ) (neg : Bool) (q : List Bool) : ℚ :=
  (decode neg q : ℚ) / 2^ell

theorem suffix_run {m r b cost : ℕ} {R : Records (m+1)} {issue : α → Signal α}
    {I : ℕ → α → Prop} {released : α → Prop} (src : Source R r b cost issue I released)
    (inj : Function.Injective R.nodes) (pos : ∀ j, 0 < R.weightNumerators j)
    {a : α} (ha : I 0 a) :
    ∃ t a' z y, (step issue)^[t] (.call a false [] []) = .finish a' (.ready z y) ∧
      released a' ∧ (y = [] ∧ z = false ∨ y.getLast? = some true) ∧
      y.length ≤ b + (m+1) + 1 ∧ t ≤ allowance b (m+1) cost ∧
      readWord (ellOf (m+1)) z y = computedCoeff R r := by
  obtain ⟨t, u, s, x, k, run, hu, hk, hw, hv, ht⟩ :=
    prefix_run src inj pos ha (m+1) le_rfl
  obtain ⟨d, v, hd, hr, bd⟩ := src.release u hu
  obtain ⟨z, y, he, hy, val, hc⟩ := finish_run s x k (m+1) hk
  refine ⟨finishTicks x.length (m+1) + (d+1) + t, v, z, y, ?_, hr, hc, by omega, ?_, ?_⟩
  · rw [Function.iterate_add_apply, run, Function.iterate_add_apply, emit_run hd,
      eventState, finish_lift, he]
  · unfold allowance finishTicks
    omega
  · rw [readWord, val, hv, full_sum, computedCoeff, MomentCoefficientProgram.run, precision_eq]
    rfl

/-- Specialization to the actual generated records. The D.3/table/operand
source is not implemented by this theorem. No coefficient is an input. -/
theorem coefficient_ready {p m b cost : ℕ} (L : BosRead.Layout p)
    {eps K : ℚ} (heps : 0 < eps) (hK : BosBounds.GainBudget eps K) (r : Fin (m+1))
    {issue : α → Signal α} {I : ℕ → α → Prop} {released : α → Prop}
    (src : Source (GeneratedLoaderMomentRecords.records p eps K m) r.val b cost issue I released)
    {a : α} (ha : I 0 a) :
    ∃ t a' z y, (step issue)^[t] (.call a false [] []) = .finish a' (.ready z y) ∧
      released a' ∧ (y = [] ∧ z = false ∨ y.getLast? = some true) ∧
      y.length ≤ b + (m+1) + 1 ∧ t ≤ allowance b (m+1) cost ∧
      readWord (ellOf (m+1)) z y =
        computedCoeff (GeneratedLoaderMomentRecords.records p eps K m) r.val ∧
      |(readWord (ellOf (m+1)) z y : ℝ) - MomentReconstruction.codeCoeff
        (ExponentialMomentNodes.momentNodes p eps K (m+1))
        (ReferenceMomentWeights.momentWeights p eps K (m+1)) r.val| <
          DecodePrecisionSchedule.precision (coefficientBits (m+1)) ∧
      |(readWord (ellOf (m+1)) z y : ℝ)| ≤
        (DecodePrecisionSchedule.coefficientBound p (m+1) : ℝ) + 1 := by
  have hp : 0 < p := by have := L.room; omega
  have B := SourcedReferenceLoader.recordBounds L heps hK
    (GeneratedLoaderMomentRecords.generatedEvaluationBounds (n := m) L heps hK)
  obtain ⟨inj, pos⟩ := records_valid hp B
  obtain ⟨t, a', z, y, h, hr, hc, hy, ht, he⟩ := suffix_run src inj pos ha
  refine ⟨t, a', z, y, h, hr, hc, hy, ht, he, ?_⟩
  rw [he]
  exact ComputedMomentAccumulator.computedCoeff_spec hp B r.val r.isLt

/-! Adapting to the existing F.5 caller. The zero-extended word is
written from the returned quotient and a unary scale tape. Neither
coefficientInteger nor magnitudeBits occurs in a machine instruction. -/
open F1ReturnToNextRequest (magnitudeBits coefficientInteger coefficientInteger_spec)
open DecodePrecisionSchedule (accumulatorBits)

inductive Pad where
  | write (marks src tmp : List Bool)
  | rewind (tmp dst : List Bool)
  | ready (dst : List Bool)

def padStep : Pad → Pad
  | .write (_ :: m) x tmp => .write m x.tail (top false x :: tmp)
  | .write [] (_ :: x) tmp => .write [] x tmp
  | .write [] [] tmp => .rewind tmp []
  | .rewind (d :: t) y => .rewind t (d :: y)
  | .rewind [] y => .ready y
  | .ready y => .ready y

theorem pad_rewind (tmp dst : List Bool) :
    padStep^[tmp.length + 1] (.rewind tmp dst) = .ready (tmp.reverse ++ dst) := by
  induction tmp generalizing dst with
  | nil => rfl
  | cons d t ih =>
    rw [List.length_cons, Function.iterate_succ_apply]
    simpa only [List.reverse_cons, List.append_assoc, List.singleton_append] using! ih (d :: dst)

theorem pad_clear (x tmp : List Bool) :
    padStep^[x.length + 1] (.write [] x tmp) = .rewind tmp [] := by
  induction x with
  | nil => rfl
  | cons d t ih =>
    rw [List.length_cons, Function.iterate_succ_apply]
    exact ih

theorem low_digit (x : List Bool) :
    top false x = (num x % 2 == 1) ∧ num x.tail = num x / 2 := by
  cases x with
  | nil => decide
  | cons d t =>
    cases d <;> simp [top, bit]
    omega

theorem pad_write (m x tmp : List Bool) :
    padStep^[m.length] (.write m x tmp) =
      .write [] (x.drop m.length) ((magnitudeBits m.length (num x)).reverse ++ tmp) := by
  induction m generalizing x tmp with
  | nil => simp [magnitudeBits]
  | cons d t ih =>
    rw [List.length_cons, Function.iterate_succ_apply, padStep, ih, magnitudeBits,
      List.reverse_cons, List.append_assoc, List.singleton_append, (low_digit x).1, (low_digit x).2]
    cases x <;> simp

def padTicks (n w : ℕ) := (n+1) + ((w-n)+1) + n

theorem pad_run (m x : List Bool) :
    padStep^[padTicks m.length x.length] (.write m x []) =
      .ready (magnitudeBits m.length (num x)) := by
  have len (n z : ℕ) : (magnitudeBits n z).length = n := by
    induction n generalizing z with
    | zero => rfl
    | succ n ih => simp [magnitudeBits, ih]
  have t : padTicks m.length x.length =
      ((magnitudeBits m.length (num x)).reverse.length+1) + ((x.drop m.length).length+1) +
        m.length := by rw [List.length_reverse, len, List.length_drop]; rfl
  rw [t, Function.iterate_add_apply, pad_write, List.append_nil, Function.iterate_add_apply,
    pad_clear, pad_rewind, List.reverse_reverse, List.append_nil]

theorem sign_read (z : Bool) (y : List Bool)
    (hc : y = [] ∧ z = false ∨ y.getLast? = some true) :
    z = decide (decode z y < 0) ∧ num y = (decode z y).natAbs := by
  have hm : z = true → 0 < num y := by
    intro hz
    rcases hc with ⟨_, e⟩ | e
    · exact (by simp [hz] at e)
    · obtain ⟨w, rfl⟩ := List.getLast?_eq_some_iff.mp e
      rw [snoc_num]
      have h : 0 < 2^w.length := Nat.two_pow_pos _
      simp only [bit, mul_one]
      omega
  cases z with
  | false => simp [decode]
  | true => simp [decode, hm rfl]

/-- The physical padding loop reads the cells from the specific
coefficient run. The resulting word and sign match the two inputs
of RuntimeF5.Row. Installation in slots 4 and 8 remains with the caller. -/
theorem to_horner {m : ℕ} (R : Records (m+1)) (r p : ℕ)
    (neg : Bool) (y mks : List Bool)
    (hc : y = [] ∧ neg = false ∨ y.getLast? = some true)
    (he : readWord (ellOf (m+1)) neg y = computedCoeff R r)
    (hm : mks.length = ellOf (m+1) + accumulatorBits p (m+1)) :
    let w := MomentCoefficientProgram.precision (coefficientTolerance (m+1)) +
      accumulatorBits p (m+1)
    let z := coefficientInteger R r
    neg = decide (z < 0) ∧
      padStep^[padTicks mks.length y.length] (.write mks y []) =
        .ready (magnitudeBits w z.natAbs) := by
  have hv : decode neg y = coefficientInteger R r := by
    rw [readWord, coefficientInteger_spec, precision_eq] at he
    exact_mod_cast (div_left_inj' (by positivity : (2:ℚ)^ellOf (m+1) ≠ 0)).mp he
  have h := sign_read neg y hc
  rw [hv] at h
  dsimp only
  exact ⟨h.1, by rw [pad_run, h.2, hm, precision_eq]⟩

/-! Connecting both unsigned product machines to the live divider.
Their positive factors are n and the weight numerator, so the two
original signs pass directly through the adapter. A zero synthetic
quotient is represented by an empty multiplier. -/
namespace Mul
export NoPECoefficientMultiplyOuter (State run table outer stopped finishWord clock multiply)
end Mul

structure Factors where
  numerator : Mul.State
  denominator : Mul.State
  marks : List Sym
  sq : Bool
  sd : Bool

inductive Request (α : Type) where
  | tick (a : α)
  | pair (a : α) (f : Factors)
  | close (a : α)

/-- No accumulator, quotient, table of products or host-generated answer
is passed to the source. The staged operands are consumed destructively. -/
inductive Link (α : Type) where
  | pull (a : α)
  | left (a : α) (sn sd : Bool) (k : List Sym) (u v : Mul.State)
  | right (a : α) (sn sd : Bool) (k : List Sym) (p x : List Bool) (v : Mul.State)
  | wipe (a : α) (sn sd : Bool) (k : List Sym) (p x d y : List Bool)
  | divisor (a : α) (sn sd : Bool) (k : List Sym) (p d : List Bool) (den : List Sym)
  | flip (a : α) (sn sd : Bool) (k : List Sym) (p : List Bool) (tmp den : List Sym)
  | restore (a : α) (sn sd : Bool) (k tmp l den : List Sym)

def link (fetch : α → Request α) : Link α → Signal (Link α)
  | .pull a =>
    match fetch a with
    | .tick b => .tick (.pull b)
    | .close b => .close (.pull b)
    | .pair b f => .tick (.left b f.sq f.sd f.marks f.numerator f.denominator)
  | .left a sn sd k u v =>
    match TM2.step Mul.table u with
    | some t => .tick (.left a sn sd k t v)
    | none => .tick (.right a sn sd k (u.stk .x) (u.stk .y) v)
  | .right a sn sd k p x v =>
    match TM2.step Mul.table v with
    | some t => .tick (.right a sn sd k p x t)
    | none => .tick (.wipe a sn sd k p x (v.stk .x) (v.stk .y))
  | .wipe a sn sd k p (_ :: x) d y => .tick (.wipe a sn sd k p x d y)
  | .wipe a sn sd k p [] d (_ :: y) => .tick (.wipe a sn sd k p [] d y)
  | .wipe a sn sd k p [] d [] => .tick (.divisor a sn sd k p d [])
  | .divisor a sn sd k p (h :: t) den => .tick (.divisor a sn sd k p t (.digit h :: den))
  | .divisor a sn sd k p [] den => .tick (.flip a sn sd k p [] den)
  | .flip a sn sd k (h :: t) tmp den => .tick (.flip a sn sd k t (.digit h :: tmp) den)
  | .flip a sn sd k [] tmp den => .tick (.restore a sn sd k tmp [] den)
  | .restore a sn sd k (h :: t) l den => .tick (.restore a sn sd k t (h :: l) den)
  | .restore a sn sd k [] l den => .enter (.pull a)
      ⟨some (.inl .start), ⟨false,false,sn,sd,none⟩, sixPorts l [] k [] den []⟩

section LinkProof
variable {fetch : α → Request α} {e : Signal (Link α)} {t : ℕ}
variable (a : α) (sn sd : Bool) (k : List Sym)

theorem left_emit (u v z : Mul.State) (c : ℕ) (run : Mul.run c u = some z)
    (h : Emits (link fetch) (.left a sn sd k z v) t e) :
    Emits (link fetch) (.left a sn sd k u v) (t+c) e := by
  induction c generalizing u with
  | zero => cases Option.some.inj run; exact h
  | succ c ih =>
    rw [Mul.run] at run
    cases he : TM2.step Mul.table u with
    | none => simp [he] at run
    | some u' => exact .later (by rw [link, he]) (ih u' (by simpa [he] using run))

theorem right_emit (p x : List Bool) (v z : Mul.State) (c : ℕ) (run : Mul.run c v = some z)
    (h : Emits (link fetch) (.right a sn sd k p x z) t e) :
    Emits (link fetch) (.right a sn sd k p x v) (t+c) e := by
  induction c generalizing v with
  | zero => cases Option.some.inj run; exact h
  | succ c ih =>
    rw [Mul.run] at run
    cases he : TM2.step Mul.table v with
    | none => simp [he] at run
    | some v' => exact .later (by rw [link, he]) (ih v' (by simpa [he] using run))

theorem restore_emit (tmp l den : List Sym) :
    Emits (link fetch) (.restore a sn sd k tmp l den) tmp.length
      (.enter (.pull a)
       ⟨some (.inl .start), ⟨false,false,sn,sd,none⟩, sixPorts (tmp.reverse ++ l) [] k [] den []⟩) := by
  induction tmp generalizing l with
  | nil => exact .now
  | cons h t ih =>
    rw [List.length_cons, List.reverse_cons, List.append_assoc, List.singleton_append]
    exact .later rfl (ih (h::l))

theorem flip_emit (p : List Bool) (tmp den : List Sym)
    (h : Emits (link fetch) (.restore a sn sd k ((p.map Sym.digit).reverse ++ tmp) [] den) t e) :
    Emits (link fetch) (.flip a sn sd k p tmp den) (t+1+p.length) e := by
  induction p generalizing tmp with
  | nil => exact .later rfl h
  | cons d p ih =>
    rw [List.map_cons, List.reverse_cons, List.append_assoc, List.singleton_append] at h
    exact .later rfl (ih _ h)

theorem divisor_emit (p d : List Bool) (den : List Sym)
    (h : Emits (link fetch) (.flip a sn sd k p [] ((d.map Sym.digit).reverse ++ den)) t e) :
    Emits (link fetch) (.divisor a sn sd k p d den) (t+1+d.length) e := by
  induction d generalizing den with
  | nil => exact .later rfl h
  | cons b d ih =>
    rw [List.map_cons, List.reverse_cons, List.append_assoc, List.singleton_append] at h
    exact .later rfl (ih _ h)

theorem wipe_emit (p x d y : List Bool)
    (h : Emits (link fetch) (.divisor a sn sd k p d []) t e) :
    Emits (link fetch) (.wipe a sn sd k p x d y) (t+1+y.length+x.length) e := by
  induction x with
  | cons b x ih => exact .later rfl ih
  | nil =>
    induction y with
    | nil => exact .later rfl h
    | cons b y ih => exact .later rfl ih

def transfer (x y p d : List Bool) :=
  p.length+1+p.length+1+d.length+1+y.length+x.length

theorem transfer_emit (x y p d : List Bool) (marks : List Bool) :
    Emits (link fetch) (.wipe a sn sd (marks.map Sym.digit) p x d y) (transfer x y p d)
      (.enter (.pull a) (Shift.atPC .start p marks [] d.reverse sn sd)) := by
  apply wipe_emit
  apply divisor_emit
  apply flip_emit
  have h := restore_emit (fetch := fetch) a sn sd (marks.map Sym.digit)
    (p.map Sym.digit).reverse [] (d.map Sym.digit).reverse
  simp only [List.length_reverse, List.length_map, List.reverse_reverse, List.append_nil] at h
  simp only [List.append_nil] at *
  have eq : sixPorts (p.map Sym.digit) [] (marks.map Sym.digit) [] (d.map Sym.digit).reverse [] =
      NoPECoefficientNumeratorShift.ports p marks [] d.reverse := by
    rw [← List.map_reverse]
    funext i
    cases i <;> rfl
  rw [eq] at h
  exact h

end LinkProof

/-- F.2 supplies a single shared table. Its synthetic-division and
difference-product programs must produce the two signed factors, not
an already multiplied numerator, denominator or rounded answer. -/
def FactorsAt {m : ℕ} (R : Records (m+1)) (r w : ℕ) (j : Fin (m+1)) (f : Factors) : Prop :=
  let table := IntegerProductTable.read (IntegerProductTable.execute R.nodeBits (Array.ofFn R.nodes)).2.1
  let q := MomentSyntheticQuotient.quotientCoeff table R.nodeBits (R.nodes j) (m+1) r
  let d := MomentSyntheticQuotient.denominator R.nodes j
  ∃ a x b y k : List Bool,
    f = ⟨Mul.outer false false [] x a, Mul.outer false false [] y b,
      k.map Sym.digit, decide (q < 0), decide (d < 0)⟩ ∧
    num a.reverse = q.natAbs ∧ num x = m+1 ∧ num b.reverse = d.natAbs ∧
    num y = R.weightNumerators j ∧ (q = 0 → a = []) ∧
    k.length = ellOf (m+1) + R.weightBits j ∧
    a.length ≤ w ∧ x.length ≤ w ∧ b.length ≤ w ∧ y.length ≤ w ∧ k.length ≤ w

def bridgeCap (w : ℕ) := 2*(w*(3*(w+2*w)+8)+1) + 11*w + 6
def dividerSpan (w : ℕ) := 11*w + 1

theorem pair_emit {fetch : α → Request α} {u v : α} {f : Factors}
    {m r w : ℕ} {R : Records (m+1)} {j : Fin (m+1)}
    (hp : fetch u = .pair v f) (h : FactorsAt R r w j f)
    (pos : 0 < R.weightNumerators j) :
    ∃ t a, Emits (link fetch) (.pull u) t (.enter (.pull v) a) ∧
      Operands R (ellOf (m+1)) r j a ∧ space a ≤ dividerSpan w ∧ t ≤ bridgeCap w := by
  let table := IntegerProductTable.read (IntegerProductTable.execute R.nodeBits (Array.ofFn R.nodes)).2.1
  let q := MomentSyntheticQuotient.quotientCoeff table R.nodeBits (R.nodes j) (m+1) r
  let d := MomentSyntheticQuotient.denominator R.nodes j
  obtain ⟨a, x, b, y, k, rfl, ha, hx, hb, hy, hz, hk, wa, wx, wb, wy, wk⟩ := h
  let sn := decide (q < 0)
  let sd := decide (d < 0)
  let p := Mul.finishWord x a []
  let z := Mul.finishWord y b []
  obtain ⟨ra, _, va, la, ca⟩ := Mul.multiply a x
  obtain ⟨rb, _, vb, lb, cb⟩ := Mul.multiply b y
  have t := transfer_emit (fetch := fetch) v sn sd x y p z k
  have rgt := right_emit v sn sd (k.map Sym.digit) p x _ _ _ rb
    (Emits.later (by rfl) t)
  have lft := left_emit v sn sd (k.map Sym.digit) _ (Mul.outer false false [] y b) _ _ ra
    (Emits.later (by rfl) rgt)
  have linkEq : link fetch (.pull u) = .tick (.left v sn sd (k.map Sym.digit)
      (Mul.outer false false [] x a) (Mul.outer false false [] y b)) := by rw [link, hp]
  refine ⟨_, _, .later linkEq lft, ?_, ?_, ?_⟩
  · refine ⟨p, k, z.reverse, ?_, hk, ?_, ?_, ?_⟩
    · have eq1 : (((m+1 : ℕ) : ℤ) * q < 0) ↔ q < 0 := by
        constructor
        · intro e
          by_contra! hq
          exact (not_lt_of_ge (mul_nonneg (by positivity) hq)) e
        · exact mul_neg_of_pos_of_neg (by positivity)
      have eq2 : d * (R.weightNumerators j : ℤ) < 0 ↔ d < 0 :=
        by
          constructor
          · intro e
            by_contra! hd
            exact (not_lt_of_ge (mul_nonneg hd (by positivity))) e
          · exact fun hd => mul_neg_of_neg_of_pos hd (by exact_mod_cast pos)
      simp only [sn, sd, q, table, d] at eq1 eq2 ⊢
      simp only [eq1, eq2]
    · rw [Int.natAbs_mul, Int.natAbs_natCast, va, ha, hx, Nat.mul_comm]
    · rw [List.reverse_reverse, Int.natAbs_mul, Int.natAbs_natCast, vb, hb, hy]
    · intro e
      have hq : q = 0 := (mul_eq_zero.mp e).resolve_left (by positivity)
      simp [p, hz hq, Mul.finishWord]
  · simp [space, reserve, Shift.atPC, NoPECoefficientNumeratorShift.ports, dividerSpan]
    change p.length ≤ _ at la
    change z.length ≤ _ at lb
    omega
  · have ma : Mul.clock x a [] ≤ w*(3*(w+2*w)+8)+1 := ca.trans (by gcongr)
    have mb : Mul.clock y b [] ≤ w*(3*(w+2*w)+8)+1 := cb.trans (by gcongr)
    change p.length ≤ _ at la
    change z.length ≤ _ at lb
    unfold bridgeCap transfer
    omega

/-- The frontier at which D.3, F.2 and the table scans still have to
be connected. During row preparation the producer may take ordinary
transitions on its private tapes. It must exhibit the actual factors
at the next pair of multiplier ports. -/
inductive Walk (fetch : α → Request α) : α → ℕ → α → Prop where
  | refl {u : α} : Walk fetch u 0 u
  | next {u v z : α} {t : ℕ} : fetch u = .tick v → Walk fetch v t z → Walk fetch u (t+1) z

theorem walk_emit {fetch : α → Request α} {u v : α} {t d : ℕ} {e : Signal (Link α)}
    (h : Walk fetch u t v) (he : Emits (link fetch) (.pull v) d e) :
    Emits (link fetch) (.pull u) (d+t) e := by
  induction h with
  | refl => exact he
  | next eq _ ih => exact .later (by rw [link, eq]) (ih he)

structure FactorSource {m : ℕ} (R : Records (m+1)) (r w prep : ℕ)
    (fetch : α → Request α) (I : ℕ → α → Prop) (released : α → Prop) : Prop where
  pair : ∀ (j : Fin (m+1)) (u : α), I j.val u →
    ∃ t v v' f, Walk fetch u t v ∧ t ≤ prep ∧ fetch v = .pair v' f ∧
      FactorsAt R r w j f ∧ I (j.val+1) v'
  close : ∀ u, I (m+1) u →
    ∃ t v v', Walk fetch u t v ∧ t ≤ prep ∧ fetch v = .close v' ∧ released v'

def atPull (P : α → Prop) : Link α → Prop
  | .pull a => P a
  | _ => False

theorem linked {m r w prep : ℕ} {R : Records (m+1)} {fetch : α → Request α}
    {I : ℕ → α → Prop} {released : α → Prop} (h : FactorSource R r w prep fetch I released)
    (pos : ∀ j, 0 < R.weightNumerators j) :
    Source R r (dividerSpan w) (bridgeCap w + prep) (link fetch)
      (fun i => atPull (I i)) (atPull released) := by
  constructor
  · intro j u hu
    cases u with
    | pull a =>
      obtain ⟨d, v, v', f, hw, hd, hv, hf, hi⟩ := h.pair j a hu
      obtain ⟨t, c, he, h1, h2, h3⟩ := pair_emit hv hf (pos j)
      exact ⟨t+d, .pull v', c, walk_emit hw he, h1, h2, hi, Nat.add_le_add h3 hd⟩
    | _ => contradiction
  · intro u hu
    cases u with
    | pull a =>
      obtain ⟨d, v, v', hw, hd, hv, hr⟩ := h.close a hu
      have e : link fetch (.pull v) = .close (.pull v') := by rw [link, hv]
      have he : Emits (link fetch) (.pull v) 0 (.close (.pull v')) := e ▸
        (Emits.now (issue := link fetch) (a := .pull v))
      exact ⟨0+d, .pull v', walk_emit hw he, hr, by omega⟩
    | _ => contradiction

/-! G.4.1, G.4.2 and the two fields of G.5. The upstream front end
still has to exhibit these finite walks from its actual setup state.
The program step does not have access to the lists of durations. -/

open ReferenceLoaderCost (elapsed tableWrites MomentTiming)
open ParameterEvaluationPrecision (nodeBits weightBits)
open MomentCoefficientMacroCost (runCounted)

inductive Blocks (fetch : α → Request α) (unit : ℕ) : α → List ℕ → α → Prop where
  | nil {u} : Blocks fetch unit u [] u
  | cons {u v z t ts} : Walk fetch u t v → t ≤ unit → Blocks fetch unit v ts z →
      Blocks fetch unit u (t :: ts) z

theorem walk_run {fetch : α → Request α} {u v : α} {t : ℕ} (h : Walk fetch u t v) :
    (step (link fetch))^[t] (.call (.pull u) false [] []) = .call (.pull v) false [] [] := by
  induction h with
  | refl => rfl
  | next eq _ ih =>
    rw [Function.iterate_succ_apply, step, link, eq]
    exact ih

theorem blocks_run {fetch : α → Request α} {u v : α} {ts : List ℕ} {unit : ℕ}
    (h : Blocks fetch unit u ts v) :
    (step (link fetch))^[ts.sum] (.call (.pull u) false [] []) = .call (.pull v) false [] [] ∧
      ts.sum ≤ ts.length * unit := by
  induction h with
  | nil => simp
  | @cons u v z t ts hw ht _ ih =>
    rw [List.sum_cons, Nat.add_comm, Function.iterate_add_apply, walk_run hw, List.length_cons,
      Nat.succ_mul]
    exact ⟨ih.1, Nat.add_le_add ih.2 ht⟩

def visits (p n : ℕ) := n * (max (nodeBits p n) (weightBits p n) + 1)

def updates {n : ℕ} (R : Records n) :=
  (IntegerProductTable.execute R.nodeBits (Array.ofFn R.nodes)).2.2

def work {n : ℕ} (R : Records n) (write : ℕ → ℕ) :=
  (List.range (updates R)).map write

theorem elapsed_eq {n : ℕ} (R : Records n) (write : ℕ → ℕ) :
    elapsed (tableWrites R.nodeBits (Array.ofFn R.nodes) write) = (work R write).sum := by
  simp only [elapsed, tableWrites, List.map_map, work, updates]
  rfl

/-- Separated D.3 cost. Use scan = G5SharpLoadTime.scan P n.
Only physical walks of the particular evaluator can discharge this. -/
theorem evaluations_time {fetch : α → Request α} {p n scan : ℕ} {u v : α} {ts : List ℕ}
    (h : Blocks fetch scan u ts v) (hn : ts.length ≤ visits p n) :
    ts.sum ≤ n * (max (nodeBits p n) (weightBits p n) + 1) * scan :=
  (blocks_run h).2.trans (Nat.mul_le_mul_right _ hn)

def finishCap (n w : ℕ) := 2*n + 2*(dividerSpan w + n) + 4

def outputCap (n w scale : ℕ) := scale + 1 + (dividerSpan w + n + 1 + 1) + scale

/-- Unit costs are for primitive invocations, never a bound on an entire
coefficient. The width w includes marks and any operand padding. -/
structure Rates (n w scale prep unit : ℕ) : Prop where
  products : bridgeCap w + 1 ≤ unit
  divideAdd : rowCap (dividerSpan w) n + 1 ≤ unit
  floor : finishCap n w ≤ unit
  publish : outputCap n w scale ≤ unit
  rowPreparation : prep ≤ (n+1)*unit

theorem component_cost {n w scale prep unit : ℕ} (B : Rates n w scale prep unit) :
    allowance (dividerSpan w) n (bridgeCap w + prep) + outputCap n w scale ≤
      (n*n+4*n+4)*unit := by
  have r : rowAllowance (dividerSpan w) n (bridgeCap w+prep) ≤ (n+3)*unit := by
    rw [Nat.add_mul]
    obtain ⟨p, d, _, _, e⟩ := B
    rw [Nat.add_mul, one_mul] at e
    unfold rowAllowance
    omega
  have u := Nat.mul_le_mul_left n r
  have p := B.products
  have e := B.rowPreparation
  have f := B.floor
  have o := B.publish
  change n * rowAllowance _ _ _ + (bridgeCap w + prep + 1) + finishCap n w +
    outputCap n w scale ≤ _
  rw [show n*n+4*n+4 = n*(n+3)+(n+1)+3 by ring, Nat.add_mul, Nat.add_mul, Nat.mul_assoc]
  omega

/-- With unit = scan P n * logN n the right side is definitionally the
one of RoundClocks.coefficient. The third summand includes writing all
F.5 padding bits. Only the actual execution bound proved below is used
for this summand. -/
theorem coefficient_time {m w scale prep unit : ℕ} (R : Records (m+1)) (r : Fin (m+1))
    {fetch : α → Request α} {u v : α} {write : ℕ → ℕ} {init t : ℕ}
    (B : Rates (m+1) w scale prep unit) (hi : init ≤ unit)
    (hw : Blocks fetch unit u (work R write) v)
    (ht : t ≤ allowance (dividerSpan w) (m+1) (bridgeCap w + prep) + outputCap (m+1) w scale) :
    init + elapsed (tableWrites R.nodeBits (Array.ofFn R.nodes) write) + t ≤
      (runCounted R.nodeBits (ellOf (m+1)) r.val R.nodes R.weightNumerators R.weightBits).2.macros *
        unit := by
  have hwlen : (work R write).length = ∑ j ∈ Finset.range (m+1), (j+2) := by
    simp only [work, updates, List.length_map, List.length_range, IntegerProductTable.writeCount_spec,
      Array.size_ofFn]
  have h' := (blocks_run hw).2
  rw [hwlen] at h'
  rw [elapsed_eq]
  apply (Nat.add_le_add (Nat.add_le_add hi h') (ht.trans (component_cost B))).trans
  conv_lhs => lhs; lhs; rw [← one_mul unit]
  rw [← Nat.add_mul, ← Nat.add_mul]
  apply Nat.mul_le_mul_right
  rw [(MomentCoefficientMacroCost.runCounted_macros_le _ _ _ _ _ _).1]
  omega

def slots (p n : ℕ) := ellOf n + accumulatorBits p n

/-- Quantities observable at the two successive digital return states.
The controller has already released all temporary arithmetic stacks.
The prefix states are the producer's actual configurations. -/
def Delivered (fetch : α → Request α) (u v : α) (mks : List Bool)
    (t tpad : ℕ) (s : Bool) (raw word : List Bool) : Prop :=
  (step (link fetch))^[t] (.call (.pull u) false [] []) = .finish (.pull v) (.ready s raw) ∧
    padStep^[tpad] (.write mks raw []) = .ready word

/-- Conditional integration point. Walk, Blocks and FactorSource must
come from the D.3/F.2/synthetic producer on the same tapes. Its controlled
calls may not be replaced by the correctness theorem for the host evaluator.
Both costs use the same witness as the receiving F.5 word. -/
theorem timed_return {p m w prep scan log : ℕ} (L : BosRead.Layout p)
    {eps K : ℚ} (heps : 0 < eps) (hK : BosBounds.GainBudget eps K) (r : Fin (m+1))
    {fetch : α → Request α} {I : ℕ → α → Prop} {released : α → Prop}
    {u v v' a : α} {ts : List ℕ} {init : ℕ} {write : ℕ → ℕ}
    (ev : Blocks fetch scan u ts v) (lengths : ts.length ≤ visits p (m+1))
    (start : Walk fetch v init v') (hi : init ≤ scan * log)
    (writes : Blocks fetch (scan * log) v'
      (work (GeneratedLoaderMomentRecords.records p eps K m) write) a)
    (src : FactorSource (GeneratedLoaderMomentRecords.records p eps K m) r.val w prep fetch I released)
    (ha : I 0 a) (scale : List Bool) (hscale : scale.length = slots p (m+1))
    (rates : Rates (m+1) w scale.length prep (scan*log)) :
    let R := GeneratedLoaderMomentRecords.records p eps K m
    let cost := elapsed (tableWrites R.nodeBits (Array.ofFn R.nodes) write)
    let z := coefficientInteger R r.val
    ∃ t tpad tail s raw word,
      Delivered fetch u tail scale (t + cost + init + ts.sum) tpad s raw word ∧
      released tail ∧ s = decide (z < 0) ∧ word = magnitudeBits (slots p (m+1)) z.natAbs ∧
      readWord (ellOf (m+1)) s raw = computedCoeff R r.val ∧
      |(readWord (ellOf (m+1)) s raw : ℝ) - MomentReconstruction.codeCoeff
        (ExponentialMomentNodes.momentNodes p eps K (m+1))
        (ReferenceMomentWeights.momentWeights p eps K (m+1)) r.val| <
          DecodePrecisionSchedule.precision (coefficientBits (m+1)) ∧
      ts.sum ≤ visits p (m+1) * scan ∧
      init + cost + (t + tpad) ≤
        (runCounted R.nodeBits (ellOf (m+1)) r.val R.nodes R.weightNumerators R.weightBits).2.macros *
        (scan * log) := by
  intro R cost z
  have hp : 0 < p := by have := L.room; omega
  have B := SourcedReferenceLoader.recordBounds L heps hK
    (GeneratedLoaderMomentRecords.generatedEvaluationBounds (n := m) L heps hK)
  have h := linked src (records_valid hp B).2
  obtain ⟨t, endState, s, raw, run, hr, hc, hy, ht, he, herr, _⟩ :=
    coefficient_ready L heps hK r h (a := .pull a) ha
  have hout := to_horner R r.val p s raw scale hc he hscale
  simp only [precision_eq] at hout
  obtain ⟨tail, heq⟩ : ∃ tail, endState = .pull tail := by
    cases endState with
    | pull a => exact ⟨a, rfl⟩
    | _ => contradiction
  subst endState
  refine ⟨t, padTicks scale.length raw.length, tail, s, raw, magnitudeBits (slots p (m+1)) z.natAbs,
    ⟨?_, hout.2⟩, hr, hout.1, rfl, he, herr, evaluations_time ev lengths, ?_⟩
  · have hw : (step (link fetch))^[cost] (.call (.pull v') false [] []) =
        .call (.pull a) false [] [] := by
      dsimp only [cost]
      rw [elapsed_eq]
      exact (blocks_run writes).1
    rw [Function.iterate_add_apply, (blocks_run ev).1, Function.iterate_add_apply, walk_run start,
      Function.iterate_add_apply, hw]
    exact run
  · apply coefficient_time R r rates hi writes
    apply Nat.add_le_add ht
    unfold padTicks outputCap
    omega

/-! Single input, r = 0. The position program supplies just the one
weight word and its fractional-bit markers. Both integer factors at the
constant basis are 1. No abstract producer hypothesis is needed here. -/
namespace Single

inductive State where
  | load (pc : Fin 14) (weight : List Bool) (marks : List Sym)
  | empty

def fetch : State → Request State
  | .empty => .close .empty
  | .load ⟨0,_⟩ y k => .pair .empty
      ⟨Mul.outer false false [] [true] [true], Mul.outer false false [] y [true], k, false, false⟩
  | .load ⟨n+1,h⟩ y k => .tick (.load ⟨n, by omega⟩ y (.digit false :: k))

def entry (y : List Bool) (k : List Sym) := State.load 13 y k
def width (y : List Bool) (k : List Sym) := max y.length (13+k.length)

theorem mark_run (y : List Bool) (k : List Sym) (n : ℕ) (hn : n < 14) :
    Walk fetch (.load ⟨n,hn⟩ y k) n (.load 0 y (List.replicate n (.digit false) ++ k)) := by
  induction n generalizing k with
  | zero => exact .refl
  | succ n ih =>
    rw [List.replicate_succ', List.append_assoc, List.singleton_append]
    exact .next rfl (ih _ (by omega))

def inv (y : List Bool) (k : List Sym) (j : ℕ) (a : State) : Prop :=
  if j = 0 then a = entry y k else a = .empty

theorem single_source (p : ℕ) (eps K : ℚ) (y tape : List Bool)
    (hy : num y = (GeneratedLoaderMomentRecords.records p eps K 0).weightNumerators 0)
    (hk : tape.length = (GeneratedLoaderMomentRecords.records p eps K 0).weightBits 0) :
    let k := tape.map Sym.digit
    FactorSource (GeneratedLoaderMomentRecords.records p eps K 0) 0 (width y k) 13
      fetch (inv y k) (· = .empty) := by
  intro k
  constructor
  · intro j u hu
    have e : j = 0 := by apply Fin.ext; change j.val = 0; omega
    subst j
    change u = entry y k at hu
    subst u
    let marks := List.replicate 13 false ++ tape
    let f : Factors :=
      ⟨Mul.outer false false [] [true] [true], Mul.outer false false [] y [true],
       marks.map Sym.digit, false, false⟩
    refine ⟨13, _, .empty, f, mark_run y k 13 (by decide), le_rfl, ?_, ?_, rfl⟩
    · simp [fetch, f, marks, k]
    · let R := GeneratedLoaderMomentRecords.records p eps K 0
      have q : MomentSyntheticQuotient.quotientCoeff
          (IntegerProductTable.read (IntegerProductTable.execute R.nodeBits (Array.ofFn R.nodes)).2.1)
          R.nodeBits (R.nodes 0) 1 0 = 1 := by
        change MomentSyntheticQuotient.quotientCoeff
          (IntegerProductTable.read (IntegerProductTable.execute 0 (Array.ofFn (fun _ : Fin 1 => (1 : ℤ)))).2.1)
          0 1 1 0 = 1
        decide
      have d : MomentSyntheticQuotient.denominator R.nodes 0 = 1 := by
        change MomentSyntheticQuotient.denominator (fun _ : Fin 1 => 1) 0 = 1
        decide
      have he : ellOf 1 = 13 := by
        rw [ellOf, (DecodePrecisionSchedule.single_input_exponents p).2.1]
      change FactorsAt R 0 (width y k) 0 f
      unfold FactorsAt
      dsimp only
      simp only [q, d]
      refine ⟨[true], [true], [true], y, marks, rfl, rfl, rfl, rfl, hy,
        by norm_num, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [marks, List.length_append, List.length_replicate, he, hk, R]
      all_goals simp [width, k, marks] <;> omega
  · intro u hu
    change u = .empty at hu
    subst u
    exact ⟨0, .empty, .empty, .refl, by decide, rfl, rfl⟩

/-- From the D.3 weight alone to the sign and all seventeen input bits
of the singleton F.5 Horner call. G.3 fixes ell = 13 and k = 4. -/
theorem weight_to_word {p : ℕ} (L : BosRead.Layout p)
    {eps K : ℚ} (heps : 0 < eps) (hK : BosBounds.GainBudget eps K) (y tape : List Bool)
    (hy : num y = (GeneratedLoaderMomentRecords.records p eps K 0).weightNumerators 0)
    (hk : tape.length = (GeneratedLoaderMomentRecords.records p eps K 0).weightBits 0) :
    let R := GeneratedLoaderMomentRecords.records p eps K 0
    let z := coefficientInteger R 0
    let k := tape.map Sym.digit
    let w := width y k
    ∃ t s raw, Delivered fetch (entry y k) .empty (List.replicate 17 false) t
      (padTicks 17 raw.length) s raw (magnitudeBits 17 z.natAbs) ∧
      s = decide (z < 0) ∧ readWord 13 s raw = computedCoeff R 0 ∧
      t ≤ allowance (dividerSpan w) 1 (bridgeCap w+13) := by
  intro R z k w
  have hp : 0 < p := by have := L.room; omega
  have B := SourcedReferenceLoader.recordBounds L heps hK
    (GeneratedLoaderMomentRecords.generatedEvaluationBounds (n := 0) L heps hK)
  have h := linked (single_source p eps K y tape hy hk) (records_valid hp B).2
  obtain ⟨t, endState, s, raw, run, hr, hc, _, ht, he, _⟩ :=
    coefficient_ready L heps hK (0 : Fin 1) h (a := .pull (entry y k)) rfl
  have eq : endState = .pull .empty := by
    cases endState with
    | pull a => exact congrArg Link.pull hr
    | _ => contradiction
  subst endState
  have el : ellOf 1 = 13 := by
    rw [ellOf, (DecodePrecisionSchedule.single_input_exponents p).2.1]
  have ha := (DecodePrecisionSchedule.single_input_exponents p).2.2
  have pad := to_horner R 0 p s raw (List.replicate 17 false) hc he (by rw [el, ha]; rfl)
  simp only [List.length_replicate, precision_eq, el, ha] at pad
  exact ⟨t, s, raw, ⟨run, pad.2⟩, pad.1, by rw [← el]; exact he, ht⟩

end Single

/-- One uniform quadratic allowance in the operand width and scale.
The preparation hypothesis is exclusively for the separate producer
of the next synthetic quotient, denominator and copied operands. -/
theorem uniform_rates {n w scale prep unit : ℕ}
    (h : 512 * (w+n+scale+1)^2 ≤ unit) (hp : prep ≤ (n+1)*unit) :
    Rates n w scale prep unit := by
  have aux : 512 * (w+n+scale+1)^2 ≥ 512*w^2 + 512*w + 512*n + 512*scale + 512 := by
    nlinarith [Nat.zero_le (w*n), Nat.zero_le (n*scale), Nat.zero_le (w*scale)]
  refine ⟨?_, ?_, ?_, ?_, hp⟩
  · unfold bridgeCap
    nlinarith
  · unfold rowCap dividerSpan portion
    nlinarith
  · unfold finishCap dividerSpan
    omega
  · unfold outputCap dividerSpan
    omega

/-- Fixed w + n + scale + 1 ≤ B N² L makes a single rate work for
all words. Here scan = rate N⁴ L and unit = scan L as in G.5. -/
theorem rates_of_width {n w scale prep B rate L : ℕ}
    (hwidth : w+n+scale+1 ≤ B*(n+2)^2*L) (hRate : 512*B^2 ≤ rate)
    (hprep : prep ≤ (n+1)*(rate*(n+2)^4*L*L)) :
    Rates n w scale prep (rate*(n+2)^4*L*L) := by
  apply uniform_rates _ hprep
  calc
    _ ≤ 512*(B*(n+2)^2*L)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hwidth 2)
    _ = 512*B^2*(n+2)^4*L*L := by ring
    _ ≤ _ := by gcongr

/-- Prefix charges use the same counted polynomial and logical rows as
the word decoder. This only converts already verified local clocks. -/
theorem charged_prefix {m : ℕ} (R : Records (m+1)) (k p unit : ℕ)
    (hk : k < m+1) (hp : p ≤ (runCounted R.nodeBits (ellOf (m+1)) k R.nodes
      R.weightNumerators R.weightBits).2.macros) :
    (NoPECoefficientChargeBridge.charge R.nodeBits (ellOf (m+1)) R.nodes
        R.weightNumerators R.weightBits k + p)*unit ≤ 44*(m+1)^3*unit :=
  Nat.mul_le_mul_right _ (NoPECoefficientChargeBridge.prefix_charge_le
    R.nodeBits (ellOf (m+1)) R.nodes R.weightNumerators R.weightBits k p hk hp)

end Coconut.F3CoefficientRun

namespace Coconut.F3CoefficientRun.Install

/-! The last two stack sweeps on a physical layout. The input is the
canonical signed output of the accumulator
and a separate width tape. The five groups are independent of the word,
width, round and number of repetitions. They pop one source and one
marker concurrently. After both empty, the reverse stack drains into Ω4.
The first subsequent empty probe raises a flag. -/
open FiniteCircuit hiding encode
open F4EncodedPopGate (encode)
open F4PaperLayoutTransport (Layout omegaSlot)
open F1ReturnToNextRequest (magnitudeBits)
open CausalNetwork F4FixedFeedbackSchedule
noncomputable section

variable {p : ℕ}

/-- 0 unit, 1 width, 2 source, 3 reverse, 4 destination, 5..10 scratch
tags, 11 pending sign, 12 destination sign, 13 completion flag. -/
abbrev Bank (p : ℕ) := Fin 14 ↪ Fin p

variable (l : Bank p)

def mark : F4PopTagGroup.Layout p :=
  ⟨l 0,l 1,l 5,l 6,by simp,by simp,by simp,by simp,by simp,by simp⟩

def raw : F4PopTagGroup.Layout p :=
  ⟨l 0,l 2,l 7,l 8,by simp,by simp,by simp,by simp,by simp,by simp⟩

def rev : F4PopTagGroup.Layout p :=
  ⟨l 0,l 3,l 9,l 10,by simp,by simp,by simp,by simp,by simp,by simp⟩

def occ (i j : Fin 14) := basis (l i) + basis (l j)

def occupied := occ l 5 6 + occ l 7 8

def probe : Groups.Group p 6 where
  A i := if i = l 13 then 0 else basis i
  C _ := basis (l 0) - occupied l - occ l 9 10
  D i := if i = l 13 then basis 0 else 0

def scratch (i : Fin p) := ∃ k : Fin 14, 5 ≤ k.val ∧ k.val ≤ 11 ∧ l k = i

open Classical in
def move : Groups.Group p 6 where
  A i := if i = l 1 then (10 : ℚ) • basis (l 1) - occ l 5 6 - basis (l 6)
    else if i = l 2 then (10 : ℚ) • basis (l 2) - occ l 7 8 - basis (l 8)
    else if i = l 3 then basis (l 3) + (1/10 : ℚ) • occ l 5 6
    else if i = l 12 then basis (l 12) + basis (l 11)
    else if scratch l i then 0 else basis i
  C := ![occ l 5 6 + basis (l 8) - basis (l 0),
    basis (l 3) + occ l 5 6 - basis (l 0),
    basis (l 3) - occupied l,
    occ l 9 10 - occupied l,
    basis (l 10) - occupied l,
    basis (l 4) + occ l 9 10 - occupied l - basis (l 0)]
  D i := if i = l 3 then (1/10 : ℚ) • (basis 0 - (9 : ℚ) • basis 1) +
      (9 : ℚ) • basis 2 - basis 3 - basis 4
    else if i = l 4 then (1/10 : ℚ) • (basis 3 + basis 4 - (9 : ℚ) • basis 5)
    else 0

def groups := [F4PopTagGroup.gate (mark l), F4PopTagGroup.gate (raw l),
  F4PopTagGroup.gate (rev l), probe l, move l]

def pass := Groups.run (groups l)

def live (x : List Bool) : ℝ := if x = [] then 0 else 1
def high (x : List Bool) : ℝ := if top false x then 1 else 0

theorem tags (L : F4PopTagGroup.Layout p) (v : Vec p) (hu : v L.unit = 1)
    (x : List Bool) (hx : v L.stack = encode x) :
    let y := Groups.eval (F4PopTagGroup.gate L) v
    y L.zero + y L.one = live x ∧ y L.one = high x := by
  have h := F4PopTagGroup.binary_tags L v hu x (e:=0) (by norm_num) (by simpa using hx)
  cases x with
  | nil => simpa [live,high,top] using (And.intro (congrArg (fun z : ℝ × ℝ => z.1+z.2) h) (congrArg Prod.snd h))
  | cons b x =>
    cases b <;> simpa [live,high,top] using (And.intro (congrArg (fun z : ℝ × ℝ => z.1+z.2) h) (congrArg Prod.snd h))

def marked (v : Vec p) :=
  Groups.eval (F4PopTagGroup.gate (rev l))
    (Groups.eval (F4PopTagGroup.gate (raw l)) (Groups.eval (F4PopTagGroup.gate (mark l)) v))

structure Input (v : Vec p) (m x t d : List Bool) (s : Bool) : Prop where
  unit : v (l 0) = 1
  width : v (l 1) = encode m
  source : v (l 2) = encode x
  tmp : v (l 3) = encode t
  dst : v (l 4) = encode d
  sign : v (l 12) + v (l 11) = if s then 1 else 0

structure Tagged (v : Vec p) (m x t d : List Bool) (s : Bool) : Prop
    extends Input l v m x t d s where
  ma : v (l 5) + v (l 6) = live m
  mb : v (l 6) = high m
  xa : v (l 7) + v (l 8) = live x
  xb : v (l 8) = high x
  ta : v (l 9) + v (l 10) = live t
  tb : v (l 10) = high t

variable {l} {v : Vec p} {s : Bool} {m x t d : List Bool}

theorem tag_input (h : Input l v m x t d s) : Tagged l (marked l v) m x t d s := by
  let a := Groups.eval (F4PopTagGroup.gate (mark l)) v
  let b := Groups.eval (F4PopTagGroup.gate (raw l)) a
  have A (i : Fin 14) (hi : i ≠ 5) (hj : i ≠ 6) : a (l i) = v (l i) :=
    F4PopTagGroup.preserves (mark l) v h.unit _ (by simpa [mark]) (by simpa [mark])
  have ua : a (l 0) = 1 := (A 0 (by decide) (by decide)).trans h.unit
  have B (i : Fin 14) (hi : i ≠ 7) (hj : i ≠ 8) : b (l i) = a (l i) :=
    F4PopTagGroup.preserves (raw l) a ua _ (by simpa [raw]) (by simpa [raw])
  have ub : b (l 0) = 1 := (B 0 (by decide) (by decide)).trans ua
  have C (i : Fin 14) (hi : i ≠ 9) (hj : i ≠ 10) : marked l v (l i) = b (l i) :=
    F4PopTagGroup.preserves (rev l) b ub _ (by simpa [rev]) (by simpa [rev])
  have hm := tags (mark l) v h.unit m h.width
  have hx := tags (raw l) a ua x ((A 2 (by decide) (by decide)).trans h.source)
  have ht := tags (rev l) b ub t ((B 3 (by decide) (by decide)).trans
    ((A 3 (by decide) (by decide)).trans h.tmp))
  refine ⟨⟨?_,?_,?_,?_,?_,?_⟩,?_,?_,?_,?_,ht.1,ht.2⟩
  all_goals simp (disch:=decide) only [C, B]
  all_goals first | exact hm.1 | exact hm.2 | exact hx.1 | exact hx.2 | skip
  all_goals simp (disch:=decide) only [A,h.unit,h.width,h.source,h.tmp,h.dst,h.sign]

def pivot (m x t : List Bool) := relu (1 - (live m + live x) - live t)

theorem probing (h : Tagged l v m x t d s) :
    let w := Groups.eval (probe l) v
    Tagged l w m x t d s ∧ w (l 13) = pivot m x t := by
  have off (i : Fin 14) (hi : i ≠ 13) : Groups.eval (probe l) v (l i) = v (l i) := by
    change dot ((probe l).A (l i)) v + dot ((probe l).D (l i)) _ = _
    simp [probe, hi]
  refine ⟨⟨⟨?_,?_,?_,?_,?_,?_⟩,?_,?_,?_,?_,?_,?_⟩,?_⟩
  case refine_13 =>
    change dot ((probe l).A (l 13)) v + dot ((probe l).D (l 13))
      (fun j => relu (dot ((probe l).C j) v)) = _
    simp [probe,occupied,occ,pivot,h.unit,h.ma,h.xa,h.ta]
  all_goals simp (disch:=decide) only [off,h.unit,h.width,h.source,h.tmp,h.dst,h.sign,
    h.ma,h.xa,h.ta]
  all_goals first | exact h.mb | exact h.xb | exact h.tb

def tmpNext (m x t : List Bool) :=
  let a := live m + live x
  encode t + (1/10:ℝ) * live m +
    ((1/10:ℝ) * (relu (live m + high x - 1) - 9 * relu (encode t + live m - 1)) +
      9 * relu (encode t - a) - relu (live t - a) - relu (high t - a))

def dstNext (m x t d : List Bool) :=
  let a := live m + live x
  encode d + 1/10 * (relu (live t - a) + relu (high t - a) -
    9 * relu (encode d + live t - a - 1))

theorem pop (xs : List Bool) : 10 * encode xs - live xs - high xs = encode xs.tail := by
  cases xs with
  | nil => simp [live, high, top, encode, Stack.encode]
  | cons b bs =>
    have h := Stack.pop_cons (F4EncodedPopGate.glyph b) (bs.map F4EncodedPopGate.glyph)
    change 10 * encode (b::bs) - live _ - high _ = encode bs
    change Stack.base 4 * encode (b::bs) - Stack.digit (F4EncodedPopGate.glyph b) = encode bs at h
    cases b <;> norm_num [live, List.cons_ne_nil, high, top, Stack.base, Stack.digit,F4EncodedPopGate.glyph] at h ⊢ <;> linarith

theorem bit_bounds (xs : List Bool) : 0 ≤ high xs ∧ high xs ≤ 1 ∧
    0 ≤ live xs ∧ live xs ≤ 1 ∧ 0 ≤ encode xs ∧ encode xs ≤ 1 := by
  have h := Stack.encode_bounds (xs.map F4EncodedPopGate.glyph)
  have hi : encode xs < 1 := lt_of_le_of_lt h.2 ((Stack.cap_lt_half _).trans (by norm_num))
  exact ⟨by unfold high; split <;> norm_num, by unfold high; split <;> norm_num,
    by unfold live; split <;> norm_num, by unfold live; split <;> norm_num,h.1,hi.le⟩

@[simp] theorem is_scratch (l : Bank p) (i : Fin 14) :
    scratch l (l i) ↔ 5 ≤ i.val ∧ i.val ≤ 11 := by
  simp [scratch]

def Clean (l : Bank p) (v : Vec p) : Prop := ∀ i, scratch l i → v i = 0

theorem clean_move (l : Bank p) (v : Vec p) : Clean l (Groups.eval (move l) v) := by
  rintro i ⟨k,hk,hu,rfl⟩
  have a : k ≠ 1 := by omega
  have b : k ≠ 2 := by omega
  have c : k ≠ 3 := by omega
  have d : k ≠ 4 := by omega
  have e : k ≠ 12 := by omega
  change dot ((move l).A (l k)) v + dot ((move l).D (l k)) _ = _
  simp [move,a,b,c,d,e,hk,hu]

set_option maxHeartbeats 800000 in
theorem move_step (h : Tagged l v m x t d s) {t' d' : List Bool}
    (ht : tmpNext m x t = encode t') (hd : dstNext m x t d = encode d') :
    let y := Groups.eval (move l) v
    Input l y m.tail x.tail t' d' s ∧ y (l 13) = v (l 13) := by
  have eq (i : Fin 14) : Groups.eval (move l) v (l i) =
      dot ((move l).A (l i)) v + dot ((move l).D (l i))
        (fun j => relu (dot ((move l).C j) v)) := rfl
  refine ⟨⟨?_,?_,?_,?_,?_,?_⟩,?_⟩
  all_goals simp only [eq]
  all_goals simp +decide only [move,occupied,occ,l.injective.eq_iff,is_scratch,↓reduceIte,
    dot_add,dot_smul,dot_basis,dot_sub,dot_zero,add_zero]
  all_goals simp only [Matrix.cons_val_zero,Matrix.cons_val_one,
    show (2 : Fin 6) = Fin.succ 1 from rfl,
    show (3 : Fin 6) = Fin.succ 2 from rfl,
    show (4 : Fin 6) = Fin.succ 3 from rfl,
    show (5 : Fin 6) = Fin.succ 4 from rfl,
    Matrix.cons_val_succ, dot_add,dot_basis,dot_sub,
    h.unit,h.width,h.source,h.tmp,h.dst,h.sign,h.ma,h.xa] <;> try rfl
  all_goals norm_num [h.mb,h.xb,h.tb,pop]
  all_goals simp [h.unit,h.dst,h.ma,h.xa,h.ta]
  · simpa [tmpNext,h.tb] using ht
  · simpa [dstNext,h.tb] using hd

theorem tick (h : Input l v m x t d s) {t' d' : List Bool}
    (ht : tmpNext m x t = encode t') (hd : dstNext m x t d = encode d') :
    Input l (pass l v) m.tail x.tail t' d' s ∧
      pass l v (l 13) = pivot m x t ∧ Clean l (pass l v) := by
  obtain ⟨hv,hp⟩ := probing (tag_input h)
  exact ⟨(move_step hv ht hd).1,(move_step hv ht hd).2.trans hp,clean_move _ _⟩

theorem push (b : Bool) (x : List Bool) :
    encode (b::x) = (encode x + 1 + (if b then 1 else 0)) / 10 := by
  have e := pop (b::x)
  cases b <;> simp [live,high,top] at e ⊢ <;> linarith

theorem work_digit (b : Bool) (m x t d : List Bool) :
    tmpNext (b::m) x t = encode (top false x :: t) ∧ dstNext (b::m) x t d = encode d ∧
      pivot (b::m) x t = 0 := by
  obtain ⟨a,_,c,_,_,_⟩ := bit_bounds x
  obtain ⟨_,e,_,g,j,k⟩ := bit_bounds t
  have u := (bit_bounds d).2.2.2.2.2
  rw [push]
  have f : live (b::m) = 1 := by simp [live]
  change tmpNext _ _ _ = (encode t+1+high x)/10 ∧ _
  simp only [tmpNext,dstNext,pivot,f,relu_of_nonneg (by linarith : 0 ≤ 1+high x-1),
    relu_of_nonneg (by linarith : 0 ≤ encode t+1-1),
    relu_of_nonpos (by linarith : encode t-(1+live x) ≤ 0),
    relu_of_nonpos (by linarith : live t-(1+live x) ≤ 0),
    relu_of_nonpos (by linarith : high t-(1+live x) ≤ 0),
    relu_of_nonpos (by linarith : encode d+live t-(1+live x)-1 ≤ 0),
    relu_of_nonpos (by linarith : 1-(1+live x)-live t ≤ 0)]
  constructor
  · ring
  · exact ⟨by ring,trivial⟩

theorem discard_digit (b : Bool) (x t d : List Bool) :
    tmpNext [] (b::x) t = encode t ∧ dstNext [] (b::x) t d = encode d ∧
      pivot [] (b::x) t = 0 := by
  obtain ⟨_,e,f,g,_,k⟩ := bit_bounds t
  have u := (bit_bounds d).2.2.2.2.2
  have h := (bit_bounds (b::x)).2.1
  have z : live [] = 0 := rfl
  have w : live (b::x) = 1 := by simp [live]
  simp only [tmpNext,dstNext,pivot,z,w,zero_add,
    relu_of_nonpos (by linarith : high (b::x)-1 ≤ 0),
    relu_of_nonpos (by linarith : encode t+0-1 ≤ 0),
    relu_of_nonpos (by linarith : encode t-1 ≤ 0),
    relu_of_nonpos (by linarith : live t-1 ≤ 0),
    relu_of_nonpos (by linarith : high t-1 ≤ 0),
    relu_of_nonpos (by linarith : encode d+live t-1-1 ≤ 0),
    relu_of_nonpos (by linarith : 1-1-live t ≤ 0)]
  exact ⟨by ring,by ring,trivial⟩

theorem rewind_digit (b : Bool) (t d : List Bool) :
    tmpNext [] [] (b::t) = encode t ∧ dstNext [] [] (b::t) d = encode (b::d) ∧
      pivot [] [] (b::t) = 0 := by
  obtain ⟨f,_,_,_,j,k⟩ := bit_bounds (b::t)
  have u := (bit_bounds d).2.2.2.2.1
  have z : live [] = 0 := rfl
  have w : live (b::t) = 1 := by simp [live]
  have r := pop (b::t)
  rw [push]
  change _ ∧ dstNext _ _ _ _ = (encode d+1+high (b::t))/10 ∧ _
  simp only [w,List.tail_cons] at r
  simp only [tmpNext,dstNext,pivot,z,w,show high [] = 0 from rfl,zero_add,sub_zero,
    relu_of_nonpos (by norm_num : (0:ℝ)-1 ≤ 0),
    relu_of_nonpos (by linarith : encode (b::t)+0-1 ≤ 0),
    relu_of_nonneg j,relu_of_nonneg f,relu_of_nonneg (by norm_num : (0:ℝ) ≤ 1),
    relu_of_nonneg (by linarith : 0 ≤ encode d+1-1),
    relu_of_nonpos (by norm_num : (1:ℝ)-1 ≤ 0)]
  exact ⟨by linarith,by ring,trivial⟩

/-- Every feedback before the final empty probe must leave the flag low. -/
structure Trace (l : Bank p) (v : Vec p) (n : ℕ) (m x t d : List Bool) (s : Bool) : Prop where
  last : Input l ((pass l)^[n] v) m x t d s
  quiet : ∀ j, j < n → ((pass l)^[j+1] v) (l 13) = 0

theorem nil_trace (h : Input l v m x t d s) : Trace l v 0 m x t d s :=
  ⟨h,fun _ hj => (Nat.not_lt_zero _ hj).elim⟩

theorem cons_trace {n : ℕ} (h : Trace l (pass l v) n m x t d s)
    (hz : pass l v (l 13) = 0) : Trace l v (n+1) m x t d s := by
  refine ⟨by rw [Function.iterate_succ_apply]; exact h.last,?_⟩
  rintro (_|j) hj
  · exact hz
  rw [Function.iterate_succ_apply]
  exact h.quiet j (by omega)

theorem join_trace {a b : ℕ} {m' x' t' d' : List Bool} (h : Trace l v a m x t d s)
    (k : Trace l ((pass l)^[a] v) b m' x' t' d' s) :
    Trace l v (b+a) m' x' t' d' s := by
  refine ⟨by rw [Function.iterate_add_apply]; exact k.last,?_⟩
  intro j hj
  by_cases u : j < a
  · exact h.quiet _ u
  rw [show j+1 = j-a+1+a by omega,Function.iterate_add_apply]
  exact k.quiet _ (by omega)

theorem write_trace (h : Input l v m x t d s) :
    Trace l v m.length [] (x.drop m.length)
      ((magnitudeBits m.length (NoPECoefficientDivisionWriteback.num x)).reverse ++ t) d s := by
  induction m generalizing x t v with
  | nil => simpa [magnitudeBits] using nil_trace h
  | cons b m ih =>
    obtain ⟨a,c,e⟩ := work_digit b m x t d
    obtain ⟨step,flag,_⟩ := tick h a c
    have tr := cons_trace (ih step) (flag.trans e)
    simp only [(low_digit x).1, (low_digit x).2] at tr
    rw [List.length_cons, magnitudeBits, List.reverse_cons,List.append_assoc,
      List.singleton_append]
    cases x <;> simpa using tr

theorem clear_trace (h : Input l v [] x t d s) :
    Trace l v x.length [] [] t d s := by
  induction x generalizing v with
  | nil => exact nil_trace h
  | cons b x ih =>
    obtain ⟨a,c,e⟩ := discard_digit b x t d
    obtain ⟨step,flag,_⟩ := tick h a c
    exact cons_trace (ih step) (flag.trans e)

theorem rewind_trace (h : Input l v [] [] t d s) :
    Trace l v t.length [] [] [] (t.reverse ++ d) s := by
  induction t generalizing v d with
  | nil => exact nil_trace h
  | cons b t ih =>
    obtain ⟨a,c,e⟩ := rewind_digit b t d
    obtain ⟨step,flag,_⟩ := tick h a c
    simpa only [List.length_cons, List.reverse_cons, List.append_assoc, List.singleton_append]
      using cons_trace (ih step) (flag.trans e)

def ticks (n w : ℕ) := n + (w-n) + n + 1

theorem saved_tick (n w : ℕ) : ticks n w + 1 = padTicks n w := by
  unfold ticks padTicks
  omega

theorem probe_end (h : Input l v [] [] [] d s) :
    Input l (pass l v) [] [] [] d s ∧ pass l v (l 13) = 1 ∧ Clean l (pass l v) := by
  have b := (bit_bounds d).2.2.2.2.2
  have ht : tmpNext [] [] [] = encode [] := by
    norm_num [tmpNext,live,high,top,encode,Stack.encode,relu]
  have hd : dstNext [] [] [] d = encode d := by
    simp only [dstNext, show high [] = 0 from rfl, show live [] = 0 from rfl,
      add_zero, sub_zero, relu_of_nonpos (by linarith : encode d - 1 ≤ 0),
      relu_of_nonpos (le_refl (0:ℝ))]
    ring
  have hp : pivot [] [] [] = 1 := by norm_num [pivot,live,relu]
  obtain ⟨a,f,c⟩ := tick h ht hd
  exact ⟨a,f.trans hp,c⟩

def Output (l : Bank p) (v : Vec p) (word : List Bool) (s : Bool) : Prop :=
  Input l v [] [] [] word s ∧ Clean l v ∧ v (l 13) = 1

theorem install (h : Input l v m x [] [] s) :
    let n := ticks m.length x.length
    let word := magnitudeBits m.length (NoPECoefficientDivisionWriteback.num x)
    Output l ((pass l)^[n] v) word s ∧
      ∀ j, j+1 < n → ((pass l)^[j+1] v) (l 13) = 0 := by
  have a := write_trace h
  have b := join_trace a (clear_trace a.last)
  have c := join_trace b (rewind_trace b.last)
  have len (k z : ℕ) : (magnitudeBits k z).length = k := by
    induction k generalizing z with
    | zero => rfl
    | succ k ih => simp [magnitudeBits,ih]
  simp only [List.append_nil,List.reverse_reverse,List.length_reverse,len,List.length_drop] at c
  rw [Nat.add_comm (x.length - m.length) m.length,
    Nat.add_comm m.length (m.length+(x.length-m.length))] at c
  obtain ⟨out,hf,hc⟩ := probe_end c.last
  dsimp only [ticks]
  refine ⟨?_,fun j hj => c.quiet j (by omega)⟩
  rw [Function.iterate_succ_apply']
  exact ⟨out,hc,hf⟩

/-- Footprint of all four *live* stacks, including the unconsumed width
markers. No allocation for an additional copy of the padded answer. -/
def Within (l : Bank p) (v : Vec p) (n w : ℕ) (s : Bool) : Prop :=
  ∃ m x t d, Input l v m x t d s ∧ m.length + t.length + d.length = n ∧ x.length ≤ w

theorem within_step {n w : ℕ} (h : Within l v n w s) :
    Within l (pass l v) n w s := by
  obtain ⟨m,x,t,d,input,total,space⟩ := h
  cases m with
  | cons b m =>
    obtain ⟨a,c,_⟩ := work_digit b m x t d
    refine ⟨_,_,_,_,(tick input a c).1,?_,?_⟩
    · simp only [List.tail_cons,List.length_cons] at total ⊢
      omega
    · rw [List.length_tail]
      omega
  | nil =>
    cases x with
    | cons b x =>
      obtain ⟨a,c,_⟩ := discard_digit b x t d
      refine ⟨_,_,_,_,(tick input a c).1,total,?_⟩
      simp only [List.tail_cons,List.length_cons] at space ⊢
      omega
    | nil =>
      cases t with
      | cons b t =>
        obtain ⟨a,c,_⟩ := rewind_digit b t d
        refine ⟨_,_,_,_,(tick input a c).1,?_,space⟩
        simp only [List.length_cons,List.tail_nil] at total ⊢
        omega
      | nil => exact ⟨_,_,_,_,(probe_end input).1,total,space⟩

theorem within (h : Input l v m x [] [] s) (j : ℕ) :
    Within l ((pass l)^[j] v) m.length x.length s := by
  induction j with
  | zero => exact ⟨m,x,[],[],h,rfl,le_rfl⟩
  | succ j ih => rw [Function.iterate_succ_apply']; exact within_step ih

theorem cleared (l : Bank p) (v : Vec p) (j : ℕ) : Clean l ((pass l)^[j+1] v) := by
  rw [Function.iterate_succ_apply']
  exact clean_move _ (Groups.eval (probe l) (marked l ((pass l)^[j] v)))

def Outside (l : Bank p) (i : Fin p) : Prop := ∀ j, l j ≠ i

theorem keep_pass (l : Bank p) (v : Vec p) (i : Fin p) (hi : Outside l i) :
    pass l v i = v i := by
  have tag (L : F4PopTagGroup.Layout p) (u : Vec p) (hz : L.zero ≠ i) (ho : L.one ≠ i) :
      Groups.eval (F4PopTagGroup.gate L) u i = u i := by
    have ha : (F4PopTagGroup.gate L).A i = basis i := by
      funext j
      simp [F4PopTagGroup.gate,hz.symm,ho.symm,basis,eq_comm]
    have hd : (F4PopTagGroup.gate L).D i = 0 := by
      funext j
      simp [F4PopTagGroup.gate,hz.symm,ho.symm]
    change dot ((F4PopTagGroup.gate L).A i) u + dot ((F4PopTagGroup.gate L).D i) _ = _
    simp [ha,hd]
  have skipped (u : Vec p) : Groups.eval (probe l) u i = u i := by
    change dot ((probe l).A i) u + dot ((probe l).D i) _ = _
    simp [probe,(hi 13).symm]
  have off (u : Vec p) : Groups.eval (move l) u i = u i := by
    have hh : ¬ scratch l i := by
      rintro ⟨j,_,_,e⟩
      exact hi j e
    change dot ((move l).A i) u + dot ((move l).D i) _ = _
    simp [move,(hi 1).symm,(hi 2).symm,(hi 3).symm,(hi 4).symm,(hi 12).symm,hh]
  unfold pass groups
  simp only [Groups.run,off,skipped]
  rw [tag (rev l) _ (hi 9) (hi 10),tag (raw l) _ (hi 7) (hi 8),tag (mark l) _ (hi 5) (hi 6)]

theorem keep (l : Bank p) (v : Vec p) (j : ℕ) (i : Fin p) (hi : Outside l i) :
    ((pass l)^[j] v) i = v i := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply',keep_pass _ _ _ hi,ih]

/-- The caller can select any private consecutive region beyond the paper
banks. The three public coordinates are the unit, Ω4 and Ω8. -/
structure Place (D : Layout p) where
  base : ℕ
  later : NoPELayout.workStart (ReturnSlots.nl D) ≤ base
  room : base + 14 ≤ p

variable {D : Layout p} (P : Place D)

def Place.atSlot (i : Fin 14) : Fin p :=
  if i = 0 then DivisionConsumer.h D
  else if i = 4 then omegaSlot D 4
  else if i = 12 then omegaSlot D 8
  else ⟨P.base+i.val,by have := P.room; omega⟩

theorem Place.after (j : Fin 40) :
    (omegaSlot D j).val < P.base :=
  lt_of_lt_of_le (NoPELayout.analog_range (ReturnSlots.nl D) _).2 P.later

theorem Place.hi : (DivisionConsumer.h D).val < P.base := by
  have hb := P.after 4
  change NoPELayout.analogStart (ReturnSlots.nl D) + 4 < P.base at hb
  change 0 < P.base
  omega

def bank : Bank p where
  toFun := P.atSlot
  inj' := by
    intro i j hij
    have hi := P.hi
    have ha := P.after 4
    have hb := P.after 8
    have ha0 : (DivisionConsumer.h D).val = 0 := rfl
    have h4 : (omegaSlot D 4).val = NoPELayout.analogStart (ReturnSlots.nl D) + 4 := rfl
    have h8 : (omegaSlot D 8).val = NoPELayout.analogStart (ReturnSlots.nl D) + 8 := rfl
    have h := congrArg Fin.val hij
    unfold Place.atSlot at h
    split_ifs at h <;> try simp only at h
    all_goals omega

theorem before (i : Fin p) (lo : 0 < i.val) (hi : i.val < P.base)
    (a : omegaSlot D 4 ≠ i) (b : omegaSlot D 8 ≠ i) : Outside (bank P) i := by
  intro k hk
  change P.atSlot k = i at hk
  unfold Place.atSlot at hk
  split_ifs at hk
  · have h : (DivisionConsumer.h D).val = 0 := rfl
    omega
  · exact a hk
  · exact b hk
  · have h := congrArg Fin.val hk
    simp only at h
    omega

theorem other_omega (j : Fin 40) (a : j ≠ 4) (b : j ≠ 8) :
    Outside (bank P) (omegaSlot D j) := by
  refine before P _ ?_ (P.after j) (by simpa using a.symm) (by simpa using b.symm)
  have h : 32 ≤ NoPELayout.digitalStart (ReturnSlots.nl D) := Initialization.constant_large _
  change 0 < NoPELayout.analogStart (ReturnSlots.nl D) + j.val
  unfold NoPELayout.analogStart NoPELayout.shadowStart
  omega

theorem control (q : Fin 15) :
    Outside (bank P) (PrepareSlots.pc (ReturnSlots.pl D) q) := by
  have h : 24 ≤ (PrepareSlots.pc (ReturnSlots.pl D) q).val ∧
      (PrepareSlots.pc (ReturnSlots.pl D) q).val < NoPELayout.digitalStart (ReturnSlots.nl D) :=
    ReadySlots.control_range (PrepareSlots.rl (ReturnSlots.pl D)) _
  have after := P.later
  have pre : NoPELayout.digitalStart (ReturnSlots.nl D) ≤
      NoPELayout.analogStart (ReturnSlots.nl D) := by
    unfold NoPELayout.analogStart NoPELayout.shadowStart
    omega
  unfold NoPELayout.workStart at after
  refine before P _ (by omega) (by omega) ?_ ?_
  all_goals
    intro e
    have hc := PrepareSource.pc_control (ReturnSlots.pl D) q
    rw [← e] at hc
    exact PrepareData.analog_not_control _ _ hc

/-- The slots of the actual consumer are populated. Its PC, ratio,
partial product and old accumulator must be provided by the caller. -/
theorem row (q : Fin 15) (y mag acc : ℝ) (v : Vec p) (j : ℕ)
    (pc : v (PrepareSlots.pc (ReturnSlots.pl D) q) = 1)
    (src : v (omegaSlot D 18) = y) (part : v (omegaSlot D 7) = mag)
    (accum : v (omegaSlot D 22) = acc) (bits : List Bool) (neg : Bool)
    (out : Output (bank P) ((pass (bank P))^[j] v) bits neg) :
    F1ReturnToNextRequest.RuntimeF5.Row D q ((pass (bank P))^[j] v) bits neg true y mag acc := by
  obtain ⟨h,c,_⟩ := out
  have cleared := c _ ((is_scratch (bank P) 11).mpr (by decide))
  have hs := h.sign
  rw [cleared,add_zero] at hs
  exact ⟨h.unit,h.dst,hs,(keep _ _ _ _ (control P q)).trans pc,
    (keep _ _ _ _ (other_omega P 18 (by decide) (by decide))).trans src,
    (keep _ _ _ _ (other_omega P 7 (by decide) (by decide))).trans part,
    (keep _ _ _ _ (other_omega P 22 (by decide) (by decide))).trans accum⟩

/-- Birth index and the later lookup are in the same continueRun. -/
theorem retained {H d r t : ℕ} (bs : Network p H d r)
    (u : FeedbackPrefix.State bs t) (i : Fin bs.length) (a : Fin H)
    (j k : ℕ) (hj : j < k) :
    cacheAt bs (Prefill.continueRun bs u k).caches i a ⟨t+j, by omega⟩ =
      bornKV (layerHead bs i a) (passInput bs (Prefill.continueRun bs u j).caches
        (Prefill.continueRun bs u j).hidden i) := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases eq : j = k
    · subst j
      exact Physical.continue_current bs u k i a
    have lt : j < k := by omega
    let index : Fin (t+k) := ⟨t+j,by omega⟩
    change cacheAt bs (CausalNetwork.pass bs (Prefill.continueRun bs u k).caches
      (Prefill.continueRun bs u k).hidden).2 i a index.castSucc = _
    rw [pass_old]
    exact ih lt

open F4FixedFeedbackSchedule.MultiHeadPhysical (network)

variable {H dim now : ℕ} (hH : 0 < H) (eps K : ℚ) (he : 0 < eps) (heads : Fin H → Head p dim)

def net : Network p H dim 6 :=
  network (Nat.zero_lt_of_lt (DivisionConsumer.h D).isLt) hH eps K he heads (groups (bank P))

theorem depth : (net P hH eps K he heads).length = 5 := rfl

/-- Entry slots are raw, with zero destination and no status pulse.
In particular no padded word or decoded value is an input. -/
structure Entry (l : Bank p) (v : Vec p) (m x : List Bool) (s : Bool) : Prop where
  unit : v (l 0) = 1
  markers : v (l 1) = encode m
  source : v (l 2) = encode x
  tmp : v (l 3) = 0
  out : v (l 4) = 0
  sign : v (l 11) = if s then 1 else 0
  dest : v (l 12) = 0
  flag : v (l 13) = 0

theorem Entry.input (e : Entry l v m x s) : Input l v m x [] [] s :=
  ⟨e.unit,e.markers,e.source,e.tmp,e.out,by rw [e.dest,zero_add,e.sign]⟩

/-- Actual time-indexed suffix, for insertion after the raw signed word.
The state includes all layer caches. This is a local network, so the
producer still has to reach the specified inlet in the joined decoder. -/
structure PhysicalReturn (u : FeedbackPrefix.State (net P hH eps K he heads) now)
    (v : Vec p) (n : ℕ) (s : Bool) (word : List Bool) : Prop where
  scaled : ∀ j ≤ n, ∃ a : ℝ, 0 < a ∧
    (Prefill.continueRun (net P hH eps K he heads) u j).hidden =
      a • pair ((pass (bank P))^[j] v)
  outside : ∀ j ≤ n, ∀ i, Outside (bank P) i → ((pass (bank P))^[j] v) i = v i
  scratch_free : ∀ j, j+1 ≤ n → Clean (bank P) ((pass (bank P))^[j+1] v)
  before : ∀ j < n, ((pass (bank P))^[j] v) (bank P 13) = 0
  done : Output (bank P) ((pass (bank P))^[n] v) word s
  old : ∀ k ≤ n, ∀ (i : Fin (net P hH eps K he heads).length) (a : Fin H) (j : Fin now),
    cacheAt (net P hH eps K he heads) (Prefill.continueRun (net P hH eps K he heads) u k).caches i a (j.castAdd k) =
      cacheAt (net P hH eps K he heads) u.caches i a j
  born : ∀ k ≤ n, ∀ (i : Fin (net P hH eps K he heads).length) (a : Fin H) (j : ℕ)
      (hj : j < k),
    cacheAt (net P hH eps K he heads) (Prefill.continueRun (net P hH eps K he heads) u k).caches i a ⟨now+j, by omega⟩ =
      bornKV (heads a) (passInput (net P hH eps K he heads) (Prefill.continueRun (net P hH eps K he heads) u j).caches
        (Prefill.continueRun (net P hH eps K he heads) u j).hidden i)

theorem physical (u : FeedbackPrefix.State (net P hH eps K he heads) now)
    (hk : 0 < K) {a : ℝ} (ha : 0 < a) (hu : u.hidden = a • pair v)
    (e : Entry (bank P) v m x s) :
    PhysicalReturn P hH eps K he heads u v (ticks m.length x.length) s
      (magnitudeBits m.length (NoPECoefficientDivisionWriteback.num x)) := by
  have h := install e.input
  refine ⟨fun j _ => MultiHeadPhysical.continue_pair _ hH eps K he heads hk
    (groups (bank P)) u ha v hu j, fun j _ i hi => keep _ _ _ _ hi, fun j _ => cleared _ _ j, ?_,
    h.1, fun k _ i a j => Physical.continue_frozen _ u k i a j, ?_⟩
  · rintro (_|j) hj
    · exact e.flag
    exact h.2 j hj
  · intro k _ i a j hj
    have H' := retained _ u i a j k hj
    have hh : layerHead (net P hH eps K he heads) i a = heads a :=
      MultiHeadPhysical.layer_head _ hH eps K he heads (groups (bank P)) i a
    rw [hh] at H'
    exact H'

/-- The receiver can supply the ratio and PC later, as long as the
two delivered fields are retained. No restriction on the other columns
is imposed here. -/
theorem as_row {n : ℕ} {u : FeedbackPrefix.State (net P hH eps K he heads) now}
    (bits : List Bool) (neg : Bool) (ret : PhysicalReturn P hH eps K he heads u v n neg bits)
    (q : Fin 15) (y mag acc : ℝ) (w : Vec p)
    (unit : w (DivisionConsumer.h D) = 1)
    (word : w (omegaSlot D 4) = ((pass (bank P))^[n] v) (omegaSlot D 4))
    (sg : w (omegaSlot D 8) = ((pass (bank P))^[n] v) (omegaSlot D 8))
    (pc : w (PrepareSlots.pc (ReturnSlots.pl D) q) = 1)
    (src : w (omegaSlot D 18) = y) (part : w (omegaSlot D 7) = mag)
    (accum : w (omegaSlot D 22) = acc) :
    F1ReturnToNextRequest.RuntimeF5.Row D q w bits neg true y mag acc := by
  obtain ⟨h,c,_⟩ := ret.done
  have hs := h.sign
  rw [c _ ((is_scratch (bank P) 11).mpr (by decide)),add_zero] at hs
  exact ⟨unit,word.trans h.dst,sg.trans hs,pc,src,part,accum⟩

theorem lane_bound (h : Input l v m x t d s) (c : Clean l v)
    (f : v (l 13) = 0 ∨ v (l 13) = 1) (i : Fin 14) : |v (l i)| ≤ 1 := by
  have low (b : List Bool) : |encode b| ≤ 1 := by
    obtain ⟨_,_,_,_,u,w⟩ := bit_bounds b
    rwa [abs_of_nonneg u]
  have sg := h.sign
  rw [c _ ((is_scratch l 11).mpr (by decide)),add_zero] at sg
  by_cases mid : 5 ≤ i.val ∧ i.val ≤ 11
  · rw [c _ ((is_scratch l i).mpr mid)]
    norm_num
  have cases' : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 12 ∨ i = 13 := by omega
  rcases cases' with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rw [h.unit]; norm_num
  · rw [h.width]; exact low _
  · rw [h.source]; exact low _
  · rw [h.tmp]; exact low _
  · rw [h.dst]; exact low _
  · rw [sg]; split <;> norm_num
  · rcases f with hz|hz <;> rw [hz] <;> norm_num

/-- Every logical feedback boundary satisfies the caller's bound. The
four stack lengths are read from the very same scaled hidden state. -/
theorem bounded {R : ℝ} (hr : 1 ≤ R) (box : ScaleBounds.Bounded R v)
    (e : Entry l v m x s) (j : ℕ) (hj : j ≤ ticks m.length x.length) :
    ScaleBounds.Bounded R ((pass l)^[j] v) := by
  cases j with
  | zero => exact box
  | succ j =>
    intro i
    by_cases h : Outside l i
    · rw [keep _ _ _ _ h]
      exact box _
    unfold Outside at h
    push Not at h
    obtain ⟨k,rfl⟩ := h
    obtain ⟨_,_,_,_,st,_,_⟩ := within e.input (j+1)
    refine (lane_bound st (cleared l v j) ?_ k).trans hr
    obtain ⟨end',quiet⟩ := install e.input
    rcases hj.eq_or_lt with eq|lt
    · right
      rw [eq]
      exact end'.2.2
    · exact Or.inl (quiet j lt)

theorem digital (i : Fin (ReturnSlots.nl D).digitalCount) :
    Outside (bank P) (NoPELayout.digital (ReturnSlots.nl D) i) := by
  obtain ⟨lo,hi⟩ := NoPELayout.digital_range (ReturnSlots.nl D) i
  have pos : 32 ≤ NoPELayout.digitalStart (ReturnSlots.nl D) := Initialization.constant_large _
  have upper := P.later
  unfold NoPELayout.workStart NoPELayout.analogStart at upper
  refine before P _ (by omega) (by omega) ?_ ?_
  all_goals
    intro eq
    have h := congrArg Fin.val eq
    simp only [omegaSlot,NoPELayout.analog,NoPELayout.analogStart] at h
    omega

theorem shadow (i : Fin (ReturnSlots.nl D).shadowCount) :
    Outside (bank P) (NoPELayout.shadow (ReturnSlots.nl D) i) := by
  obtain ⟨lo,hi⟩ := NoPELayout.shadow_range (ReturnSlots.nl D) i
  have pos : 32 ≤ NoPELayout.digitalStart (ReturnSlots.nl D) := Initialization.constant_large _
  have upper := P.later
  unfold NoPELayout.workStart at upper
  unfold NoPELayout.shadowStart at lo
  refine before P _ (by omega) (by omega) ?_ ?_
  all_goals
    intro eq
    have h := congrArg Fin.val eq
    simp only [omegaSlot,NoPELayout.analog] at h
    omega

def remaining : Pad → ℕ
  | .write m x tmp => padTicks m.length x.length + tmp.length
  | .rewind tmp _ => tmp.length + 1
  | .ready _ => 0

theorem decreases (a : Pad) : remaining a ≤ remaining (padStep a) + 1 := by
  cases a with
  | write m x tmp =>
    cases m <;> cases x <;> simp only [remaining,padStep,List.tail_cons,
      List.length_nil,List.length_cons,padTicks,List.tail_nil] <;> omega
  | rewind t y => cases t <;> simp [remaining,padStep]
  | ready => simp [remaining,padStep]

theorem pad_lower {n : ℕ} {a : Pad} {word : List Bool}
    (h : padStep^[n] a = .ready word) : remaining a ≤ n := by
  induction n generalizing a with
  | zero =>
    change a = .ready word at h
    rw [h]
    exact le_rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply] at h
    exact (decreases a).trans (Nat.succ_le_succ (ih h))

theorem word_unique {n : ℕ} {word : List Bool}
    (h : padStep^[n] (.write m x []) = .ready word) :
    ticks m.length x.length + 1 ≤ n ∧
      word = magnitudeBits m.length (NoPECoefficientDivisionWriteback.num x) := by
  have le : padTicks m.length x.length ≤ n := pad_lower h
  have stable (i : ℕ) (w : List Bool) : padStep^[i] (.ready w) = .ready w := by
    induction i with
    | zero => rfl
    | succ i ih => rw [Function.iterate_succ_apply',ih]; rfl
  rw [← Nat.sub_add_cancel le, Function.iterate_add_apply,pad_run,stable] at h
  exact ⟨by rw [saved_tick]; exact le, (Pad.ready.inj h).symm⟩

/-- Apply to the very same witness from timed_return or Single.weight_to_word.
The consumed sign and source are exactly those left by the controller.
The empty probe saves one tick relative to the two explicit phase changes. -/
theorem delivered {α : Type} {fetch : α → Request α} {a b : α} {w : List Bool}
    {time pad : ℕ} (run : Delivered fetch a b m time pad s x w)
    (u : FeedbackPrefix.State (net P hH eps K he heads) now)
    (hk : 0 < K) {c : ℝ} (hc : 0 < c) (hu : u.hidden = c • pair v)
    (e : Entry (bank P) v m x s) :
    time + ticks m.length x.length < time + pad ∧
      PhysicalReturn P hH eps K he heads u v (ticks m.length x.length) s w := by
  obtain ⟨lt,rfl⟩ := word_unique run.2
  exact ⟨by omega,physical P hH eps K he heads u hk hc hu e⟩

open F1ReturnToNextRequest (coefficientInteger)
open DecodePrecisionSchedule (coefficientBits)
open ComputedMomentAccumulator (computedCoeff)

/-- Handoff at the raw-word boundary, with the physical suffix specialized
to that particular output. The joined prefix must realize Entry after
generating the operands and executing the signed fold on its own lanes. -/
theorem coefficient_ports {α : Type} {n b limit : ℕ} (L : BosRead.Layout p)
    (hk : BosBounds.GainBudget eps K) (r : Fin (n+1))
    {issue : α → Signal α} {I : ℕ → α → Prop} {released : α → Prop}
    (src : Source (GeneratedLoaderMomentRecords.records p eps K n) r.val b limit issue I released)
    {a : α} (ha : I 0 a) (width : List Bool) (hw : width.length = slots p (n+1)) :
    let R := GeneratedLoaderMomentRecords.records p eps K n
    let z := coefficientInteger R r.val
    ∃ time tail sg xs,
      (step issue)^[time] (.call a false [] []) = .finish tail (.ready sg xs) ∧
      released tail ∧ time ≤ allowance b (n+1) limit ∧ xs.length ≤ b+(n+1)+1 ∧
      sg = decide (z < 0) ∧ readWord (ellOf (n+1)) sg xs = computedCoeff R r.val ∧
      |(readWord (ellOf (n+1)) sg xs : ℝ) - MomentReconstruction.codeCoeff
        (ExponentialMomentNodes.momentNodes p eps K (n+1))
        (ReferenceMomentWeights.momentWeights p eps K (n+1)) r.val| <
          DecodePrecisionSchedule.precision (coefficientBits (n+1)) ∧
      ∀ {time₀ : ℕ} (u : FeedbackPrefix.State (net P hH eps K he heads) time₀)
        {c : ℝ} {v : Vec p}, 0 < c → u.hidden = c • pair v →
        Entry (bank P) v width xs sg →
        PhysicalReturn P hH eps K he heads u v (ticks width.length xs.length)
          (decide (z < 0)) (magnitudeBits (slots p (n+1)) z.natAbs) := by
  intro R z
  obtain ⟨time,tail,sg,xs,run,clean,canon,len,cost,value,err,_⟩ :=
    coefficient_ready L he hk r src ha
  have hr := to_horner R r.val p sg xs width canon value hw
  simp only [precision_eq] at hr
  refine ⟨time,tail,sg,xs,run,clean,cost,len,hr.1,value,err,?_⟩
  intro time₀ u c v hc hu entry
  have out := physical P hH eps K he heads u hk.1 hc hu entry
  rw [← (word_unique hr.2).2,hr.1] at out
  exact out

end
end Coconut.F3CoefficientRun.Install

namespace Coconut.F3CoefficientRun.Inlet

open F4ReciprocalBitStream (frame recordBit valueLE Glyph)
open NoPECoefficientDivisionTM2Writeback (Sym)
open NoPECoefficientDivisionWriteback (num)
open ParameterEvaluationPrecision (nodeBits weightBits)
open F1ReturnToNextRequest (magnitudeBits coefficientInteger)
open ComputedMomentAccumulator (computedCoeff)

/-! The C.7 length port has already lost its opening delimiter. Copy
its digits and stop marker, preserving even the original zero padding.
Only the private copy is normalized before transfer to the evaluator. -/

abbrev Tape := List Glyph
def digits (z : List Bool) : Tape := z.map recordBit ++ [3]

inductive Wire where
  | take (src temp : Tape)
  | copy (temp src dup : Tape)
  | skip (src dup : Tape)
  | out (src dup : Tape)
  | invalid

def wire : Wire → Wire
  | .take (g :: src) temp =>
    if g = 3 then .copy temp [3] [3]
    else if g.val < 2 then .take src (g :: temp) else .invalid
  | .copy (g :: temp) src dup => .copy temp (g :: src) (g :: dup)
  | .copy [] src dup => .skip src dup
  | .skip src (g :: dup) =>
    if g = 0 then .skip src dup else .out src (2 :: g :: dup)
  | .out a b => .out a b
  | _ => .invalid

def trim : List Bool → List Bool
  | false :: z => trim z
  | z => z

def zeroes : List Bool → ℕ
  | false :: z => zeroes z + 1
  | _ => 0

theorem trim_push (z : List Bool) (d : Bool) :
    trim (z ++ [d]) =
      if trim z = [] ∧ d = false then [] else trim z ++ [d] := by
  induction z with
  | nil => cases d <;> rfl
  | cons b z ih =>
    cases b
    · exact ih
    · simp [trim]

theorem value_bits (n : ℕ) : valueLE n.bits = n := by
  induction n using Nat.binaryRec' with
  | zero => simp [valueLE]
  | bit b m h ih =>
    rw [Nat.bits_append_bit m b h, valueLE, ih]
    cases b <;> simp [Nat.bit, Nat.add_comm]

theorem canon (z : List Bool) : trim z.reverse = (valueLE z).bits.reverse := by
  induction z with
  | nil => simp [trim,valueLE]
  | cons d z ih =>
    have val : valueLE (d::z) = Nat.bit d (valueLE z) := by
      cases d <;> simp [valueLE,Nat.bit,Nat.add_comm]
    rw [List.reverse_cons,trim_push,ih,val]
    by_cases hz : valueLE z = 0
    · rw [hz]; cases d <;> simp [Nat.bit]
    have hn : (valueLE z).bits ≠ [] := by
      intro eq
      have h := value_bits (valueLE z)
      rw [eq] at h
      exact hz h.symm
    rw [Nat.bits_append_bit _ _ (by simp [hz]),List.reverse_cons]
    simp [hn]

theorem take_run (z : List Bool) (t : Tape) :
    wire^[z.length+1] (.take (digits z) t) =
      .copy ((z.map recordBit).reverse ++ t) [3] [3] := by
  induction z generalizing t with
  | nil => rfl
  | cons d z ih =>
    rw [List.length_cons,Function.iterate_succ_apply,List.map_cons,List.reverse_cons,
      List.append_assoc,List.singleton_append]
    cases d <;> exact ih _

theorem copy_run (x a b : Tape) :
    wire^[x.length+1] (.copy x a b) = .skip (x.reverse ++ a) (x.reverse ++ b) := by
  induction x generalizing a b with
  | nil => rfl
  | cons d x ih =>
    rw [List.length_cons,Function.iterate_succ_apply,List.reverse_cons,List.append_assoc,
      List.append_assoc,List.singleton_append,List.singleton_append]
    exact ih _ _

theorem skip_run (z : List Bool) (a : Tape) :
    wire^[zeroes z+1] (.skip a (digits z)) = .out a (frame (trim z)) := by
  induction z with
  | nil => rfl
  | cons d z ih =>
    cases d with
    | false => rw [zeroes,Function.iterate_succ_apply]; exact ih
    | true => rfl

def pre (z : List Bool) := (zeroes z+1) + (z.length+1) + (z.length+1)

theorem inlet (z : List Bool) {n : ℕ} (hz : valueLE z.reverse = n) :
    wire^[pre z] (.take (digits z) []) = .out (digits z) (frame n.bits.reverse) := by
  have e := canon z.reverse
  rw [List.reverse_reverse,hz] at e
  rw [pre, Function.iterate_add_apply,take_run,List.append_nil,Function.iterate_add_apply,
    show z.length = (z.map recordBit).reverse.length from by simp,copy_run,
    List.reverse_reverse,← e]
  exact skip_run _ _

theorem pre_le (z : List Bool) : pre z ≤ 3*(z.length+1) := by
  have h : zeroes z ≤ z.length := by
    induction z with
    | nil => exact le_rfl
    | cons d z ih => cases d <;> simp [zeroes,ih]
  unfold pre
  omega

def space : Wire → ℕ
  | .take a b | .skip a b | .out a b => a.length + b.length
  | .copy a b c => a.length + b.length + c.length
  | .invalid => 0

theorem space_step (w : Wire) : space (wire w) ≤ space w + 1 := by
  cases w with
  | take a t =>
    cases a <;> simp [space,wire]
    split_ifs <;> simp
    omega
  | copy a b c => cases a <;> simp [space,wire]; omega
  | skip a b =>
    cases b <;> simp [space,wire]
    split_ifs <;> simp <;> omega
  | out | invalid => simp [space,wire]

theorem inlet_space (z : List Bool) (j : ℕ) (hj : j ≤ pre z) :
    space (wire^[j] (.take (digits z) [])) ≤ 4*(z.length+1) := by
  have h (w : Wire) (k : ℕ) : space (wire^[k] w) ≤ space w + k := by
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact (space_step _).trans (Nat.succ_le_succ ih)
  have b := h (.take (digits z) []) j
  have init : space (.take (digits z) []) = z.length+1 := by simp [space,digits]
  have := pre_le z
  omega

structure Port where
  scale : Tape
  nodes : Tape
  weights : Tape

/-- A renaming of ports of the fixed evaluator. Only the driver tests
done. No externally supplied cost or logical record is read at runtime. -/
structure Pins (A : Type) where
  entry : Tape → A
  step : A → A
  done : A → Bool
  output : A → Port

inductive Phase (A B : Type) where
  | inlet (w : Wire)
  | eval (saved : Tape) (e : A)
  | use (saved : Tape) (b : B)

variable {A B : Type}

def dispatch (p : Pins A) (load : Port → B) (next : B → Request B) :
    Phase A B → Request (Phase A B)
  | .inlet (.out z y) => .tick (.eval z (p.entry y))
  | .inlet w => .tick (.inlet (wire w))
  | .eval z a => if p.done a then .tick (.use z (load (p.output a))) else .tick (.eval z (p.step a))
  | .use z b =>
    match next b with
    | .tick b' => .tick (.use z b')
    | .pair b' f => .pair (.use z b') f
    | .close b' => .close (.use z b')

variable {fetch : A → Request A} {u v w : A} {a b rate : ℕ}

theorem join (h : Walk fetch u a v) (g : Walk fetch v b w) :
    Walk fetch u (a+b) w := by
  induction h with
  | refl => simpa using g
  | next e _ ih => rw [Nat.succ_add]; exact .next e (ih g)

theorem split (k : ℕ) (h : Walk fetch u a v) (hk : k ≤ a) :
    ∃ w, Walk fetch u k w ∧ Walk fetch w (a-k) v := by
  induction k generalizing a u with
  | zero => exact ⟨_,.refl,h⟩
  | succ k ih =>
    cases h with
    | refl => omega
    | next e h =>
      obtain ⟨w,h₁,h₂⟩ := ih h (by omega)
      exact ⟨w,.next e h₁,by simpa using h₂⟩

theorem partition (ts : List ℕ) (h : Walk fetch u ts.sum v)
    (ht : ∀ c ∈ ts, c ≤ rate) : Blocks fetch rate u ts v := by
  induction ts generalizing u with
  | nil => cases h; exact .nil
  | cons c ts ih =>
    rw [List.sum_cons] at h
    obtain ⟨z,f,g⟩ := split c h (by omega)
    rw [Nat.add_sub_cancel_left] at g
    exact .cons f (ht c (by simp)) (ih g (fun i hi => ht i (by simp [hi])))

/-- No extra block is charged when the evaluator already used the
entire visit count. Repartition the same single-step trace instead. -/
def widen (k : ℕ) : List ℕ → List ℕ
  | [] => [k]
  | x :: xs => (k+x)::xs

theorem widened (k : ℕ) (ts : List ℕ) {r n : ℕ} (hn : 0 < n) (len : ts.length ≤ n)
    (hi : ∀ c ∈ ts, c ≤ r) (hk : k+r ≤ rate) :
    (widen k ts).length ≤ n ∧ (widen k ts).sum = k+ts.sum ∧
    ∀ c ∈ widen k ts, c ≤ rate := by
  cases ts with
  | nil => simp [widen]; omega
  | cons d ds =>
    refine ⟨len,by simp [widen,Nat.add_assoc],?_⟩
    intro c hc
    rcases List.mem_cons.mp hc with rfl | h
    · exact (Nat.add_le_add_left (hi d (by simp)) k).trans hk
    · exact (hi _ (List.mem_cons_of_mem _ h)).trans (by omega)

variable (p : Pins A) (load : Port → B) (next : B → Request B)

theorem inlet_walk (z : List Bool) {n : ℕ} (hz : valueLE z.reverse = n) :
    Walk (dispatch p load next) (.inlet (.take (digits z) [])) (pre z+1)
      (.eval (digits z) (p.entry (frame n.bits.reverse))) := by
  let F := dispatch p load next
  have take' (x : List Bool) (t : Tape) :
      Walk F (.inlet (.take (digits x) t)) (x.length+1)
        (.inlet (.copy ((x.map recordBit).reverse ++ t) [3] [3])) := by
    induction x generalizing t with
    | nil => exact .next rfl .refl
    | cons d x ih =>
      rw [List.length_cons,List.map_cons,List.reverse_cons,List.append_assoc,List.singleton_append]
      cases d <;> exact .next rfl (ih _)
  have copy' (x a b : Tape) :
      Walk F (.inlet (.copy x a b)) (x.length+1)
        (.inlet (.skip (x.reverse ++ a) (x.reverse ++ b))) := by
    induction x generalizing a b with
    | nil => exact .next rfl .refl
    | cons d x ih =>
      rw [List.length_cons,List.reverse_cons,List.append_assoc,List.append_assoc,
        List.singleton_append,List.singleton_append]
      exact .next rfl (ih _ _)
  have skip' (x : List Bool) (a : Tape) :
      Walk F (.inlet (.skip a (digits x))) (zeroes x+1)
        (.inlet (.out a (frame (trim x)))) := by
    induction x with
    | nil => exact .next rfl .refl
    | cons d x ih =>
      cases d with
      | false => exact .next rfl ih
      | true => exact .next rfl .refl
  have h := join (take' z []) (copy' ((z.map recordBit).reverse ++ []) [3] [3])
  rw [List.append_nil,List.length_reverse,List.length_map,List.reverse_reverse] at h
  have he := canon z.reverse
  rw [List.reverse_reverse,hz] at he
  have t := join h (skip' z (digits z))
  rw [he] at t
  rw [show pre z+1 = ((z.length+1+(z.length+1))+(zeroes z+1))+1 by unfold pre; omega]
  exact join t (.next rfl .refl)

theorem eval_walk (z : Tape) (u : A) (k : ℕ)
    (h : ∀ i < k, p.done (p.step^[i] u) = false) :
    Walk (dispatch p load next) (.eval z u) k (.eval z (p.step^[k] u)) := by
  induction k generalizing u with
  | zero => exact .refl
  | succ k ih =>
    have no : p.done u = false := h 0 (by omega)
    rw [Function.iterate_succ_apply]
    exact .next (by simp [dispatch,no]) (ih (p.step u) (fun i hi => by
      simpa only [Function.iterate_succ_apply] using h (i+1) (by omega)))

def start (p : Pins A) (n : ℕ) := p.entry (frame n.bits.reverse)

/-- One actual trace, measured before the first coefficient operation.
The evaluator supplies its first-stop proof, not the output of F.3. -/
theorem evaluations {width n : ℕ} (hn : 0 < n) (z : List Bool) (hz : valueLE z.reverse = n)
    (ts : List ℕ) (count : ts.length ≤ visits width n)
    (per : ∀ i ∈ ts, i ≤ a) (budget : 3*(z.length+1)+2+a ≤ rate)
    (live : ∀ j < ts.sum, p.done (p.step^[j] (start p n)) = false)
    (stop : p.done (p.step^[ts.sum] (start p n)) = true) :
    let chunks := widen (pre z+2) ts
    let terminal := p.step^[ts.sum] (start p n)
    let F := dispatch p load next
    Blocks F rate (.inlet (.take (digits z) [])) chunks
      (.use (digits z) (load (p.output terminal))) ∧
      chunks.sum = pre z + 2 + ts.sum ∧ chunks.length ≤ visits width n ∧
      chunks.sum ≤ visits width n * rate := by
  intro chunks terminal F
  have pos : 0 < visits width n := by unfold visits; positivity
  have h := pre_le z
  obtain ⟨len,sum,bounds⟩ := widened (rate:=rate) (pre z+2) ts pos count per (by omega)
  have run := join (inlet_walk p load next z hz) (eval_walk p load next (digits z)
    (start p n) ts.sum live)
  have exit : Walk F (.eval (digits z) terminal) 1
      (.use (digits z) (load (p.output terminal))) :=
    .next (by simp [F,dispatch,terminal,stop]) .refl
  have total := join run exit
  rw [show pre z + 1 + ts.sum + 1 = chunks.sum by dsimp [chunks]; omega] at total
  have blocks := partition chunks total bounds
  exact ⟨blocks,sum,len,evaluations_time blocks len⟩

theorem use_walk (z : Tape) {b b' : B} {j : ℕ} (hw : Walk next b j b') :
    Walk (dispatch p load next) (.use z b) j (.use z b') := by
  induction hw with
  | refl => exact .refl
  | next e _ ih => exact .next (by simp [dispatch,e]) ih

theorem use_blocks (z : Tape) {b b' : B} {ts : List ℕ} (hw : Blocks next rate b ts b') :
    Blocks (dispatch p load next) rate (.use z b) ts (.use z b') := by
  induction hw with
  | nil => exact .nil
  | cons h le _ ih => exact .cons (use_walk p load next z h) le ih

def embeds (saved : Tape) (P : B → Prop) (u : Phase A B) : Prop :=
  ∃ t, u = .use saved t ∧ P t

theorem use_source (saved : Tape) {n r w cost : ℕ}
    {R : ComputedMomentAccumulator.Records (n+1)} {I : ℕ → B → Prop} {released : B → Prop}
    (h : FactorSource R r w cost next I released) :
    FactorSource R r w cost (dispatch p load next)
      (fun i => embeds saved (I i)) (embeds saved released) := by
  constructor
  · rintro j _ ⟨a,rfl,ha⟩
    obtain ⟨t,b,c,f,hb,ht,issue,valid,step⟩ := h.pair j a ha
    exact ⟨t,_,.use saved c,f,use_walk p load next saved hb,ht,
      by simp [dispatch,issue],valid,c,rfl,step⟩
  · rintro _ ⟨a,rfl,ha⟩
    obtain ⟨t,b,c,hb,ht,issue,done⟩ := h.close a ha
    exact ⟨t,_,.use saved c,use_walk p load next saved hb,ht,
      by simp [dispatch,issue],c,rfl,done⟩

/-- Each node and weight is popped from the actual framed stack. The
weight pass simultaneously pushes the fractional markers for the shift.
Only the terminal singleton pattern is wired to the constant basis. -/
inductive Reader where
  | boot (port : Port)
  | scale (src nodes weights : Tape) (s : List Bool)
  | node (s : List Bool) (ns ws : Tape) (x : List Bool)
  | weight (s : List Bool) (ns ws : Tape) (x y : List Bool) (k : List Sym)
  | row (s x y : List Bool) (k : List Sym) (ns ws : Tape)
  | discard (s x y : List Bool) (k : List Sym) (ns ws : Tape)
  | unit (q : Single.State)
  | fault

def readStep : Reader → Request Reader
  | .boot ⟨g::tail,ns,ws⟩ =>
    .tick (if g = 2 then .scale tail ns ws [] else .fault)
  | .scale (g::tail) ns ws s =>
    .tick (if g.val < 2 then .scale tail ns ws (decide (g=1) :: s)
      else if g = 3 ∧ tail = [] ∧ ns.head? = some 2 then .node s ns.tail ws [] else .fault)
  | .node s (g::tail) ws x =>
    .tick (if g.val < 2 then .node s tail ws (decide (g=1) :: x)
      else if g = 3 ∧ ws.head? = some 2 then .weight s tail ws.tail x [] [] else .fault)
  | .weight s ns (g::tail) x y k =>
    let d := decide (g = 1)
    .tick (if g.val < 2 then .weight s ns tail x (d::y) (.digit d::k)
      else if g = 3 then .row s x y k ns tail else .fault)
  | .row s x y k (g::ns) ws =>
    .tick (if g = 2 then .discard s x y k ns ws else .fault)
  | .row [] [true] y k [] [] => .tick (.unit (Single.entry y k))
  | .row s x y k [] ws => .tick (.row s x y k [] ws)
  | .discard s (_::x) y k ns ws => .tick (.discard s x y k ns ws)
  | .discard s [] (_::y) (_::k) ns ws => .tick (.discard s [] y k ns ws)
  | .discard s [] [] [] ns ws => .tick (.node s ns ws [])
  | .unit q =>
    match Single.fetch q with
    | .tick q' => .tick (.unit q')
    | .pair q' f => .pair (.unit q') f
    | .close q' => .close (.unit q')
  | _ => .tick .fault

def stream (x : List Bool) (tail : Tape) := x.map recordBit ++ 3::tail

theorem scale_run (x acc : List Bool) (ns ws : Tape) :
    Walk readStep (.scale (digits x) (2::ns) ws acc) (x.length+1)
      (.node (x.reverse ++ acc) ns ws []) := by
  induction x generalizing acc with
  | nil => exact .next rfl .refl
  | cons d x ih =>
    rw [List.length_cons,List.reverse_cons,List.append_assoc,List.singleton_append]
    cases d <;> exact .next rfl (ih _)

theorem node_run (s x acc : List Bool) (ns ws : Tape) :
    Walk readStep (.node s (stream x ns) (2::ws) acc) (x.length+1)
      (.weight s ns ws (x.reverse ++ acc) [] []) := by
  induction x generalizing acc with
  | nil => exact .next rfl .refl
  | cons d x ih =>
    rw [List.length_cons,List.reverse_cons,List.append_assoc,List.singleton_append]
    cases d <;> exact .next rfl (ih _)

theorem weight_run (s x y acc : List Bool) (k : List Sym) (ns ws : Tape) :
    Walk readStep (.weight s ns (stream y ws) x acc k) (y.length+1)
      (.row s x (y.reverse ++ acc) (y.reverse.map Sym.digit ++ k) ns ws) := by
  induction y generalizing acc k with
  | nil => exact .next rfl .refl
  | cons d y ih =>
    rw [List.length_cons,List.reverse_cons,List.append_assoc,List.singleton_append,
      List.map_append,List.append_assoc,List.map_singleton,List.singleton_append]
    cases d <;> exact .next rfl (ih _ _)

theorem front (s x y : List Bool) (ns ws : Tape) :
    Walk readStep
      (.boot ⟨frame s.reverse,frame x.reverse ++ ns,frame y.reverse ++ ws⟩)
      (s.length+x.length+y.length+4)
      (.row s x y (y.map Sym.digit) ns ws) := by
  have hs := scale_run s.reverse [] (stream x.reverse ns) (2::stream y.reverse ws)
  have hx := node_run s x.reverse [] ns (stream y.reverse ws)
  have hy := weight_run s x y.reverse [] [] ns ws
  simp only [List.length_reverse,List.reverse_reverse,List.append_nil] at hs hx hy
  have h := join (join hs hx) hy
  rw [show s.length+x.length+y.length+4 =
    (s.length+1+(x.length+1)+(y.length+1))+1 by omega]
  refine .next ?_ h
  simp [readStep,frame,digits,stream]

theorem num_value (x : List Bool) : num x = valueLE x := by
  induction x with
  | nil => rfl
  | cons d x ih =>
    rw [NoPECoefficientMultiplyCarry.num_cons,ih,valueLE]
    cases d <;> rfl

def injectUnit (I : Single.State → Prop) (v : Reader) : Prop :=
  ∃ s, v = .unit s ∧ I s

theorem unit_walk {u v : Single.State} {k : ℕ} (h : Walk Single.fetch u k v) :
    Walk readStep (.unit u) k (.unit v) := by
  induction h with
  | refl => exact .refl
  | next e _ ih => exact .next (by simp [readStep,e]) ih

theorem unit_source {width : ℕ} {eps K : ℚ} (y : List Bool)
    (hy : valueLE y = (GeneratedLoaderMomentRecords.records width eps K 0).weightNumerators 0)
    (hk : y.length = (GeneratedLoaderMomentRecords.records width eps K 0).weightBits 0) :
    let k := y.map Sym.digit
    FactorSource (GeneratedLoaderMomentRecords.records width eps K 0) 0 (Single.width y k) 13
      readStep (fun j => injectUnit (Single.inv y k j)) (· = .unit .empty) := by
  intro k
  have h := Single.single_source width eps K y y ((num_value y).trans hy) hk
  constructor
  · rintro j _ ⟨a,rfl,ha⟩
    obtain ⟨t,b,c,f,hb,ht,issue,valid,step⟩ := h.pair j a ha
    exact ⟨t,_,.unit c,f,unit_walk hb,ht,by simp [readStep,issue],valid,c,rfl,step⟩
  · rintro _ ⟨a,rfl,ha⟩
    obtain ⟨t,b,c,hb,ht,issue,done⟩ := h.close a ha
    exact ⟨t,_,.unit c,unit_walk hb,ht,by simp [readStep,issue],congrArg Reader.unit done⟩

def run (p : Pins A) := dispatch p Reader.boot readStep

def singlePort (y : List Bool) : Port :=
  ⟨frame [],frame [true],frame y.reverse⟩

theorem single_front (y : List Bool) :
    Walk readStep (.boot (singlePort y)) (y.length+6)
      (.unit (Single.entry y (y.map Sym.digit))) := by
  have h := front [] [true] y [] []
  simp only [List.length_nil,List.length_cons,List.reverse_nil,List.reverse_singleton,
    List.append_nil] at h
  rw [show y.length+6 = (0+(0+1)+y.length+4)+1 by omega]
  exact join h (.next rfl .refl)

def ready (z : List Bool) (y : List Bool) : Phase A Reader :=
  .use (digits z) (.unit (Single.entry y (y.map Sym.digit)))

def freed (z : List Bool) : Phase A Reader := .use (digits z) (.unit .empty)

/-- From the internal register carrying the first weight, produce an
actual signed word on the *same* request machine, returning to its
saved length. Markers are the second copy produced by weight_run. -/
theorem single_tail {width : ℕ} (L : BosRead.Layout width)
    {eps K : ℚ} (heps : 0 < eps) (hK : BosBounds.GainBudget eps K) (z y : List Bool)
    (hy : valueLE y = (GeneratedLoaderMomentRecords.records width eps K 0).weightNumerators 0)
    (hk : y.length = (GeneratedLoaderMomentRecords.records width eps K 0).weightBits 0) :
    let R := GeneratedLoaderMomentRecords.records width eps K 0
    let q := coefficientInteger R 0
    let w := Single.width y (y.map Sym.digit)
    ∃ t s raw, Delivered (run p) (ready z y) (freed z) (List.replicate 17 false) t
      (padTicks 17 raw.length) s raw (magnitudeBits 17 q.natAbs) ∧
      s = decide (q < 0) ∧ readWord 13 s raw = computedCoeff R 0 ∧
      t ≤ allowance (dividerSpan w) 1 (bridgeCap w+13) ∧ raw.length ≤ dividerSpan w + 2 := by
  intro R q w
  have hp : 0 < width := by have := L.room; omega
  have B := SourcedReferenceLoader.recordBounds L heps hK
    (GeneratedLoaderMomentRecords.generatedEvaluationBounds (n := 0) L heps hK)
  have h := linked (use_source p Reader.boot readStep (digits z)
    (unit_source y hy hk)) (records_valid hp B).2
  obtain ⟨t, endState, s, raw, exec, hr, hc, hw, ht, he, _⟩ :=
    coefficient_ready L heps hK (0 : Fin 1) h (a := .pull (ready z y))
      ⟨_,rfl,_,rfl,rfl⟩
  have eq : endState = .pull (freed z) := by
    cases endState with
    | pull a =>
      obtain ⟨b,hb,eq⟩ := hr
      change b = .unit .empty at eq
      rw [hb,eq]
      rfl
    | _ => contradiction
  subst endState
  have el : ellOf 1 = 13 := by
    rw [ellOf, (DecodePrecisionSchedule.single_input_exponents width).2.1]
  have ha := (DecodePrecisionSchedule.single_input_exponents width).2.2
  have pad := to_horner R 0 width s raw (List.replicate 17 false) hc he (by rw [el, ha]; rfl)
  simp only [List.length_replicate,precision_eq,el,ha] at pad
  exact ⟨t,s,raw,⟨exec,pad.2⟩,pad.1,by rw [← el]; exact he,ht,by unfold w; omega⟩

/-- The absent D.3 implementation must instantiate the first-stop
facts below from its own entry. This splice never restarts the control,
injects a quotient, or skips the node and scale records at n=1. -/
theorem single_run {width : ℕ} (L : BosRead.Layout width)
    {eps K : ℚ} (heps : 0 < eps) (hK : BosBounds.GainBudget eps K)
    (z : List Bool) (hz : valueLE z.reverse = 1)
    (ts : List ℕ) (count : ts.length ≤ visits width 1)
    (per : ∀ i ∈ ts, i ≤ a) (budget : 3*(z.length+1)+2+a ≤ rate)
    (live : ∀ j < ts.sum, p.done (p.step^[j] (start p 1)) = false)
    (stop : p.done (p.step^[ts.sum] (start p 1)) = true)
    (y : List Bool) (ports : p.output (p.step^[ts.sum] (start p 1)) = singlePort y)
    (hy : valueLE y = (GeneratedLoaderMomentRecords.records width eps K 0).weightNumerators 0)
    (hk : y.length = (GeneratedLoaderMomentRecords.records width eps K 0).weightBits 0) :
    let R := GeneratedLoaderMomentRecords.records width eps K 0
    let q := coefficientInteger R 0
    let w := Single.width y (y.map Sym.digit)
    let nodeWeight := pre z + 2 + ts.sum
    ∃ t s raw, Delivered (run p) (.inlet (.take (digits z) [])) (freed z)
      (List.replicate 17 false) (t + (y.length+6) + nodeWeight)
      (padTicks 17 raw.length) s raw (magnitudeBits 17 q.natAbs) ∧
      s = decide (q < 0) ∧ readWord 13 s raw = computedCoeff R 0 ∧
      nodeWeight ≤ visits width 1 * rate ∧
      t ≤ allowance (dividerSpan w) 1 (bridgeCap w+13) ∧ raw.length ≤ dividerSpan w + 2 := by
  intro R q w nodeWeight
  obtain ⟨blocks,elapsed,_,cost⟩ := evaluations p Reader.boot readStep (Nat.zero_lt_succ 0)
    z hz ts count per budget live stop
  have preRun := (blocks_run blocks).1
  rw [ports,elapsed] at preRun
  have pull := walk_run (use_walk p Reader.boot readStep (digits z) (single_front y))
  obtain ⟨t,s,raw,⟨exec,pad⟩,sign,val,ht,len⟩ := single_tail p L heps hK z y hy hk
  rw [elapsed] at cost
  refine ⟨t,s,raw,⟨?_,pad⟩,sign,val,cost,ht,len⟩
  unfold run nodeWeight
  rw [Function.iterate_add_apply,preRun,Function.iterate_add_apply,pull]
  exact exec

/-- The specification uses lists to index cuts of the actual two record
tapes. No instruction builds such a list or selects a row by array lookup. -/
abbrev Pair := List Bool × List Bool

def pack (pick : Pair → List Bool) (rows : List Pair) :=
  rows.flatMap fun r => frame (pick r).reverse

def skipCost (rows : List Pair) :=
  (rows.map fun r => 2 * (r.1.length + r.2.length + 2)).sum

theorem discard (s x y : List Bool) (ns ws : Tape) :
    Walk readStep (.discard s x y (y.map Sym.digit) ns ws) (x.length+y.length+1)
      (.node s ns ws []) := by
  induction x with
  | nil =>
    induction y with
    | nil => exact .next rfl .refl
    | cons d y ih =>
      simp only [List.length_cons] at ih ⊢
      exact .next rfl ih
  | cons d x ih =>
    rw [List.length_cons,Nat.succ_add]
    exact .next rfl ih

theorem seek (s x y : List Bool) (prior : List Pair) (ns ws : Tape) :
    Walk readStep
      (.node s ((pack Prod.fst prior ++ frame x.reverse ++ ns).tail)
        (pack Prod.snd prior ++ frame y.reverse ++ ws) [])
      (skipCost prior + (x.length+y.length+2))
      (.row s x y (y.map Sym.digit) ns ws) := by
  have pair (a b : List Bool) (ns ws : Tape) :
      Walk readStep (.node s (stream a.reverse ns) (frame b.reverse ++ ws) [])
        (a.length+b.length+2) (.row s a b (b.map Sym.digit) ns ws) := by
    have i := node_run s a.reverse [] ns (stream b.reverse ws)
    have j := weight_run s a b.reverse [] [] ns ws
    simp only [List.length_reverse,List.reverse_reverse,List.append_nil] at i j
    rw [show a.length+b.length+2 = a.length+1+(b.length+1) by omega]
    simpa only [frame,List.cons_append,List.append_assoc,List.nil_append,stream]
      using join i j
  induction prior with
  | nil =>
    simpa [pack,skipCost,frame,stream] using pair x y ns ws
  | cons r rs ih =>
    let t := pack Prod.fst rs ++ frame x.reverse ++ ns
    let u := pack Prod.snd rs ++ frame y.reverse ++ ws
    have hd : t.head? = some 2 := by
      cases rs <;> simp [t,pack,frame]
    obtain ⟨ds,eq⟩ := List.head?_eq_some_iff.mp hd
    have burn : Walk readStep (.row s r.1 r.2 (r.2.map Sym.digit) t u)
        (r.1.length+r.2.length+2) (.node s t.tail u []) := by
      rw [eq]
      exact .next (by simp [readStep]) (discard _ _ _ _ _)
    have all := join (join (pair r.1 r.2 t u) burn) ih
    have time : skipCost (r::rs) + (x.length+y.length+2) =
        r.1.length+r.2.length+2+(r.1.length+r.2.length+2)+
          (skipCost rs + (x.length+y.length+2)) := by
      simp only [skipCost,List.map_cons,List.sum_cons]
      omega
    rw [time]
    simpa only [t,u,pack,List.flatMap_cons,frame,stream,List.append_assoc,List.cons_append,
      List.tail_cons,List.nil_append] using all

theorem select (s x y : List Bool) (prior : List Pair) (ns ws : Tape) :
    Walk readStep (.boot ⟨frame s.reverse,pack Prod.fst prior ++ frame x.reverse ++ ns,
      pack Prod.snd prior ++ frame y.reverse ++ ws⟩)
      (s.length+skipCost prior+x.length+y.length+4)
      (.row s x y (y.map Sym.digit) ns ws) := by
  let t := pack Prod.fst prior ++ frame x.reverse ++ ns
  have hd : t.head? = some 2 := by cases prior <;> simp [t,pack,frame]
  obtain ⟨ds,eq⟩ := List.head?_eq_some_iff.mp hd
  have start' (ws : Tape) : Walk readStep (.boot ⟨frame s.reverse,t,ws⟩) (s.length+2)
      (.node s t.tail ws []) := by
    have h := scale_run s.reverse [] ds ws
    simp only [List.length_reverse,List.reverse_reverse,List.append_nil] at h
    rw [eq]
    exact .next rfl h
  rw [show s.length+skipCost prior+x.length+y.length+4 =
    s.length+2+(skipCost prior+(x.length+y.length+2)) by omega]
  exact join (start' _) (seek s x y prior ns ws)

/-- Reserve the inlet in the same scan rate as the evaluator. The
spelling bound concerns the actual C.7 word, including high zeroes. -/
theorem scan_rate {n c r ρ : ℕ} (z : List Bool)
    (size : z.length ≤ c * Nat.clog 2 (n+2)) (slack : 3*c+5+r ≤ ρ) :
    3*(z.length+1)+2+r*(n+2)^4*Nat.clog 2 (n+2) ≤ ρ*(n+2)^4*Nat.clog 2 (n+2) := by
  let L := Nat.clog 2 (n+2)
  have e : 0 < L := (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr (by simp; omega)
  have a : 3*(z.length+1)+2 ≤ (3*c+5)*L := by
    change z.length ≤ c*L at size
    rw [Nat.add_mul, Nat.mul_assoc]
    omega
  have b : 3*c+5 ≤ (3*c+5)*(n+2)^4 :=
    Nat.le_mul_of_pos_right _ (by positivity)
  exact (Nat.add_le_add (a.trans (Nat.mul_le_mul_right _ b)) le_rfl).trans
    (by rw [← Nat.add_mul,← Nat.add_mul]; gcongr)

end Coconut.F3CoefficientRun.Inlet

namespace Coconut.F3CoefficientRun.Restore

/-! Locate the actual pre-trim state of any completed controller trace.
The witness also pins the suffix length, even when the trace idled at
ready. The suffix is charged inside the existing controller time. -/

def left : Finish → ℕ
  | .trim _ t | .restore _ t _ => t.length+1
  | _ => 0

theorem left_step (w : Finish) : left w ≤ left (finishStep w) + 1 := by
  cases w with
  | trim s t =>
    cases t with
    | nil => exact le_rfl
    | cons b t => cases b <;> exact le_rfl
  | restore s t dst => cases t <;> exact le_rfl
  | _ => exact Nat.zero_le _

theorem left_run {w : Finish} {n : ℕ} {z : Bool} {x : List Bool}
    (h : finishStep^[n] w = .ready z x) : left w ≤ n := by
  induction n generalizing w with
  | zero =>
    change w = .ready z x at h
    rw [h]
    exact le_rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply] at h
    exact (left_step w).trans (Nat.succ_le_succ (ih h))

variable {α : Type}

def early : Control α → Prop
  | .finish _ (.trim _ _) | .finish _ (.restore _ _ _) | .finish _ (.ready _ _) => False
  | _ => True

theorem advance (issue : α → Signal α) {w : Control α} (h : early w) :
    early (step issue w) ∨ ∃ a s t, step issue w = .finish a (.trim s t) := by
  cases w with
  | call a s x k =>
    left
    simp only [step]
    cases issue a <;> trivial
  | row a r =>
    left
    cases r <;> simp [step,early]
    rename_i k g
    cases g <;> trivial
  | finish a f =>
    cases f with
    | drop s x k => left; cases k <;> trivial
    | convert s c x tmp =>
      cases x with
      | nil => exact Or.inr ⟨a,s,c::tmp,rfl⟩
      | cons d ds => exact Or.inl trivial
    | _ => contradiction

theorem locate (issue : α → Signal α) {u : Control α} {a : α} {n : ℕ} {z : Bool}
    {x : List Bool} (start : early u)
    (h : (step issue)^[n] u = .finish a (.ready z x)) :
    ∃ i s t, (step issue)^[i] u = .finish a (.trim s t) ∧
      i+(t.length+1) ≤ n ∧ finishStep^[t.length+1] (.trim s t) = .ready z x := by
  induction n generalizing u with
  | zero =>
    change u = _ at h
    subst u
    contradiction
  | succ n ih =>
    rw [Function.iterate_succ_apply] at h
    rcases advance issue start with next | ⟨b,s,t,eq⟩
    · obtain ⟨i,sign,tmp,entry,le,done⟩ := ih next h
      exact ⟨i+1,sign,tmp,by rw [Function.iterate_succ_apply,entry], by omega,done⟩
    rw [eq,finish_lift] at h
    obtain ⟨rfl,run⟩ := Control.finish.inj h
    have le : t.length+1 ≤ n := left_run run
    obtain ⟨z',x',done,_⟩ := trim_run s t
    rw [← Nat.sub_add_cancel le, Function.iterate_add_apply,done,
      Function.iterate_fixed (show finishStep (.ready z' x') = .ready z' x' from rfl)] at run
    exact ⟨1,s,t,eq,by omega,done.trans run⟩

open FiniteCircuit hiding encode
open F4EncodedPopGate (encode)
open Install (Bank live high)
noncomputable section
variable {p : ℕ} (l : Bank p)

/-- The high-to-low temporary occupies lane 3 and the partial result
lane 2. The actual width tape is never moved. The stop for the caller
is 10. The next program overwrites this temporary on its first tag. -/
def src : F4PopTagGroup.Layout p :=
  ⟨l 0,l 3,l 5,l 6,by simp,by simp,by simp,by simp,by simp,by simp⟩
def dst : F4PopTagGroup.Layout p :=
  ⟨l 0,l 2,l 7,l 8,by simp,by simp,by simp,by simp,by simp,by simp⟩

def active := basis (l 5) + basis (l 6)
def writing := basis (l 7) + basis (l 8)

def turn : Groups.Group p 6 where
  A i := if i = l 3 then (10 : ℚ) • basis (l 3) - active l - basis (l 6)
    else if i = l 2 then basis (l 2) + (1/5 : ℚ) • basis (l 6)
    else if i = l 5 ∨ i = l 6 ∨ i = l 7 ∨ i = l 8 ∨ i = l 10 then 0
    else basis i
  C := ![basis (l 5) + writing l - basis (l 0), basis (l 2) + active l - basis (l 0),
    basis (l 11) - active l - writing l, basis (l 0) - active l,0,0]
  D i := if i = l 2 then (1/10:ℚ) • (basis 0 - (9:ℚ) • basis 1)
    else if i = l 11 then -basis 2 else if i = l 10 then basis 3 else 0

def groups := [F4PopTagGroup.gate (src l),F4PopTagGroup.gate (dst l),turn l]

def pass := Groups.run (groups l)

def sign (s : Bool) : ℝ := if s then 1 else 0

structure Core (v : Vec p) (t d : List Bool) (s : Bool) : Prop where
  unit : v (l 0) = 1
  src : v (l 3) = encode t
  dst : v (l 2) = encode d
  neg : v (l 11) = sign s

structure Tagged (v : Vec p) (t d : List Bool) (s : Bool) : Prop extends Core l v t d s where
  a : v (l 5) + v (l 6) = live t
  b : v (l 6) = high t
  c : v (l 7) + v (l 8) = live d

def tags (v : Vec p) :=
  Groups.eval (F4PopTagGroup.gate (dst l)) (Groups.eval (F4PopTagGroup.gate (src l)) v)

def Outside (i : Fin p) : Prop :=
  i ≠ l 2 ∧ i ≠ l 3 ∧ i ≠ l 5 ∧ i ≠ l 6 ∧ i ≠ l 7 ∧ i ≠ l 8 ∧ i ≠ l 10 ∧ i ≠ l 11

def Clean (v : Vec p) := ∀ j : Fin 14, 5 ≤ j.val → j.val ≤ 8 → v (l j) = 0

theorem keep_pass (v : Vec p) (i : Fin p) (hi : Outside l i) :
    pass l v i = v i := by
  obtain ⟨h2,h3,h5,h6,h7,h8,h10,h11⟩ := hi
  have tag (L : F4PopTagGroup.Layout p) (u : Vec p) (hz : i ≠ L.zero) (ho : i ≠ L.one) :
      Groups.eval (F4PopTagGroup.gate L) u i = u i := by
    have ha : (F4PopTagGroup.gate L).A i = basis i := by
      funext j
      simp [F4PopTagGroup.gate,hz,ho,basis,eq_comm]
    have hd : (F4PopTagGroup.gate L).D i = 0 := by
      funext j
      simp [F4PopTagGroup.gate,hz,ho]
    change dot ((F4PopTagGroup.gate L).A i) u + dot ((F4PopTagGroup.gate L).D i) _ = _
    simp [ha,hd]
  have last (w : Vec p) : Groups.eval (turn l) w i = w i := by
    change dot ((turn l).A i) w + dot ((turn l).D i) _ = _
    simp [turn,h2,h3,h5,h6,h7,h8,h10,h11]
  unfold pass groups
  simp only [Groups.run,last]
  rw [tag (dst l) _ h7 h8,tag (src l) _ h5 h6]

theorem keep (v : Vec p) (j : ℕ) (i : Fin p) (hi : Outside l i) :
    ((pass l)^[j] v) i = v i := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply',keep_pass _ _ _ hi,ih]

theorem clear (v : Vec p) : Clean l (pass l v) := by
  intro j lo hi
  have h : j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 := by omega
  change dot ((turn l).A (l j)) (tags l v) + dot ((turn l).D (l j)) _ = _
  rcases h with rfl|rfl|rfl|rfl <;> simp +decide [turn]

variable {l} {v : Vec p} {t d : List Bool} {s : Bool}

theorem tag (h : Core l v t d s) : Tagged l (tags l v) t d s := by
  let a := Groups.eval (F4PopTagGroup.gate (src l)) v
  have A (i : Fin 14) (hi : i ≠ 5) (hj : i ≠ 6) : a (l i) = v (l i) :=
    F4PopTagGroup.preserves (src l) v h.unit _ (by simpa [src]) (by simpa [src])
  have ha := (A 0 (by decide) (by decide)).trans h.unit
  have B (i : Fin 14) (hi : i ≠ 7) (hj : i ≠ 8) : tags l v (l i) = a (l i) :=
    F4PopTagGroup.preserves (dst l) a ha _ (by simpa [dst]) (by simpa [dst])
  have g := Install.tags (src l) v h.unit t h.src
  have f := Install.tags (dst l) a ha d ((A 2 (by decide) (by decide)).trans h.dst)
  refine ⟨⟨?_,?_,?_,?_⟩,?_,?_,f.1⟩
  all_goals simp (disch:=decide) only [B]
  all_goals first | exact g.1 | exact g.2 | skip
  all_goals simp (disch:=decide) only [A,h.unit,h.src,h.dst,h.neg]

def word (t d : List Bool) :=
  encode d + 1/5 * high t + 1/10 *
    (relu (live t - high t + live d - 1) - 9 * relu (encode d + live t - 1))

def pol (s : Bool) (t d : List Bool) :=
  sign s - relu (sign s - live t - live d)

set_option maxHeartbeats 700000 in
theorem action (h : Tagged l v t d s) {d' : List Bool} {s' : Bool}
    (hd : word t d = encode d') (hs : pol s t d = sign s') :
    Core l (Groups.eval (turn l) v) t.tail d' s' ∧
      Groups.eval (turn l) v (l 10) = relu (1-live t) := by
  have eq (i : Fin 14) : Groups.eval (turn l) v (l i) =
      dot ((turn l).A (l i)) v + dot ((turn l).D (l i))
        (fun j => relu (dot ((turn l).C j) v)) := rfl
  have z : v (l 5) = live t - high t := by linarith [h.a,h.b]
  refine ⟨⟨?_,?_,?_,?_⟩,?_⟩
  all_goals simp only [eq]
  all_goals simp +decide only [turn,active,writing,l.injective.eq_iff,↓reduceIte,
    dot_add,dot_smul,dot_basis,dot_sub,dot_zero,dot_neg,add_zero,zero_add]
  all_goals simp [h.unit,h.src,h.dst,h.neg,h.a,h.c,-smul_add]
  all_goals norm_num [h.unit,h.src,h.dst,h.neg,h.a,h.c,-smul_add]
  · simpa [h.b] using Install.pop t
  · simpa [word,h.b,z] using hd
  · simpa [pol,sub_eq_add_neg] using hs

def push (b : Bool) (d : List Bool) := if b = false ∧ d = [] then [] else b::d
def finalSign (s : Bool) (d : List Bool) := if d = [] then false else s

def current (s : Bool) (t d : List Bool) :=
  if d = [] then Finish.trim s t else Finish.restore s t d

theorem current_cons (s b : Bool) (t d : List Bool) :
    finishStep (current s (b::t) d) = current s t (push b d) := by
  cases d <;> cases b <;> rfl

theorem current_nil (s : Bool) (d : List Bool) :
    finishStep (current s [] d) = .ready (finalSign s d) d := by cases d <;> rfl

theorem sign_box (s : Bool) : 0 ≤ sign s ∧ sign s ≤ 1 := by
  cases s <;> norm_num [sign]

theorem pop (b : Bool) (h : Core l v (b::t) d s) :
    Core l (pass l v) t (push b d) s ∧ pass l v (l 10) = 0 := by
  have live' : live (b::t) = 1 := by simp [live]
  have e := (Install.bit_bounds d).2.2.2.2.1
  have pol' : pol s (b::t) d = sign s := by
    rw [pol, live',relu_of_nonpos (by linarith [(sign_box s).2,(Install.bit_bounds d).2.2.1]),sub_zero]
  have word' : word (b::t) d = encode (push b d) := by
    rw [word,live',relu_of_nonneg (by linarith : 0 ≤ encode d + 1 - 1)]
    cases d with
    | nil => cases b <;> norm_num [push,high,live,top,Install.push,encode,Stack.encode,
        F4EncodedPopGate.glyph,Stack.digit,Stack.base,relu]
    | cons q qs =>
      have k : live (q::qs) = 1 := by simp [live]
      rw [k,show push b (q::qs) = b::q::qs by simp [push], Install.push b (q::qs)]
      cases b <;> norm_num [high,top,relu] <;> ring
  obtain ⟨next,probe⟩ := action (tag h) word' pol'
  rw [live'] at probe
  exact ⟨next,by simpa [relu] using! probe⟩

theorem last (h : Core l v [] d s) :
    Core l (pass l v) [] d (finalSign s d) ∧ pass l v (l 10) = 1 := by
  have e := (Install.bit_bounds d).2.2.2.2.2
  have pol' : pol s [] d = sign (finalSign s d) := by
    rw [pol,show live [] = 0 from rfl,sub_zero]
    by_cases u : d = []
    · subst d
      rw [show live [] = 0 from rfl,sub_zero,relu_of_nonneg (sign_box s).1,sub_self]
      rfl
    rw [show live d = 1 by simp [live,u],relu_of_nonpos (by linarith [(sign_box s).2])]
    simp [finalSign,u]
  have word' : word [] d = encode d := by
    simp only [word,show live [] = 0 from rfl,show high [] = 0 from rfl,
      zero_add,sub_zero,add_zero,relu_of_nonpos (by linarith [(Install.bit_bounds d).2.2.2.1] :
        live d - 1 ≤ 0),relu_of_nonpos (by linarith : encode d - 1 ≤ 0)]
    ring
  obtain ⟨next,probe⟩ := action (tag h) word' pol'
  exact ⟨next,by simpa [live,relu] using! probe⟩

theorem suffix (h : Core l v t d s) {z : Bool} {x : List Bool}
    (eq : finishStep^[t.length+1] (current s t d) = .ready z x) :
    let w := (pass l)^[t.length+1] v
    Core l w [] x z ∧ w (l 10) = 1 ∧
      ∀ j < t.length, ((pass l)^[j+1] v) (l 10) = 0 := by
  induction t generalizing d v with
  | nil =>
    change finishStep (current s [] d) = _ at eq
    rw [current_nil] at eq
    cases eq
    exact ⟨(last h).1,(last h).2,fun _ u => (Nat.not_lt_zero _ u).elim⟩
  | cons b t ih =>
    rw [List.length_cons,Function.iterate_succ_apply,current_cons] at eq
    obtain ⟨ha,hb⟩ := pop b h
    obtain ⟨hd,hf,quiet⟩ := ih ha eq
    simp only [List.length_cons]
    rw [Function.iterate_succ_apply]
    refine ⟨hd,hf,?_⟩
    rintro (_|j) hj
    · exact hb
    rw [Function.iterate_succ_apply]
    exact quiet _ (by omega)

theorem lane (h : Core l v t d s) (c : Clean l v)
    (f : v (l 10) = 0 ∨ v (l 10) = 1)
    (i : Fin p) (hi : ¬ Outside l i) : |v i| ≤ 1 := by
  have low (b : List Bool) : |encode b| ≤ 1 := by
    obtain ⟨_,_,_,_,u,w⟩ := Install.bit_bounds b
    rwa [abs_of_nonneg u]
  unfold Outside at hi
  simp only [not_and_or,ne_eq,not_not] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rw [h.dst]; exact low _
  · rw [h.src]; exact low _
  · rw [c 5 (by decide) (by decide)]; norm_num
  · rw [c 6 (by decide) (by decide)]; norm_num
  · rw [c 7 (by decide) (by decide)]; norm_num
  · rw [c 8 (by decide) (by decide)]; norm_num
  · rcases f with hf|hf <;> rw [hf] <;> norm_num
  · rw [h.neg,abs_of_nonneg (sign_box _).1]; exact (sign_box _).2

theorem bounded (h : Core l v t d s) (box : ScaleBounds.Bounded 1 v) (j : ℕ) :
    ScaleBounds.Bounded 1 ((pass l)^[j] v) := by
  induction j generalizing v t d s with
  | zero => exact box
  | succ j ih =>
    have up {x y : List Bool} {b : Bool} (hc : Core l (pass l v) x y b)
        (f : pass l v (l 10) = 0 ∨ pass l v (l 10) = 1) :
        ScaleBounds.Bounded 1 (pass l v) := by
      intro i
      by_cases hi : Outside l i
      · rw [keep_pass _ _ _ hi]; exact box i
      exact lane hc (clear l v) f i hi
    rw [Function.iterate_succ_apply]
    cases t with
    | nil => exact ih (last h).1 (up (last h).1 (Or.inr (last h).2))
    | cons b t => exact ih (pop b h).1 (up (pop b h).1 (Or.inl (pop b h).2))

/-- Physical predecessor of Install.Entry. The input magnitude has
not been trimmed or reversed. Lane 1 is the very tape retained for
the subsequent consumer. No padded answer is present. -/
structure Start (l : Bank p) (v : Vec p) (marks t : List Bool) (s : Bool) : Prop where
  core : Core l v t [] s
  markers : v (l 1) = encode marks
  out : v (l 4) = 0
  stop : v (l 10) = 0
  dest : v (l 12) = 0
  flag : v (l 13) = 0

theorem to_entry {marks src : List Bool} {neg : Bool}
    (h : Start l v marks t s) (box : ScaleBounds.Bounded 1 v)
    (eq : finishStep^[t.length+1] (.trim s t) = .ready neg src) :
    let k := t.length+1
    let y := (Groups.run (groups l))^[k] v
    (∀ j < k, let x := (Groups.run (groups l))^[j] v
      ScaleBounds.Bounded 1 x ∧ x (l 10) = 0) ∧
    ScaleBounds.Bounded 1 y ∧ y (l 10) = 1 ∧ Install.Entry l y marks src neg ∧
    (∀ j i, Outside l i → ((Groups.run (groups l))^[j] v) i = v i) := by
  intro k y
  obtain ⟨c,hf,quiet⟩ := suffix h.core eq
  refine ⟨?_,bounded h.core box _,hf,?_,fun j i hi => keep _ _ j i hi⟩
  · intro j hj
    refine ⟨bounded h.core box _,?_⟩
    cases j with
    | zero => exact h.stop
    | succ j => exact quiet j (by unfold k at hj; omega)
  · exact ⟨c.unit,(keep l v k (l 1) (by simp +decide [Outside])).trans h.markers,c.dst,c.src,
      (keep l v k (l 4) (by simp +decide [Outside])).trans h.out,c.neg,
      (keep l v k (l 12) (by simp +decide [Outside])).trans h.dest,
      (keep l v k (l 13) (by simp +decide [Outside])).trans h.flag⟩

/-- Time and bit identity for the very same trace that Deployed.install
consumes. Use the first conjunct of to_entry as the validity argument
of local_steps. Its projected endpoint supplies the next input. -/
theorem from_delivered {fetch : α → Request α} {a b : α}
    {marks raw word : List Bool} {time pad : ℕ} {neg : Bool}
    (h : Delivered fetch a b marks time pad neg raw word) :
    ∃ i s t, (step (link fetch))^[i] (.call (.pull a) false [] []) =
        .finish (.pull b) (.trim s t) ∧
      i+(t.length+1) ≤ time ∧
      i+(t.length+1)+Install.ticks marks.length raw.length < time+pad ∧
      finishStep^[t.length+1] (.trim s t) = .ready neg raw ∧
      ∀ {p : ℕ} (l : Bank p) (v : Vec p), Start l v marks t s → ScaleBounds.Bounded 1 v →
        let y := (Groups.run (groups l))^[t.length+1] v
        Install.Entry l y marks raw neg ∧
        Install.Output l ((Groups.run (Install.groups l))^[Install.ticks marks.length raw.length] y)
          word neg := by
  obtain ⟨i,sg,tmp,atTrim,le,eq⟩ := locate (link fetch) (u := .call (.pull a) false [] [])
    (by trivial) h.1
  obtain ⟨plt,hw⟩ := Install.word_unique h.2
  refine ⟨i,sg,tmp,atTrim,le,by omega,eq,?_⟩
  intro q l v start bounds y
  have entry := (to_entry start bounds eq).2.2.2.1
  rw [hw]
  exact ⟨entry,(Install.install entry.input).1⟩

end
end Coconut.F3CoefficientRun.Restore

namespace Coconut.F3CoefficientRun.Reserved

open F4PaperLayoutTransport (Layout omegaSlot)

variable {p : ℕ} {D : Layout p} (P : Install.Place D)

/-- The placement leaves the first work cell free even at base =
workStart. Lane zero is the public unit. Every other private lane
has strictly positive offset. This also protects the init flag. -/
theorem outside (i : Fin p)
    (hi : i.val = NoPELayout.workStart (ReturnSlots.nl D) ∨ i.val = 6) :
    Install.Outside (Install.bank P) i := by
  have hw := P.later
  have h₁ := (NoPELayout.analog_range (ReturnSlots.nl D)
    (⟨4,by have := (ReturnSlots.nl D).analog_ge; omega⟩)).2
  have h₂ := (NoPELayout.analog_range (ReturnSlots.nl D)
    (⟨8,by have := (ReturnSlots.nl D).analog_ge; omega⟩)).2
  have hd : 32 ≤ NoPELayout.digitalStart (ReturnSlots.nl D) := Initialization.constant_large _
  have ha : 32 ≤ NoPELayout.analogStart (ReturnSlots.nl D) := by
    unfold NoPELayout.analogStart NoPELayout.shadowStart
    omega
  change NoPELayout.analogStart (ReturnSlots.nl D) + 4 < _ at h₁
  change NoPELayout.analogStart (ReturnSlots.nl D) + 8 < _ at h₂
  intro j eq
  change P.atSlot j = i at eq
  have e := congrArg Fin.val eq
  unfold Install.Place.atSlot at e
  split_ifs at e
  · change 0 = i.val at e
    omega
  · change NoPELayout.analogStart (ReturnSlots.nl D)+4 = i.val at e
    omega
  · change NoPELayout.analogStart (ReturnSlots.nl D)+8 = i.val at e
    omega
  · change P.base + j.val = i.val at e
    omega

theorem preserved (v : Vec p) (a b : ℕ) (i : Fin p)
    (hi : Install.Outside (Install.bank P) i) :
    let x := (Restore.pass (Install.bank P))^[a] v
    x i = v i ∧ ((Install.pass (Install.bank P))^[b] x) i = v i := by
  have e : Restore.Outside (Install.bank P) i :=
    ⟨(hi 2).symm,(hi 3).symm,(hi 5).symm,(hi 6).symm,(hi 7).symm,(hi 8).symm,
     (hi 10).symm,(hi 11).symm⟩
  have h := Restore.keep _ v a i e
  exact ⟨h,(Install.keep _ _ _ _ hi).trans h⟩

theorem exit_init (v : Vec p) (a b : ℕ) (i : Fin p)
    (hi : i.val = NoPELayout.workStart (ReturnSlots.nl D) ∨ i.val = 6) :
    let x := (Restore.pass (Install.bank P))^[a] v
    x i = v i ∧ ((Install.pass (Install.bank P))^[b] x) i = v i :=
  preserved P v a b i (outside P i hi)

theorem controls (v : Vec p) (a b : ℕ) (q : Fin 15) :
    let i := PrepareSlots.pc (ReturnSlots.pl D) q
    let x := (Restore.pass (Install.bank P))^[a] v
    x i = v i ∧ ((Install.pass (Install.bank P))^[b] x) i = v i :=
  preserved P v a b _ (Install.control P q)

end Coconut.F3CoefficientRun.Reserved

namespace Coconut.F3CoefficientRun.SharedLength

/-! A single normalized copy for D.3 and the reciprocal loop. The
source is the unsigned cursor D+22, including the terminator. Only two
lanes are written. A zero destination means "copy", never a digit: the
first digit of every legal cursor encodes at least 1/10. The two ramps
at 3/20 and 1/5 select pop-zero versus push-sign. After that push the
stop bit holds the completed record, even on extra local passes. -/

open FiniteCircuit hiding encode
open Stack (encode)
open Inlet (digits zeroes trim Tape)
open F4ReciprocalBitStream (frame valueLE)
open ScaleBounds (Bounded)
noncomputable section

abbrev Bank (p : ℕ) := Fin 4 ↪ Fin p
variable {p : ℕ} (l : Bank p)

/-- Lane 0 is a local unit, lane 1 the read-only cursor, lane 2 the
shared framed length and lane 3 the first-stop flag. -/
def gate : Groups.Group p 5 where
  A i := if i = l 2 then (10 : ℚ) • basis (l 2) - basis (l 0) - (3/10 : ℚ) • basis (l 3)
    else if i = l 3 then 0 else basis i
  C := ![basis (l 0) - (10 : ℚ) • basis (l 2),
    basis (l 1) - (10 : ℚ) • basis (l 2),
    basis (l 2) - (3/20 : ℚ) • basis (l 0),
    basis (l 2) - (1/5 : ℚ) • basis (l 0),
    basis (l 2) + basis (l 3) - basis (l 0)]
  D i := if i = l 2 then basis 0 + basis 1 - (68/5 : ℚ) • basis 2 +
      (37/10 : ℚ) • basis 3 + (9/10 : ℚ) • basis 4
    else if i = l 3 then (20 : ℚ) • (basis 2 - basis 3) else 0

def groups := [gate l]
def pass := Groups.run (groups l)
def ticks (z : List Bool) := zeroes z + 2

theorem keep_step (v : Vec p) (i : Fin p) (a : i ≠ l 2) (b : i ≠ l 3) :
    pass l v i = v i := by
  change dot ((gate l).A i) v + dot ((gate l).D i) _ = _
  simp [gate,a,b]

theorem keep (v : Vec p) (j : ℕ) (i : Fin p) (a : i ≠ l 2) (b : i ≠ l 3) :
    (pass l)^[j] v i = v i := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply',keep_step _ _ _ a b,ih]

def next (r x b : ℝ) : ℝ :=
  10*x - 1 - 3/10*b + (relu (1-10*x) + relu (r-10*x) -
    68/5*relu (x-3/20) + 37/10*relu (x-1/5) + 9/10*relu (x+b-1))

def flag (x : ℝ) : ℝ := 20*(relu (x-3/20) - relu (x-1/5))

variable {l} {v : Vec p} {z : List Bool}

set_option maxHeartbeats 600000 in
theorem action (unit : v (l 0) = 1) :
    pass l v (l 2) = next (v (l 1)) (v (l 2)) (v (l 3)) ∧
    pass l v (l 3) = flag (v (l 2)) := by
  have eq (i : Fin 4) : pass l v (l i) =
      dot ((gate l).A (l i)) v + dot ((gate l).D (l i))
        (fun j => relu (dot ((gate l).C j) v)) := rfl
  constructor
  all_goals simp only [eq]
  all_goals simp +decide only [gate,l.injective.eq_iff,↓reduceIte,
    dot_add,dot_smul,dot_basis,dot_sub,dot_zero,zero_add]
  all_goals simp only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one,
    show (2 : Fin 5) = Fin.succ 1 from rfl,
    show (3 : Fin 5) = Fin.succ 2 from rfl,
    show (4 : Fin 5) = Fin.succ 3 from rfl,
    show (2 : Fin 4) = Fin.succ 1 from rfl,
    show (3 : Fin 4) = Fin.succ 2 from rfl,
    show (2 : Fin 3) = Fin.succ 1 from rfl,
    Matrix.cons_val_succ, dot_add,dot_smul,dot_basis,dot_sub]
  all_goals norm_num [unit,next,flag,-smul_add]

theorem box (a : Tape) : 0 ≤ encode a ∧ encode a ≤ 1/2 :=
  ⟨(Stack.encode_bounds a).1,(Stack.encode_bounds a).2.trans (Stack.cap_lt_half _).le⟩

theorem upper {r x b : ℝ} (rle : r ≤ 1/2) (lo : 1/5 ≤ x) :
    next r x b = (x+3)/10 - 3/10*b + 9/10*relu (x+b-1) ∧ flag x = 1 := by
  unfold next flag
  rw [relu_of_nonpos (by linarith : 1-10*x ≤ 0),
    relu_of_nonpos (by linarith : r-10*x ≤ 0),
    relu_of_nonneg (by linarith : 0 ≤ x-3/20),
    relu_of_nonneg (by linarith : 0 ≤ x-1/5)]
  constructor <;> ring

structure State (l : Bank p) (v : Vec p) (z : List Bool) (x : Tape) (b : ℝ) : Prop where
  unit : v (l 0) = 1
  cursor : v (l 1) = encode (digits z)
  shared : v (l 2) = encode x
  stop : v (l 3) = b

abbrev Entry (l : Bank p) (v : Vec p) (z : List Bool) := State l v z [] 0

variable {x : Tape} {b : ℝ}

theorem update (h : State l v z x b) {y : Tape} {c : ℝ}
    (hy : next (encode (digits z)) (encode x) b = encode y)
    (hc : flag (encode x) = c) : State l (pass l v) z y c := by
  have g := action h.unit
  rw [h.cursor,h.shared,h.stop] at g
  exact ⟨(keep_step l v _ (by simp) (by simp)).trans h.unit,
    (keep_step l v _ (by simp) (by simp)).trans h.cursor,g.1.trans hy,g.2.trans hc⟩

theorem bounded (base : Bounded 1 v) {y : Tape} {c : ℝ}
    (g : State l (pass l v) z y c) (hc : c = 0 ∨ c = 1) :
    Bounded 1 (pass l v) := by
  intro i
  by_cases a : i = l 2
  · rw [a,g.shared,abs_of_nonneg (box y).1]
    linarith [(box y).2]
  by_cases d : i = l 3
  · rw [d,g.stop]
    rcases hc with rfl|rfl <;> norm_num
  rw [keep_step _ _ _ a d]
  exact base _

theorem copy (h : Entry l v z) : State l (pass l v) z (digits z) 0 := by
  apply update h
  · norm_num [next,Stack.encode,relu_of_nonneg (box (digits z)).1,relu,max_eq_left (box (digits z)).1]
  · norm_num [flag,Stack.encode,relu]

theorem pop {t : List Bool} (h : State l v z (digits (false::t)) 0) :
    State l (pass l v) z (digits t) 0 := by
  have e : 10 * encode (digits (false::t)) - 1 = encode (digits t) := by
    have a := Stack.pop_cons (0 : Fin 4) (digits t)
    norm_num [Stack.base,Stack.digit] at a
    exact a
  have r := (box (digits z)).2
  have s := box (digits t)
  let u := encode (digits (false::t))
  have lo : 1/10 ≤ u := by unfold u; linarith [s.1]
  have hi : u ≤ 3/20 := by unfold u; linarith [s.2]
  apply update h
  · change next _ u _ = _
    rw [next,relu_of_nonpos (by linarith : 1-10*u ≤ 0),
      relu_of_nonpos (by linarith : encode (digits z)-10*u ≤ 0),
      relu_of_nonpos (by linarith : u-3/20 ≤ 0),
      relu_of_nonpos (by linarith : u-1/5 ≤ 0),
      relu_of_nonpos (by linarith : u+0-1 ≤ 0)]
    simpa using e
  · change flag u = _
    rw [flag,relu_of_nonpos (by linarith : u-3/20 ≤ 0),
      relu_of_nonpos (by linarith : u-1/5 ≤ 0)]
    norm_num

theorem push {t : List Bool} (h : State l v z (digits t) 0)
    (lo : 1/5 ≤ encode (digits t)) : State l (pass l v) z (frame t) 1 := by
  have g := upper (b:=0) (box (digits z)).2 lo
  apply update h _ g.2
  rw [g.1,relu_of_nonpos (by linarith [(box (digits t)).2] : encode (digits t)+0-1 ≤ 0)]
  change _ = encode ((2 : Fin 4) :: digits t)
  rw [Stack.encode]
  norm_num [Stack.base,Stack.digit]
  ring

theorem hold {t : List Bool} (h : State l v z (frame t) 1) :
    pass l v = v := by
  have e := Stack.encode_cons (2 : Fin 4) (digits t)
  norm_num [Stack.base,Stack.digit] at e
  have lo : 1/5 ≤ encode (frame t) := by
    change 1/5 ≤ encode ((2:Fin 4)::digits t)
    linarith [(box (digits t)).1]
  have g := upper (b:=1) (box (digits z)).2 lo
  have same : State l (pass l v) z (frame t) 1 := by
    apply update h _ g.2
    rw [g.1,relu_of_nonneg (by linarith [(box (frame t)).1] : 0 ≤ encode (frame t)+1-1)]
    ring
  funext i
  by_cases a : i = l 2
  · rw [a,same.shared,h.shared]
  by_cases d : i = l 3
  · rw [d,same.stop,h.stop]
  exact keep_step _ _ _ a d

theorem terminal (t : List Bool) (ht : t = [] ∨ ∃ u, t = true::u) :
    1/5 ≤ encode (digits t) := by
  rcases ht with rfl | ⟨u,rfl⟩
  · norm_num [digits,Stack.encode,Stack.digit,Stack.base,show (3:Fin 4).val = 3 from rfl]
  · have a := Stack.encode_cons (1 : Fin 4) (digits u)
    norm_num [Stack.base,Stack.digit] at a
    change 1/5 ≤ encode ((1:Fin 4)::digits u)
    linarith [(box (digits u)).1]

def Valid (l : Bank p) (v : Vec p) (k : ℕ) : Prop :=
  ∀ j < k, let w := (Groups.run (groups l))^[j] v
    Bounded 1 w ∧ w (l 3) = 0

theorem prepend {k : ℕ} (h : State l v z x 0) (hv : Bounded 1 v)
    (tail : Valid l (pass l v) k) : Valid l v (k+1) := by
  rintro (_|j) hj
  · exact ⟨hv,h.stop⟩
  simp only [Function.iterate_succ_apply]
  exact tail j (by omega)

theorem sweep (t : List Bool) (h : State l v z (digits t) 0) (hv : Bounded 1 v) :
    let k := zeroes t + 1
    let w := (pass l)^[k] v
    Valid l v k ∧ Bounded 1 w ∧ State l w z (frame (trim t)) 1 := by
  have finish {v : Vec p} (hv : Bounded 1 v) {a : List Bool} (ha : State l v z (digits a) 0)
      (stop : a = [] ∨ ∃ b, a = true::b) :
      Valid l v 1 ∧ Bounded 1 (pass l v) ∧ State l (pass l v) z (frame a) 1 := by
    have endp := push ha (terminal a stop)
    exact ⟨prepend ha hv (by intro i hi; omega),bounded hv endp (Or.inr rfl),endp⟩
  induction t generalizing v with
  | nil => exact finish hv h (Or.inl rfl)
  | cons d t ih =>
    cases d with
    | true => exact finish hv h (Or.inr ⟨t,rfl⟩)
    | false =>
      obtain ⟨valid,box',out⟩ := ih (pop h) (bounded hv (pop h) (Or.inl rfl))
      simp only [zeroes,trim,Function.iterate_succ_apply]
      exact ⟨prepend h hv valid,box',out⟩

/-- The validity field matches the projected premise of local_steps.
The cursor and the exact shared value are returned in the same frame.
No canonical binary spelling is required at entry. -/
theorem run {n : ℕ} (h : Entry l v z) (hv : Bounded 1 v) (hz : valueLE z.reverse = n) :
    let k := ticks z
    let w := (Groups.run (groups l))^[k] v
    Valid l v k ∧ Bounded 1 w ∧ State l w z (frame n.bits.reverse) 1 ∧
    (∀ j, (pass l)^[j] w = w) ∧ k ≤ z.length + 2 ∧ k ≤ Inlet.pre z := by
  have c := copy h
  obtain ⟨valid,box',out⟩ := sweep z c (bounded hv c (Or.inl rfl))
  have canon := Inlet.canon z.reverse
  rw [List.reverse_reverse,hz] at canon
  rw [canon] at out
  have len (t : List Bool) : zeroes t ≤ t.length := by
    induction t with
    | nil => exact le_rfl
    | cons b t ih => cases b <;> simp [zeroes,ih]
  have size := len z
  intro k w
  have e : w = (pass l)^[zeroes z+1] (pass l v) :=
    Function.iterate_succ_apply (pass l) (zeroes z+1) v
  refine ⟨prepend h hv valid,e.symm ▸ box',e.symm ▸ out,?_,by unfold k ticks; omega,
    by unfold k ticks Inlet.pre; omega⟩
  intro j
  rw [e]
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply',ih,hold out]

/-- A later read after any number of intervening writes outside the
shared lane still gives exactly the first record, including its sign and
terminator. The consumer's input tape is uniquely fixed by this read. -/
theorem shared {n : ℕ} {w : Vec p} (h : State l v z (frame n.bits.reverse) 1)
    (same : w (l 2) = v (l 2)) :
    w (l 2) = encode (frame n.bits.reverse) ∧
    ∀ t : Tape, w (l 2) = encode t → t = frame n.bits.reverse := by
  have e := same.trans h.shared
  exact ⟨e,fun _ read => Stack.encode_injective (read.symm.trans e)⟩

/-- Feed the normalized lane directly into the evaluator and leave it
available to the second consumer. Only the two transfer instructions
are added to the native evaluator walk. The physical prefix is separate. -/
theorem evaluations {A B : Type} (pins : Inlet.Pins A) (load : Inlet.Port → B)
    (fetch : B → Request B) {width n a rate : ℕ}
    (h : Entry l v z) (hv : Bounded 1 v) (hn : 0 < n) (hz : valueLE z.reverse = n)
    (ts : List ℕ) (count : ts.length ≤ visits width n)
    (per : ∀ i ∈ ts, i ≤ a) (budget : 2+a ≤ rate)
    (live : ∀ j < ts.sum, pins.done (pins.step^[j] (Inlet.start pins n)) = false)
    (stop : pins.done (pins.step^[ts.sum] (Inlet.start pins n)) = true) :
    let k := ticks z
    let w := (Groups.run (groups l))^[k] v
    let F := Inlet.dispatch pins load fetch
    let chunks := Inlet.widen 2 ts
    let endp := pins.step^[ts.sum] (Inlet.start pins n)
    Valid l v k ∧ Bounded 1 w ∧ w (l 3) = 1 ∧ w (l 1) = encode (digits z) ∧
    k ≤ z.length + 2 ∧
    ∃ t : Tape, w (l 2) = encode t ∧ t = frame n.bits.reverse ∧
      Blocks F rate (.inlet (.out (digits z) t)) chunks
        (.use (digits z) (load (pins.output endp))) ∧
      chunks.sum = 2 + ts.sum ∧ chunks.length ≤ visits width n ∧
      chunks.sum ≤ visits width n * rate := by
  intro k w F chunks endp
  obtain ⟨valid,bound,out,_,size,_⟩ := run h hv hz
  have pos : 0 < visits width n := by unfold visits; positivity
  obtain ⟨len,sum,bounds⟩ := Inlet.widened 2 ts pos count per budget
  have go : Walk F (.inlet (.out (digits z) (frame n.bits.reverse))) 1
      (.eval (digits z) (Inlet.start pins n)) := .next rfl .refl
  have done : Walk F (.eval (digits z) endp) 1
      (.use (digits z) (load (pins.output endp))) :=
    .next (by simp [F,Inlet.dispatch,endp,stop]) .refl
  have walk := Inlet.join (Inlet.join go
    (Inlet.eval_walk pins load fetch (digits z) (Inlet.start pins n) ts.sum live)) done
  rw [show 1+ts.sum+1 = chunks.sum by unfold chunks; omega] at walk
  have blocks := Inlet.partition chunks walk bounds
  exact ⟨valid,bound,out.stop,out.cursor,size,_,out.shared,rfl,blocks,sum,len,
    evaluations_time blocks len⟩

/-- The reciprocal consumer may place its own bank anywhere disjoint
from the normalized length. Use its off-bank preservation theorem
before, during or after its release pass. -/
theorem readonly {ι : Type} {n : ℕ} {w : Vec p} (e : ι ↪ Fin p)
    (off : l 2 ∉ Set.range e) (h : State l v z (frame n.bits.reverse) 1)
    (preserved : ∀ i, i ∉ Set.range e → w i = v i) :
    w (l 2) = encode (frame n.bits.reverse) :=
  (preserved _ off).trans h.shared

/-- When the well-formed signed D+18 record and D+22 cursor are viewed
in the same frame, stripping the former's sign gives exactly the
source of the physical pass. Neither source is written. -/
theorem signed_cursor (h : Entry l v z) {i : Fin p} (hi : i ≠ l 2) (hj : i ≠ l 3)
    (rec18 : v i = encode (frame z)) (j : ℕ) :
    let w := (pass l)^[j] v
    w i = encode (frame z) ∧ w (l 1) = encode (digits z) ∧ 10 * w i - 3 = w (l 1) := by
  intro w
  have a : w i = encode (frame z) := (keep l v j i hi hj).trans rec18
  have c : w (l 1) = encode (digits z) := (keep l v j _ (by simp) (by simp)).trans h.cursor
  refine ⟨a,c,?_⟩
  rw [a,c]
  have g := Stack.pop_cons (2 : Fin 4) (digits z)
  norm_num [Stack.base,Stack.digit] at g
  exact g

end
end Coconut.F3CoefficientRun.SharedLength

namespace Coconut.F3CoefficientRun.RecordRun

/-! This section instantiates the actual D.3 state machine, including
its not yet expanded prepare and resume instructions. Counts here are
mixed instruction counts. The following reader and the arithmetic
suffix have their own native counts. None is a feedback bound for the
combined computation. Only SharedLength is charged in local feedback
passes. The shared length is never normalized again. -/

open F4ReciprocalBitStream (frame valueLE)
open GeneratedLoaderMomentRecords (records)
open NoPECoefficientDivisionTM2Writeback (Sym)
open Inlet (Tape Reader Phase digits readStep)
open ParameterEvaluationPrecision (weightBits)
open F1ReturnToNextRequest (magnitudeBits coefficientInteger)
open ComputedMomentAccumulator (computedCoeff)

variable (p : ℕ) (eps K : ℚ)

def pins : Inlet.Pins D3MomentRecordTape.State :=
  ⟨D3MomentRecordTape.entry,D3MomentRecordTape.step p eps K,D3MomentRecordTape.done,
    fun q => ⟨D3MomentRecordTape.scaleStack q,D3MomentRecordTape.nodeStack q,D3MomentRecordTape.weightStack q⟩⟩

abbrev Machine := Phase D3MomentRecordTape.State Reader
def driver := Inlet.run (pins p eps K)
def first (z : List Bool) (src : Tape) : Machine := .inlet (.out (digits z) src)
def received (z : List Bool) (q : D3MomentRecordTape.State) : Machine :=
  .use (digits z) (.boot ((pins p eps K).output q))

def mixed (n : ℕ) := 2 + D3MomentRecordTape.ticks p eps K n

/-- The only extra requests are the two transfers on either side of
the evaluator. The caller enters at the physical output of SharedLength. -/
theorem intake {m : ℕ} (z : List Bool) {src : Tape}
    (hc : src = frame (m+1).bits.reverse) :
    let n := m+1
    let q := D3MomentRecordTape.terminal p eps K n src
    Walk (driver p eps K) (first z src) (mixed p eps K n) (received p eps K z q) := by
  intro n q
  obtain ⟨_,_,live,stop,_⟩ := D3MomentRecordTape.inlet_spec p eps K hc
  let ts := D3MomentRecordTape.segments p eps K n
  have go : Walk (driver p eps K) (first z src) 1
      (.eval (digits z) (D3MomentRecordTape.entry src)) := .next rfl .refl
  have done : Walk (driver p eps K) (.eval (digits z) q) 1 (received p eps K z q) := by
    refine .next ?_ .refl
    have hq : D3MomentRecordTape.done q = true := stop
    simp [driver,Inlet.run,Inlet.dispatch,pins,hq,received]
  have trace := Inlet.join (Inlet.join go (Inlet.eval_walk (pins p eps K)
    Reader.boot readStep (digits z) (D3MomentRecordTape.entry src) ts.sum live)) done
  have total : ts.sum = D3MomentRecordTape.ticks p eps K n := (D3MomentRecordTape.segments_spec p eps K m).1
  rw [show mixed p eps K n = 1+ts.sum+1 by unfold mixed; omega]
  exact trace

def tailN (n j : ℕ) := D3MomentRecordTape.table (D3MomentRecordTape.xs p eps K n) (j+1) (n-(j+1))
def tailW (n j : ℕ) := D3MomentRecordTape.table (D3MomentRecordTape.ys p eps K n) (j+1) (n-(j+1))

/-- A cut of the live machine, indexed in the proof only. The two
suffix stacks begin at exactly the same next row. -/
def cut (z : List Bool) (n j : ℕ) : Machine :=
  let y := D3MomentRecordTape.ys p eps K n j
  .use (digits z) (.row (D3MomentRecordTape.scaleBits p n).bits (D3MomentRecordTape.xs p eps K n j)
    y (y.map Sym.digit) (tailN p eps K n j) (tailW p eps K n j))

def readTicks (n j : ℕ) :=
  (D3MomentRecordTape.scaleBits p n).bits.length + Inlet.skipCost (D3MomentRecordTape.pairs p eps K n j) +
    (D3MomentRecordTape.xs p eps K n j).length + (D3MomentRecordTape.ys p eps K n j).length + 4

theorem reach {m : ℕ} (z : List Bool) {src : Tape}
    (hc : src = frame (m+1).bits.reverse) (j : Fin (m+1)) :
    let n := m+1
    let q := D3MomentRecordTape.terminal p eps K n src
    Walk (driver p eps K) (received p eps K z q) (readTicks p eps K n j)
      (cut p eps K z n j) := by
  intro n q
  obtain ⟨_,hs,hx,hy⟩ := D3MomentRecordTape.selected p eps K hc j
  unfold received cut
  simp only [pins,hs,hx,hy,tailN,tailW,n,q,Nat.succ_sub_succ_eq_sub]
  simpa only [pins,driver,Inlet.run,readTicks,Inlet.pack,tailN,tailW,n,Nat.succ_sub_succ_eq_sub] using
    Inlet.use_walk (pins p eps K) Reader.boot readStep (digits z)
      (Inlet.select (D3MomentRecordTape.scaleBits p n).bits (D3MomentRecordTape.xs p eps K n j)
      (D3MomentRecordTape.ys p eps K n j) (D3MomentRecordTape.pairs p eps K n j)
      (tailN p eps K n j) (tailW p eps K n j))

theorem skip {n i k : ℕ} :
    let rows := (List.range' i k).map fun j => (D3MomentRecordTape.xs p eps K n j,D3MomentRecordTape.ys p eps K n j)
    Inlet.skipCost rows = k * (2 * (D3MomentRecordTape.scaleBits p n + 1 + (weightBits p n + 2) + 2)) := by
  induction k generalizing i with
  | zero => simp [Inlet.skipCost]
  | succ k ih =>
    simp only [List.range'_succ,List.map_cons,Inlet.skipCost,List.sum_cons] at *
    rw [ih (i:=i+1),Nat.succ_mul k]
    simp only [D3MomentRecordTape.xs,D3MomentRecordTape.ys,D3MomentRecordTape.digits_length,Nat.add_comm]

theorem lengths {m : ℕ} (j : Fin (m+1)) :
    let n := m+1
    let x := D3MomentRecordTape.scaleBits p n + 1
    let y := weightBits p n + 2
    readTicks p eps K n j = (D3MomentRecordTape.scaleBits p n).bits.length +
      j.val * (2*(x+y+2)) + x + y + 4 ∧
    (tailN p eps K n j).length = (m-j.val)*(x+2) ∧
    (tailW p eps K n j).length = (m-j.val)*(y+2) := by
  intro n x y
  have hx : ∀ i, (D3MomentRecordTape.xs p eps K n i).length = x := fun _ => D3MomentRecordTape.digits_length _ _
  have hy : ∀ i, (D3MomentRecordTape.ys p eps K n i).length = y := fun _ => D3MomentRecordTape.digits_length _ _
  have sub : n-(j.val+1) = m-j.val := by unfold n; omega
  simp only [readTicks,tailN,tailW,D3MomentRecordTape.pairs,skip p eps K,hx,hy,D3MomentRecordTape.rows_length hx,
    D3MomentRecordTape.rows_length hy,sub,x,y,and_self]

/-- A single call at a shared length. All row cuts below refer to the
same evaluator state and source. No restart or table rebuild occurs
between the two cuts. -/
theorem successor {m : ℕ} (z : List Bool) (j : Fin (m+1)) (hj : j.val < m) :
    let n := m+1
    let x := D3MomentRecordTape.xs p eps K n j
    let y := D3MomentRecordTape.ys p eps K n j
    let x' := D3MomentRecordTape.xs p eps K n (j.val+1)
    let y' := D3MomentRecordTape.ys p eps K n (j.val+1)
    Walk (driver p eps K) (cut p eps K z n j) (x.length+y.length+x'.length+y'.length+4)
      (cut p eps K z n (j.val+1)) := by
  intro n x y x' y'
  let s := (D3MomentRecordTape.scaleBits p n).bits
  let ns := tailN p eps K n (j.val+1)
  let ws := tailW p eps K n (j.val+1)
  have suffix (f : ℕ → List Bool) :
      D3MomentRecordTape.table f (j.val+1) (n-(j.val+1)) =
      frame (f (j.val+1)).reverse ++ D3MomentRecordTape.table f (j.val+1+1) (n-(j.val+1+1)) := by
    rw [show n-(j.val+1) = n-(j.val+1+1)+1 by unfold n; omega,D3MomentRecordTape.table_next]
    rfl
  have nx : tailN p eps K n j = frame x'.reverse ++ ns := suffix _
  have ny : tailW p eps K n j = frame y'.reverse ++ ws := suffix _
  have one : Walk readStep
      (.row s x y (y.map Sym.digit) (frame x'.reverse ++ ns) (frame y'.reverse ++ ws)) 1
      (.discard s x y (y.map Sym.digit) (Inlet.stream x'.reverse ns) (frame y'.reverse ++ ws)) := by
    have h : frame x'.reverse ++ ns = 2 :: Inlet.stream x'.reverse ns := by simp [frame,Inlet.stream]
    rw [h]
    have eq (a b c : List Bool) (ns ws : Tape) :
        readStep (.row a b c (c.map Sym.digit) (2::ns) ws) =
          .tick (.discard a b c (c.map Sym.digit) ns ws) := by
      cases a with
      | cons => rfl
      | nil =>
        cases b with
        | nil => rfl
        | cons d t => cases d <;> cases t <;> rfl
    exact .next (eq _ _ _ _ _) .refl
  have two := Inlet.discard s x y (Inlet.stream x'.reverse ns) (frame y'.reverse ++ ws)
  have three : Walk readStep (.node s (Inlet.stream x'.reverse ns) (frame y'.reverse ++ ws) [])
      (Inlet.skipCost [] + (x'.length+y'.length+2)) (.row s x' y' (y'.map Sym.digit) ns ws) := by
    simpa [Inlet.pack,frame,Inlet.stream] using Inlet.seek s x' y' [] ns ws
  have walk := Inlet.join (Inlet.join one two) three
  have total : 1+(x.length+y.length+1)+(Inlet.skipCost []+(x'.length+y'.length+2)) =
      x.length+y.length+x'.length+y'.length+4 := by simp [Inlet.skipCost]; omega
  rw [total] at walk
  unfold cut
  rw [nx,ny]
  exact Inlet.use_walk (pins p eps K) Reader.boot readStep (digits z) walk

variable {p eps K}
variable {d m : ℕ} {l : SharedLength.Bank d} {v : Vec d} {z : List Bool}

/-- Match the encoded C+0 with the actual source accepted by D.3.
The endpoint values and the marker count are facts about the very
same control trace. Rows are addressed by stopping the reader after
the specified prefix, never by passing the index to the controller. -/
theorem rows (L : BosRead.Layout p) (heps : 0 < eps) (hK : BosBounds.GainBudget eps K)
    (entry : SharedLength.Entry l v z) (box : ScaleBounds.Bounded 1 v)
    (hz : valueLE z.reverse = m+1) :
    let n := m+1
    let k := SharedLength.ticks z
    let w := (SharedLength.pass l)^[k] v
    let R := records p eps K m
    SharedLength.Valid l v k ∧ ScaleBounds.Bounded 1 w ∧
    w (l 1) = Stack.encode (digits z) ∧ w (l 3) = 1 ∧
    ∃ src : Tape, w (l 2) = Stack.encode src ∧ src = frame n.bits.reverse ∧
      let q := D3MomentRecordTape.terminal p eps K n src
      q = .work src (D3MomentRecordTape.suffixOut p eps K n 0) .halt ∧
      D3MomentRecordTape.decode n q = R ∧
      Walk (driver p eps K) (first z src) (mixed p eps K n) (received p eps K z q) ∧
      ∀ j : Fin n,
        let x := D3MomentRecordTape.xs p eps K n j
        let y := D3MomentRecordTape.ys p eps K n j
        let i := readTicks p eps K n j
        Walk (driver p eps K) (received p eps K z q) i (cut p eps K z n j) ∧
        (step (link (driver p eps K)))^[mixed p eps K n + i]
          (.call (.pull (first z src)) false [] []) = .call (.pull (cut p eps K z n j)) false [] [] ∧
        valueLE (D3MomentRecordTape.scaleBits p n).bits = R.nodeBits ∧
        (valueLE x : ℤ) = R.nodes j ∧ x.length = R.nodeBits+1 ∧
        valueLE y = R.weightNumerators j ∧ y.length = R.weightBits j := by
  intro n k w R
  obtain ⟨valid,bound,out,_,_,_⟩ := SharedLength.run entry box hz
  have hs : ∃ t : Tape, w (l 2) = Stack.encode t := ⟨_,out.shared⟩
  obtain ⟨src,read⟩ := hs
  obtain ⟨hc,hq,hr,_⟩ := D3MomentRecordTape.shared_length (m:=m) (src:=src) (lane:=w (l 2))
    L heps hK (by norm_num : (0:ℝ) < 1) (by simpa using read) (by simpa using! out.shared)
  have t := intake p eps K z hc
  refine ⟨valid,bound,out.cursor,out.stop,src,read,hc,hq,hr,t,?_⟩
  intro j x y i
  have u := reach p eps K z hc j
  exact ⟨u,walk_run (Inlet.join t u),
    (Inlet.value_bits _).trans (D3MomentRecordTape.scaleBits_eq p m eps K).symm,D3MomentRecordTape.selected_values L heps hK j⟩

/-- At n=1 the only nonconstant input to the arithmetic suffix is
the emitted weight. No weight, table, first-stop time or coefficient
is supplied to this theorem. The prefix includes mixed D.3 steps. -/
theorem singleton (L : BosRead.Layout p) (heps : 0 < eps) (hK : BosBounds.GainBudget eps K)
    (entry : SharedLength.Entry l v z) (box : ScaleBounds.Bounded 1 v)
    (hz : valueLE z.reverse = 1) :
    let R := records p eps K 0
    let y := D3MomentRecordTape.ys p eps K 1 0
    let k := SharedLength.ticks z
    let w := (SharedLength.pass l)^[k] v
    let q := coefficientInteger R 0
    let width := Single.width y (y.map Sym.digit)
    SharedLength.Valid l v k ∧ ScaleBounds.Bounded 1 w ∧ w (l 3) = 1 ∧
    ∃ src t s raw, w (l 2) = Stack.encode src ∧
      Delivered (driver p eps K) (first z src) (Inlet.freed z)
        (List.replicate 17 false) (t + (y.length+6) + mixed p eps K 1)
        (padTicks 17 raw.length) s raw (magnitudeBits 17 q.natAbs) ∧
      s = decide (q < 0) ∧ readWord 13 s raw = computedCoeff R 0 ∧
      t ≤ allowance (dividerSpan width) 1 (bridgeCap width+13) ∧
      raw.length ≤ dividerSpan width + 2 := by
  intro R y k w q width
  obtain ⟨valid,bound,_,done,src,read,hc,_,_,run,_⟩ := rows (m:=0) L heps hK entry box hz
  obtain ⟨ports,hy,hw⟩ := D3MomentRecordTape.singleton L heps hK hc
  have eq : (pins p eps K).output (D3MomentRecordTape.terminal p eps K 1 src) = Inlet.singlePort y := by
    simp only [pins,D3MomentRecordTape.scaleStack,D3MomentRecordTape.nodeStack,D3MomentRecordTape.weightStack,ports]
    rfl
  have init := walk_run run
  unfold received at init
  rw [eq] at init
  have pull := walk_run (Inlet.use_walk (pins p eps K) Reader.boot readStep
    (digits z) (Inlet.single_front y))
  obtain ⟨t,s,raw,⟨exec,pad⟩,sign,val,ht,len⟩ :=
    Inlet.single_tail (pins p eps K) L heps hK z y hy hw
  refine ⟨valid,bound,done,src,t,s,raw,read,⟨?_,pad⟩,sign,val,ht,len⟩
  rw [Function.iterate_add_apply,init,Function.iterate_add_apply]
  unfold driver Inlet.run
  rw [pull]
  exact exec

/-! The node word delivered by D.3 has exactly s+1 bits, including
padding. On its one reversal, write one zero per bit after the first
and then a top one. This produces the two MSB-first magnitudes of
the linear factor without a binary-to-unary conversion. It consumes
the selected row; the two suffixes and the weight tape are untouched. -/

structure Saved where
  cursor : Tape
  scale : List Bool
  weight : List Bool
  marks : List Sym
  nodes : Tape
  weights : Tape

inductive Linear where
  | start (q : Machine)
  | turn (saved : Saved) (rest node powers : List Bool)
  | factor (saved : Saved) (node powers : List Bool)
  | fault

def form : Linear → Linear
  | .start (.use t (.row s (d::x) y k ns ws)) => .turn ⟨t,s,y,k,ns,ws⟩ x [d] []
  | .turn a (b::x) u r => .turn a x (b::u) (false::r)
  | .turn a [] u r => .factor a u (true::r)
  | .factor a u r => .factor a u r
  | _ => .fault

theorem turn (a : Saved) (x u r : List Bool) :
    form^[x.length+1] (.turn a x u r) =
      .factor a (x.reverse ++ u) (true :: (List.replicate x.length false ++ r)) := by
  induction x generalizing u r with
  | nil => rfl
  | cons d x ih =>
    rw [List.length_cons,Function.iterate_succ_apply,form,ih,List.reverse_cons,
      List.append_assoc,List.singleton_append,List.replicate_add,List.append_assoc]
    rfl

def power (s : ℕ) := true :: List.replicate s false

theorem power_value (s : ℕ) : (valueLE (power s).reverse : ℤ) = 2^s := by
  simp only [power,List.reverse_cons,List.reverse_replicate]
  induction s with
  | zero => decide
  | succ s ih =>
    rw [List.replicate_succ,List.cons_append,valueLE,pow_succ]
    norm_num
    rw [ih,mul_comm]

def saved (p : ℕ) (eps K : ℚ) (z : List Bool) (n j : ℕ) : Saved :=
  let y := D3MomentRecordTape.ys p eps K n j
  ⟨digits z,(D3MomentRecordTape.scaleBits p n).bits,y,y.map Sym.digit,
    tailN p eps K n j,tailW p eps K n j⟩

theorem linear {p : ℕ} (eps K : ℚ) (z : List Bool) (n j : ℕ) :
    let s := D3MomentRecordTape.scaleBits p n
    let x := D3MomentRecordTape.xs p eps K n j
    form^[s+2] (.start (cut p eps K z n j)) =
      .factor (saved p eps K z n j) x.reverse (power s) := by
  intro s x
  have len : x.length = s+1 := D3MomentRecordTape.digits_length _ _
  let y := D3MomentRecordTape.ys p eps K n j
  change form^[s+2] (.start (.use (digits z) (.row s.bits x y (y.map Sym.digit)
    (tailN p eps K n j) (tailW p eps K n j)))) = _
  cases hx : x with
  | nil => simp [hx] at len
  | cons b t =>
    have e : t.length = s := by simpa [hx] using len
    rw [Function.iterate_succ_apply,form]
    have h := turn (saved p eps K z n j) t [b] []
    rw [e,List.append_nil] at h
    rw [List.reverse_cons]
    exact h

/-- Reading the two magnitudes as the constant and linear slots. -/
def coeff (u a : List Bool) : ℕ → ℤ
  | 0 => -(valueLE u.reverse : ℤ)
  | 1 => valueLE a.reverse
  | _ => 0

open IntegerProductTable (read initialTable writeDown)

theorem first_write (n : ℕ) (A x : ℤ) (i : ℕ) :
    read (writeDown A x 1 (initialTable (n+1))).1 i =
      if i = 0 then -x else if i = 1 then A else 0 := by
  have sz : 1 < (initialTable (n+1)).size := by simp [initialTable]
  have init (j : ℕ) : read (initialTable (n+1)) j = if j = 0 then 1 else 0 := by
    by_cases eq : j = 0
    · subst j; simp [IntegerProductTable.read,initialTable]
    · rw [IntegerProductTable.read,initialTable,Array.getElem?_setIfInBounds_ne (Ne.symm eq)]
      by_cases h : j < n+1+1 <;> simp [eq,h]
  unfold writeDown
  rw [IntegerProductTable.writeDown_invariant A x _ sz le_rfl]
  match i with
  | 0 | 1 => simp [IntegerProductTable.newCoeff,IntegerProductTable.previous,init]
  | j+2 => simp [init]

theorem factor_spec (L : BosRead.Layout p) (heps : 0 < eps) (hK : BosBounds.GainBudget eps K)
    (j : Fin (m+1)) :
    let R := records p eps K m
    let n := m+1
    let x := D3MomentRecordTape.xs p eps K n j
    let s := D3MomentRecordTape.scaleBits p n
    ∀ i, coeff x.reverse (power s) i =
      read (writeDown (2^R.nodeBits) (R.nodes j) 1 (initialTable n)).1 i := by
  intro R n x s i
  have hx : (valueLE x : ℤ) = R.nodes j := (D3MomentRecordTape.selected_values L heps hK j).1
  have hs : R.nodeBits = s := D3MomentRecordTape.scaleBits_eq _ _ _ _
  rw [first_write,hs]
  match i with
  | 0 | 1 => simp [coeff,hx,power_value]
  | j+2 => simp [coeff]

def handoff : Control (Link Machine) → Linear
  | .call (.pull q) false [] [] => .start q
  | _ => .fault

/-- One actual transfer from a cut of the shared trace to the signed
linear factor. For j=0 the two occupied slots agree with the first
writeDown on initialTable. For later j this is the factor, not the
updated product table. The sign convention is minus for the constant,
plus for the top coefficient. -/
theorem transfer (L : BosRead.Layout p) (heps : 0 < eps) (hK : BosBounds.GainBudget eps K)
    (entry : SharedLength.Entry l v z) (box : ScaleBounds.Bounded 1 v)
    (hz : valueLE z.reverse = m+1) :
    let n := m+1
    let w := (SharedLength.pass l)^[SharedLength.ticks z] v
    let R := records p eps K m
    let s := D3MomentRecordTape.scaleBits p n
    ∃ src : Tape, w (l 2) = Stack.encode src ∧
      ∀ j : Fin n,
        let q := (step (link (driver p eps K)))^[mixed p eps K n + readTicks p eps K n j]
          (.call (.pull (first z src)) false [] [])
        ∃ u a : List Bool,
          form^[s+2] (handoff q) = .factor (saved p eps K z n j) u a ∧
          u.length = s+1 ∧ a.length = s+1 ∧
          (valueLE u.reverse : ℤ) = R.nodes j ∧ (valueLE a.reverse : ℤ) = 2^R.nodeBits ∧
          (∀ i, coeff u a i =
            read (writeDown (2^R.nodeBits) (R.nodes j) 1 (initialTable n)).1 i) := by
  intro n w R s
  obtain ⟨_,_,_,_,src,read,_,_,_,_,all⟩ := rows L heps hK entry box hz
  refine ⟨src,read,?_⟩
  intro j q
  obtain ⟨_,reached,_,node,len,_⟩ := all j
  have hs : R.nodeBits = s := D3MomentRecordTape.scaleBits_eq _ _ _ _
  refine ⟨(D3MomentRecordTape.xs p eps K n j).reverse,power s,?_,?_,?_,?_,?_,factor_spec L heps hK j⟩
  · unfold q
    rw [reached]
    exact linear eps K z n j
  · rw [List.length_reverse,len]
    exact congrArg (· + 1) hs
  · simp [power]
  · rw [List.reverse_reverse]
    exact node
  · rw [hs,power_value]

end Coconut.F3CoefficientRun.RecordRun

namespace Coconut.F3CoefficientRun.SetupRun

/-! The p, n and precision indices in the correctness claims do not
supply the evaluation words. They are read at the end of SharedLength,
from the same projected frame. Only the entry uses setup and C+0.
The D.3 row instructions are still mixed, even when the transfer and
record reader are charged exactly. -/

open F4ReciprocalBitStream (frame valueLE)
open D3MomentRecordTape (terminal)
open D3MomentRecordTape.Configured
open ParameterEvaluationPrecision (nodeBits weightBits)
open ConstantParserPrefixCost (binary)

variable {p d m : ℕ} {eps K : ℚ} {v : Vec d} {z : List Bool} {l : SharedLength.Bank d}

def pins (p : ℕ) (eps K : ℚ) (setup : Fin 16 → Inlet.Tape) : Inlet.Pins Call :=
  ⟨pinEntry setup,pinStep p eps K,pinDone,fun u => (RecordRun.pins p eps K).output (pinView u)⟩

/-- g is the placement of the sixteen setup cells. The three raw
digit records, not the start/stop ABI, are the ones read as stacks. -/
structure InFrame (l : SharedLength.Bank d) (g : Fin 16 ↪ Fin d) (v : Vec d)
    (p n : ℕ) (setup : Fin 16 → Inlet.Tape) : Prop where
  sep : ∀ i, g i ≠ l 2 ∧ g i ≠ l 3
  stored : ∀ i : Fin 16, 13 ≤ i.val → v (g i) = Stack.encode (setup i)
  node : v (g 13) = Stack.encode (frame (binary (nodeBits p n)))
  weight : v (g 14) = Stack.encode (frame (binary (weightBits p n)))
  grid : v (g 15) = Stack.encode (frame (binary (ExponentialMomentNodes.queryGrid n)))

variable {g : Fin 16 ↪ Fin d} {setup : Fin 16 → Inlet.Tape}

/-- The length may have any zero padding. This statement compares
the actual output lane to the published bank after all prefix steps. -/
theorem lanes {n : ℕ} (h : InFrame l g v p n setup)
    (entry : SharedLength.Entry l v z) (box : ScaleBounds.Bounded 1 v)
    (hz : valueLE z.reverse = n) :
    let k := SharedLength.ticks z
    let w := (SharedLength.pass l)^[k] v
    SharedLength.Valid l v k ∧ ScaleBounds.Bounded 1 w ∧
    w (l 3) = 1 ∧ (∀ j i, (SharedLength.pass l)^[j] v (g i) = v (g i)) ∧
    ∃ a : Bank, a.setup = setup ∧ w (l 2) = Stack.encode a.c0 ∧
      (∀ i : Fin 16, 13 ≤ i.val → w (g i) = Stack.encode (a.setup i)) ∧ Inputs a p n := by
  intro k w
  obtain ⟨valid,bound,out,_,_,_⟩ := SharedLength.run entry box hz
  have keep (j i) := SharedLength.keep l v j (g i) (h.sep i).1 (h.sep i).2
  have orig (i) : w (g i) = v (g i) := keep k i
  obtain ⟨src,read⟩ : ∃ s : Inlet.Tape, w (l 2) = Stack.encode s := ⟨_,out.shared⟩
  let a : Bank := ⟨src,setup⟩
  have got (i : Fin 16) (hi : 13 ≤ i.val) : w (g i) = Stack.encode (a.setup i) :=
    (orig i).trans (h.stored i hi)
  refine ⟨valid,bound,out.stop,keep,a,rfl,read,got,?_⟩
  apply of_lanes (h:=1) (c:=w (l 2)) (v:=fun i => w (g i)) (by norm_num)
  · simpa using read
  · intro i hi; simpa using got i hi
  · simpa using! out.shared
  · simpa using (orig 13).trans h.node
  · simpa using (orig 14).trans h.weight
  · simpa using (orig 15).trans h.grid

def mixed (p : ℕ) (eps K : ℚ) (m : ℕ) := Inlet.widen 2 (chunks p eps K m)

/-- The downstream state type is free. In particular the arithmetic
table can start directly on the bank returned by the pin machine. -/
theorem feed {B : Type} (load : Inlet.Port → B) (next : B → Request B)
    (eps K : ℚ) (h : InFrame l g v p (m+1) setup)
    (entry : SharedLength.Entry l v z) (box : ScaleBounds.Bounded 1 v)
    (hz : valueLE z.reverse = m+1) :
    let n := m+1
    let k := SharedLength.ticks z
    let w := (SharedLength.pass l)^[k] v
    let ts := mixed p eps K m
    let f := Inlet.dispatch (pins p eps K setup) load next
    let cap := 2 + D3MomentRecordTape.scanCap p eps K n
    SharedLength.Valid l v k ∧ ScaleBounds.Bounded 1 w ∧ w (l 3) = 1 ∧
    (∀ j i, (SharedLength.pass l)^[j] v (g i) = v (g i)) ∧
    ∃ a : Bank, a.setup = setup ∧ w (l 2) = Stack.encode a.c0 ∧ Inputs a p n ∧
      (∀ j, ((pinStep p eps K)^[j] (pinEntry a.setup a.c0)).1 = a) ∧
      Blocks f cap (.inlet (.out (Inlet.digits z) a.c0)) ts
        (.use (Inlet.digits z) (load ((RecordRun.pins p eps K).output
          (terminal p eps K n a.c0)))) ∧
      ts.sum = 2 + mixedTicks p eps K n ∧ ts.length ≤ visits p n ∧
      ts.sum ≤ visits p n * cap := by
  intro n k w ts f cap
  obtain ⟨valid,bound,done,kept,a,eq,read,_,input⟩ := lanes h entry box hz
  obtain ⟨count,per,live,stop,view,total⟩ := pins_spec input eps K
  have source : Inlet.start (pins p eps K setup) n = pinEntry a.setup a.c0 := by
    change pinEntry setup (frame n.bits.reverse) = _
    rw [eq,input.1]
  have budget : 2+chunkRate p eps K*(n+2)^4*Nat.clog 2 (n+2) ≤ cap := by
    unfold cap D3MomentRecordTape.scanCap
    have hrate := chunkRate_le p eps K
    gcongr
  have run := SharedLength.evaluations (pins p eps K setup) load next
    (width:=p) entry box (Nat.zero_lt_succ m) hz (chunks p eps K m) count per budget
    (by rw [source]; exact live) (by rw [source]; exact stop)
  obtain ⟨_,_,_,_,_,src,_,hc,blocks,time,len,limit⟩ := run
  rw [hc,← input.1,source] at blocks
  have out : (pins p eps K setup).output
      ((pins p eps K setup).step^[(chunks p eps K m).sum] (pinEntry a.setup a.c0)) =
      (RecordRun.pins p eps K).output (terminal p eps K n a.c0) :=
    congrArg (RecordRun.pins p eps K).output view
  rw [out] at blocks
  rw [total] at time
  exact ⟨valid,bound,done,kept,a,eq,read,input,fun j => congrArg Prod.fst
    (bank_kept p eps K a j),blocks,time,len,limit⟩

open Inlet (Reader readStep digits)
open NoPECoefficientDivisionTM2Writeback (Sym)
open F1ReturnToNextRequest (magnitudeBits coefficientInteger)
open GeneratedLoaderMomentRecords (records)
open ComputedMomentAccumulator (computedCoeff)

/-- Start the controller on the configured call. Moving from the read
state into the factor stage changes only the tag of control. -/
abbrev Machine := Inlet.Phase Call Inlet.Reader

def first (z : List Bool) (src : Inlet.Tape) : Machine := .inlet (.out (digits z) src)

def project : Machine → RecordRun.Machine
  | .use t r => .use t r
  | .eval t u => .eval t (pinView u)
  | .inlet w => .inlet w

def atRow (p : ℕ) (eps K : ℚ) (z : List Bool) (n j : ℕ) : Machine :=
  let y := D3MomentRecordTape.ys p eps K n j
  .use (digits z) (.row (D3MomentRecordTape.scaleBits p n).bits
    (D3MomentRecordTape.xs p eps K n j) y (y.map Sym.digit)
    (RecordRun.tailN p eps K n j) (RecordRun.tailW p eps K n j))

theorem read_at (eps K : ℚ) (h : InFrame l g v p (m+1) setup)
    (entry : SharedLength.Entry l v z) (box : ScaleBounds.Bounded 1 v)
    (hz : valueLE z.reverse = m+1) :
    let n := m+1
    let k := SharedLength.ticks z
    let w := (SharedLength.pass l)^[k] v
    let f := Inlet.run (pins p eps K setup)
    let t := 2+mixedTicks p eps K n
    SharedLength.Valid l v k ∧ ScaleBounds.Bounded 1 w ∧ w (l 3) = 1 ∧
    ∃ a : Bank, a.setup = setup ∧ w (l 2) = Stack.encode a.c0 ∧ Inputs a p n ∧
    ∀ j : Fin n, (step (link f))^[t+RecordRun.readTicks p eps K n j]
        (.call (.pull (first z a.c0)) false [] []) =
        .call (.pull (atRow p eps K z n j)) false [] [] ∧
      project (atRow p eps K z n j) = RecordRun.cut p eps K z n j := by
  intro n k w f t
  obtain ⟨valid,bound,done,_,a,eq,read,input,_,blocks,total,_,_⟩ :=
    feed Inlet.Reader.boot readStep eps K h entry box hz
  have init := (blocks_run blocks).1
  rw [total] at init
  refine ⟨valid,bound,done,a,eq,read,input,?_⟩
  intro j
  refine ⟨?_,rfl⟩
  have row : Walk f
      (.use (digits z) (.boot ((RecordRun.pins p eps K).output (terminal p eps K n a.c0))))
      (RecordRun.readTicks p eps K n j) (atRow p eps K z n j) := by
    obtain ⟨_,hs,hx,hy⟩ := D3MomentRecordTape.selected p eps K input.1 j
    simp only [RecordRun.pins,hs,hx,hy,atRow,RecordRun.tailN,RecordRun.tailW,n,
      Nat.succ_sub_succ_eq_sub]
    simpa only [f,pins,Inlet.run,RecordRun.readTicks,Inlet.pack,RecordRun.tailN,
        RecordRun.tailW,n,Nat.succ_sub_succ_eq_sub] using
      Inlet.use_walk (pins p eps K setup) Inlet.Reader.boot readStep (digits z)
        (Inlet.select (D3MomentRecordTape.scaleBits p n).bits (D3MomentRecordTape.xs p eps K n j)
          (D3MomentRecordTape.ys p eps K n j) (D3MomentRecordTape.pairs p eps K n j)
          (RecordRun.tailN p eps K n j) (RecordRun.tailW p eps K n j))
  rw [Nat.add_comm t,Function.iterate_add_apply]
  exact (congrArg ((step (link f))^[RecordRun.readTicks p eps K n j]) init).trans (walk_run row)

theorem singleton (L : BosRead.Layout p) (heps : 0 < eps) (hK : BosBounds.GainBudget eps K)
    (h : InFrame l g v p 1 setup)
    (entry : SharedLength.Entry l v z) (box : ScaleBounds.Bounded 1 v)
    (hz : valueLE z.reverse = 1) :
    let R := records p eps K 0
    let y := D3MomentRecordTape.ys p eps K 1 0
    let k := SharedLength.ticks z
    let w := (SharedLength.pass l)^[k] v
    let q := coefficientInteger R 0
    let width := Single.width y (y.map Sym.digit)
    SharedLength.Valid l v k ∧ ScaleBounds.Bounded 1 w ∧ w (l 3) = 1 ∧
    ∃ (a : Bank) (t : ℕ) (s : Bool) (raw : List Bool), a.setup = setup ∧ w (l 2) = Stack.encode a.c0 ∧ Inputs a p 1 ∧
      Delivered (Inlet.run (pins p eps K setup)) (first z a.c0) (Inlet.freed z)
        (List.replicate 17 false) (t + (y.length+6) + (2 + mixedTicks p eps K 1))
        (padTicks 17 raw.length) s raw (magnitudeBits 17 q.natAbs) ∧
      s = decide (q < 0) ∧ readWord 13 s raw = computedCoeff R 0 ∧
      t ≤ allowance (dividerSpan width) 1 (bridgeCap width+13) ∧
      raw.length ≤ dividerSpan width + 2 := by
  intro R y k w q width
  obtain ⟨valid,bound,done,_,a,eq,read,input,_,blocks,total,_,_⟩ :=
    feed (m:=0) Inlet.Reader.boot readStep eps K h entry box hz
  obtain ⟨ports,hy,hw⟩ := D3MomentRecordTape.singleton L heps hK input.1
  have out : (RecordRun.pins p eps K).output (terminal p eps K 1 a.c0) = Inlet.singlePort y := by
    simp only [RecordRun.pins,D3MomentRecordTape.scaleStack,D3MomentRecordTape.nodeStack,
      D3MomentRecordTape.weightStack,ports]
    rfl
  have init := (blocks_run blocks).1
  rw [total,out] at init
  have pull := walk_run (Inlet.use_walk (pins p eps K setup) Inlet.Reader.boot readStep
    (digits z) (Inlet.single_front y))
  obtain ⟨t,s,raw,⟨exec,pad⟩,sign,val,ht,len⟩ :=
    Inlet.single_tail (pins p eps K setup) L heps hK z y hy hw
  refine ⟨valid,bound,done,a,t,s,raw,eq,read,input,⟨?_,pad⟩,sign,val,ht,len⟩
  unfold Inlet.run first
  rw [Function.iterate_add_apply,init,Function.iterate_add_apply,pull]
  exact exec

end Coconut.F3CoefficientRun.SetupRun

namespace Coconut.F3CoefficientRun.ProductCell

/-! One F.2 update from two consecutive magnitude words. With
nonnegative nodes, the sign in slot j after k factors is (-1)^(k-j).
The two contributions have this same sign after the subtraction.
This makes unsigned products and one addition sufficient. Factors
and coefficients at this interface are low-bit-first. -/

open Turing
open NoPECoefficientDivisionTM2Writeback (Sym)
open NoPECoefficientDivisionWriteback (num decode)
open NoPECoefficientDivisionSweep (bit)
open Inlet (join)
abbrev Word := List Bool

inductive State where
  | copyA (x : Word) (u : NoPECoefficientFactorCopy.State)
  | copyX (a : Word) (u : Mul.State) (v : NoPECoefficientFactorCopy.State)
  | left (a x : Word) (u v : Mul.State)
  | right (a x low leftProd : Word) (v : Mul.State)
  | erase (a x low leftProd rightProd old : Word)
  | flip (a x low leftProd rightProd rev : Word)
  | cast (a x low leftProd rev : Word) (column : List Sym)
  | add (a x low : Word) (reg : Add)

def start (a x low old : Word) : State :=
  .copyA x (NoPECoefficientFactorCopy.start a low old)

/-- The preserved .out and .y ports are forwarded into the next
instruction. Neither operand is rebuilt from a numerical value. -/
def request : State → Request State
  | .copyA x u =>
    match TM2.step NoPECoefficientFactorCopy.table u with
    | some u' => .tick (.copyA x u')
    | none => .tick (.copyX (u.stk .out) (Mul.outer false false [] (u.stk .save) (u.stk .y))
        (NoPECoefficientFactorCopy.start x (u.stk .keep) []))
  | .copyX a u v =>
    match TM2.step NoPECoefficientFactorCopy.table v with
    | some v' => .tick (.copyX a u v')
    | none => .tick (.left a (v.stk .out) u (Mul.outer false false [] (v.stk .save) (v.stk .y)))
  | .left a x u v =>
    match TM2.step Mul.table u with
    | some u' => .tick (.left a x u' v)
    | none => .tick (.right a x (u.stk .y) (u.stk .x) v)
  | .right a x low t v =>
    match TM2.step Mul.table v with
    | some v' => .tick (.right a x low t v')
    | none => .tick (.erase a x low t (v.stk .x) (v.stk .y))
  | .erase a x low t r (_::old) => .tick (.erase a x low t r old)
  | .erase a x low t r [] => .tick (.flip a x low t r [])
  | .flip a x low t (b::r) tmp => .tick (.flip a x low t r (b::tmp))
  | .flip a x low t [] tmp => .tick (.cast a x low t tmp [])
  | .cast a x low t (b::tmp) k => .tick (.cast a x low t tmp (.digit b::k))
  | .cast a x low t [] k => .tick (.add a x low (.scan false false false t k []))
  | .add a x low (.done s t) => .close (.add a x low (.done s t))
  | .add a x low q => .tick (.add a x low (addStep q))

theorem copy_lift (f : NoPECoefficientFactorCopy.State → State)
    (hf : ∀ u v, TM2.step NoPECoefficientFactorCopy.table u = some v →
      request (f u) = .tick (f v))
    {i : ℕ} {a b : NoPECoefficientFactorCopy.State}
    (h : NoPECoefficientFactorCopy.run i a = some b) :
    Walk request (f a) i (f b) := by
  induction i generalizing a with
  | zero => cases Option.some.inj h; exact .refl
  | succ i ih =>
    rw [NoPECoefficientFactorCopy.run] at h
    cases e : TM2.step NoPECoefficientFactorCopy.table a with
    | none => simp [e] at h
    | some v => exact .next (hf _ _ e) (ih (a:=v) (by simpa [e] using h))

theorem mul_lift (f : Mul.State → State)
    (hf : ∀ u v, TM2.step Mul.table u = some v → request (f u) = .tick (f v))
    {i : ℕ} {a b : Mul.State} (h : Mul.run i a = some b) :
    Walk request (f a) i (f b) := by
  induction i generalizing a with
  | zero => cases Option.some.inj h; exact .refl
  | succ i ih =>
    rw [Mul.run] at h
    cases e : TM2.step Mul.table a with
    | none => simp [e] at h
    | some v => exact .next (hf _ _ e) (ih (a:=v) (by simpa [e] using h))

variable (a x low old : Word)

def product (a y : Word) := Mul.finishWord y a.reverse []
def firstTicks (a x low old : Word) :=
  NoPECoefficientFactorCopy.clock a + ((NoPECoefficientFactorCopy.clock x +
    ((Mul.clock low a.reverse [] + ((Mul.clock old x.reverse [] + 1) + 1)) + 1)) + 1)

theorem products :
    Walk request (start a x low old) (firstTicks a x low old)
      (.erase a x low (product a low) (product x old) old) := by
  let u := Mul.outer false false [] low a.reverse
  let v := Mul.outer false false [] old x.reverse
  have h₁ := copy_lift (State.copyA x) (by intro u v e; simp [request,e])
    (NoPECoefficientFactorCopy.reaches a low old)
  have h₂ := copy_lift (State.copyX a u) (by intro r s e; simp [request,e])
    (NoPECoefficientFactorCopy.reaches x old [])
  have h₃ := mul_lift (fun t => State.left a x t v) (by intro r s e; simp [request,e])
    (Mul.multiply a.reverse low).1
  have h₄ := mul_lift (State.right a x low (product a low)) (by intro r s e; simp [request,e])
    (Mul.multiply x.reverse old).1
  exact join h₁ (.next rfl (join h₂ (.next rfl (join h₃ (.next rfl (join h₄ (.next rfl .refl)))))))

theorem collect (t r : Word) :
    Walk request (.erase a x low t r old) (old.length + 2*r.length + 3)
      (.add a x low (.scan false false false t (r.map Sym.digit) [])) := by
  have drop (y : Word) : Walk request (.erase a x low t r y) (y.length+1)
      (.flip a x low t r []) := by
    induction y with
    | nil => exact .next rfl .refl
    | cons d y ih => exact .next rfl ih
  have flip (y z : Word) : Walk request (.flip a x low t y z) (y.length+1)
      (.cast a x low t (y.reverse ++ z) []) := by
    induction y generalizing z with
    | nil => exact .next rfl .refl
    | cons d y ih =>
      rw [List.reverse_cons,List.append_assoc,List.singleton_append]
      exact .next rfl (ih _)
  have cast (y : Word) (k : List Sym) : Walk request (.cast a x low t y k) (y.length+1)
      (.add a x low (.scan false false false t (y.reverse.map Sym.digit ++ k) [])) := by
    induction y generalizing k with
    | nil => exact .next rfl .refl
    | cons d y ih =>
      rw [List.reverse_cons,List.map_append,List.append_assoc,List.map_singleton,List.singleton_append]
      exact .next rfl (ih _)
  have steps := join (join (drop old) (flip r [])) (cast (r.reverse ++ []) [])
  simp only [List.append_nil,List.length_reverse,List.reverse_reverse] at steps
  rw [show old.length+2*r.length+3 = old.length+1+(r.length+1)+(r.length+1) by omega]
  exact steps

theorem positive_word (w : Word) : signed false w = num w := by
  induction w with
  | nil => rfl
  | cons b w ih => rw [signed,ih,NoPECoefficientMultiplyCarry.num_cons]; push_cast; ring

theorem negative_word (w : Word) : signed true w < 0 := by
  induction w with
  | nil => decide
  | cons b w ih => rw [signed]; cases b <;> norm_num [bit] <;> omega

/-- The add controller is absorbing at done. Cut its proved execution
at the first such state; extra stationary steps are never charged. -/
theorem through {q : Add} {n : ℕ} {w : Word} (h : addStep^[n] q = .done false w) :
    ∃ i ≤ n, Walk request (.add a x low q) i (.add a x low (.done false w)) := by
  induction n generalizing q with
  | zero => change q = _ at h; subst q; exact ⟨0,le_rfl,.refl⟩
  | succ n ih =>
    cases q with
    | done s y =>
      rw [Function.iterate_fixed (show addStep (.done s y) = .done s y from rfl)] at h
      cases h
      exact ⟨0,Nat.zero_le _,.refl⟩
    | scan | rewind =>
      rw [Function.iterate_succ_apply] at h
      obtain ⟨i,hi,walk⟩ := ih h
      exact ⟨i+1,Nat.succ_le_succ hi,.next rfl walk⟩

theorem sum_walk (t r : Word) :
    ∃ i w, Walk request (.add a x low (.scan false false false t (r.map Sym.digit) [])) i
      (.add a x low (.done false w)) ∧
      num w = num t + num r ∧ w.length = max t.length r.length + 1 ∧
      i ≤ addTicks t r := by
  obtain ⟨s,w,run,len,val⟩ := add_run false false t r
  rw [positive_word, show decode false r = (num r : ℤ) by simp [decode]] at val
  have hs : s = false := by
    cases s with
    | false => rfl
    | true => have := negative_word w; omega
  subst s
  rw [positive_word] at val
  obtain ⟨i,cap,steps⟩ := through a x low run
  exact ⟨i,w,steps,by omega,len,cap⟩

def work (b : ℕ) := 2*(2*b+2) + 2*(b*(3*(b+2*b)+8)+1) + 4 +
  (b+2*(b+2*b)+3) + (2*(b+2*b)+3)

/-- A and X are retained, low becomes the next old coefficient and
the consumed old coefficient is wiped. The multiplicative growth of
the *word lengths* is avoided by using the short factors as MSB
multipliers. The new length grows by at most 2*f+1 per round. -/
theorem run {b f : ℕ} (ha : a.length ≤ f) (hx : x.length ≤ f)
    (hf : f ≤ b) (hl : low.length ≤ b) (ho : old.length ≤ b) :
    ∃ i w, Walk request (start a x low old) i (.add a x low (.done false w)) ∧
      num w = num a * num low + num x * num old ∧
      w.length ≤ max low.length old.length + 2*f + 1 ∧ i ≤ work b := by
  obtain ⟨i,w,steps,val,len,time⟩ := sum_walk a x low (product a low) (product x old)
  have one (u y : Word) (hu : u.length ≤ f) (hy : y.length ≤ b) :
      num (product u y) = num u * num y ∧
      (product u y).length ≤ y.length+2*f ∧
      Mul.clock y u.reverse [] ≤ b*(3*(b+2*b)+8)+1 := by
    obtain ⟨_,_,v,k,t⟩ := Mul.multiply u.reverse y
    rw [List.reverse_reverse] at v
    rw [List.length_reverse] at k t
    have le : u.length ≤ b := hu.trans hf
    exact ⟨v,k.trans (by omega),t.trans (by gcongr)⟩
  obtain ⟨v₁,k₁,t₁⟩ := one a low ha hl
  obtain ⟨v₂,k₂,t₂⟩ := one x old hx ho
  rw [v₁,v₂] at val
  have full := join (join (products a x low old)
    (collect a x low old (product a low) (product x old))) steps
  refine ⟨_,w,full,val,by omega,?_⟩
  unfold addTicks at time
  unfold work firstTicks NoPECoefficientFactorCopy.clock
  omega

end Coconut.F3CoefficientRun.ProductCell

namespace Coconut.F3CoefficientRun.ProductSweep

/-! A descending pass over a flat tape. Each magnitude is most
significant bit first and ends with a separator. During the pass the
old coefficient at degree j is buffered until j-1 has been read. The
new tape is then swept back to descending order. An empty source
initiates the final update with zero as the missing lower neighbor.
There is no size argument, degree lookup, or array in the controller. -/
open NoPECoefficientDivisionWriteback (num)
open Inlet (join)
open ProductCell (Word)
abbrev Tape := List (Option Bool)

def record (x : Word) (tail : Tape) := x.reverse.map some ++ none::tail
def tape (xs : List Word) : Tape := xs.foldr record []

inductive State where
  | read (a x old : Word) (src : Tape) (low : Word) (dst : Tape)
  | cell (last : Bool) (src dst : Tape) (u : ProductCell.State)
  | emit (last : Bool) (a x low : Word) (src dst : Tape) (out : Word)
  | rewind (a x : Word) (src : Tape) (tmp : Word) (dst : Tape)
  | send (a x : Word) (src : Tape) (tmp : Word) (dst : Tape)
  | ready (a x : Word) (dst : Tape)
  | fault

def start (a x : Word) (src : Tape) : State := .read a x [] src [] []

def step : State → Request State
  | .read a x old (some b :: src) low dst => .tick (.read a x old src (b::low) dst)
  | .read a x old (none :: src) low dst =>
    .tick (.cell false src dst (ProductCell.start a x low old))
  | .read a x old [] low dst => .tick (.cell true [] dst (ProductCell.start a x low old))
  | .cell last src dst u =>
    match ProductCell.request u with
    | .tick q => .tick (.cell last src dst q)
    | .close (.add a x low (.done false w)) => .tick (.emit last a x low src (none::dst) w)
    | _ => .tick .fault
  | .emit e a x low src dst (b::out) => .tick (.emit e a x low src (some b::dst) out)
  | .emit false a x low src dst [] => .tick (.read a x low src [] dst)
  | .emit true a x [] [] dst [] => .tick (.rewind a x dst [] [])
  | .rewind a x (some b::src) tmp dst => .tick (.rewind a x src (b::tmp) dst)
  | .rewind a x (none::src) tmp dst => .tick (.send a x src tmp (none::dst))
  | .rewind a x [] [] dst => .tick (.ready a x dst)
  | .send a x src (b::tmp) dst => .tick (.send a x src tmp (some b::dst))
  | .send a x src [] dst => .tick (.rewind a x src [] dst)
  | .ready a x dst => .close (.ready a x dst)
  | _ => .tick .fault

variable (a x : Word)

theorem intake (old u : Word) (src dst : Tape) :
    Walk step (.read a x old (record u src) [] dst) (u.length+1)
      (.cell false src dst (ProductCell.start a x u old)) := by
  have go (w t : Word) : Walk step
      (.read a x old (w.map some ++ none::src) t dst) (w.length+1)
      (.cell false src dst (ProductCell.start a x (w.reverse ++ t) old)) := by
    induction w generalizing t with
    | nil => exact .next rfl .refl
    | cons b w ih =>
      rw [List.reverse_cons,List.append_assoc,List.singleton_append]
      exact .next rfl (ih _)
  simpa only [record,List.reverse_reverse,List.length_reverse,List.append_nil] using go u.reverse []

theorem lift (last : Bool) (src dst : Tape)
    {u v : ProductCell.State} {i : ℕ} (h : Walk ProductCell.request u i v) :
    Walk step (.cell last src dst u) i (.cell last src dst v) := by
  induction h with
  | refl => exact .refl
  | next e _ ih => exact .next (by simp [step,e]) ih

theorem emit (e : Bool) (low w : Word) (src dst : Tape) :
    Walk step (.cell e src dst (.add a x low (.done false w))) (w.length+1)
      (.emit e a x low src (record w dst) []) := by
  have go (y : Word) (t : Tape) : Walk step (.emit e a x low src t y) y.length
      (.emit e a x low src (y.reverse.map some ++ t) []) := by
    induction y generalizing t with
    | nil => exact .refl
    | cons b y ih =>
      rw [List.reverse_cons,List.map_append,List.append_assoc,List.map_singleton,List.singleton_append]
      cases e <;> cases low <;> cases src <;> exact .next rfl (ih _)
  exact .next rfl (go _ _)

theorem reverse_record (w : Word) (src dst : Tape) :
    Walk step (.rewind a x (record w src) [] dst) (2*w.length+2)
      (.rewind a x src [] (record w dst)) := by
  have r (u t : Word) : Walk step (.rewind a x (u.map some ++ none::src) t dst)
      (u.length+1) (.send a x src (u.reverse ++ t) (none::dst)) := by
    induction u generalizing t with
    | nil => exact .next rfl .refl
    | cons b u ih =>
      rw [List.reverse_cons,List.append_assoc,List.singleton_append]
      exact .next rfl (ih _)
  have s (u : Word) (d : Tape) : Walk step (.send a x src u d) (u.length+1)
      (.rewind a x src [] (u.reverse.map some ++ d)) := by
    induction u generalizing d with
    | nil => exact .next rfl .refl
    | cons b u ih =>
      rw [List.reverse_cons,List.map_append,List.append_assoc,List.map_singleton,List.singleton_append]
      exact .next rfl (ih _)
  have first := r w.reverse []
  simp only [List.reverse_reverse,List.length_reverse,List.append_nil] at first
  rw [show 2*w.length+2 = w.length+1+(w.length+1) by omega]
  exact join first (s _ _)

theorem reverse_all (ws : List Word) (xs : List Word) :
    Walk step (.rewind a x (tape ws) [] (tape xs)) (2*(tape ws).length+1)
      (.ready a x (tape (ws.reverse ++ xs))) := by
  induction ws generalizing xs with
  | nil => exact .next rfl .refl
  | cons w ws ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append]
    have e : (tape (w::ws)).length = w.length+1+(tape ws).length := by
      change (record w (tape ws)).length = _
      simp [record]; omega
    rw [e,show 2*(w.length+1+(tape ws).length)+1 =
      2*w.length+2+(2*(tape ws).length+1) by omega]
    exact join (reverse_record a x w _ _) (ih (w::xs))

def Width (b : ℕ) (us : List Word) := ∀ u ∈ us, u.length ≤ b

theorem tape_bound {b : ℕ} {us : List Word} (h : Width b us) :
    (tape us).length ≤ us.length * (b+1) := by
  induction us with
  | nil => simp [tape]
  | cons w ws ih =>
    have one := h w List.mem_cons_self
    have rest := ih (fun u hu => h u (List.mem_cons_of_mem _ hu))
    change (record w (tape ws)).length ≤ _
    simp only [record,List.length_append,List.length_map,List.length_reverse,
      List.length_cons,Nat.succ_mul]
    omega

def limbs (a x old : ℕ) : List ℕ → List ℕ
  | [] => [x*old]
  | y::ys => (a*y+x*old) :: limbs a x y ys

def perWrite (b f : ℕ) := b+1 + ProductCell.work b + (b+2*f+1+1) + 1

/-- A sweep invariant. In the final state exactly one output record
per write is present, in reverse chronological order. The old tape
is gone, including the buffered high coefficient. -/
theorem writes {b f : ℕ} (ha : a.length ≤ f) (hx : x.length ≤ f) (hf : f ≤ b)
    (ws : List Word) (hw : Width b ws) (old : Word) (ho : old.length ≤ b)
    (prior : List Word) :
    ∃ i out, Walk step (.read a x old (tape ws) [] (tape prior)) i
        (.rewind a x (tape (out.reverse ++ prior)) [] []) ∧
      out.map num = limbs (num a) (num x) (num old) (ws.map num) ∧
      out.length = ws.length+1 ∧ Width (b+2*f+1) out ∧
      i ≤ (ws.length+1)*perWrite b f := by
  induction ws generalizing old prior with
  | nil =>
    obtain ⟨t,w,go,numw,len,time⟩ := ProductCell.run a x [] old ha hx hf (by simp) ho
    have use := lift true [] (tape prior) go
    have seq := join use (emit a x true [] w [] (tape prior))
    have endp : Walk step (.emit true a x [] [] (record w (tape prior)) []) 1
        (.rewind a x (record w (tape prior)) [] []) := .next rfl .refl
    refine ⟨_,[w],.next rfl (join seq endp),?_,rfl,?_,?_⟩
    · simp [limbs,numw,show num [] = 0 by rfl]
    · simp [Width]
      simp at len
      omega
    · simp only [List.length_nil] at len ⊢
      rw [Nat.one_mul]
      unfold perWrite
      omega
  | cons u us ih =>
    have hu := hw u List.mem_cons_self
    have rest : Width b us := fun y hy => hw y (List.mem_cons_of_mem _ hy)
    obtain ⟨t,w,go,numw,len,time⟩ := ProductCell.run a x u old ha hx hf hu ho
    have first := intake a x old u (tape us) (tape prior)
    have mult := lift false (tape us) (tape prior) go
    have transfer := emit a x false u w (tape us) (tape prior)
    obtain ⟨k,out,walk,nums,le,wide,cap⟩ := ih rest u hu (w::prior)
    have join' : Walk step
        (.emit false a x u (tape us) (record w (tape prior)) []) (k+1)
        (.rewind a x (tape (out.reverse ++ (w::prior))) [] []) := .next rfl walk
    have all := join (join (join first mult) transfer) join'
    refine ⟨u.length+1+t+(w.length+1)+(k+1),w::out,?_,?_,by simp [le],?_,?_⟩
    · rw [List.reverse_cons,List.append_assoc,List.singleton_append]
      exact all
    · rw [List.map_cons,numw,nums,List.map_cons,limbs]
    · intro v hv
      rcases List.mem_cons.mp hv with rfl | h
      · omega
      exact wide v h
    · rw [List.length_cons,Nat.succ_mul (us.length+1)]
      unfold perWrite at *
      omega

def rate (b f : ℕ) := perWrite b f + 2*(b+2*f+1+1)+1

theorem run {b f : ℕ} (ha : a.length ≤ f) (hx : x.length ≤ f) (hf : f ≤ b)
    (ws : List Word) (hw : Width b ws) :
    ∃ i out, Walk step (start a x (tape ws)) i (.ready a x (tape out)) ∧
      out.map num = limbs (num a) (num x) 0 (ws.map num) ∧
      out.length = ws.length+1 ∧ Width (b+2*f+1) out ∧
      i ≤ (ws.length+1)*rate b f := by
  obtain ⟨t,out,body,nums,len,wide,cap⟩ := writes a x ha hx hf ws hw [] (by simp) []
  have back := reverse_all a x out.reverse []
  simp only [List.append_nil,List.reverse_reverse] at body back
  have size := tape_bound (us:=out.reverse) (b:=b+2*f+1)
    (fun u hu => wide u (List.mem_reverse.mp hu))
  rw [List.length_reverse,len] at size
  refine ⟨_,out,join body back,nums,len,wide,?_⟩
  rw [rate,Nat.mul_add,Nat.mul_add,Nat.mul_one,← Nat.mul_assoc _ 2,Nat.mul_comm _ 2,
    Nat.mul_assoc 2]
  omega

open IntegerProductTable (previous writeDown newCoeff)

/-- Decode from the highest coefficient down. The top sign is plus
and every record boundary toggles the sign, also for zero records. -/
def value : List ℕ → ℕ → ℤ
  | [], _ => 0
  | b::bs, j => -value bs j + if j = bs.length then (b : ℤ) else 0

theorem above (xs : List ℕ) {j : ℕ} (hj : xs.length ≤ j) : value xs j = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.length_cons] at hj
    rw [value,ih (by omega),if_neg (by omega)]
    norm_num

theorem shift (b : ℕ) (bs : List ℕ) (j : ℕ) :
    previous (value (b::bs)) j =
      -previous (value bs) j + if j = bs.length+1 then (b:ℤ) else 0 := by
  cases j with
  | zero => simp [previous]
  | succ j => simp [previous,value]

theorem limb_count (A X old : ℕ) (ws : List ℕ) :
    (limbs A X old ws).length = ws.length+1 := by
  induction ws generalizing old with
  | nil => rfl
  | cons u us ih => simp [limbs,ih]

theorem update (A X old : ℕ) (ws : List ℕ) (j : ℕ) :
    value (limbs A X old ws) j = newCoeff A X (value ws) j +
      if j = ws.length then (X:ℤ)*old else 0 := by
  induction ws generalizing old with
  | nil =>
    cases j <;> simp [value,limbs,newCoeff,previous]
  | cons u us ih =>
    rw [limbs,value,ih,limb_count,newCoeff,newCoeff,shift,value,List.length_cons]
    push_cast
    split_ifs <;> ring

def Mirrors (ws : List Word) (table : Array ℤ) :=
  ∀ j, IntegerProductTable.read table j = value (ws.map num) j

theorem initial (n : ℕ) : Mirrors [[true]] (IntegerProductTable.initialTable n) := by
  intro j
  have one : num [true] = 1 := rfl
  simp only [List.map_cons,List.map_nil,one,value,List.length_nil,neg_zero,zero_add]
  by_cases h : j = 0
  · subst j
    simp [IntegerProductTable.read,IntegerProductTable.initialTable]
  · rw [IntegerProductTable.read,IntegerProductTable.initialTable,
      Array.getElem?_setIfInBounds_ne (Ne.symm h)]
    by_cases l : j < n+1 <;> simp [h,l]

theorem correct {table : Array ℤ} {ws out : List Word}
    (room : ws.length < table.size) (holds : Mirrors ws table)
    (trace : out.map num = limbs (num a) (num x) 0 (ws.map num)) :
    Mirrors out (writeDown (num a) (num x) ws.length table).1 := by
  intro j
  have funEq : IntegerProductTable.read table = value (ws.map num) := funext holds
  rw [writeDown,IntegerProductTable.writeDown_invariant _ _ _ room le_rfl,
    trace,funEq]
  by_cases hj : j ≤ ws.length
  · rw [if_pos ⟨by omega,hj⟩,update]
    simp
  rw [if_neg (by omega),above _ (by simp; omega),above _ (by rw [limb_count,List.length_map]; omega)]

/-- The input tape itself determines the descending loop and the new
degree. The array is used only to identify its decoded result. -/
theorem write_down {b f : ℕ} (ha : a.length ≤ f) (hx : x.length ≤ f) (hf : f ≤ b)
    {table : Array ℤ} {ws : List Word} (hw : Width b ws)
    (room : ws.length < table.size) (holds : Mirrors ws table) :
    ∃ i out, Walk step (start a x (tape ws)) i (.ready a x (tape out)) ∧
      Mirrors out (writeDown (num a) (num x) ws.length table).1 ∧
      out.length = ws.length+1 ∧ Width (b+2*f+1) out ∧
      i ≤ (ws.length+1)*rate b f := by
  obtain ⟨i,out,path,vals,len,size,clock⟩ := run a x ha hx hf ws hw
  exact ⟨i,out,path,correct a x room holds vals,len,size,clock⟩

end Coconut.F3CoefficientRun.ProductSweep

namespace Coconut.F3CoefficientRun.ProductPass

/-! Product sweep driver. Read the actual framed node stack from
D.3. The exponent is not passed to the control. The first node
digit starts a stack [1], each later digit pushes a low zero. A
reverse archive restores every input glyph after the last sweep.
Scale and weights stay in their own read-only cells. -/

open Inlet (join Tape)
open ProductCell (Word)
open NoPECoefficientDivisionWriteback (num)
open F4ReciprocalBitStream (frame recordBit valueLE)
abbrev Cells := ProductSweep.Tape

inductive PC where
  | openRow (src archive : Tape) (table : Cells)
  | take (src archive : Tape) (table : Cells) (a x : Word)
  | sweep (src archive : Tape) (q : ProductSweep.State)
  | release (src archive : Tape) (table : Cells) (a x : Word)
  | restore (src archive : Tape) (table : Cells)
  | done (src : Tape) (table : Cells)
  | fault

def control : PC → Request PC
  | .openRow [] rev tab => .tick (.restore [] rev tab)
  | .openRow (g::t) rev tab =>
    .tick (if g = 2 then .take t (g::rev) tab [] [] else .fault)
  | .take (g::t) rev tab a x =>
    .tick (if g.val < 2 then
      .take t (g::rev) tab (x.isEmpty::a) (decide (g=1)::x)
    else if g = 3 then .sweep t (g::rev) (ProductSweep.start a x tab)
    else .fault)
  | .sweep src rev q =>
    match ProductSweep.step q with
    | .tick w => .tick (.sweep src rev w)
    | .close (.ready a x tab) => .tick (.release src rev tab a x)
    | _ => .tick .fault
  | .release src rev tab (_::a) (_::x) => .tick (.release src rev tab a x)
  | .release src rev tab [] [] => .tick (.openRow src rev tab)
  | .restore src (g::rev) tab => .tick (.restore (g::src) rev tab)
  | .restore src [] tab => .tick (.done src tab)
  | .done src tab => .close (.done src tab)
  | _ => .tick .fault

theorem scan (src rev : Tape) (tab : Cells) (y a x : Word) (hx : x ≠ []) :
    Walk control (.take (Inlet.stream y src) rev tab a x) (y.length+1)
      (.sweep src (3::((y.map recordBit).reverse ++ rev))
        (ProductSweep.start (List.replicate y.length false ++ a) (y.reverse ++ x) tab)) := by
  induction y generalizing rev a x with
  | nil => exact .next rfl .refl
  | cons d y ih =>
    rw [List.map_cons,List.reverse_cons,List.reverse_cons,List.append_assoc,List.append_assoc,
      List.singleton_append,List.singleton_append,List.length_cons,List.replicate_add,
      List.append_assoc,List.replicate_one,List.singleton_append]
    refine .next ?_ (ih (recordBit d :: rev) (false::a) (d::x) (by simp))
    cases d <;> cases x <;> simp_all only [List.cons_ne_nil,not_true_eq_false,ne_eq,
      Inlet.stream,List.map_cons,List.cons_append,control,recordBit,List.isEmpty_cons] <;> rfl

theorem open_record (src rev : Tape) (tab : Cells) (x : Word) (f : ℕ)
    (len : x.length = f+1) :
    Walk control (.openRow (frame x.reverse ++ src) rev tab) (x.length+2)
      (.sweep src ((frame x.reverse).reverse ++ rev)
        (ProductSweep.start (RecordRun.power f).reverse x tab)) := by
  obtain ⟨d,t,e⟩ : ∃ d t, x.reverse = d::t := by
    cases he : x.reverse with
    | nil => have := congrArg List.length he; simp [len] at this
    | cons d t => exact ⟨d,t,rfl⟩
  have hx : x = t.reverse ++ [d] := by simpa using congrArg List.reverse e
  have l : t.length = f := by rw [hx] at len; simpa using len
  have go := scan src (recordBit d::2::rev) tab t [true] [d] (by simp)
  rw [l,← hx] at go
  rw [e,len]
  have one : Walk control (.openRow (frame (d::t) ++ src) rev tab) 2
      (.take (Inlet.stream t src) (recordBit d::2::rev) tab [true] [d]) := by
    have h : frame (d::t) ++ src = 2::recordBit d::Inlet.stream t src := by
      simp [frame,Inlet.stream]
    rw [h]
    cases d <;> exact .next rfl (.next rfl .refl)
  rw [Nat.add_comm _ 2]
  simpa [frame,RecordRun.power,List.append_assoc] using join one go

theorem sweep (src rev : Tape) {q r : ProductSweep.State} {i : ℕ}
    (h : Walk ProductSweep.step q i r) :
    Walk control (.sweep src rev q) i (.sweep src rev r) := by
  induction h with
  | refl => exact .refl
  | next e _ ih => exact .next (by simp [control,e]) ih

theorem release (src rev : Tape) (tab : Cells) (a x : Word) (len : a.length=x.length) :
    Walk control (.sweep src rev (.ready a x tab)) (x.length+2) (.openRow src rev tab) := by
  have go (y z : Word) (h : y.length=z.length) :
      Walk control (.release src rev tab y z) (z.length+1) (.openRow src rev tab) := by
    induction y generalizing z with
    | nil => cases z with
      | nil => exact .next rfl .refl
      | cons => simp at h
    | cons d y ih => cases z with
      | nil => simp at h
      | cons b z => exact .next rfl (ih z (by simpa using h))
  exact .next rfl (go a x len)

theorem restore (rev : Tape) (tab : Cells) :
    Walk control (.openRow [] rev tab) (rev.length+2) (.done rev.reverse tab) := by
  have go (u t : Tape) :
      Walk control (.restore t u tab) (u.length+1) (.done (u.reverse ++ t) tab) := by
    induction u generalizing t with
    | nil => exact .next rfl .refl
    | cons d u ih =>
      rw [List.reverse_cons,List.append_assoc,List.singleton_append]
      exact .next rfl (ih _)
  exact .next rfl (by simpa using go rev [])

open ProductSweep (tape Mirrors Width)
open IntegerProductTable (writeDown rounds initialTable execute)

def source (xs : List Word) := xs.flatMap (fun x => frame x.reverse)
def numbers (xs : List Word) := xs.map (fun x => (num x : ℤ))
def span (f k : ℕ) := f+k*(2*f+1)

def cost (f k : ℕ) : ℕ → ℕ
  | 0 => 0
  | r+1 => f+2+(k+2)*ProductSweep.rate (span f k) f+(f+2)+cost f (k+1) r

theorem size (xs : List Word) (f : ℕ) (h : ∀ x ∈ xs, x.length = f) :
    (source xs).length = xs.length*(f+2) := by
  induction xs with
  | nil => simp [source]
  | cons x xs ih =>
    have r := ih (fun u hu => h u (List.mem_cons_of_mem _ hu))
    change (frame x.reverse ++ source xs).length = _
    simp only [List.length_append,frame,List.length_cons,List.length_map,List.length_reverse,
      List.length_nil,h x List.mem_cons_self,r,Nat.succ_mul]
    omega

/-- After k factors, the next node is at the top of src. The table
has exactly k+1 records, even when a coefficient vanishes. -/
theorem loop (s : ℕ) (xs : List Word) (lengths : ∀ x ∈ xs, x.length=s+1)
    (k : ℕ) (rev : Tape) (tab : Array ℤ) (ws : List Word)
    (room : k+xs.length < tab.size) (count : ws.length=k+1)
    (wide : Width (span (s+1) k) ws) (holds : Mirrors ws tab) :
    ∃ i out, Walk control (.openRow (source xs) rev (tape ws)) i
          (.openRow [] ((source xs).reverse ++ rev) (tape out)) ∧
      Mirrors out (rounds (2^s) (numbers xs) k tab).1 ∧
      out.length = k+xs.length+1 ∧ Width (span (s+1) (k+xs.length)) out ∧
      i ≤ cost (s+1) k xs.length := by
  induction xs generalizing k rev tab ws with
  | nil => exact ⟨0,ws,.refl,holds,count,wide,le_rfl⟩
  | cons x xs ih =>
    have hx := lengths x List.mem_cons_self
    have tail := fun y hy => lengths y (List.mem_cons_of_mem x hy)
    have ha : (RecordRun.power s).reverse.length = s+1 := by simp [RecordRun.power]
    have left := open_record (source xs) rev (tape ws) x s hx
    have enough : ws.length < tab.size := by rw [List.length_cons] at room; omega
    obtain ⟨t,mid,go,hm,len,wid,limit⟩ := ProductSweep.write_down (RecordRun.power s).reverse x
      ha.le hx.le (by unfold span; omega) wide enough holds
    rw [Inlet.num_value,RecordRun.power_value,count] at hm
    rw [count] at len limit
    change t ≤ (k+2)*ProductSweep.rate (span (s+1) k) (s+1) at limit
    have more : k+1+xs.length < (writeDown (2^s) (num x) (k+1) tab).1.size := by
      rw [writeDown,(IntegerProductTable.writePrefix_size_count _ _ _ _ _).1]
      rw [List.length_cons] at room
      omega
    have width : span (s+1) k + 2*(s+1) + 1 = span (s+1) (k+1) := by
      unfold span
      rw [Nat.succ_mul k]
      omega
    rw [width] at wid
    let saved := (frame x.reverse).reverse ++ rev
    have body := sweep (source xs) saved go
    have right := release (source xs) saved (tape mid) _ _ (ha.trans hx.symm)
    obtain ⟨i,out,finish,correct,len',wide',time⟩ :=
      ih tail (k+1) saved _ mid more len wid hm
    have seq := join (join (join left body) right) finish
    have eq : k+(x::xs).length=k+1+xs.length := by simp; omega
    rw [eq]
    refine ⟨x.length+2+t+(x.length+2)+i,out,?_,correct,len',wide',?_⟩
    · rw [show source (x::xs) = frame x.reverse ++ source xs by rfl,
        List.reverse_append,List.append_assoc]
      exact seq
    · rw [List.length_cons,cost]
      omega

def ticks (s n : ℕ) := cost (s+1) 0 n + (n*(s+1+2)+2)

theorem execute_all (s : ℕ) (xs : List Word) (lengths : ∀ x ∈ xs, x.length=s+1)
    (nodes : Array ℤ) (values : numbers xs = nodes.toList) :
    ∃ i out, Walk control (.openRow (source xs) [] (tape [[true]])) i
          (.done (source xs) (tape out)) ∧
      Mirrors out (execute s nodes).2.1 ∧ out.length = nodes.size+1 ∧
      Width (span (s+1) nodes.size) out ∧ i ≤ ticks s nodes.size := by
  have count : xs.length = nodes.size := by simpa [numbers] using congrArg List.length values
  obtain ⟨i,out,run,corr,len,wide,cap⟩ := loop s xs lengths 0 [] (initialTable nodes.size)
    [[true]] (by simp [initialTable,count]) rfl (by simp [Width,span]) (ProductSweep.initial _)
  rw [List.append_nil] at run
  have back := restore (source xs).reverse (tape out)
  rw [List.reverse_reverse,List.length_reverse,size xs _ lengths] at back
  rw [values] at corr
  rw [Nat.zero_add,count] at len wide
  refine ⟨_,out,join run back,corr,len,wide,?_⟩
  rw [← count,ticks]
  omega

end Coconut.F3CoefficientRun.ProductPass

namespace Coconut.F3CoefficientRun.ProductPass

open Inlet (Tape)
open ProductCell (Word)
open ProductSweep (tape Mirrors Width)
open GeneratedLoaderMomentRecords (records)
open D3MomentRecordTape (xs ys table terminal scaleBits)
open D3MomentRecordTape.Configured (Bank Inputs Call mixedTicks)
open IntegerProductTable (execute)
open F4ReciprocalBitStream (valueLE frame)

variable {p m d : ℕ} {eps K : ℚ}

/-- The table of words here is used only to interpret the emitted
source stack, never to initialize the machine. -/
def words (p : ℕ) (eps K : ℚ) (n : ℕ) := (List.range' 0 n).map (xs p eps K n)

theorem from_records (L : BosRead.Layout p) (heps : 0 < eps)
    (hK : BosBounds.GainBudget eps K) {a : Bank} (input : Inputs a p (m+1)) :
    let n := m+1
    let R := records p eps K m
    let u := (RecordRun.pins p eps K).output (terminal p eps K n a.c0)
    let seq := words p eps K n
    u = ⟨D3MomentRecordTape.pack R.nodeBits.bits,source seq,table (ys p eps K n) 0 n⟩ ∧
      (∀ x ∈ seq, x.length = R.nodeBits+1) ∧ numbers seq = (Array.ofFn R.nodes).toList := by
  intro n R u seq
  have final := (D3MomentRecordTape.inlet_spec p eps K input.1).2.2.2.2
  refine ⟨?_,?_,?_⟩
  · unfold u R seq n
    rw [final,D3MomentRecordTape.scaleBits_eq]
    simp only [source,words,List.flatMap_map]
    rfl
  · intro x hx
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    simp [xs,D3MomentRecordTape.digits_length,R,D3MomentRecordTape.scaleBits_eq,n]
  · apply List.ext_getElem (by simp [numbers,seq,words,n])
    intro i _ hi
    have h : i < m+1 := by simpa using hi
    have v := (D3MomentRecordTape.selected_values L heps hK ⟨i,h⟩).1
    simp only [numbers,seq,words,List.getElem_map,List.getElem_range',one_mul,zero_add,
      Array.getElem_toList,Array.getElem_ofFn,Inlet.num_value]
    exact v

/-- Tick once to transfer the same three tapes and the physical table
to the next controller. No projection to an array occurs in fetch. -/
inductive State (B : Type) where
  | compute (scale weights : Tape) (pc : PC)
  | use (b : B)

variable {B : Type} (load : Inlet.Port → Cells → B) (next : B → Request B)

def boot (u : Inlet.Port) : State B :=
  .compute u.scale u.weights (.openRow u.nodes [] (tape [[true]]))

def fetch : State B → Request (State B)
  | .compute s w pc =>
    match control pc with
    | .tick q => .tick (.compute s w q)
    | .close (.done src tab) => .tick (.use (load ⟨s,src,w⟩ tab))
    | _ => .tick (.compute s w .fault)
  | .use b =>
    match next b with
    | .tick q => .tick (.use q)
    | .pair q a => .pair (.use q) a
    | .close q => .close (.use q)

theorem lift (s w : Tape) {pc q : PC} {i : ℕ} (h : Walk control pc i q) :
    Walk (fetch load next) (.compute s w pc) i (.compute s w q) := by
  induction h with
  | refl => exact .refl
  | next e _ ih => exact .next (by simp [fetch,e]) ih

theorem pass (L : BosRead.Layout p) (heps : 0 < eps)
    (hK : BosBounds.GainBudget eps K) {a : Bank} (input : Inputs a p (m+1)) :
    let n := m+1
    let R := records p eps K m
    let port := (RecordRun.pins p eps K).output (terminal p eps K n a.c0)
    ∃ i out, Walk (fetch load next) (boot port) i (.use (load port (tape out))) ∧
      Mirrors out (execute R.nodeBits (Array.ofFn R.nodes)).2.1 ∧ out.length=n+1 ∧
      Width (span (R.nodeBits+1) n) out ∧ i ≤ ticks R.nodeBits n + 1 := by
  intro n R port
  obtain ⟨shape,lengths,values⟩ := from_records L heps hK input
  obtain ⟨i,out,go,valid,count,wide,cap⟩ :=
    execute_all R.nodeBits (words p eps K n) lengths (Array.ofFn R.nodes) values
  rw [Array.size_ofFn] at count wide cap
  have run := lift load next port.scale port.weights go
  have src : port.nodes = source (words p eps K n) := congrArg Inlet.Port.nodes shape
  rw [← src] at run
  refine ⟨i+1,out,?_,valid,count,wide,Nat.succ_le_succ cap⟩
  exact Inlet.join run (show Walk (fetch load next) _ 1 _ from .next rfl .refl)

abbrev Driver (B : Type) := Inlet.Phase Call (State B)

def drive (p : ℕ) (eps K : ℚ) (setup : Fin 16 → Tape) :=
  Inlet.dispatch (SetupRun.pins p eps K setup) boot (fetch load next)

variable {l : SharedLength.Bank d} {g : Fin 16 ↪ Fin d} {v : Vec d}
    {z : List Bool} {setup : Fin 16 → Tape}

/-- One linked execution. The prefix feedback, the mixed D.3
segments and the native stack instructions are recorded separately.
The freshly written table, restored nodes and untouched weights go
directly to the continuation, on the same call and saved cursor. -/
theorem configured (L : BosRead.Layout p) (heps : 0 < eps)
    (hK : BosBounds.GainBudget eps K) (h : SetupRun.InFrame l g v p (m+1) setup)
    (entry : SharedLength.Entry l v z) (box : ScaleBounds.Bounded 1 v)
    (hz : valueLE z.reverse = m+1) :
    let n := m+1
    let R := records p eps K m
    let k := SharedLength.ticks z
    let w := (SharedLength.pass l)^[k] v
    let f := drive load next p eps K setup
    SharedLength.Valid l v k ∧ ScaleBounds.Bounded 1 w ∧ w (l 3) = 1 ∧
    (∀ t j, (SharedLength.pass l)^[t] v (g j) = v (g j)) ∧
    ∃ (a : Bank) (i : ℕ) (out : List Word), a.setup = setup ∧ w (l 2) = Stack.encode a.c0 ∧
      Inputs a p n ∧
      (step (link f))^[i + (2+mixedTicks p eps K n)]
        (.call (.pull (.inlet (.out (Inlet.digits z) a.c0))) false [] []) =
        .call (.pull (.use (Inlet.digits z) (.use (load
          ((RecordRun.pins p eps K).output (terminal p eps K n a.c0)) (tape out))))) false [] [] ∧
      Mirrors out (execute R.nodeBits (Array.ofFn R.nodes)).2.1 ∧ out.length=n+1 ∧
      Width (span (R.nodeBits+1) n) out ∧ i ≤ ticks R.nodeBits n + 1 := by
  intro n R k w f
  obtain ⟨valid,bound,done,keep,a,eq,read,input,_,blocks,total,_,_⟩ :=
    SetupRun.feed boot (fetch load next) eps K h entry box hz
  obtain ⟨i,out,run,corr,len,wide,limit⟩ := pass load next L heps hK input
  have start := (blocks_run blocks).1
  rw [total] at start
  refine ⟨valid,bound,done,keep,a,i,out,eq,read,input,?_,corr,len,wide,limit⟩
  unfold f drive
  rw [Function.iterate_add_apply,start]
  exact walk_run (Inlet.use_walk _ _ _ _ run)

end Coconut.F3CoefficientRun.ProductPass

namespace Coconut.F3CoefficientRun.ProductPass

open ProductSweep (tape Width Mirrors)
open IntegerProductTable (execute)
open Inlet (Tape)
open GeneratedLoaderMomentRecords (records)
open D3MomentRecordTape (terminal)
open D3MomentRecordTape.Configured (Bank Inputs)

def budget (s n : ℕ) := 512 * (span (s+1) n + 1)^2

theorem rate_bound {s k n : ℕ} (hk : k ≤ n) :
    ProductSweep.rate (span (s+1) k) (s+1) + 3*(s+1+2) + 3 ≤ budget s n := by
  have mono : span (s+1) k ≤ span (s+1) n := by unfold span; gcongr
  have h : s+1 ≤ span (s+1) n := by unfold span; omega
  let b := span (s+1) n
  calc
    _ ≤ ProductSweep.rate b b + 3*(b+2)+3 := by
      unfold ProductSweep.rate ProductSweep.perWrite ProductCell.work
      gcongr
    _ ≤ _ := by unfold ProductSweep.rate ProductSweep.perWrite ProductCell.work budget b; nlinarith

/-- Charge both input scans, all releases and the final transfer
against the updates counted by the original product algorithm. -/
theorem cost_bound (s k : ℕ) (ns : List ℤ) (tab : Array ℤ) (n : ℕ)
    (h : k+ns.length ≤ n) :
    cost (s+1) k ns.length + ns.length*(s+1+2) + ns.length*3 ≤
      (IntegerProductTable.rounds (2^s) ns k tab).2 * budget s n := by
  induction ns generalizing k tab with
  | nil => simp [cost,IntegerProductTable.rounds]
  | cons x ns ih =>
    rw [List.length_cons] at h
    have r := ih (k+1) (IntegerProductTable.writeDown (2^s) x (k+1) tab).1 (by omega)
    have cap := Nat.mul_le_mul_left (k+2) (rate_bound (s:=s) (n:=n) (k:=k) (by omega))
    have extra := Nat.le_mul_of_pos_left (3*(s+1+2)+3) (show 0 < k+2 by omega)
    rw [Nat.mul_add _ _ 3,Nat.mul_add] at cap
    rw [List.length_cons,cost,Nat.succ_mul ns.length,Nat.succ_mul ns.length,
      IntegerProductTable.rounds]
    simp only [IntegerProductTable.writeDown,
      (IntegerProductTable.writePrefix_size_count _ _ _ _ _).2,Nat.add_mul] at r ⊢
    rw [Nat.mul_add (k+2)] at extra
    simp only [Nat.add_mul] at cap extra
    omega

theorem ticks_bound (s : ℕ) (ns : Array ℤ) (hn : 0 < ns.size) :
    ticks s ns.size + 1 ≤ (execute s ns).2.2 * budget s ns.size := by
  have h := cost_bound s 0 ns.toList (IntegerProductTable.initialTable ns.size) ns.size (by simp)
  rw [Array.length_toList] at h
  unfold ticks execute
  dsimp only
  omega

/-- Partition the actual walk into the prescribed number of slots.
Every duration is the intersection of that slot with [0,t). -/
def slot (u t j : ℕ) := min u (t-j*u)

theorem slot_sum (u t k : ℕ) : ((List.range k).map (slot u t)).sum = min t (k*u) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ,List.map_append,List.sum_append,ih,List.map_singleton,
      List.sum_singleton,slot,Nat.succ_mul]
    omega

variable {m p : ℕ} {eps K : ℚ} {B : Type}
  (load : Inlet.Port → Cells → B) (next : B → Request B)

/-- Work slots for timed_return on the same machine as the evaluator.
Only the polynomial segment is budgeted here. No mixed step has been
identified with a physical feedback step. -/
theorem charged (L : BosRead.Layout p) (heps : 0 < eps) (hK : BosBounds.GainBudget eps K)
    {a : Bank} (input : Inputs a p (m+1)) (saved : Tape) {u : ℕ}
    (bound : budget (records p eps K m).nodeBits (m+1) ≤ u) :
    let n := m+1
    let R := records p eps K m
    let port := (RecordRun.pins p eps K).output (terminal p eps K n a.c0)
    let f := drive load next p eps K a.setup
    ∃ t out, Blocks f u (.use saved (boot port)) (work R (slot u t))
        (.use saved (.use (load port (tape out)))) ∧
      (work R (slot u t)).sum = t ∧ t ≤ ticks R.nodeBits n + 1 ∧
      Mirrors out (execute R.nodeBits (Array.ofFn R.nodes)).2.1 ∧
      out.length=n+1 ∧ Width (span (R.nodeBits+1) n) out := by
  intro n R port f
  obtain ⟨t,out,run,corr,len,wide,limit⟩ := pass load next L heps hK input
  have cap := ticks_bound R.nodeBits (Array.ofFn R.nodes) (by simp)
  rw [Array.size_ofFn] at cap
  have time : t ≤ updates R * u :=
    (limit.trans cap).trans (Nat.mul_le_mul_left _ bound)
  have eq : (work R (slot u t)).sum = t := by
    rw [work,slot_sum,min_eq_left time]
  refine ⟨t,out,?_,eq,limit,corr,len,wide⟩
  apply Inlet.partition
  · rw [eq]
    exact Inlet.use_walk _ _ _ _ run
  · intro j hj
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hj
    exact min_le_left _ _

end Coconut.F3CoefficientRun.ProductPass

namespace Coconut.F3CoefficientRun.SignedCell

/-! The product stack is unsigned. Its sign is carried separately
through the two additions. The first add converts a sign-magnitude
table cell to two's complement. The second consumes the signed
product. In the synthetic quotient, the length of the actual node
controls a final right shift. For a difference or a cumulative
denominator product, no shift is issued. -/
open Inlet (join)
open ProductCell (Word)
open NoPECoefficientDivisionTM2Writeback (Sym)
open NoPECoefficientDivisionWriteback (num decode)
open NoPECoefficientDivisionSweep (bit)

inductive State where
  | multiply (shift neg sign : Bool) (column : List Sym) (q : ProductCell.State)
  | first (shift neg : Bool) (x prod : Word) (a : Add)
  | flip (shift neg s : Bool) (x base prod rev : Word)
  | digits (shift neg s : Bool) (x base rev : Word) (tmp : List Sym)
  | second (shift : Bool) (x : Word) (a : Add)
  | copy (s : Bool) (word x rev : Word)
  | restore (s : Bool) (word rev x marks : Word)
  | finish (x : Word) (f : Finish)

def start (shift neg sign : Bool) (x old : Word) (column : List Sym) : State :=
  .multiply shift neg sign column (ProductCell.start [] x [] old)

def fetch : State → Request State
  | .multiply shift neg sign col q =>
    match ProductCell.request q with
    | .tick v => .tick (.multiply shift neg sign col v)
    | .close (.add [] x [] (.done false w)) =>
      .tick (.first shift neg x w (.scan false sign sign [] col []))
    | _ => .close (.multiply shift neg sign col q)
  | .first shift neg x w (.done s b) => .tick (.flip shift neg s x b w [])
  | .first shift neg x w a => .tick (.first shift neg x w (addStep a))
  | .flip sh neg s x b (d::w) r => .tick (.flip sh neg s x b w (d::r))
  | .flip sh neg s x b [] r => .tick (.digits sh neg s x b r [])
  | .digits sh neg s x b (d::r) k => .tick (.digits sh neg s x b r (.digit d::k))
  | .digits sh neg s x b [] k => .tick (.second sh x (.scan s neg neg b k []))
  | .second true x (.done s y) => .tick (.copy s y x [])
  | .second false x (.done s y) => .tick (.finish x (.drop s y []))
  | .second shift x a => .tick (.second shift x (addStep a))
  | .copy s y (d::x) r => .tick (.copy s y x (d::r))
  | .copy s y [] r => .tick (.restore s y r [] [])
  | .restore s y (d::r) x k => .tick (.restore s y r (d::x) (false::k))
  | .restore s y [] x k => .tick (.finish x (.drop s y k.tail))
  | .finish x (.ready s w) => .close (.finish x (.ready s w))
  | .finish x f => .tick (.finish x (finishStep f))

variable (sh neg sign : Bool) (x old col : Word)

theorem multiply {u v : ProductCell.State} {i : ℕ} (h : Walk ProductCell.request u i v) :
    Walk fetch (.multiply sh neg sign (col.map Sym.digit) u) i
      (.multiply sh neg sign (col.map Sym.digit) v) := by
  induction h with
  | refl => exact .refl
  | next e _ ih => exact .next (by simp [fetch,e]) ih

theorem adding (f : Add → State)
    (h : ∀ a, (∀ s y, a ≠ .done s y) → fetch (f a) = .tick (f (addStep a)))
    {a : Add} {n : ℕ} {s : Bool} {y : Word} (run : addStep^[n] a = .done s y) :
    ∃ i ≤ n, Walk fetch (f a) i (f (.done s y)) := by
  induction n generalizing a with
  | zero => change a = _ at run; subst a; exact ⟨0,le_rfl,.refl⟩
  | succ n ih =>
    cases a with
    | done z w =>
      rw [Function.iterate_fixed (show addStep (.done z w) = .done z w from rfl)] at run
      cases run
      exact ⟨0,Nat.zero_le _,.refl⟩
    | scan | rewind =>
      rw [Function.iterate_succ_apply] at run
      obtain ⟨i,hi,r⟩ := ih run
      exact ⟨i+1,Nat.succ_le_succ hi,.next (h _ (by simp)) r⟩

theorem transfer (s : Bool) (b w : Word) :
    Walk fetch (.first sh neg x w (.done s b)) (2*w.length+3)
      (.second sh x (.scan s neg neg b (w.map Sym.digit) [])) := by
  have flip (u r : Word) :
      Walk fetch (.flip sh neg s x b u r) (u.length+1)
        (.digits sh neg s x b (u.reverse ++ r) []) := by
    induction u generalizing r with
    | nil => exact .next rfl .refl
    | cons d u ih =>
      rw [List.reverse_cons,List.append_assoc,List.singleton_append]
      exact .next rfl (ih _)
  have cast (u : Word) (k : List Sym) :
      Walk fetch (.digits sh neg s x b u k) (u.length+1)
        (.second sh x (.scan s neg neg b (u.reverse.map Sym.digit ++ k) [])) := by
    induction u generalizing k with
    | nil => exact .next rfl .refl
    | cons d u ih =>
      rw [List.reverse_cons,List.map_append,List.append_assoc,List.map_singleton,List.singleton_append]
      exact .next rfl (ih _)
  have run := join (flip w []) (cast (w.reverse ++ []) [])
  simp only [List.append_nil,List.reverse_reverse,List.length_reverse] at run
  rw [show 2*w.length+3=w.length+1+(w.length+1)+1 by omega]
  exact .next rfl run

def marks (sh : Bool) (x : Word) := if sh then List.replicate (x.length-1) false else []
def markTime (sh : Bool) (x : Word) := if sh then 2*x.length+3 else 1

theorem marker (s : Bool) (y : Word) :
    Walk fetch (.second sh x (.done s y)) (markTime sh x)
      (.finish x (.drop s y (marks sh x))) := by
  cases sh with
  | false => exact .next rfl .refl
  | true =>
    have go (u r : Word) : Walk fetch (.copy s y u r) (u.length+1)
        (.restore s y (u.reverse ++ r) [] []) := by
      induction u generalizing r with
      | nil => exact .next rfl .refl
      | cons d u ih =>
        rw [List.reverse_cons,List.append_assoc,List.singleton_append]
        exact .next rfl (ih _)
    have back (r u k : Word) : Walk fetch (.restore s y r u k) (r.length+1)
        (.finish (r.reverse ++ u) (.drop s y (List.replicate r.length false ++ k).tail)) := by
      induction r generalizing u k with
      | nil => exact .next rfl .refl
      | cons d r ih =>
        rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,
          List.replicate_add,List.append_assoc,List.replicate_one,List.singleton_append]
        exact .next rfl (ih _ _)
    have run := join (go x []) (back (x.reverse ++ []) [] [])
    simp only [List.append_nil,List.reverse_reverse,List.length_reverse,List.tail_replicate] at run
    rw [show markTime true x=x.length+1+(x.length+1)+1 by simp [markTime]; omega]
    exact .next rfl run

theorem finish_spec (s : Bool) (w k : Word) :
    ∃ z y, finishStep^[k.length+2*(w.length-k.length)+4] (.drop s w k) = .ready z y ∧
      y.length ≤ w.length-k.length+1 ∧
      decode z y = signed s w >>> k.length ∧
      (y = [] ∧ z = false ∨ y.getLast? = some true) := by
  obtain ⟨u,hu,lu,vu⟩ := floor_run s w k
  obtain ⟨v,hv,lv,vv⟩ := convert_run s s u []
  obtain ⟨z,y,hy,ly,vy,cy⟩ := trim_run s v.reverse
  rw [List.length_reverse] at ly
  refine ⟨z,y,?_,by omega,?_,cy⟩
  · have t : k.length+2*(w.length-k.length)+4 =
        v.reverse.length+1+(u.length+1)+(k.length+1) := by rw [List.length_reverse]; omega
    rw [t,Function.iterate_add_apply,hu,Function.iterate_add_apply,hv,List.append_nil]
    exact hy
  · rw [vy,List.reverse_reverse,Int.shiftRight_eq_div_pow,Nat.cast_pow,Nat.cast_ofNat,
      ← vu,decode]
    cases s <;> simp [bit] at vv ⊢ <;> omega

theorem finishing {a : Finish} {n : ℕ} {s : Bool} {y : Word}
    (run : finishStep^[n] a = .ready s y) :
    ∃ i ≤ n, Walk fetch (.finish x a) i (.finish x (.ready s y)) := by
  induction n generalizing a with
  | zero => change a = _ at run; subst a; exact ⟨0,le_rfl,.refl⟩
  | succ n ih =>
    cases a with
    | ready z w =>
      rw [Function.iterate_fixed (show finishStep (.ready z w) = .ready z w from rfl)] at run
      cases run
      exact ⟨0,Nat.zero_le _,.refl⟩
    | drop | convert | trim | restore =>
      rw [Function.iterate_succ_apply] at run
      obtain ⟨i,hi,r⟩ := ih run
      exact ⟨i+1,Nat.succ_le_succ hi,.next rfl r⟩

def budget (b : ℕ) := ProductCell.work b + 32*b + 48

def Canonical (s : Bool) (y : Word) :=
  (y = [] ∧ s = false ∨ y.getLast? = some true)

theorem spelling {s : Bool} {y : Word} {z : ℤ} (can : Canonical s y) (v : decode s y = z) :
    s = decide (z < 0) ∧ num y = z.natAbs ∧ (z=0 → y=[]) := by
  obtain ⟨hs,hw⟩ := sign_read s y can
  rw [v] at hs hw
  refine ⟨hs,hw,?_⟩
  intro h
  rcases can with ⟨e,_⟩|e
  · exact e
  obtain ⟨w,rfl⟩ := List.getLast?_eq_some_iff.mp e
  have := Nat.two_pow_pos w.length
  rw [h,snoc_num] at hw
  simp [bit] at hw

theorem run {b f : ℕ} (hx : x.length ≤ f) (hf : f ≤ b)
    (ho : old.length ≤ b) (hc : col.length ≤ b) :
    ∃ i s y, Walk fetch (start sh neg sign x old (col.map Sym.digit)) i
        (.finish x (.ready s y)) ∧ Canonical s y ∧
      decode s y = (decode sign col + (num x : ℤ)*decode neg old) >>>
        (if sh then x.length-1 else 0) ∧
      y.length ≤ max old.length col.length+2*f+4 ∧ i ≤ budget b := by
  obtain ⟨t,w,go,v,l,cap⟩ := ProductCell.run [] x [] old (by simp) hx hf (by simp) ho
  simp only [List.length_nil,Nat.zero_max] at l
  rw [show num [] = 0 from rfl,Nat.zero_mul,Nat.zero_add] at v
  have p := multiply sh neg sign col go
  obtain ⟨s,a,stepA,lenA,valA⟩ := add_run false sign [] col
  obtain ⟨i,hi,fst⟩ := adding (State.first sh neg x w)
    (by intro q h; cases q <;> first | rfl | exact (h _ _ rfl).elim) stepA
  obtain ⟨z,r,stepB,lenB,valB⟩ := add_run s neg a w
  obtain ⟨j,hj,snd⟩ := adding (State.second sh x)
    (by intro q h; cases sh <;> cases q <;> first | rfl | exact (h _ _ rfl).elim) stepB
  obtain ⟨sg,y,done,len,val,can⟩ := finish_spec z r (marks sh x)
  obtain ⟨k,hk,last⟩ := finishing x done
  have seq := join p (.next rfl (join (join (join (join fst (transfer sh neg x s a w)) snd)
    (marker sh x z r)) last))
  refine ⟨_,sg,y,seq,can,?_,?_,?_⟩
  · have one : decode neg w = (num x : ℤ)*decode neg old := by
      cases neg <;> simp [decode,v]
    rw [val,valB,valA,one,show signed false [] = 0 by rfl,zero_add]
    cases sh <;> simp [marks]
  · simp only [List.length_nil,Nat.zero_max] at lenA
    omega
  · unfold addTicks at hi hj
    unfold budget markTime
    have hm : (marks sh x).length ≤ f := by cases sh <;> simp [marks]; omega
    simp only [List.length_nil,Nat.zero_max] at lenA hi
    split <;> omega

end Coconut.F3CoefficientRun.SignedCell

namespace Coconut.F3CoefficientRun.QuotientPass

open Inlet (join)
open ProductCell (Word)
open ProductSweep (Width Mirrors tape record Tape value)
open NoPECoefficientDivisionTM2Writeback (Sym)
open NoPECoefficientDivisionWriteback (num decode)
open MomentSyntheticQuotient (quotientCoeff fromTop)
open IntegerProductTable (read)

inductive PC where
  | loop (sign neg : Bool) (x y todo : Word) (src rev : Tape)
  | scan (sign neg : Bool) (x y todo : Word) (src rev : Tape) (col : List Sym)
  | cell (sign : Bool) (todo : Word) (src rev : Tape) (q : SignedCell.State)
  | back (neg : Bool) (x y : Word) (src rev : Tape)
  | done (neg : Bool) (x y : Word) (src : Tape)
  | fault

def fetch : PC → Request PC
  | .loop sign neg x y (_::k) src rev => .tick (.scan sign neg x y k src rev [])
  | .loop _ neg x y [] src rev => .tick (.back neg x y src rev)
  | .scan s z x y k (some d::src) rev col =>
    .tick (.scan s z x y k src (some d::rev) (.digit d::col))
  | .scan s z x y k (none::src) rev col =>
    .tick (.cell (!s) k src (none::rev) (SignedCell.start true z s x y col))
  | .cell s k src rev q =>
    match SignedCell.fetch q with
    | .tick u => .tick (.cell s k src rev u)
    | .close (.finish x (.ready z y)) => .tick (.loop s z x y k src rev)
    | _ => .tick .fault
  | .back z x y src (d::rev) => .tick (.back z x y (d::src) rev)
  | .back z x y src [] => .tick (.done z x y src)
  | .done z x y src => .close (.done z x y src)
  | _ => .tick .fault

def enter (x k : Word) (src : Tape) := PC.loop false false x [] k src []

def tone : ℕ → Bool
  | 0 => false
  | i+1 => !tone i

theorem tape_append (xs ys : List Word) : tape (xs++ys) = tape xs ++ tape ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change record x (tape (xs++ys)) = record x (tape xs) ++ tape ys
    rw [ih]
    simp [record,List.append_assoc]

theorem location (xs ys : List Word) (w : Word) :
    value ((xs++w::ys).map num) ys.length = decode (tone xs.length) w := by
  induction xs with
  | nil =>
    simp only [List.nil_append,List.map_cons,value,List.length_map]
    rw [ProductSweep.above _ (by simp)]
    simp [tone,decode]
  | cons x xs ih =>
    rw [List.cons_append,List.map_cons,value,ih,List.length_cons,tone]
    have ne : ys.length ≠ ((xs ++ w::ys).map num).length := by simp; omega
    rw [if_neg ne,add_zero]
    cases tone xs.length <;> simp [decode]

theorem scan (s z : Bool) (x y k w : Word) (src rev : Tape) :
    Walk fetch (.loop s z x y (false::k) (record w src) rev) (w.length+2)
      (.cell (!s) k src ((record w []).reverse ++ rev)
        (SignedCell.start true z s x y (w.map Sym.digit))) := by
  have go (u : Word) (v : Tape) (c : List Sym) :
      Walk fetch (.scan s z x y k (u.map some ++ none::src) v c) (u.length+1)
        (.cell (!s) k src (none::((u.map some).reverse ++ v))
          (SignedCell.start true z s x y (u.reverse.map Sym.digit ++ c))) := by
    induction u generalizing v c with
    | nil => exact .next rfl .refl
    | cons d u ih =>
      rw [List.map_cons,List.reverse_cons,List.reverse_cons,List.map_append,
        List.append_assoc,List.append_assoc,List.singleton_append,List.map_singleton,
        List.singleton_append]
      exact .next rfl (ih _ _)
  have h := go w.reverse rev []
  simp only [List.length_reverse,List.reverse_reverse,List.append_nil] at h
  simp only [record,List.reverse_append,List.reverse_singleton,List.cons_append,List.nil_append]
  exact .next rfl h

theorem lift (s : Bool) (k : Word) (src rev : Tape)
    {u v : SignedCell.State} {i : ℕ} (h : Walk SignedCell.fetch u i v) :
    Walk fetch (.cell s k src rev u) i (.cell s k src rev v) := by
  induction h with
  | refl => exact .refl
  | next e _ ih => exact .next (by simp [fetch,e]) ih

theorem restore (s z : Bool) (x y : Word) (src rev : Tape) :
    Walk fetch (.loop s z x y [] src rev) (rev.length+2)
      (.done z x y (rev.reverse ++ src)) := by
  have go (r t : Tape) : Walk fetch (.back z x y t r) (r.length+1)
      (.done z x y (r.reverse ++ t)) := by
    induction r generalizing t with
    | nil => exact .next rfl .refl
    | cons d r ih =>
      rw [List.reverse_cons,List.append_assoc,List.singleton_append]
      exact .next rfl (ih _)
  exact .next rfl (go _ _)

def span (b f j : ℕ) := b+j*(2*f+4)
def rate (b f n : ℕ) := b+2+SignedCell.budget (span b f n)+1

/-- After the first d records of the high-to-low tape, fromTop is
in the actual normalized register. The reversed archive contains
precisely those records. The remainder has not been scanned. -/
theorem segment {b s n : ℕ} {tab : Array ℤ} {x : Word} (len : x.length=s+1)
    (hs : s+1 ≤ b) (us vs : List Word) (k : Word)
    (hsize : us.length+vs.length=n+1) (lim : us.length ≤ n)
    (wide : Width b (us++vs)) (corr : Mirrors (us++vs) tab) :
    ∃ i z y, Walk fetch (enter x (List.replicate us.length false ++ k) (tape (us++vs))) i
      (.loop (tone us.length) z x y k (tape vs) (tape us).reverse) ∧
      SignedCell.Canonical z y ∧
      decode z y = fromTop (read tab) s (num x) n us.length ∧
      y.length ≤ span b (s+1) us.length ∧ i ≤ us.length*rate b (s+1) n := by
  induction us using List.reverseRecOn generalizing vs k with
  | nil => exact ⟨0,false,[],.refl,Or.inl ⟨rfl,rfl⟩,rfl,Nat.zero_le _,Nat.zero_le _⟩
  | append_singleton us w ih =>
    simp only [List.length_append,List.length_singleton] at hsize lim ⊢
    simp only [List.append_assoc,List.singleton_append] at corr wide ⊢
    obtain ⟨i,z,y,prior,_,val,leny,cap⟩ := ih (w::vs) (false::k)
      (by rw [List.length_cons]; omega) (by omega) wide corr
    have hw := wide w (by simp)
    have h1 : b ≤ span b (s+1) n := by unfold span; omega
    have h2 : span b (s+1) us.length ≤ span b (s+1) n := by unfold span; gcongr; omega
    obtain ⟨j,t,r,walk,can,v,wid,clock⟩ := SignedCell.run true z (tone us.length) x y w
      len.le (hs.trans h1) (leny.trans h2) (hw.trans h1)
    have a := scan (tone us.length) z x y k w (tape vs) (tape us).reverse
    have step := lift (!(tone us.length)) k (tape vs)
      ((record w []).reverse ++ (tape us).reverse) walk
    have last : Walk fetch
        (.cell (!(tone us.length)) k (tape vs) ((record w []).reverse ++ (tape us).reverse)
          (.finish x (.ready t r))) 1
        (.loop (!(tone us.length)) t x r k (tape vs)
          ((record w []).reverse ++ (tape us).reverse)) := .next rfl .refl
    have seq := join (join (join prior a) step) last
    refine ⟨i+(w.length+2)+j+1,t,r,?_,can,?_,?_,?_⟩
    · rw [List.replicate_add,List.append_assoc,List.replicate_one,List.singleton_append,
        tape_append us [w],List.reverse_append,tone]
      exact seq
    · rw [v,val,len,fromTop,show n-us.length = vs.length by omega,corr,location]
      simp
    · have h : b ≤ span b (s+1) us.length := by unfold span; omega
      rw [show span b (s+1) (us.length+1) =
        span b (s+1) us.length+(2*(s+1)+4) by unfold span; rw [Nat.succ_mul us.length]; omega]
      omega
    · rw [Nat.succ_mul us.length]
      unfold rate at *
      omega

def ticks (b f n d : ℕ) := d*rate b f n + (d*(b+1)+2)

/-- Read exactly the top n-r cells. No sign or digit of the
quotient is supplied to the controller. The same node and the
complete product tape are again available at exit. -/
theorem run {b s n : ℕ} {tab : Array ℤ} {x : Word} (len : x.length=s+1)
    (hs : s+1 ≤ b) {ws : List Word} (count : ws.length=n+1)
    (wide : Width b ws) (corr : Mirrors ws tab) (r : ℕ) :
    let q := quotientCoeff (read tab) s (num x) n r
    ∃ i z y, Walk fetch (enter x (List.replicate (n-r) false) (tape ws)) i
        (.done z x y (tape ws)) ∧
      z = decide (q < 0) ∧ num y = q.natAbs ∧ (q=0 → y=[]) ∧
      y.length ≤ span b (s+1) (n-r) ∧ i ≤ ticks b (s+1) n (n-r) := by
  intro q
  let us := ws.take (n-r)
  let vs := ws.drop (n-r)
  have split : us++vs=ws := List.take_append_drop _ _
  have lu : us.length = n-r := List.length_take_of_le (by omega)
  have h : us.length+vs.length=n+1 := by rw [← List.length_append,split,count]
  obtain ⟨i,z,y,body,can,val,wid,clock⟩ := segment len hs us vs [] h (by omega)
    (by rw [split]; exact wide) (by rw [split]; exact corr)
  rw [lu,List.append_nil,split] at body
  rw [lu] at val wid clock
  have back := restore (tone (n-r)) z x y (tape vs) (tape us).reverse
  rw [List.reverse_reverse,List.length_reverse,← tape_append,split] at back
  obtain ⟨sign,abs,empty⟩ := SignedCell.spelling can val
  have len' := ProductSweep.tape_bound (us:=us) (b:=b)
    (fun a ha => wide a (by rw [← split]; simp [ha]))
  rw [lu] at len'
  exact ⟨_,z,y,join body back,sign,abs,empty,wid,by unfold ticks; omega⟩

end Coconut.F3CoefficientRun.QuotientPass

namespace Coconut.F3CoefficientRun.ReadDepth

/-! The round is a Q stack of zero glyphs, as in Bus.tally. One
extra zero discounts the constant coefficient. The scan preserves
the Q word and the entire product tape. Its only new output is the
unary stack needed by QuotientPass. -/
open Inlet (join)
open ProductCell (Word)
open ProductSweep (tape record Tape)

inductive PC where
  | count (src rev : Tape) (q saved : Inlet.Tape) (depth : Word)
  | back (src rev : Tape) (q : Inlet.Tape) (depth : Word)
  | done (src : Tape) (q : Inlet.Tape) (depth : Word)
  | fault

def fetch : PC → Request PC
  | .count (some d::src) rev q a k => .tick (.count src (some d::rev) q a k)
  | .count (none::src) rev (d::q) a k => .tick (.count src (none::rev) q (d::a) k)
  | .count (none::src) rev [] a k => .tick (.count src (none::rev) [] a (false::k))
  | .count [] rev [] (_::a) k => .tick (.back [] rev a k)
  | .back src (d::rev) a k => .tick (.back (d::src) rev a k)
  | .back src [] a k => .tick (.done src a k)
  | .done src a k => .close (.done src a k)
  | _ => .tick .fault

def enter (src : Tape) (q : Inlet.Tape) : PC := .count src [] (0::q) [] []
def tally (r : ℕ) : Inlet.Tape := List.replicate r 0

theorem scan (w : Word) (src rev : Tape) (q a : Inlet.Tape) (k : Word) :
    Walk fetch (.count (record w src) rev q a k) w.length
      (.count (none::src) ((w.reverse.map some).reverse ++ rev) q a k) := by
  have go (u : Word) (t : Tape) : Walk fetch (.count (u.map some ++ none::src) t q a k)
      u.length (.count (none::src) ((u.map some).reverse ++ t) q a k) := by
    induction u generalizing t with
    | nil => exact .refl
    | cons d u ih =>
      rw [List.map_cons,List.reverse_cons,List.append_assoc,List.singleton_append]
      exact .next rfl (ih _)
  simpa only [List.length_reverse] using! go w.reverse rev

theorem all (ws : List Word) (rev : Tape) (r : ℕ) (a : Inlet.Tape) (k : Word) :
    Walk fetch (.count (tape ws) rev (tally r) a k) (tape ws).length
      (.count [] ((tape ws).reverse ++ rev) (tally (r-ws.length))
        (tally (min ws.length r) ++ a) (List.replicate (ws.length-r) false ++ k)) := by
  induction ws generalizing rev r a k with
  | nil => simp [tape,tally]; exact .refl
  | cons w ws ih =>
    have h := scan w (tape ws) rev (tally r) a k
    have e : tape (w::ws) = w.reverse.map some ++ none::tape ws := rfl
    rw [e,List.reverse_append,List.reverse_cons,List.append_assoc,List.append_assoc,
      List.singleton_append,List.length_append,List.length_map,List.length_reverse,
      List.length_cons,List.length_cons]
    let v := none :: ((w.reverse.map some).reverse ++ rev)
    cases r with
    | zero =>
      have rest := ih v 0 a (false::k)
      simp only [Nat.sub_zero,Nat.zero_sub,Nat.min_zero,tally,List.replicate_zero,
        List.nil_append] at rest ⊢
      rw [List.replicate_add,List.append_assoc,List.replicate_one,List.singleton_append]
      exact join h (.next rfl rest)
    | succ r =>
      have rest := ih v r (0::a) k
      rw [Nat.succ_sub_succ_eq_sub,Nat.succ_sub_succ_eq_sub,
        show min (ws.length+1) (r+1) = min ws.length r + 1 by omega]
      rw [show tally (r+1) = 0::tally r by simp [tally,List.replicate_succ]] at h ⊢
      simp only [tally,List.replicate_add,List.replicate_one,List.append_assoc,
        List.singleton_append] at rest ⊢
      exact join h (.next rfl rest)

theorem run (ws : List Word) {n r : ℕ} (count : ws.length=n+1) (hr : r ≤ n) :
    Walk fetch (enter (tape ws) (tally r)) (2*(tape ws).length+2)
      (.done (tape ws) (tally r) (List.replicate (n-r) false)) := by
  let d := List.replicate (n-r) false
  have back (u t : Tape) : Walk fetch (.back t u (tally r) d) (u.length+1)
      (.done (u.reverse ++ t) (tally r) d) := by
    induction u generalizing t with
    | nil => exact .next rfl .refl
    | cons b u ih =>
      rw [List.reverse_cons,List.append_assoc,List.singleton_append]
      exact .next rfl (ih _)
  have a := all ws [] (r+1) [] []
  rw [count,Nat.succ_sub_succ_eq_sub,Nat.sub_eq_zero_of_le hr,
    Nat.min_eq_right (by omega),Nat.succ_sub_succ_eq_sub] at a
  simp only [tally,List.replicate_succ,List.append_nil] at a
  have b := back (tape ws).reverse []
  rw [List.length_reverse,List.reverse_reverse,List.append_nil] at b
  rw [show 2*(tape ws).length+2=(tape ws).length+((tape ws).length+1+1) by omega]
  exact join a (.next rfl b)

end Coconut.F3CoefficientRun.ReadDepth

namespace Coconut.F3CoefficientRun.QuotientRow

open ProductCell (Word)
open ProductSweep (Tape tape Width Mirrors)
open NoPECoefficientDivisionTM2Writeback (Sym)
open NoPECoefficientDivisionWriteback (num)
open IntegerProductTable (read execute)
open MomentSyntheticQuotient (quotientCoeff)
open Inlet (join Reader readStep Port)
open F4ReciprocalBitStream (frame valueLE)
open D3MomentRecordTape (xs ys terminal scaleBits table)
open D3MomentRecordTape.Configured (Inputs Bank mixedTicks)
open GeneratedLoaderMomentRecords (records)

/-- The result is a cut for the denominator pass: current record,
unread suffix, restored round stack, restored table and the actual
signed magnitude of the synthetic quotient. -/
structure Result where
  scale : Word
  node : Word
  weight : Word
  marks : List Sym
  nodes : Inlet.Tape
  weights : Inlet.Tape
  round : Inlet.Tape
  cells : Tape
  negative : Bool
  magnitude : Word

inductive PC where
  | readRow (q : Inlet.Tape) (src : Tape) (u : Reader)
  | depth (s x y : Word) (k : List Sym) (ns ws : Inlet.Tape) (a : ReadDepth.PC)
  | quotient (s y : Word) (k : List Sym) (ns ws q : Inlet.Tape) (u : QuotientPass.PC)
  | done (r : Result)
  | fault

def load (q : Inlet.Tape) (p : Port) (src : Tape) : PC := .readRow q src (.boot p)

def fetch : PC → Request PC
  | .readRow q src (.row s x y k ns ws) =>
    .tick (.depth s x y k ns ws (ReadDepth.enter src q))
  | .readRow q src u =>
    match readStep u with
    | .tick v => .tick (.readRow q src v)
    | _ => .tick .fault
  | .depth s x y k ns ws a =>
    match ReadDepth.fetch a with
    | .tick b => .tick (.depth s x y k ns ws b)
    | .close (.done src q count) => .tick (.quotient s y k ns ws q
        (QuotientPass.enter x count src))
    | _ => .tick .fault
  | .quotient s y k ns ws q u =>
    match QuotientPass.fetch u with
    | .tick v => .tick (.quotient s y k ns ws q v)
    | .close (.done z x w src) => .tick (.done ⟨s,x,y,k,ns,ws,q,src,z,w⟩)
    | _ => .tick .fault
  | .done r => .close (.done r)
  | .fault => .tick .fault

variable (q : Inlet.Tape) (src : Tape) (s x y : Word) (k : List Sym) (ns ws : Inlet.Tape)

theorem read_node (a t : Word) (u : Inlet.Tape) :
    Walk fetch (.readRow q src (.node s (Inlet.stream a ns) (2::u) t)) (a.length+1)
      (.readRow q src (.weight s ns u (a.reverse ++ t) [] [])) := by
  induction a generalizing t with
  | nil => exact .next rfl .refl
  | cons d a ih =>
    rw [List.length_cons,List.reverse_cons,List.append_assoc,List.singleton_append]
    cases d <;> exact .next rfl (ih _)

theorem read_weight (a t : Word) :
    Walk fetch (.readRow q src (.weight s ns (Inlet.stream a ws) x t k)) (a.length+1)
      (.readRow q src (.row s x (a.reverse ++ t) (a.reverse.map Sym.digit ++ k) ns ws)) := by
  induction a generalizing t k with
  | nil => exact .next rfl .refl
  | cons d a ih =>
    rw [List.length_cons,List.reverse_cons,List.append_assoc,List.singleton_append,
      List.map_append,List.append_assoc,List.map_singleton,List.singleton_append]
    cases d <;> exact .next rfl (ih _ _)

theorem read_pair :
    Walk fetch (.readRow q src (.node s (Inlet.stream x.reverse ns)
        (frame y.reverse ++ ws) [])) (x.length+y.length+2)
      (.readRow q src (.row s x y (y.map Sym.digit) ns ws)) := by
  have u := read_node q src s ns x.reverse [] (Inlet.stream y.reverse ws)
  have v := read_weight q src s x [] ns ws y.reverse []
  simp only [List.reverse_reverse,List.append_nil,List.length_reverse] at u v
  rw [show x.length+y.length+2=x.length+1+(y.length+1) by omega]
  simpa only [frame,Inlet.stream,List.cons_append,List.append_assoc,List.nil_append]
    using join u v

theorem front :
    Walk fetch (load q ⟨frame s.reverse,frame x.reverse ++ ns,frame y.reverse ++ ws⟩ src)
      (s.length+x.length+y.length+4)
      (.readRow q src (.row s x y (y.map Sym.digit) ns ws)) := by
  let t := frame x.reverse ++ ns
  let u := frame y.reverse ++ ws
  have a (h b : Word) : Walk fetch (.readRow q src (.scale (Inlet.stream h []) t u b))
      (h.length+1) (.readRow q src (.node (h.reverse ++ b) t.tail u [])) := by
    induction h generalizing b with
    | nil => exact .next rfl .refl
    | cons d h ih =>
      rw [List.length_cons,List.reverse_cons,List.append_assoc,List.singleton_append]
      cases d <;> exact .next rfl (ih _)
  have first : Walk fetch (load q ⟨frame s.reverse,t,u⟩ src) (s.length+2)
      (.readRow q src (.node s (Inlet.stream x.reverse ns) u [])) := by
    have e := a s.reverse []
    simp only [List.reverse_reverse,List.length_reverse,List.append_nil] at e
    have h : t.tail = Inlet.stream x.reverse ns := by simp [t,frame,Inlet.stream]
    rw [h] at e
    have eq : frame s.reverse = 2::Inlet.stream s.reverse [] := by simp [frame,Inlet.stream]
    rw [eq]
    exact .next rfl e
  rw [show s.length+x.length+y.length+4=(s.length+2)+(x.length+y.length+2) by omega]
  exact join first (read_pair _ _ _ _ _ _ _)

theorem depth {u v : ReadDepth.PC} {i : ℕ} (h : Walk ReadDepth.fetch u i v) :
    Walk fetch (.depth s x y k ns ws u) i (.depth s x y k ns ws v) := by
  induction h with
  | refl => exact .refl
  | next e _ ih => exact .next (by simp [fetch,e]) ih

theorem quotient {u v : QuotientPass.PC} {i : ℕ} (h : Walk QuotientPass.fetch u i v) :
    Walk fetch (.quotient s y k ns ws q u) i (.quotient s y k ns ws q v) := by
  induction h with
  | refl => exact .refl
  | next e _ ih => exact .next (by simp [fetch,e]) ih

def work (b f n r : ℕ) := 2*((n+1)*(b+1))+2 + QuotientPass.ticks b f n (n-r) + 3

theorem run {b f n r : ℕ} {tab : Array ℤ} {cells : List Word}
    (hx : x.length=f+1) (hf : f+1 ≤ b) (hr : r ≤ n)
    (count : cells.length=n+1) (wide : Width b cells) (corr : Mirrors cells tab)
    (hq : Stack.encode q = Stack.encode (ReadDepth.tally r)) :
    let z := quotientCoeff (read tab) f (num x) n r
    ∃ i w, Walk fetch (.readRow q (tape cells) (.row s x y k ns ws)) i
        (.done ⟨s,x,y,k,ns,ws,q,tape cells,decide (z<0),w⟩) ∧
      num w = z.natAbs ∧ (z=0 → w=[]) ∧
      w.length ≤ QuotientPass.span b (f+1) (n-r) ∧ i ≤ work b (f+1) n r := by
  intro z
  have eq := Stack.encode_injective hq
  subst q
  obtain ⟨i,sg,w,go,sign,abs,empty,len,limit⟩ := QuotientPass.run hx hf count wide corr r
  subst sg
  have a := depth s x y k ns ws (ReadDepth.run cells count hr)
  have c := quotient (ReadDepth.tally r) s y k ns ws go
  have l := ProductSweep.tape_bound wide
  rw [count] at l
  refine ⟨2*(tape cells).length+2+(i+1+1)+1,w,?_,abs,empty,len,?_⟩
  · exact .next rfl (join a (.next rfl (join c (.next rfl .refl))))
  · unfold work
    omega

theorem resume {u v : PC} {i : ℕ} (h : Walk fetch u i v) :
    Walk (ProductPass.fetch (load q) fetch) (.use u) i (.use v) := by
  induction h with
  | refl => exact .refl
  | next e _ ih => exact .next (by simp [ProductPass.fetch,e]) ih

open ProductPass (drive)
variable {p d m : ℕ} {eps K : ℚ} {l : SharedLength.Bank d}
  {g : Fin 16 ↪ Fin d} {v : Vec d} {z : Word} {setup : Fin 16 → Inlet.Tape}

def cut (p : ℕ) (eps K : ℚ) (n : ℕ) (q : Inlet.Tape) (src : Tape)
    (negative : Bool) (mag : Word) : Result :=
  let y := ys p eps K n 0
  ⟨(scaleBits p n).bits,xs p eps K n 0,y,y.map Sym.digit,
   table (xs p eps K n) 1 (n-1),table (ys p eps K n) 1 (n-1),q,src,negative,mag⟩

def readerTime (p : ℕ) (eps K : ℚ) (n : ℕ) :=
  (scaleBits p n).bits.length+(xs p eps K n 0).length+(ys p eps K n 0).length+4

theorem first {a : Bank} (input : Inputs a p (m+1)) :
    let n := m+1
    let y := ys p eps K n 0
    let port := (RecordRun.pins p eps K).output (terminal p eps K n a.c0)
    Walk fetch (load q port src) (readerTime p eps K n)
      (.readRow q src (.row (scaleBits p n).bits (xs p eps K n 0) y (y.map Sym.digit)
        (table (xs p eps K n) 1 m) (table (ys p eps K n) 1 m))) := by
  intro n wt port
  obtain ⟨_,hs,hx,hy⟩ := D3MomentRecordTape.selected p eps K input.1 0
  simp only [port,n,RecordRun.pins,hs,hx,hy,Fin.val_zero,Nat.sub_zero,
    D3MomentRecordTape.pairs,List.range'_zero,List.map_nil,List.flatMap_nil,List.nil_append]
  exact front _ _ _ _ _ _ _

/-- Q is the live round lane, not the epoch number passed to an
arithmetic operation. Even for the first node, every r < n is allowed.
The actual first row remains available for the denominator pass. -/
theorem configured (L : BosRead.Layout p) (heps : 0 < eps)
    (hK : BosBounds.GainBudget eps K) (h : SetupRun.InFrame l g v p (m+1) setup)
    (entry : SharedLength.Entry l v z) (box : ScaleBounds.Bounded 1 v)
    (hz : valueLE z.reverse=m+1) (r : Fin (m+1)) (Q : Fin d)
    (sep : Q ≠ l 2 ∧ Q ≠ l 3) (lane : v Q = Stack.encode q)
    (round : v Q = Stack.encode (ReadDepth.tally r.val)) :
    let n := m+1
    let R := records p eps K m
    let tab := (execute R.nodeBits (Array.ofFn R.nodes)).2.1
    let hq := quotientCoeff (read tab) R.nodeBits (R.nodes 0) n r.val
    let f := R.nodeBits+1
    let b := ProductPass.span f n
    let w := (SharedLength.pass l)^[SharedLength.ticks z] v
    let driver := drive (load q) fetch p eps K setup
    SharedLength.Valid l v (SharedLength.ticks z) ∧ ScaleBounds.Bounded 1 w ∧
    w (l 3)=1 ∧ w Q=Stack.encode q ∧
    ∃ (a : Bank) (i j : ℕ) (cells : List Word) (mag : Word),
      a.setup=setup ∧ w (l 2)=Stack.encode a.c0 ∧ Inputs a p n ∧
      (step (link driver))^[j + readerTime p eps K n + (i+(2+mixedTicks p eps K n))]
        (.call (.pull (.inlet (.out (Inlet.digits z) a.c0))) false [] []) =
        .call (.pull (.use (Inlet.digits z) (.use (.done
          (cut p eps K n q (tape cells) (decide (hq<0)) mag))))) false [] [] ∧
      Mirrors cells tab ∧ cells.length=n+1 ∧ Width b cells ∧
      num mag = hq.natAbs ∧ (hq=0 → mag=[]) ∧ mag.length ≤ QuotientPass.span b f (n-r) ∧
      i ≤ ProductPass.ticks R.nodeBits n + 1 ∧ j ≤ work b f n r := by
  intro n R tab hq f b w driver
  obtain ⟨valid,bound,done,_,a,i,cells,eq,live,input,prior,corr,count,wide,limit⟩ :=
    ProductPass.configured (load q) fetch L heps hK h entry box hz
  have keep : w Q = Stack.encode q :=
    (SharedLength.keep l v _ _ sep.1 sep.2).trans lane
  have start := first q (tape cells) (eps:=eps) (K:=K) input
  obtain ⟨value,len,_,_⟩ := D3MomentRecordTape.selected_values L heps hK (0 : Fin (m+1))
  let wt := ys p eps K n 0
  have size : f ≤ b := by unfold b ProductPass.span; omega
  obtain ⟨j,mag,go,val,empty,width,cap⟩ :=
    run q (scaleBits p n).bits (xs p eps K n 0) wt (wt.map Sym.digit)
      (table (xs p eps K n) 1 m) (table (ys p eps K n) 1 m) len size r.isLt.le
      count wide corr (lane.symm.trans round)
  have vx : (num (xs p eps K n 0) : ℤ) = R.nodes 0 :=
    (congrArg (fun u : ℕ => (u : ℤ)) (Inlet.num_value (xs p eps K n 0))).trans value
  rw [vx] at go val empty
  refine ⟨valid,bound,done,keep,a,i,j,cells,mag,eq,live,input,?_,corr,count,wide,
    val,empty,width,limit,cap⟩
  have tail := Inlet.use_walk (SetupRun.pins p eps K setup) ProductPass.boot
    (ProductPass.fetch (load q) fetch) (Inlet.digits z) (resume q (join start go))
  unfold driver n
  rw [Nat.add_comm j,Function.iterate_add_apply,prior]
  exact walk_run tail

/-- Every cut in the generated product is exact. In particular the
signed shift already used for the accumulator cannot change any
coefficient by rounding, even for a negative intermediate word. -/
theorem exact_steps (s : ℕ) (nodes : Fin (m+1) → ℤ) (j : Fin (m+1))
    (r : Fin (m+1)) :
    let tab := read (execute s (Array.ofFn nodes)).2.1
    (∀ i < m+1-r.val, MomentSyntheticQuotient.scale s ∣
      tab (m+1-i) + nodes j * MomentSyntheticQuotient.fromTop tab s (nodes j) (m+1) i) ∧
    quotientCoeff tab s (nodes j) (m+1) r.val =
      (MomentSyntheticQuotient.omittedProduct s nodes j).coeff r.val := by
  intro tab
  have h : ∀ k ≤ m+1, tab k = (MomentSyntheticQuotient.fullProduct s nodes).coeff k := by
    intro k _
    simpa only [Array.toList_ofFn,IntegerProductTable.product,List.map_ofFn,List.prod_ofFn,
      MomentSyntheticQuotient.fullProduct,Function.comp_apply] using!
      (IntegerProductTable.productTable_spec s (Array.ofFn nodes)).2.2 k
  exact ⟨fun i hi => MomentSyntheticQuotient.numerator_dvd s nodes j tab h i (by omega),
    MomentSyntheticQuotient.quotientCoeff_spec s nodes j tab h r r.isLt⟩

end Coconut.F3CoefficientRun.QuotientRow

namespace Coconut.F3CoefficientRun.DenominatorPass

/-! Read a tape of other nodes, updating a signed product. Two
calls, one on the previously processed rows and one on the unread
suffix, exclude the current row by construction. Every read glyph
is archived and copied back. -/
open Turing
open Inlet (join Tape stream)
open ProductCell (Word)
open F4ReciprocalBitStream (frame recordBit)
open NoPECoefficientDivisionTM2Writeback (Sym)
open NoPECoefficientDivisionWriteback (decode num)
open NoPECoefficientFactorCopy (table)

inductive PC where
  | next (x : Word) (z : Bool) (acc : Word) (src rev : Tape)
  | digits (x : Word) (z : Bool) (acc : Word) (src rev : Tape) (y : Word)
  | copy (z : Bool) (src rev : Tape) (u : NoPECoefficientFactorCopy.State)
  | column (x : Word) (z : Bool) (acc y : Word) (src rev : Tape) (tmp : Word) (col : List Sym)
  | diff (x : Word) (z : Bool) (acc : Word) (src rev : Tape) (u : SignedCell.State)
  | mul (x : Word) (src rev : Tape) (u : SignedCell.State)
  | erase (x : Word) (z : Bool) (acc : Word) (src rev : Tape) (d : Word)
  | back (x : Word) (z : Bool) (acc : Word) (src rev : Tape)
  | done (x : Word) (z : Bool) (acc : Word) (src : Tape)
  | fault

def fetch : PC → Request PC
  | .next x z acc [] rev => .tick (.back x z acc [] rev)
  | .next x z acc (g::src) rev =>
    .tick (if g=2 then .digits x z acc src (g::rev) [] else .fault)
  | .digits x z acc (g::src) rev y =>
    .tick (if g.val < 2 then .digits x z acc src (g::rev) (decide (g=1)::y)
      else if g=3 then .copy z src (g::rev) (NoPECoefficientFactorCopy.start x y acc)
      else .fault)
  | .copy z src rev u =>
    match TM2.step table u with
    | some v => .tick (.copy z src rev v)
    | none => .tick (.column (u.stk .out) z (u.stk .keep) (u.stk .save) src rev (u.stk .y) [])
  | .column x z acc y src rev (d::t) c =>
    .tick (.column x z acc y src rev t (.digit d::c))
  | .column x z acc y src rev [] c => .tick (.diff x z acc src rev
      (SignedCell.start false true false [true] y c))
  | .diff x z acc src rev u =>
    match SignedCell.fetch u with
    | .tick v => .tick (.diff x z acc src rev v)
    | .close (.finish [true] (.ready s d)) => .tick (.mul x src rev
        (SignedCell.start false (xor z s) false d acc []))
    | _ => .tick .fault
  | .mul x src rev u =>
    match SignedCell.fetch u with
    | .tick v => .tick (.mul x src rev v)
    | .close (.finish d (.ready s b)) => .tick (.erase x s b src rev d)
    | _ => .tick .fault
  | .erase x z acc src rev (_::w) => .tick (.erase x z acc src rev w)
  | .erase x z acc src rev [] => .tick (.next x z acc src rev)
  | .back x z acc src (g::t) => .tick (.back x z acc (g::src) t)
  | .back x z acc src [] => .tick (.done x z acc src)
  | .done x z acc src => .close (.done x z acc src)
  | _ => .tick .fault

variable (x : Word) (z : Bool) (acc y : Word) (src rev : Tape)

theorem intake :
    Walk fetch (.next x z acc (frame y.reverse ++ src) rev) (y.length+2)
      (.copy z src ((frame y.reverse).reverse ++ rev)
        (NoPECoefficientFactorCopy.start x y acc)) := by
  have go (w t : Word) (r : Tape) :
      Walk fetch (.digits x z acc (stream w src) r t) (w.length+1)
        (.copy z src (3::((w.map recordBit).reverse ++ r))
          (NoPECoefficientFactorCopy.start x (w.reverse ++ t) acc)) := by
    induction w generalizing t r with
    | nil => exact .next rfl .refl
    | cons d w ih =>
      rw [List.map_cons,List.reverse_cons,List.reverse_cons,List.append_assoc,
        List.append_assoc,List.singleton_append,List.singleton_append]
      cases d <;> exact .next rfl (ih _ _)
  have h := go y.reverse [] (2::rev)
  simp only [List.length_reverse,List.reverse_reverse,List.append_nil] at h
  have eq : frame y.reverse ++ src = 2::stream y.reverse src := by simp [frame,stream]
  rw [eq]
  simp only [frame,List.reverse_cons,List.reverse_append,List.append_assoc,List.cons_append]
  exact .next rfl h

theorem copy {u v : NoPECoefficientFactorCopy.State} {i : ℕ}
    (h : NoPECoefficientFactorCopy.run i u = some v) :
    Walk fetch (.copy z src rev u) i (.copy z src rev v) := by
  induction i generalizing u with
  | zero => cases Option.some.inj h; exact .refl
  | succ i ih =>
    rw [NoPECoefficientFactorCopy.run] at h
    cases e : TM2.step table u with
    | none => simp [e] at h
    | some q => exact .next (by simp [fetch,e]) (ih (u:=q) (by simpa [e] using h))

theorem prepare :
    Walk fetch (.copy z src rev (NoPECoefficientFactorCopy.start x y acc))
      (NoPECoefficientFactorCopy.clock x + (x.length+1+1))
      (.diff x z acc src rev (SignedCell.start false true false [true] y (x.map Sym.digit))) := by
  have c := copy z src rev (NoPECoefficientFactorCopy.reaches x y acc)
  have go (w : Word) (t : List Sym) :
      Walk fetch (.column x z acc y src rev w t) (w.length+1)
        (.diff x z acc src rev (SignedCell.start false true false [true] y
          (w.reverse.map Sym.digit ++ t))) := by
    induction w generalizing t with
    | nil => exact .next rfl .refl
    | cons d w ih =>
      rw [List.reverse_cons,List.map_append,List.append_assoc,List.map_singleton,
        List.singleton_append]
      exact .next rfl (ih _)
  have a := go x.reverse []
  simp only [List.length_reverse,List.reverse_reverse,List.append_nil] at a
  exact join c (.next rfl a)

theorem lift (f : SignedCell.State → PC)
    (step : ∀ u v, SignedCell.fetch u = .tick v → fetch (f u) = .tick (f v))
    {u v : SignedCell.State} {i : ℕ} (h : Walk SignedCell.fetch u i v) :
    Walk fetch (f u) i (f v) := by
  induction h with
  | refl => exact .refl
  | next e _ ih => exact .next (step _ _ e) ih

theorem erase (w : Word) :
    Walk fetch (.erase x z acc src rev w) (w.length+1) (.next x z acc src rev) := by
  induction w with
  | nil => exact .next rfl .refl
  | cons d w ih => exact .next rfl ih

theorem back :
    Walk fetch (.next x z acc [] rev) (rev.length+2) (.done x z acc rev.reverse) := by
  have go (u t : Tape) : Walk fetch (.back x z acc t u) (u.length+1)
      (.done x z acc (u.reverse ++ t)) := by
    induction u generalizing t with
    | nil => exact .next rfl .refl
    | cons b u ih =>
      rw [List.reverse_cons,List.append_assoc,List.singleton_append]
      exact .next rfl (ih _)
  exact .next rfl (by simpa using go rev [])

def per (b : ℕ) := 2*SignedCell.budget b + 6*b+14

theorem one {b f : ℕ} (hx : x.length ≤ f) (hy : y.length ≤ f) (hf : f+6 ≤ b)
    (ha : acc.length ≤ b) :
    ∃ i s w, Walk fetch (.next x z acc (frame y.reverse ++ src) rev) i
      (.next x s w src ((frame y.reverse).reverse ++ rev)) ∧
      SignedCell.Canonical s w ∧ decode s w = decode z acc * ((num x : ℤ)-num y) ∧
      w.length ≤ acc.length + (2*(f+6)+4) ∧ i ≤ per b := by
  let r := (frame y.reverse).reverse ++ rev
  have first := intake x z acc y src rev
  have second := prepare x z acc y src r
  obtain ⟨i,t,d,walk,_,value,len,lim⟩ := SignedCell.run false true false [true] y x
    (f:=1) (b:=b) le_rfl (by omega) (by omega) (by omega)
  have diff := lift (PC.diff x z acc src r) (by intro u v e; simp [fetch,e]) walk
  have hd : d.length ≤ f+6 := by omega
  have vd : decode t d = (num x : ℤ)-num y := by
    rw [value]
    simp [decode,show num [true] = 1 by rfl,sub_eq_add_neg]
  obtain ⟨j,s,w,run,can,val,wid,cap⟩ := SignedCell.run false (xor z t) false d acc [] hd hf ha
    (by simp)
  have prod := lift (PC.mul x src r) (by intro u v e; simp [fetch,e]) run
  have clean := erase x s w src r d
  have tail : Walk fetch (.diff x z acc src r (.finish [true] (.ready t d)))
      (j+(d.length+1+1)+1) (.next x s w src r) :=
    .next rfl (join prod (.next rfl clean))
  have all := join (join (join first second) diff) tail
  refine ⟨_,s,w,all,can,?_,?_,?_⟩
  · rw [← vd,val]
    cases t <;> cases z <;> simp [decode,show num [] = 0 from rfl] <;> ring
  · simp at wid
    omega
  · unfold per NoPECoefficientFactorCopy.clock
    omega

def product (x : Word) (ys : List Word) :=
  (ys.map fun y => (num x : ℤ) - num y).prod

def stride (f : ℕ) := 2*(f+6)+4

theorem loop {b f : ℕ} (hx : x.length ≤ f) (ys : List Word) (wide : ProductSweep.Width f ys)
    (hf : f+6 ≤ b) (ha : acc.length + ys.length * stride f ≤ b)
    (hc : SignedCell.Canonical z acc) :
    ∃ i s w, Walk fetch (.next x z acc (ProductPass.source ys) rev) i
        (.next x s w [] ((ProductPass.source ys).reverse ++ rev)) ∧
      SignedCell.Canonical s w ∧ decode s w = decode z acc * product x ys ∧
      w.length ≤ acc.length + ys.length*stride f ∧ i ≤ ys.length*per b := by
  induction ys generalizing z acc rev with
  | nil => exact ⟨0,z,acc,.refl,hc,by simp [product],by simp,by simp⟩
  | cons u us ih =>
    rw [List.length_cons,Nat.succ_mul] at ha ⊢
    have hu := wide u List.mem_cons_self
    obtain ⟨i,t,d,go,can,val,len,time⟩ := one x z acc u (ProductPass.source us) rev hx hu hf (by omega)
    change d.length ≤ acc.length + stride f at len
    have h : ProductSweep.Width f us := fun a h => wide a (List.mem_cons_of_mem _ h)
    obtain ⟨j,s,w,rest,canon,eq,wid,lim⟩ :=
      ih t d ((frame u.reverse).reverse ++ rev) h (by omega) can
    refine ⟨i+j,s,w,?_,canon,?_,by omega,?_⟩
    · rw [show ProductPass.source (u::us)=frame u.reverse ++ ProductPass.source us by rfl,
        List.reverse_append,List.append_assoc]
      exact join go rest
    · rw [eq,val]
      simp [product,mul_assoc]
    · rw [Nat.succ_mul]
      omega

def ticks (b f n : ℕ) := n*per b + (n*(f+2)+2)

theorem run {b f : ℕ} (hx : x.length ≤ f) (ys : List Word) (hw : ∀ y ∈ ys, y.length=f)
    (hf : f+6 ≤ b) (ha : acc.length + ys.length * stride f ≤ b)
    (hc : SignedCell.Canonical z acc) :
    ∃ i s w, Walk fetch (.next x z acc (ProductPass.source ys) []) i (.done x s w (ProductPass.source ys)) ∧
      SignedCell.Canonical s w ∧ decode s w = decode z acc * product x ys ∧
      w.length ≤ acc.length + ys.length*stride f ∧ i ≤ ticks b f ys.length := by
  obtain ⟨i,s,w,run,can,val,len,time⟩ :=
    loop x z acc [] hx ys (fun u hu => (hw u hu).le) hf ha hc
  rw [List.append_nil] at run
  have last := back x s w (ProductPass.source ys).reverse
  rw [List.reverse_reverse,List.length_reverse,ProductPass.size ys f hw] at last
  exact ⟨_,s,w,join run last,can,val,len,Nat.add_le_add_right time _⟩

/-- Source order on the left is reversed. The proof uses the index
partition, so value coincidences would not skip a second row. -/
theorem partition {n : ℕ} (nodes : Fin n → ℤ) (j : Fin n)
    (digits : Fin n → Word) (values : ∀ i, (num (digits i) : ℤ) = nodes i)
    (prior tail : List (Fin n)) (h : prior ++ j::tail = List.ofFn (fun i : Fin n => i)) :
    product (digits j) (prior.reverse.map digits) * product (digits j) (tail.map digits) =
      MomentSyntheticQuotient.denominator nodes j := by
  let g (i : Fin n) := if i=j then (1:ℤ) else nodes j - nodes i
  have den : (∏ i, g i) = MomentSyntheticQuotient.denominator nodes j := by
    rw [← Finset.mul_prod_erase _ g (Finset.mem_univ j),show g j=1 by simp [g],one_mul]
    exact Finset.prod_congr rfl (fun i hi => if_neg (Finset.mem_erase.mp hi).1)
  have nd : (prior ++ j::tail).Nodup := by rw [h]; exact List.nodup_finRange n
  have np : j ∉ prior := fun hp =>
    (List.nodup_append.mp nd).2.2 j hp j List.mem_cons_self rfl
  have nt := (List.nodup_cons.mp (List.nodup_append.mp nd).2.1).1
  have aux (l : List (Fin n)) (ne : j ∉ l) :
      product (digits j) (l.map digits) = (l.map g).prod := by
    unfold product
    rw [List.map_map]
    congr 1
    apply List.map_congr_left
    intro i hi
    have ni : i ≠ j := by rintro rfl; contradiction
    simp [values,g,ni]
  rw [aux _ (by simpa using np),aux _ nt,List.map_reverse,List.prod_reverse]
  have eq := congrArg (fun l : List (Fin n) => (l.map g).prod) h
  simp only [List.map_append,List.prod_append,List.map_cons,List.prod_cons,List.map_ofFn,
    List.prod_ofFn,Function.comp_def,show g j=1 by simp [g],one_mul] at eq
  exact eq.trans den

inductive Pair where
  | before (suffix : Tape) (a : PC)
  | after (prior : Tape) (a : PC)
  | done (x : Word) (z : Bool) (w : Word) (prior suffix : Tape)
  | fault

def step : Pair → Request Pair
  | .before right a =>
    match fetch a with
    | .tick u => .tick (.before right u)
    | .close (.done node s d left) => .tick (.after left (.next node s d right []))
    | _ => .tick .fault
  | .after left a =>
    match fetch a with
    | .tick u => .tick (.after left u)
    | .close (.done node s d right) => .tick (.done node s d left right)
    | _ => .tick .fault
  | .done node s d left right => .close (.done node s d left right)
  | .fault => .tick .fault

def enter (x : Word) (prior suffix : Tape) : Pair :=
  .before suffix (.next x false [true] prior [])

theorem pair_lift (g : PC → Pair)
    (h : ∀ u v, fetch u = .tick v → step (g u) = .tick (g v))
    {u v : PC} {i : ℕ} (p : Walk fetch u i v) : Walk step (g u) i (g v) := by
  induction p with
  | refl => exact .refl
  | next e _ ih => exact .next (h _ _ e) ih

def cap (f n : ℕ) := f+6+n*stride f+1

theorem pair {f : ℕ} (hx : x.length ≤ f) (a b : List Word)
    (ha : ∀ y ∈ a, y.length=f) (hb : ∀ y ∈ b, y.length=f) :
    let w := cap f (a.length+b.length)
    let d := product x a * product x b
    ∃ i y, Walk step (enter x (ProductPass.source a) (ProductPass.source b)) i
        (.done x (decide (d<0)) y (ProductPass.source a) (ProductPass.source b)) ∧
      num y = d.natAbs ∧ (d=0 → y=[]) ∧ y.length ≤ w ∧
      i ≤ ticks w f (a.length+b.length)+4 := by
  intro w d
  have h : f+6 ≤ w := by unfold w cap; omega
  have budget : 1+a.length*stride f+b.length*stride f ≤ w := by
    unfold w cap
    rw [Nat.add_mul]
    omega
  obtain ⟨i,u,p,left,can,val,len,lim⟩ :=
    run x false [true] hx a ha h (by simp; omega) (Or.inr rfl)
  change p.length ≤ 1+a.length*stride f at len
  obtain ⟨j,s,t,right,canon,eq,width,time⟩ :=
    run x u p hx b hb h (by omega) can
  have v : decode s t = d := by rw [eq,val,show decode false [true] = 1 from rfl,one_mul]
  obtain ⟨sg,abs,zero⟩ := SignedCell.spelling canon v
  subst s
  have first := pair_lift (Pair.before (ProductPass.source b)) (by intro u v e; simp [step,e]) left
  have second := pair_lift (Pair.after (ProductPass.source a)) (by intro u v e; simp [step,e]) right
  refine ⟨i+(j+1+1),t,?_,abs,zero,by omega,?_⟩
  · exact join first (.next rfl (join second (.next rfl .refl)))
  · unfold ticks at lim time ⊢
    rw [Nat.add_mul,Nat.add_mul]
    omega

end Coconut.F3CoefficientRun.DenominatorPass

namespace Coconut.F3CoefficientRun.RatioRow

open Inlet (Tape join)
open ProductCell (Word)
open NoPECoefficientDivisionWriteback (num)
open NoPECoefficientDivisionTM2Writeback (Sym)
open ProductSweep (tape Width Mirrors)
open F4ReciprocalBitStream (frame)
open IntegerProductTable (execute read)
open MomentSyntheticQuotient (denominator quotientCoeff)

structure Saved where
  scale : Word
  weight : Word
  marks : List Sym
  weights : Tape
  round : Tape
  cells : ProductSweep.Tape
  sign : Bool
  mag : Word

def save (r : QuotientRow.Result) : Saved :=
  ⟨r.scale,r.weight,r.marks,r.weights,r.round,r.cells,r.negative,r.magnitude⟩

inductive PC where
  | q (prior : Tape) (a : QuotientRow.PC)
  | d (saved : Saved) (u : DenominatorPass.Pair)
  | fault

def fetch : PC → Request PC
  | .q prior a =>
    match QuotientRow.fetch a with
    | .tick v => .tick (.q prior v)
    | .close (.done r) => .tick (.d (save r) (DenominatorPass.enter r.node prior r.nodes))
    | _ => .tick .fault
  | .d st u =>
    match DenominatorPass.step u with
    | .tick v => .tick (.d st v)
    | .close v => .close (.d st v)
    | _ => .tick .fault
  | .fault => .tick .fault

def boot (round : Tape) (p : Inlet.Port) (tab : ProductSweep.Tape) :=
  PC.q [] (QuotientRow.load round p tab)

theorem q_lift (prior : Tape) {u v : QuotientRow.PC} {i : ℕ}
    (h : Walk QuotientRow.fetch u i v) : Walk fetch (.q prior u) i (.q prior v) := by
  induction h with
  | refl => exact .refl
  | next e _ ih => exact .next (by simp [fetch,e]) ih

theorem d_lift (saved : Saved) {u v : DenominatorPass.Pair} {i : ℕ}
    (h : Walk DenominatorPass.step u i v) : Walk fetch (.d saved u) i (.d saved v) := by
  induction h with
  | refl => exact .refl
  | next e _ ih => exact .next (by simp [fetch,e]) ih

def cap (b f n r : ℕ) := QuotientRow.work b f n r + 1 +
  (DenominatorPass.ticks (DenominatorPass.cap f (n-1)) f (n-1)+4)

theorem run {n f b : ℕ} (nodes : Fin n → ℤ) (j r : Fin n)
    (digits : Fin n → Word) (values : ∀ i, (num (digits i) : ℤ) = nodes i)
    (lens : ∀ i, (digits i).length=f+1) (hf : f+1 ≤ b)
    (prior tail : List (Fin n)) (part : prior ++ j::tail = List.ofFn (fun i : Fin n => i))
    {cells : List Word} (count : cells.length=n+1) (wide : Width b cells)
    (corr : Mirrors cells (execute f (Array.ofFn nodes)).2.1)
    (s y : Word) (k : List Sym) (ws q : Tape) (hq : Stack.encode q = Stack.encode (ReadDepth.tally r)) :
    let l := ProductPass.source (prior.reverse.map digits)
    let u := ProductPass.source (tail.map digits)
    let a := quotientCoeff (read (execute f (Array.ofFn nodes)).2.1) f (nodes j) n r
    let d := denominator nodes j
    ∃ i p w, Walk fetch (.q l (.readRow q (tape cells) (.row s (digits j) y k u ws))) i
        (.d ⟨s,y,k,ws,q,tape cells,decide (a<0),p⟩
          (.done (digits j) (decide (d<0)) w l u)) ∧
      num p = a.natAbs ∧ (a=0 → p=[]) ∧ num w = d.natAbs ∧ (d=0 → w=[]) ∧
      p.length ≤ QuotientPass.span b (f+1) (n-r) ∧
      w.length ≤ DenominatorPass.cap (f+1) (n-1) ∧ i ≤ cap b (f+1) n r := by
  intro l u a d
  have total := congrArg List.length part
  simp only [List.length_append,List.length_cons,List.length_ofFn] at total
  have eq : (prior.reverse.map digits).length + (tail.map digits).length = n-1 := by
    rw [List.length_map,List.length_reverse,List.length_map]
    omega
  have len (xs : List (Fin n)) : ∀ y ∈ xs.map digits, y.length=f+1 := by
    intro y hy
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hy
    exact lens i
  obtain ⟨i,p,go,val,empty,width,lim⟩ :=
    QuotientRow.run q s (digits j) y k u ws (lens j) hf r.isLt.le count wide corr hq
  rw [values] at go val empty
  obtain ⟨t,w,den,v,h,le,time⟩ :=
    DenominatorPass.pair (digits j) (lens j).le _ _ (len prior.reverse) (len tail)
  rw [DenominatorPass.partition nodes j digits values prior tail part] at den v h
  rw [eq] at le time
  have first := q_lift l go
  have second := d_lift ⟨s,y,k,ws,q,tape cells,decide (a<0),p⟩ den
  refine ⟨i+(t+1),p,w,join first (.next rfl second),val,empty,v,h,width,le,?_⟩
  unfold cap
  omega

end Coconut.F3CoefficientRun.RatioRow

namespace Coconut.F3CoefficientRun.RatioRow

open Inlet (Tape join)
open ProductCell (Word)
open ProductSweep (tape Width Mirrors)
open NoPECoefficientDivisionWriteback (num)
open NoPECoefficientDivisionTM2Writeback (Sym)
open IntegerProductTable (execute read)
open MomentSyntheticQuotient (denominator quotientCoeff)
open D3MomentRecordTape (xs ys table scaleBits terminal)
open D3MomentRecordTape.Configured (Inputs Bank mixedTicks)
open GeneratedLoaderMomentRecords (records)
open F4ReciprocalBitStream (valueLE)

variable {p d m : ℕ} {eps K : ℚ} {l : SharedLength.Bank d}
  {g : Fin 16 ↪ Fin d} {v : Vec d} {z : Word} {setup : Fin 16 → Tape}

def digits (p : ℕ) (eps K : ℚ) (n : ℕ) (i : Fin n) := xs p eps K n i.val

theorem order (p : ℕ) (eps K : ℚ) (n : ℕ) :
    (List.ofFn (fun i : Fin n => i)).map (digits p eps K n) = ProductPass.words p eps K n := by
  apply List.ext_getElem (by simp [ProductPass.words])
  intro i _ _
  simp only [ProductPass.words,List.getElem_map,List.getElem_ofFn,
    digits,List.getElem_range',one_mul,zero_add]

theorem first_tail (p : ℕ) (eps K : ℚ) (m : ℕ) :
    ∃ t, 0::t = List.ofFn (fun i : Fin (m+1) => i) ∧
      ProductPass.source (t.map (digits p eps K (m+1))) = table (xs p eps K (m+1)) 1 m := by
  obtain ⟨t,h⟩ : ∃ t, 0::t = List.ofFn (fun i : Fin (m+1) => i) := by
    rw [List.ofFn_succ]
    exact ⟨_,rfl⟩
  have u := order p eps K (m+1)
  rw [← h,List.map_cons,ProductPass.words,List.range'_succ,List.map_cons] at u
  refine ⟨t,h,?_⟩
  rw [(List.cons.inj u).2,ProductPass.source,List.flatMap_map]
  rfl

theorem lift (q : Tape) {u v : PC} {i : ℕ} (h : Walk fetch u i v) :
    Walk (ProductPass.fetch (boot q) fetch) (.use u) i (.use v) := by
  induction h with
  | refl => exact .refl
  | next e _ ih => exact .next (by simp [ProductPass.fetch,e]) ih

def output (p : ℕ) (eps K : ℚ) (m : ℕ) (q : Tape) (c : ProductSweep.Tape)
    (a d : ℤ) (mag den : Word) : PC :=
  let r := QuotientRow.cut p eps K (m+1) q c (decide (a<0)) mag
  .d (save r) (.done r.node (decide (d<0)) den [] r.nodes)

/-- At the cut just before the two final products, the first node,
weight, row shift symbols, quotient and denominator are all live
together. The complete table and both suffixes are available to the
following row. No value is read from an omitted polynomial. -/
theorem configured (L : BosRead.Layout p) (heps : 0 < eps)
    (hK : BosBounds.GainBudget eps K) (h : SetupRun.InFrame l g v p (m+1) setup)
    (entry : SharedLength.Entry l v z) (box : ScaleBounds.Bounded 1 v)
    (hz : valueLE z.reverse=m+1) (r : Fin (m+1)) (q : Tape) (Q : Fin d)
    (sep : Q ≠ l 2 ∧ Q ≠ l 3) (lane : v Q = Stack.encode q)
    (round : v Q = Stack.encode (ReadDepth.tally r.val)) :
    let n := m+1
    let R := records p eps K m
    let tab := (execute R.nodeBits (Array.ofFn R.nodes)).2.1
    let a := quotientCoeff (read tab) R.nodeBits (R.nodes 0) n r.val
    let D := denominator R.nodes 0
    let f := R.nodeBits+1
    let b := ProductPass.span f n
    let w := (SharedLength.pass l)^[SharedLength.ticks z] v
    let driver := ProductPass.drive (boot q) fetch p eps K setup
    SharedLength.Valid l v (SharedLength.ticks z) ∧ ScaleBounds.Bounded 1 w ∧
    w (l 3)=1 ∧ w Q=Stack.encode q ∧
    ∃ (bank : Bank) (i j : ℕ) (cells : List Word) (mag den : Word),
      bank.setup=setup ∧ w (l 2)=Stack.encode bank.c0 ∧ Inputs bank p n ∧
      (step (link driver))^[j + QuotientRow.readerTime p eps K n + (i+(2+mixedTicks p eps K n))]
        (.call (.pull (.inlet (.out (Inlet.digits z) bank.c0))) false [] []) =
        .call (.pull (.use (Inlet.digits z) (.use
          (output p eps K m q (tape cells) a D mag den)))) false [] [] ∧
      Mirrors cells tab ∧ cells.length=n+1 ∧ Width b cells ∧
      num mag = a.natAbs ∧ (a=0 → mag=[]) ∧ num den = D.natAbs ∧ (D=0 → den=[]) ∧
      mag.length ≤ QuotientPass.span b f (n-r) ∧ den.length ≤ DenominatorPass.cap f (n-1) ∧
      i ≤ ProductPass.ticks R.nodeBits n + 1 ∧ j ≤ cap b f n r := by
  intro n R tab a D f b w driver
  obtain ⟨valid,bound,done,_,bank,i,cells,eq,live,input,prior,corr,count,wide,limit⟩ :=
    ProductPass.configured (boot q) fetch L heps hK h entry box hz
  have keep : w Q = Stack.encode q :=
    (SharedLength.keep l v _ _ sep.1 sep.2).trans lane
  have start := q_lift [] (QuotientRow.first q (tape cells) (eps:=eps) (K:=K) input)
  let wt := ys p eps K n 0
  have size : f ≤ b := by unfold b ProductPass.span; omega
  have values (j : Fin n) : (num (digits p eps K n j) : ℤ) = R.nodes j := by
    rw [Inlet.num_value]
    exact (D3MomentRecordTape.selected_values L heps hK j).1
  have lens (j : Fin n) : (digits p eps K n j).length=R.nodeBits+1 :=
    (D3MomentRecordTape.selected_values L heps hK j).2.1
  obtain ⟨t,part,shape⟩ := first_tail p eps K m
  obtain ⟨j,mag,den,go,val,empty,value,zero,width,len,time⟩ :=
    run R.nodes 0 r _ values lens size [] t part count wide corr (scaleBits p n).bits
      wt (wt.map Sym.digit) (table (ys p eps K n) 1 m) q (lane.symm.trans round)
  rw [shape] at go
  refine ⟨valid,bound,done,keep,bank,i,j,cells,mag,den,eq,live,input,?_,corr,count,wide,
    val,empty,value,zero,width,len,limit,time⟩
  have tail := Inlet.use_walk (SetupRun.pins p eps K setup) ProductPass.boot
    (ProductPass.fetch (boot q) fetch) (Inlet.digits z) (lift q (join start go))
  unfold driver n
  rw [Nat.add_comm j,Function.iterate_add_apply,prior]
  exact walk_run tail

end Coconut.F3CoefficientRun.RatioRow

namespace Coconut.F3CoefficientRun.RoutedRun

/-! The later D.3 interface routes the exponential subcalls. We
count its two types of whole-rational returns separately, before
entering exactly the same table and row machine as above. -/
open ProductCell (Word)
open ProductSweep (Width Mirrors tape)
open D3MomentRecordTape (terminal)
open D3MomentRecordTape.Configured
open GeneratedLoaderMomentRecords (records)
open F4ReciprocalBitStream (frame valueLE)
open IntegerProductTable (execute)

def pins (p : ℕ) (eps K : ℚ) (setup : Fin 16 → Inlet.Tape) : Inlet.Pins Routed.Pins :=
  ⟨Routed.openPins setup,Routed.advance p eps K,Routed.stopped,
    fun u => (RecordRun.pins p eps K).output (Routed.view u)⟩

def rate (p : ℕ) (eps K : ℚ) (n : ℕ) :=
  2 + Routed.perRate p eps K * (n+2)^4 * Nat.clog 2 (n+2)

theorem holes_le (p : ℕ) (eps K : ℚ) (x : Routed.Control) (t : ℕ) :
    Routed.holes p eps K x t ≤ t := by
  induction t generalizing x with
  | zero => exact le_rfl
  | succ t ih =>
    rw [Routed.holes]
    have h := ih (Routed.tick p eps K x)
    cases Routed.unpaid x <;> simp <;> omega

variable {p d m : ℕ} {eps K : ℚ} {l : SharedLength.Bank d}
  {g : Fin 16 ↪ Fin d} {v : Vec d} {z : Word} {setup : Fin 16 → Inlet.Tape}
  {B : Type} (load : Inlet.Port → ProductSweep.Tape → B) (next : B → Request B)

def drive (p : ℕ) (eps K : ℚ) (setup : Fin 16 → Inlet.Tape) :=
  Inlet.dispatch (pins p eps K setup) ProductPass.boot (ProductPass.fetch load next)

/-- The result exposes the exact partition used by the runner and
the live row entry. The declared holes are charged one mixed step
each. No claim about the cost of implementing them is made here. -/
theorem feed (L : BosRead.Layout p) (heps : 0 < eps)
    (hK : BosBounds.GainBudget eps K) (h : SetupRun.InFrame l g v p (m+1) setup)
    (entry : SharedLength.Entry l v z) (box : ScaleBounds.Bounded 1 v)
    (hz : valueLE z.reverse=m+1) :
    let n := m+1
    let R := records p eps K m
    let w := (SharedLength.pass l)^[SharedLength.ticks z] v
    let f := drive load next p eps K setup
    let d := n*(Routed.keyCalls n+1)
    SharedLength.Valid l v (SharedLength.ticks z) ∧ ScaleBounds.Bounded 1 w ∧
    w (l 3)=1 ∧ (∀ j i, (SharedLength.pass l)^[j] v (g i) = v (g i)) ∧
    ∃ (a : Bank) (ts : List ℕ) (u i : ℕ) (cells : List Word),
      let port := (RecordRun.pins p eps K).output (terminal p eps K n a.c0)
      a.setup=setup ∧ w (l 2)=Stack.encode a.c0 ∧ Inputs a p n ∧
      (∀ j, ((Routed.advance p eps K)^[j] (Routed.openPins a.setup a.c0)).1=a) ∧
      Routed.holes p eps K (Routed.entry a) ts.sum = d ∧ ts.sum = u+d ∧
      ts.length = n ∧ (Inlet.widen 2 ts).length ≤ visits p n ∧
      (Inlet.widen 2 ts).sum = 2+(u+d) ∧
      Blocks f (rate p eps K n) (.inlet (.out (Inlet.digits z) a.c0)) (Inlet.widen 2 ts)
        (.use (Inlet.digits z) (ProductPass.boot port)) ∧
      Walk f (.use (Inlet.digits z) (ProductPass.boot port)) i
        (.use (Inlet.digits z) (.use (load port (tape cells)))) ∧
      Mirrors cells (execute R.nodeBits (Array.ofFn R.nodes)).2.1 ∧ cells.length=n+1 ∧
      Width (ProductPass.span (R.nodeBits+1) n) cells ∧ i ≤ ProductPass.ticks R.nodeBits n + 1 := by
  intro n R w f d
  obtain ⟨valid,bound,done,keep,a,eq,read,_,input⟩ := SetupRun.lanes h entry box hz
  obtain ⟨ts,len,per,live,stop,view,holes,_⟩ := Routed.pins_spec L heps hK input
  have source : Inlet.start (pins p eps K setup) n = Routed.openPins a.setup a.c0 := by
    change Routed.openPins setup (frame n.bits.reverse) = _
    rw [eq,input.1]
  have count : ts.length ≤ visits p n := by
    rw [len]
    exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  obtain ⟨_,_,_,_,_,_,_,hc,blocks,total,limit,_⟩ := SharedLength.evaluations
    (pins p eps K setup) ProductPass.boot (ProductPass.fetch load next)
    (width:=p) (rate:=rate p eps K n) entry box (Nat.zero_lt_succ m) hz ts count per le_rfl
    (by rw [source]; exact live) (by rw [source]; exact stop)
  have out : (pins p eps K setup).output
      ((pins p eps K setup).step^[ts.sum] (Routed.openPins a.setup a.c0)) =
      (RecordRun.pins p eps K).output (terminal p eps K n a.c0) :=
    congrArg (RecordRun.pins p eps K).output view
  rw [hc,← input.1,source,out] at blocks
  have paid : d ≤ ts.sum := by
    have le := holes_le p eps K (Routed.entry a) ts.sum
    rw [holes] at le
    exact le
  have split := (Nat.sub_add_cancel paid).symm
  obtain ⟨i,cells,go,corr,size,wide,cap⟩ := ProductPass.pass load next L heps hK input
  refine ⟨valid,bound,done,keep,a,ts,ts.sum-d,i,cells,eq,read,input,
    fun j => congrArg Prod.fst (Routed.keeps p eps K a j),
    holes,split,len,limit,?_,blocks,?_,corr,size,wide,cap⟩
  · rw [total,Nat.sub_add_cancel paid]
  · exact Inlet.use_walk _ _ _ _ go

end Coconut.F3CoefficientRun.RoutedRun

namespace Coconut.F3CoefficientRun.Expand

/-! Read one MSB frame and restore it in full. Copy mode produces
an LSB word. Unary mode doubles the marker stack for each new bit
and pushes the low digit. It is used only on precision registers. -/
open Inlet (join Tape)
open ProductCell (Word)
open F4ReciprocalBitStream (valueLE frame recordBit)

inductive PC where
  | start (unary : Bool) (src : Tape)
  | read (unary : Bool) (src rev : Tape) (out : Word)
  | double (digit : Bool) (src rev : Tape) (old out : Word)
  | back (src rev : Tape) (out : Word)
  | done (src : Tape) (out : Word)
  | fault

def fetch : PC → Request PC
  | .start mode (g::src) => .tick (if g=2 then .read mode src [g] [] else .fault)
  | .read mode (g::src) rev w =>
    .tick (if g.val < 2 then
      if mode then .double (decide (g=1)) src (g::rev) w []
      else .read false src (g::rev) (decide (g=1)::w)
    else if g=3 ∧ src=[] then .back [] (g::rev) w else .fault)
  | .double d src rev (_::old) w => .tick (.double d src rev old (false::false::w))
  | .double d src rev [] w => .tick (.read true src rev (if d then false::w else w))
  | .back src (g::rev) w => .tick (.back (g::src) rev w)
  | .back src [] w => .tick (.done src w)
  | .done src w => .close (.done src w)
  | _ => .tick .fault

def result (mode : Bool) (u : Word) : Word :=
  if mode then List.replicate (valueLE u.reverse) false else u.reverse

def cost (mode : Bool) (u : Word) :=
  u.length * ((if mode then valueLE u.reverse else 0)+2) + u.length + 5

theorem double (src rev : Tape) (d : Bool) (w : Word) :
    Walk fetch (.double d src rev w []) (w.length+1)
      (.read true src rev (List.replicate ((if d then 1 else 0)+2*w.length) false)) := by
  have go (a t : Word) :
      Walk fetch (.double d src rev a t) (a.length+1)
        (.read true src rev (List.replicate ((if d then 1 else 0)+2*a.length) false ++ t)) := by
    induction a generalizing t with
    | nil => cases d <;> exact .next rfl .refl
    | cons b a ih =>
      rw [List.length_cons,Nat.mul_succ,← Nat.add_assoc,List.replicate_add
        ((if d then 1 else 0)+2*a.length),List.append_assoc]
      exact .next rfl (ih _)
  simpa using go w []

theorem digit (mode d : Bool) (u : Word) (src rev : Tape) :
    ∃ i, Walk fetch (.read mode (recordBit d::src) rev (result mode u)) i
        (.read mode src (recordBit d::rev) (result mode (u++[d]))) ∧
      i ≤ (if mode then valueLE u.reverse else 0)+2 := by
  cases mode with
  | false =>
    refine ⟨1,?_,by simp⟩
    simp only [result,Bool.false_eq_true,↓reduceIte,List.reverse_append,List.reverse_singleton,
      List.singleton_append]
    cases d <;> exact .next rfl .refl
  | true =>
    have a := double src (recordBit d::rev) d (result true u)
    rw [show (result true u).length = valueLE u.reverse by simp [result]] at a
    have h : result true (u++[d]) =
        List.replicate ((if d then 1 else 0)+2*valueLE u.reverse) false := by
      cases d <;> simp [result,valueLE]
    rw [h]
    refine ⟨valueLE u.reverse+2,?_,le_rfl⟩
    cases d <;> exact .next rfl a

theorem scan (mode : Bool) (u : Word) (src rev : Tape) :
    ∃ i, Walk fetch (.read mode (u.map recordBit ++ src) rev []) i
        (.read mode src ((u.map recordBit).reverse ++ rev) (result mode u)) ∧
      i ≤ u.length*((if mode then valueLE u.reverse else 0)+2) := by
  induction u using List.reverseRecOn generalizing src with
  | nil => cases mode <;> exact ⟨0,.refl,Nat.zero_le _⟩
  | append_singleton u d ih =>
    obtain ⟨i,go,hi⟩ := ih (recordBit d::src)
    obtain ⟨j,next,hj⟩ := digit mode d u src ((u.map recordBit).reverse ++ rev)
    rw [List.map_append,List.append_assoc,List.map_singleton,List.singleton_append,
      List.reverse_append,List.reverse_singleton,List.singleton_append]
    refine ⟨_,join go next,?_⟩
    rw [List.length_append,List.length_singleton,Nat.succ_mul]
    have mono : (if mode then valueLE u.reverse else 0)+2 ≤
        (if mode then valueLE (u++[d]).reverse else 0)+2 := by
      cases mode <;> cases d <;> simp [valueLE] <;> omega
    exact Nat.add_le_add (hi.trans (Nat.mul_le_mul_left _ mono)) (hj.trans mono)

theorem back (rev : Tape) (w : Word) :
    Walk fetch (.back [] rev w) (rev.length+1) (.done rev.reverse w) := by
  have go (u t : Tape) : Walk fetch (.back t u w) (u.length+1)
      (.done (u.reverse ++ t) w) := by
    induction u generalizing t with
    | nil => exact .next rfl .refl
    | cons b u ih =>
      rw [List.reverse_cons,List.append_assoc,List.singleton_append]
      exact .next rfl (ih _)
  simpa using go rev []

theorem run (mode : Bool) (u : Word) :
    ∃ i, Walk fetch (.start mode (frame u)) i (.done (frame u) (result mode u)) ∧
      i ≤ cost mode u := by
  obtain ⟨i,h,cap⟩ := scan mode u [3] [2]
  have e : (frame u).reverse = 3::((u.map recordBit).reverse ++ [2]) := by
    simp [frame]
  have last := back (frame u).reverse (result mode u)
  rw [List.reverse_reverse,List.length_reverse,e] at last
  have size : (frame u).length=u.length+2 := by simp [frame]
  refine ⟨i+((frame u).length+1+1)+1,?_,by unfold cost; omega⟩
  exact .next rfl (join h (.next rfl last))

theorem value (k : ℕ) :
    result true (ConstantParserPrefixCost.binary k) = List.replicate k false := by
  cases k with
  | zero => rfl
  | succ k => simp [result,ConstantParserPrefixCost.binary,Inlet.value_bits]

end Coconut.F3CoefficientRun.Expand

namespace Coconut.F3CoefficientRun.FactorLoop

/-! The next row is stored before the pair is issued. The two
MSB operands, weight, length and shifts leave with the pair and
are consumed by link. The prior-node stack grows by one frame.
At end of input the entire prior stack, last scale frame and
product tape are explicitly popped. -/
open ProductCell (Word)
open ProductSweep (Width Mirrors tape)
open Inlet (Tape join)
open F4ReciprocalBitStream (frame recordBit)
open NoPECoefficientDivisionTM2Writeback (Sym)
open NoPECoefficientDivisionWriteback (num)
open ConstantParserPrefixCost (binary)
open DecodePrecisionSchedule (coefficientBits)
open ComputedMomentAccumulator (Records)
open IntegerProductTable (execute read)
open MomentSyntheticQuotient (denominator quotientCoeff)

structure Constants where
  length : Tape
  precision : Tape
  round : Tape

structure Carry where
  cursor : Inlet.Port
  prior : Tape
  table : ProductSweep.Tape

structure PairData where
  sq : Bool
  sd : Bool
  y : Word
  shifts : List Sym

inductive PC where
  | head (c : Constants) (u : Carry)
  | ratio (len prec : Tape) (q : RatioRow.PC)
  | putScale (c : Constants) (u : Carry) (d : PairData) (a b s x : Word)
  | putNode (c : Constants) (u : Carry) (d : PairData) (a b x : Word)
  | flip (c : Constants) (u : Carry) (d : PairData) (a b na nb : Word)
  | len (prec round : Tape) (u : Carry) (d : PairData) (a b : Word) (p : Expand.PC)
  | prec (len round : Tape) (u : Carry) (d : PairData) (a b x : Word) (p : Expand.PC)
  | marks (c : Constants) (u : Carry) (sq sd : Bool) (a b x y more : Word) (k : List Sym)
  | clear (c : Constants) (s prior : Tape) (table : ProductSweep.Tape)
  | done (c : Constants)
  | fault

def stash (len prec : Tape) (u : RatioRow.Saved) (x : Word) (z : Bool)
    (b : Word) (prior ns : Tape) : PC :=
  .putScale ⟨len,prec,u.round⟩ ⟨⟨[3],ns,u.weights⟩,3::prior,u.cells⟩
    ⟨u.sign,z,u.weight,u.marks⟩ u.mag b u.scale x

def fetch : PC → Request PC
  | .head c ⟨⟨s,[],[]⟩,prior,tab⟩ => .tick (.clear c s prior tab)
  | .head c u => .tick (.ratio c.length c.precision
      (.q u.prior (QuotientRow.load c.round u.cursor u.table)))
  | .ratio len prec q =>
    match RatioRow.fetch q with
    | .tick v => .tick (.ratio len prec v)
    | .close (.d st (.done x z b prior ns)) => .tick (stash len prec st x z b prior ns)
    | _ => .tick .fault
  | .putScale c ⟨⟨s,ns,ws⟩,p,t⟩ d a b (g::u) x =>
    .tick (.putScale c ⟨⟨recordBit g::s,ns,ws⟩,p,t⟩ d a b u x)
  | .putScale c ⟨⟨s,ns,ws⟩,p,t⟩ d a b [] x =>
    .tick (.putNode c ⟨⟨2::s,ns,ws⟩,p,t⟩ d a b x)
  | .putNode c ⟨port,p,t⟩ d a b (g::x) =>
    .tick (.putNode c ⟨port,recordBit g::p,t⟩ d a b x)
  | .putNode c ⟨port,p,t⟩ d a b [] => .tick (.flip c ⟨port,2::p,t⟩ d a b [] [])
  | .flip c u d (g::a) b r t => .tick (.flip c u d a b (g::r) t)
  | .flip c u d [] (g::b) r t => .tick (.flip c u d [] b r (g::t))
  | .flip c u d [] [] r t => .tick (.len c.precision c.round u d r t (.start false c.length))
  | .len prec round u d a b p =>
    match Expand.fetch p with
    | .tick v => .tick (.len prec round u d a b v)
    | .close (.done l x) => .tick (.prec l round u d a b x (.start true prec))
    | _ => .tick .fault
  | .prec len round u d a b x p =>
    match Expand.fetch p with
    | .tick v => .tick (.prec len round u d a b x v)
    | .close (.done e w) => .tick (.marks ⟨len,e,round⟩ u d.sq d.sd a b x d.y w
        (.digit false::.digit false::.digit false::d.shifts))
    | _ => .tick .fault
  | .marks c u sq sd a b x y (_::t) k =>
    .tick (.marks c u sq sd a b x y t (.digit false::k))
  | .marks c u sq sd a b x y [] k =>
    .pair (.head c u) ⟨Mul.outer false false [] x a,Mul.outer false false [] y b,k,sq,sd⟩
  | .clear c (_::s) p t => .tick (.clear c s p t)
  | .clear c [] (_::p) t => .tick (.clear c [] p t)
  | .clear c [] [] (_::t) => .tick (.clear c [] [] t)
  | .clear c [] [] [] => .close (.done c)
  | .done c => .close (.done c)
  | .fault => .tick .fault

def constants (n : ℕ) (q : Tape) : Constants :=
  ⟨frame n.bits.reverse,frame (binary (coefficientBits n)),q⟩

def load (c : Constants) (p : Inlet.Port) (src : ProductSweep.Tape) : PC :=
  .head c ⟨p,[],src⟩

theorem ratio (l p : Tape) {q t : RatioRow.PC} {i : ℕ} (h : Walk RatioRow.fetch q i t) :
    Walk fetch (.ratio l p q) i (.ratio l p t) := by
  induction h with
  | refl => exact .refl
  | next e _ ih => exact .next (by simp [fetch,e]) ih

theorem expand (f : Expand.PC → PC)
    (h : ∀ u v, Expand.fetch u = .tick v → fetch (f u) = .tick (f v))
    {u v : Expand.PC} {i : ℕ} (p : Walk Expand.fetch u i v) :
    Walk fetch (f u) i (f v) := by
  induction p with
  | refl => exact .refl
  | next e _ ih => exact .next (h _ _ e) ih

variable (c : Constants) (u : Carry) (d : PairData) (a b s x : Word)
    (ns ws prior : Tape) (tab : ProductSweep.Tape)

theorem scale :
    Walk fetch (.putScale c ⟨⟨[3],ns,ws⟩,3::prior,tab⟩ d a b s x) (s.length+1)
      (.putNode c ⟨⟨frame s.reverse,ns,ws⟩,3::prior,tab⟩ d a b x) := by
  have go (w : Word) (t : Tape) :
      Walk fetch (.putScale c ⟨⟨t,ns,ws⟩,3::prior,tab⟩ d a b w x) (w.length+1)
        (.putNode c ⟨⟨2::(w.reverse.map recordBit ++ t),ns,ws⟩,3::prior,tab⟩ d a b x) := by
    induction w generalizing t with
    | nil => exact .next rfl .refl
    | cons g w ih =>
      rw [List.reverse_cons,List.map_append,List.append_assoc,List.map_singleton,
        List.singleton_append]
      exact .next rfl (ih _)
  exact go _ _

theorem node (p : Inlet.Port) :
    Walk fetch (.putNode c ⟨p,3::prior,tab⟩ d a b x) (x.length+1)
      (.flip c ⟨p,frame x.reverse ++ prior,tab⟩ d a b [] []) := by
  have go (w : Word) (t : Tape) :
      Walk fetch (.putNode c ⟨p,t,tab⟩ d a b w) (w.length+1)
        (.flip c ⟨p,2::(w.reverse.map recordBit ++ t),tab⟩ d a b [] []) := by
    induction w generalizing t with
    | nil => exact .next rfl .refl
    | cons g w ih =>
      rw [List.reverse_cons,List.map_append,List.append_assoc,List.map_singleton,
        List.singleton_append]
      exact .next rfl (ih _)
  simpa [frame,List.append_assoc] using go x (3::prior)

theorem flip :
    Walk fetch (.flip c u d a b [] []) (a.length+(b.length+1))
      (.len c.precision c.round u d a.reverse b.reverse (.start false c.length)) := by
  have left (w t : Word) : Walk fetch (.flip c u d w b t []) w.length
      (.flip c u d [] b (w.reverse ++ t) []) := by
    induction w generalizing t with
    | nil => exact .refl
    | cons g w ih =>
      rw [List.reverse_cons,List.append_assoc,List.singleton_append]
      exact .next rfl (ih _)
  have right (w t : Word) : Walk fetch (.flip c u d [] w a.reverse t) (w.length+1)
      (.len c.precision c.round u d a.reverse (w.reverse ++ t) (.start false c.length)) := by
    induction w generalizing t with
    | nil => exact .next rfl .refl
    | cons g w ih =>
      rw [List.reverse_cons,List.append_assoc,List.singleton_append]
      exact .next rfl (ih _)
  have l := left a []
  have r := right b []
  simp only [List.append_nil] at l r
  exact join l r

def more (n : ℕ) (y : Word) := List.replicate (ellOf n) false ++ y
def setupCost (n : ℕ) :=
  Expand.cost false n.bits.reverse + (Expand.cost true (binary (coefficientBits n)) +
    (coefficientBits n+1)+1)

def issued (n : ℕ) (sq sd : Bool) (p w y : Word) : Factors :=
  ⟨Mul.outer false false [] n.bits p.reverse,Mul.outer false false [] y w.reverse,
   (more n y).map Sym.digit,sq,sd⟩

theorem loadPair (n : ℕ) (q : Tape) (sq sd : Bool) (y : Word) :
    ∃ i v, Walk fetch
        (.len (frame (binary (coefficientBits n))) q u ⟨sq,sd,y,y.map Sym.digit⟩
          a.reverse b.reverse (.start false (frame n.bits.reverse))) i v ∧
      fetch v = .pair (.head (constants n q) u) (issued n sq sd a b y) ∧ i ≤ setupCost n := by
  let c := constants n q
  let d : PairData := ⟨sq,sd,y,y.map Sym.digit⟩
  obtain ⟨i,r₁,ci⟩ := Expand.run false n.bits.reverse
  obtain ⟨j,r₂,cj⟩ := Expand.run true (binary (coefficientBits n))
  simp only [Expand.result,Bool.false_eq_true,↓reduceIte,List.reverse_reverse] at r₁
  rw [Expand.value] at r₂
  have len := expand (PC.len c.precision q u d a.reverse b.reverse)
    (by intro t v e; simp [fetch,e]) r₁
  have prec := expand (PC.prec c.length q u d a.reverse b.reverse n.bits)
    (by intro t v e; simp [fetch,e]) r₂
  have mark (k : ℕ) (t : List Sym) :
      Walk fetch (.marks c u sq sd a.reverse b.reverse n.bits y (List.replicate k false) t) k
        (.marks c u sq sd a.reverse b.reverse n.bits y []
          (List.replicate k (.digit false) ++ t)) := by
    induction k generalizing t with
    | zero => exact .refl
    | succ k ih =>
      rw [List.replicate_succ,List.replicate_add,List.append_assoc,List.replicate_one,
        List.singleton_append]
      exact .next rfl (ih _)
  have seq := join len (.next rfl (join prec (.next rfl (mark (coefficientBits n)
    (.digit false::.digit false::.digit false::y.map Sym.digit)))))
  refine ⟨_,_,seq,?_,?_⟩
  · unfold issued more ellOf
    rw [List.map_append,List.map_replicate,List.replicate_add,List.append_assoc]
    rfl
  · unfold setupCost
    omega

def emitCost (n : ℕ) (s x a b : Word) :=
  s.length+1+(x.length+1)+(a.length+(b.length+1))+setupCost n+1

theorem handoff (n : ℕ) (q : Tape) (sq sd : Bool) (y : Word) :
    let c := constants n q
    let row := RatioRow.PC.d ⟨s,y,y.map Sym.digit,ws,q,tab,sq,a⟩ (.done x sd b prior ns)
    let next : Carry := ⟨⟨frame s.reverse,ns,ws⟩,frame x.reverse ++ prior,tab⟩
    ∃ i v, Walk fetch (.ratio c.length c.precision row) i v ∧
      fetch v = .pair (.head c next) (issued n sq sd a b y) ∧ i ≤ emitCost n s x a b := by
  intro c row next
  let d : PairData := ⟨sq,sd,y,y.map Sym.digit⟩
  obtain ⟨i,v,walk,send,limit⟩ := loadPair next a b n q sq sd y
  have left := scale c d a b s x ns ws prior tab
  have right := node c d a b x prior tab ⟨frame s.reverse,ns,ws⟩
  have seq := join (join (join left right) (flip c next d a b)) walk
  refine ⟨_,v,.next rfl seq,send,?_⟩
  unfold emitCost
  omega

theorem close :
    Walk fetch (.head c ⟨⟨ns,[],[]⟩,prior,tab⟩) (ns.length+(prior.length+tab.length)+1)
      (.clear c [] [] []) := by
  have one (r : Tape) : Walk fetch (.clear c r prior tab) r.length (.clear c [] prior tab) := by
    induction r with
    | nil => exact .refl
    | cons _ _ ih => exact .next rfl ih
  have two (r : Tape) : Walk fetch (.clear c [] r tab) r.length (.clear c [] [] tab) := by
    induction r with
    | nil => exact .refl
    | cons _ _ ih => exact .next rfl ih
  have three (r : ProductSweep.Tape) : Walk fetch (.clear c [] [] r) r.length (.clear c [] [] []) := by
    induction r with
    | nil => exact .refl
    | cons _ _ ih => exact .next rfl ih
  exact .next rfl (join (one ns) (join (two prior) (three tab)))

variable {m : ℕ}

structure Spelling (R : Records (m+1)) where
  node : Fin (m+1) → Word
  weight : Fin (m+1) → Word
  xval : ∀ j, (num (node j) : ℤ) = R.nodes j
  xlen : ∀ j, (node j).length = R.nodeBits+1
  yval : ∀ j, num (weight j) = R.weightNumerators j
  ylen : ∀ j, (weight j).length = R.weightBits j

variable {R : Records (m+1)} (S : Spelling R) (q : Tape) (cells : List Word)

def cursor (prior tail : List (Fin (m+1))) : Carry :=
  ⟨⟨frame R.nodeBits.bits.reverse,ProductPass.source (tail.map S.node),
     ProductPass.source (tail.map S.weight)⟩,
    ProductPass.source (prior.reverse.map S.node),tape cells⟩

def Inv (j : ℕ) (pc : PC) :=
  ∃ a b : List (Fin (m+1)), a++b=List.ofFn (fun i : Fin (m+1) => i) ∧ a.length=j ∧
    pc = .head (constants (m+1) q) (cursor S cells a b)

def free (n : ℕ) (q : Tape) (u : PC) := u = .done (constants n q)

def wordCap (n f h r : ℕ) :=
  let b := ProductPass.span f n
  QuotientPass.span b f (n-r) + DenominatorPass.cap f (n-1) + n.bits.length + ellOf n + h

def prep (n f h r : ℕ) :=
  let b := ProductPass.span f n
  let w := wordCap n f h r
  let sl := (f-1).bits.length
  let entry := sl+f+h+4+1
  let deliver := sl+1+(f+1)+(w+(w+1))+setupCost n+1
  let clear := sl+2 + (n*(f+2)+(n+1)*(b+1)) + 1
  entry + RatioRow.cap b f n r + deliver + clear

theorem valid (r j : Fin (m+1)) (h : ℕ) (hy : R.weightBits j ≤ h)
    (a d : Word) :
    let n := m+1
    let f := R.nodeBits+1
    let z := quotientCoeff (read (execute R.nodeBits (Array.ofFn R.nodes)).2.1)
      R.nodeBits (R.nodes j) n r
    let b := denominator R.nodes j
    num a=z.natAbs → (z=0 → a=[]) → num d=b.natAbs →
    a.length ≤ QuotientPass.span (ProductPass.span f n) f (n-r) →
    d.length ≤ DenominatorPass.cap f (n-1) →
    FactorsAt R r (wordCap n f h r) j (issued n (decide (z<0)) (decide (b<0)) a d (S.weight j)) := by
  intro n f z b ha zero hd ma md
  have yl := S.ylen j
  have mk : (more n (S.weight j)).length=ellOf n+R.weightBits j := by
    simp [more,yl]
  have len : num n.bits=n := by rw [Inlet.num_value,Inlet.value_bits]
  dsimp only [wordCap]
  refine ⟨a.reverse,n.bits,d.reverse,S.weight j,more n (S.weight j),rfl,
    by simpa only [List.reverse_reverse] using ha,len,
    by simpa only [List.reverse_reverse] using hd,S.yval j,?_,mk,?_,?_,?_,?_,?_⟩
  · intro h
    rw [zero h,List.reverse_nil]
  all_goals try rw [List.length_reverse]
  all_goals omega

theorem position (a b : List (Fin (m+1))) (i j : Fin (m+1))
    (h : a++i::b=List.ofFn (fun t : Fin (m+1) => t)) (ha : a.length = j.val) : i=j := by
  have hx : j.val < (a++i::b).length := by simp only [List.length_append,List.length_cons]; omega
  have get : (a++i::b)[j.val] = j := by
    have g := congrArg (fun u : List (Fin (m+1)) => u[j.val]?) h
    rw [List.getElem?_eq_getElem hx,List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact j.isLt),
      List.getElem_ofFn] at g
    exact Option.some.inj g
  rw [List.getElem_append_right (by omega)] at get
  simpa only [ha,Nat.sub_self,List.getElem_cons_zero] using get

/-- The pair successor has the same table and constants. The scale
is restored, the current node was pushed onto prior, and both
current weight stacks are transferred to the arithmetic subroutine. -/
theorem issue (r j : Fin (m+1)) (h : ℕ) (hy : R.weightBits j ≤ h)
    (hq : Stack.encode q = Stack.encode (ReadDepth.tally r))
    (count : cells.length=m+1+1)
    (wide : Width (ProductPass.span (R.nodeBits+1) (m+1)) cells)
    (corr : Mirrors cells (execute R.nodeBits (Array.ofFn R.nodes)).2.1)
    (left right : List (Fin (m+1))) (part : left++j::right=List.ofFn (fun i => i)) :
    let n := m+1
    let f := R.nodeBits+1
    ∃ t v out, Walk fetch (.head (constants n q) (cursor S cells left (j::right))) t v ∧
      t ≤ prep n f h r ∧
      fetch v = .pair (.head (constants n q) (cursor S cells (left++[j]) right)) out ∧
      FactorsAt R r (wordCap n f h r) j out := by
  intro n f
  let b := ProductPass.span f n
  let w := wordCap n f h r
  let l := ProductPass.source (left.reverse.map S.node)
  let ns := ProductPass.source (right.map S.node)
  let ws := ProductPass.source (right.map S.weight)
  let s := R.nodeBits.bits
  let x := S.node j
  let y := S.weight j
  let c := constants n q
  let tab := tape cells
  let z := quotientCoeff (read (execute R.nodeBits (Array.ofFn R.nodes)).2.1)
    R.nodeBits (R.nodes j) n r
  let d := denominator R.nodes j
  have hf : f ≤ b := by unfold b ProductPass.span; omega
  have readRow := ratio c.length c.precision (RatioRow.q_lift l
    (QuotientRow.front q tab s x y ns ws))
  have beginRow : Walk fetch (.head c (cursor S cells left (j::right)))
      (s.length+x.length+y.length+4+1)
      (.ratio c.length c.precision (.q l (.readRow q tab
        (.row s x y (y.map Sym.digit) ns ws)))) := .next rfl readRow
  obtain ⟨i,p,t,go,val,empty,abs,_,len,lim,time⟩ := RatioRow.run R.nodes j r S.node
    S.xval S.xlen hf left right part count wide corr s y (y.map Sym.digit) ws q hq
  have arith := ratio c.length c.precision go
  obtain ⟨k,v,send,ready,cap⟩ := handoff p t s x ns ws l tab n q (decide (z<0)) (decide (d<0)) y
  have all := join (join beginRow arith) send
  refine ⟨_,v,_,all,?_,?_,valid S r j h hy p t val empty abs len lim⟩
  · have hx : x.length=f := S.xlen j
    have hw : y.length ≤ h := (S.ylen j).trans_le hy
    have sl : (f-1).bits.length=s.length := by simp [f,s]
    change p.length ≤ QuotientPass.span (ProductPass.span f n) f (n-r) at len
    change t.length ≤ DenominatorPass.cap f (n-1) at lim
    have lp : p.length ≤ w := by dsimp only [w,wordCap]; omega
    have lt : t.length ≤ w := by dsimp only [w,wordCap]; omega
    unfold emitCost at cap
    change i ≤ RatioRow.cap b f n r at time
    unfold prep
    dsimp only
    rw [sl]
    change _ ≤ s.length+f+h+4+1 + RatioRow.cap b f n r +
      (s.length+1+(f+1)+(w+(w+1))+setupCost n+1) + _
    omega
  · have eq : cursor S cells (left++[j]) right =
        ⟨⟨frame s.reverse,ns,ws⟩,frame x.reverse ++ l,tab⟩ := by
      simp only [cursor,List.reverse_append,List.reverse_singleton,List.singleton_append]
      rfl
    rw [eq]
    exact ready

theorem source (r : Fin (m+1)) (h : ℕ) (hy : ∀ j, R.weightBits j ≤ h)
    (hq : Stack.encode q = Stack.encode (ReadDepth.tally r))
    (count : cells.length=m+1+1)
    (wide : Width (ProductPass.span (R.nodeBits+1) (m+1)) cells)
    (corr : Mirrors cells (execute R.nodeBits (Array.ofFn R.nodes)).2.1) :
    FactorSource R r (wordCap (m+1) (R.nodeBits+1) h r)
      (prep (m+1) (R.nodeBits+1) h r) fetch (Inv S q cells) (free (m+1) q) := by
  constructor
  · rintro j _ ⟨a,b,part,len,rfl⟩
    cases b with
    | nil =>
      have e := congrArg List.length part
      simp only [List.length_append,List.length_nil,List.length_ofFn] at e
      omega
    | cons i b =>
      have same := position a b i j part len
      subst i
      obtain ⟨t,v,f,go,limit,send,ok⟩ := issue S q cells r j h (hy j) hq count wide corr a b part
      exact ⟨t,v,_,f,go,limit,send,ok,a++[j],b,
        by simpa only [List.append_assoc,List.singleton_append] using part,
        by simp [len],rfl⟩
  · rintro _ ⟨a,b,part,len,rfl⟩
    have e := congrArg List.length part
    simp only [List.length_append,List.length_ofFn] at e
    have hb : b=[] := List.length_eq_zero_iff.mp (by omega)
    subst b
    let c := constants (m+1) q
    let s := frame R.nodeBits.bits.reverse
    let prior := ProductPass.source (a.reverse.map S.node)
    have clock := close c s prior (tape cells)
    refine ⟨_,_,.done c,clock,?_,rfl,rfl⟩
    have hs : s.length=R.nodeBits.bits.length+2 := by simp [s,frame]
    have hp : prior.length=(m+1)*(R.nodeBits+1+2) := by
      unfold prior
      have lens : ∀ x ∈ a.reverse.map S.node, x.length=R.nodeBits+1 := by
        intro y hy
        obtain ⟨i,_,rfl⟩ := List.mem_map.mp hy
        exact S.xlen i
      rw [ProductPass.size _ _ lens,List.length_map,List.length_reverse,len]
    have ht := ProductSweep.tape_bound wide
    rw [count] at ht
    unfold prep
    simp only [Nat.add_sub_cancel]
    omega

end Coconut.F3CoefficientRun.FactorLoop

namespace Coconut.F3CoefficientRun.Supply

/-! After the final row, restore both precision registers and issue
an output marker stack. Its length is proved from the actual two
G.3 frames. Neither a ready word nor a width stack is an input. -/
open Inlet (Tape join)
open ProductCell (Word)
open ConstantParserPrefixCost (binary)
open F4ReciprocalBitStream (frame)
open DecodePrecisionSchedule (coefficientBits accumulatorBits)
open ComputedMomentAccumulator (Records)
open FactorLoop (Constants)

inductive PC where
  | rows (acc : Tape) (q : FactorLoop.PC)
  | coeff (l q acc : Tape) (u : Expand.PC)
  | acc (c : Constants) (t : Word) (u : Expand.PC)
  | merge (c : Constants) (acc : Tape) (src dst : Word)
  | ready (c : Constants) (acc : Tape) (marks : Word)
  | fault

def fetch : PC → Request PC
  | .rows a q =>
    match FactorLoop.fetch q with
    | .tick v => .tick (.rows a v)
    | .pair v f => .pair (.rows a v) f
    | .close (.done c) => .tick (.coeff c.length c.round a (.start true c.precision))
    | _ => .tick .fault
  | .coeff l q a u =>
    match Expand.fetch u with
    | .tick v => .tick (.coeff l q a v)
    | .close (.done e t) => .tick (.acc ⟨l,e,q⟩ (false::false::false::t) (.start true a))
    | _ => .tick .fault
  | .acc c t u =>
    match Expand.fetch u with
    | .tick v => .tick (.acc c t v)
    | .close (.done a y) => .tick (.merge c a t y)
    | _ => .tick .fault
  | .merge c a (_::t) w => .tick (.merge c a t (false::w))
  | .merge c a [] w => .tick (.ready c a w)
  | .ready c a t => .close (.ready c a t)
  | .fault => .tick .fault

def load (c : Constants) (a : Tape) (port : Inlet.Port) (tab : ProductSweep.Tape) :=
  PC.rows a (FactorLoop.load c port tab)

def accFrame (p n : ℕ) := frame (binary (accumulatorBits p n))
def final (p n : ℕ) (q : Tape) :=
  PC.ready (FactorLoop.constants n q) (accFrame p n) (List.replicate (slots p n) false)

def cost (p n : ℕ) := Expand.cost true (binary (coefficientBits n)) +
  (Expand.cost true (binary (accumulatorBits p n)) + (ellOf n+1+1) + 1) + 1

theorem rows (a : Tape) {u v : FactorLoop.PC} {i : ℕ} (h : Walk FactorLoop.fetch u i v) :
    Walk fetch (.rows a u) i (.rows a v) := by
  induction h with
  | refl => exact .refl
  | next e _ ih => exact .next (by simp [fetch,e]) ih

theorem expand (f : Expand.PC → PC)
    (h : ∀ u v, Expand.fetch u = .tick v → fetch (f u) = .tick (f v))
    {u v : Expand.PC} {i : ℕ} (p : Walk Expand.fetch u i v) :
    Walk fetch (f u) i (f v) := by
  induction p with
  | refl => exact .refl
  | next e _ ih => exact .next (h _ _ e) ih

theorem markers (p n : ℕ) (q : Tape) :
    let c := FactorLoop.constants n q
    ∃ i, Walk fetch (.coeff c.length q (accFrame p n) (.start true c.precision)) i
        (final p n q) ∧ i+1 ≤ cost p n := by
  intro c
  let a := accFrame p n
  obtain ⟨i,x,l⟩ := Expand.run true (binary (coefficientBits n))
  obtain ⟨j,y,r⟩ := Expand.run true (binary (accumulatorBits p n))
  rw [Expand.value] at x y
  have first := expand (PC.coeff c.length q a) (by intro u v e; simp [fetch,e]) x
  have second := expand (PC.acc c (List.replicate (ellOf n) false))
    (by intro u v e; simp [fetch,e]) y
  have go (k : ℕ) (w : Word) : Walk fetch (.merge c a (List.replicate k false) w) (k+1)
      (.ready c a (List.replicate k false ++ w)) := by
    induction k generalizing w with
    | zero => exact .next rfl .refl
    | succ k ih =>
      nth_rw 1 [List.replicate_succ]
      rw [List.replicate_add,List.append_assoc,List.replicate_one,
        List.singleton_append]
      exact .next rfl (ih _)
  have last := go (ellOf n) (List.replicate (accumulatorBits p n) false)
  rw [← List.replicate_add] at last
  have e : List.replicate (ellOf n) false =
      false::false::false::List.replicate (coefficientBits n) false := by
    unfold ellOf
    rw [List.replicate_succ,List.replicate_succ,List.replicate_succ]
  have body := join second (.next rfl last)
  rw [e] at body
  refine ⟨_,join first (.next rfl body),?_⟩
  unfold cost
  omega

def live (a : Tape) (I : ℕ → FactorLoop.PC → Prop) (i : ℕ) (v : PC) :=
  ∃ u, v = .rows a u ∧ I i u

theorem supply {p m r w prep : ℕ} {R : Records (m+1)}
    {I : ℕ → FactorLoop.PC → Prop} {q : Tape}
    (h : FactorSource R r w prep FactorLoop.fetch I (FactorLoop.free (m+1) q)) :
    FactorSource R r w (prep+cost p (m+1)) fetch (live (accFrame p (m+1)) I)
      (fun v => v=final p (m+1) q) := by
  constructor
  · rintro j _ ⟨u,rfl,hu⟩
    obtain ⟨i,v,t,f,go,lim,send,ok,step⟩ := h.pair j u hu
    exact ⟨i,_,.rows _ t,f,rows _ go,by omega,by simp [fetch,send],ok,t,rfl,step⟩
  · rintro _ ⟨u,rfl,hu⟩
    obtain ⟨i,v,t,go,lim,send,stop⟩ := h.close u hu
    unfold FactorLoop.free at stop
    subst t
    obtain ⟨j,run,cap⟩ := markers p (m+1) q
    refine ⟨i+(j+1),final p (m+1) q,final p (m+1) q,join (rows _ go)
      (.next (by simp [fetch,send,FactorLoop.constants]) run),by omega,rfl,rfl⟩

def placed (I : ℕ → PC → Prop) (i : ℕ) (u : ProductPass.State PC) :=
  ∃ v, u = .use v ∧ I i v

theorem placed_source {m r w prep : ℕ} {R : Records (m+1)} {I : ℕ → PC → Prop}
    {v : PC} (load : Inlet.Port → ProductSweep.Tape → PC)
    (h : FactorSource R r w prep fetch I (fun t => t=v)) :
    FactorSource R r w prep (ProductPass.fetch load fetch) (placed I) (fun t => t=.use v) := by
  have lift {u v : PC} {i : ℕ} (g : Walk fetch u i v) :
      Walk (ProductPass.fetch load fetch) (.use u) i (.use v) := by
    induction g with
    | refl => exact .refl
    | next e _ ih => exact .next (by simp [ProductPass.fetch,e]) ih
  constructor
  · rintro j _ ⟨u,rfl,hu⟩
    obtain ⟨i,z,t,f,go,lim,send,ok,step⟩ := h.pair j u hu
    exact ⟨i,_,.use t,f,lift go,lim,by simp [ProductPass.fetch,send],ok,t,rfl,step⟩
  · rintro _ ⟨u,rfl,hu⟩
    obtain ⟨i,z,t,go,lim,send,stop⟩ := h.close u hu
    subst t
    exact ⟨i,_,.use v,lift go,lim,by simp [ProductPass.fetch,send],rfl⟩

end Coconut.F3CoefficientRun.Supply

namespace Coconut.F3CoefficientRun.Supply

open ComputedMomentAccumulator (computedCoeff)
open F1ReturnToNextRequest (magnitudeBits coefficientInteger)
open Inlet (Tape join)
open ProductCell (Word)
open ProductSweep (tape Mirrors Width)
open GeneratedLoaderMomentRecords (records)
open FactorLoop (Spelling Inv)
open ParameterEvaluationPrecision (weightBits)
open D3MomentRecordTape (xs ys terminal table)
open D3MomentRecordTape.Configured (Bank Inputs)
open IntegerProductTable (execute)
open ConstantParserPrefixCost (binary)
open DecodePrecisionSchedule (coefficientBits)
open F4ReciprocalBitStream (frame valueLE)

variable {p m : ℕ} {eps K : ℚ}

def spelling (L : BosRead.Layout p) (heps : 0 < eps) (hK : BosBounds.GainBudget eps K)
    (m : ℕ) : Spelling (records p eps K m) where
  node := fun j => xs p eps K (m+1) j.val
  weight := fun j => ys p eps K (m+1) j.val
  xval := by
    intro j
    rw [Inlet.num_value]
    exact (D3MomentRecordTape.selected_values L heps hK j).1
  xlen := fun j => (D3MomentRecordTape.selected_values L heps hK j).2.1
  yval := by
    intro j
    rw [Inlet.num_value]
    exact (D3MomentRecordTape.selected_values L heps hK j).2.2.1
  ylen := fun j => (D3MomentRecordTape.selected_values L heps hK j).2.2.2

theorem ordered (x : ℕ → Word) (n : ℕ) :
    ProductPass.source ((List.ofFn (fun j : Fin n => j)).map (fun i => x i.val)) =
      table x 0 n := by
  have e : (List.ofFn (fun j : Fin n => j)).map (fun i => x i.val) = (List.range' 0 n).map x := by
    apply List.ext_getElem (by simp)
    intro i _ _
    simp
  rw [e,ProductPass.source,List.flatMap_map]
  rfl

theorem initial (L : BosRead.Layout p) (heps : 0 < eps) (hK : BosBounds.GainBudget eps K)
    {a : Bank} (input : Inputs a p (m+1)) (q : Tape) (cells : List Word) :
    let n := m+1
    let port := (RecordRun.pins p eps K).output (terminal p eps K n a.c0)
    Inv (spelling L heps hK m) q cells 0
      (FactorLoop.load (FactorLoop.constants n q) port (tape cells)) := by
  intro n port
  refine ⟨[],List.ofFn (fun i : Fin n => i),rfl,rfl,?_⟩
  have final := (D3MomentRecordTape.inlet_spec p eps K input.1).2.2.2.2
  unfold port n
  rw [final]
  simp only [FactorLoop.load,FactorLoop.cursor,spelling,ordered,D3MomentRecordTape.scaleBits_eq]
  rfl

def width (p n f r : ℕ) := FactorLoop.wordCap n f (weightBits p n+2) r
def prep (p n f r : ℕ) := FactorLoop.prep n f (weightBits p n+2) r + cost p n

def startRows (n p : ℕ) (q : Tape) :=
  load (FactorLoop.constants n q) (accFrame p n)

def program {A : Type} (pins : Inlet.Pins A) (n p : ℕ) (q : Tape) :=
  Inlet.dispatch pins ProductPass.boot (ProductPass.fetch (startRows n p q) fetch)

def atStart {A : Type} (_pins : Inlet.Pins A) (p n : ℕ) (q saved : Tape)
    (port : Inlet.Port) (tab : ProductSweep.Tape) : Inlet.Phase A (ProductPass.State PC) :=
  .use saved (.use (startRows n p q port tab))

def atEnd {A : Type} (p n : ℕ) (q saved : Tape) : Inlet.Phase A (ProductPass.State PC) :=
  .use saved (.use (final p n q))

theorem release {A : Type} (pins : Inlet.Pins A) (L : BosRead.Layout p) (heps : 0 < eps)
    (hK : BosBounds.GainBudget eps K) (r : Fin (m+1)) (q saved : Tape)
    (hq : Stack.encode q = Stack.encode (ReadDepth.tally r))
    {a : Bank} (input : Inputs a p (m+1)) (cells : List Word)
    (count : cells.length=m+1+1)
    (wide : Width (ProductPass.span ((records p eps K m).nodeBits+1) (m+1)) cells)
    (corr : Mirrors cells (execute (records p eps K m).nodeBits
      (Array.ofFn (records p eps K m).nodes)).2.1) :
    let n := m+1
    let R := records p eps K m
    let w := width p n (R.nodeBits+1) r
    let k := prep p n (R.nodeBits+1) r
    let port := (RecordRun.pins p eps K).output (terminal p eps K n a.c0)
    let f := program pins n p q
    let z := coefficientInteger R r.val
    ∃ t s raw,
      Delivered f (atStart pins p n q saved port (tape cells)) (atEnd p n q saved)
        (List.replicate (slots p n) false) t (padTicks (slots p n) raw.length) s raw
        (magnitudeBits (slots p n) z.natAbs) ∧
      s = decide (z<0) ∧ readWord (ellOf n) s raw = computedCoeff R r ∧
      t ≤ allowance (dividerSpan w) n (bridgeCap w+k) ∧ raw.length ≤ dividerSpan w+n+1 := by
  intro n R w k port f z
  let S := spelling L heps hK m
  have y (j : Fin n) : R.weightBits j ≤ weightBits p n+2 := by
    rw [← S.ylen]
    simp [S,spelling,D3MomentRecordTape.ys,D3MomentRecordTape.digits_length,n]
  have src := FactorLoop.source S q cells r _ y hq count wide corr
  have hosted := supply (p:=p) src
  have h := placed_source (startRows n p q) hosted
  have control := Inlet.use_source pins ProductPass.boot (ProductPass.fetch (startRows n p q) fetch)
    saved h
  have hp : 0 < p := by have := L.room; omega
  have B := SourcedReferenceLoader.recordBounds L heps hK
    (GeneratedLoaderMomentRecords.generatedEvaluationBounds (n:=m) L heps hK)
  have linkRun := linked control (records_valid hp B).2
  have zero := initial L heps hK input q cells
  obtain ⟨t,endState,s,raw,go,hr,hc,hy,ht,he,_⟩ := coefficient_ready L heps hK r linkRun
    (a:=.pull (atStart pins p n q saved port (tape cells))) ⟨_,rfl,_,rfl,_,rfl,zero⟩
  have eq : endState = .pull (atEnd p n q saved) := by
    cases endState with
    | pull a =>
      obtain ⟨b,hb,eq⟩ := hr
      change b = .use (final p n q) at eq
      rw [hb,eq]
      rfl
    | _ => contradiction
  subst endState
  have pad := to_horner R r p s raw (List.replicate (slots p n) false) hc he
    (by rw [List.length_replicate]; rfl)
  simp only [List.length_replicate,precision_eq] at pad
  exact ⟨t,s,raw,⟨go,pad.2⟩,pad.1,he,ht,hy⟩

end Coconut.F3CoefficientRun.Supply

namespace Coconut.F3CoefficientRun.Supply

open ComputedMomentAccumulator (computedCoeff)
open F1ReturnToNextRequest (magnitudeBits coefficientInteger)
open Inlet (Tape)
open ProductCell (Word)
open ProductSweep (tape)
open GeneratedLoaderMomentRecords (records)
open D3MomentRecordTape (terminal)
open D3MomentRecordTape.Configured (Bank Inputs)
open ConstantParserPrefixCost (binary)
open DecodePrecisionSchedule (coefficientBits)
open F4ReciprocalBitStream (frame valueLE)

variable {p d m : ℕ} {eps K : ℚ} {l : SharedLength.Bank d}
  {g : Fin 16 ↪ Fin d} {v : Vec d} {z : Word} {setup : Fin 16 → Tape}

/-- The two additional frame equalities come from the coefficient
and accumulator outputs of the same G.3 setup. -/
structure Precision (g : Fin 16 ↪ Fin d) (v : Vec d) (p n : ℕ)
    (setup : Fin 16 → Tape) : Prop where
  stored : ∀ i : Fin 16, i=11 ∨ i=12 → v (g i) = Stack.encode (setup i)
  coefficient : v (g 11) = Stack.encode (frame (binary (coefficientBits n)))
  accumulator : v (g 12) = Stack.encode (accFrame p n)

def readRows (setup : Fin 16 → Tape) (src q : Tape) :=
  load ⟨src,setup 11,q⟩ (setup 12)

def drive (p : ℕ) (eps K : ℚ) (setup : Fin 16 → Tape) (src q : Tape) :=
  RoutedRun.drive (readRows setup src q) fetch p eps K setup

abbrev Machine := Inlet.Phase D3MomentRecordTape.Configured.Routed.Pins (ProductPass.State PC)
def start (z : Word) (src : Tape) : Machine := .inlet (.out (Inlet.digits z) src)

/-- One run for every positive length and every round. The start
and final controls differ only by the inlet phase and cleared
temporary storage. The supply lemma constructs the entire FactorSource from
the three restored output tapes. The D.3 time retains the unpaid
return count. -/
theorem delivered (L : BosRead.Layout p) (heps : 0 < eps)
    (hK : BosBounds.GainBudget eps K) (h : SetupRun.InFrame l g v p (m+1) setup)
    (widths : Precision g v p (m+1) setup)
    (entry : SharedLength.Entry l v z) (box : ScaleBounds.Bounded 1 v)
    (hz : valueLE z.reverse=m+1) (r : Fin (m+1)) (q : Tape) (Q : Fin d)
    (sep : Q ≠ l 2 ∧ Q ≠ l 3) (lane : v Q = Stack.encode q)
    (round : v Q = Stack.encode (ReadDepth.tally r.val)) :
    let n := m+1
    let R := records p eps K m
    let f := R.nodeBits+1
    let w := width p n f r
    let k := prep p n f r
    let D := n*(D3MomentRecordTape.Configured.Routed.keyCalls n+1)
    let bank := (SharedLength.pass l)^[SharedLength.ticks z] v
    let a := coefficientInteger R r.val
    SharedLength.Valid l v (SharedLength.ticks z) ∧ ScaleBounds.Bounded 1 bank ∧
    bank (l 3)=1 ∧ bank Q=Stack.encode q ∧
    ∃ (b : Bank) (u i t : ℕ) (s : Bool) (raw : Word), b.setup=setup ∧
      bank (l 2)=Stack.encode b.c0 ∧ Inputs b p n ∧
      D3MomentRecordTape.Configured.Routed.holes p eps K
        (D3MomentRecordTape.Configured.Routed.entry b) (u+D) = D ∧
      Delivered (drive p eps K setup b.c0 q) (start z b.c0) (atEnd p n q (Inlet.digits z))
        (List.replicate (slots p n) false) (t+i+(2+(u+D))) (padTicks (slots p n) raw.length)
        s raw (magnitudeBits (slots p n) a.natAbs) ∧
      s = decide (a<0) ∧ readWord (ellOf n) s raw = computedCoeff R r ∧
      2+(u+D) ≤ visits p n * RoutedRun.rate p eps K n ∧
      i ≤ ProductPass.ticks R.nodeBits n+1 ∧
      t ≤ allowance (dividerSpan w) n (bridgeCap w+k) ∧ raw.length ≤ dividerSpan w+n+1 := by
  intro n R f w k D bank a
  obtain ⟨valid,bound,done,_,b,ts,u,i,cells,eq,actual,input,_,holes,time,_,visits',sum,
    blocks,walk,corr,count,wide,cap⟩ :=
    RoutedRun.feed (startRows n p q) fetch L heps hK h entry box hz
  have keep := (SharedLength.keep l v (SharedLength.ticks z) Q sep.1 sep.2).trans lane
  have c : setup 11 = frame (binary (coefficientBits n)) :=
    Stack.encode_injective ((widths.stored 11 (.inl rfl)).symm.trans widths.coefficient)
  have ac : setup 12 = accFrame p n :=
    Stack.encode_injective ((widths.stored 12 (.inr rfl)).symm.trans widths.accumulator)
  have read : readRows setup b.c0 q = startRows n p q := by
    unfold readRows
    rw [input.1,c,ac]
    rfl
  have clock := evaluations_time blocks visits'
  rw [sum] at clock
  rw [time] at holes
  obtain ⟨t,s,raw,⟨go,pad⟩,sign,value,lim,len⟩ := release (RoutedRun.pins p eps K setup)
    L heps hK r q (Inlet.digits z) (lane.symm.trans round) input cells count wide corr
  refine ⟨valid,bound,done,keep,b,u,i,t,s,raw,eq,actual,input,holes,
    ⟨?_,pad⟩,sign,value,clock,cap,lim,len⟩
  have initialRun := (blocks_run blocks).1
  rw [sum] at initialRun
  unfold drive start D n
  rw [read,Function.iterate_add_apply,initialRun,Function.iterate_add_apply,walk_run walk]
  exact go

end Coconut.F3CoefficientRun.Supply

namespace Coconut.F3CoefficientRun.RatioRow

theorem cap_le {w b f n : ℕ} (r : ℕ) (hf : f ≤ w) (hb : b ≤ w)
    (hq : QuotientPass.span b f n ≤ w) (hd : DenominatorPass.cap f (n-1) ≤ w) :
    cap b f n r ≤ (n+1)*(256*(w+1)^2) := by
  have fq : QuotientPass.rate b f n ≤ w+2+SignedCell.budget w+1 := by
    unfold QuotientPass.rate SignedCell.budget ProductCell.work
    gcongr
  have fd : DenominatorPass.per (DenominatorPass.cap f (n-1)) ≤ DenominatorPass.per w := by
    unfold DenominatorPass.per SignedCell.budget ProductCell.work
    gcongr
  calc
    _ ≤ 2*((n+1)*(w+1))+2 + (n*(w+2+SignedCell.budget w+1)+(n*(w+1)+2))+3 + 1 +
        (n*DenominatorPass.per w+(n*(w+2)+2)+4) := by
      unfold cap QuotientRow.work QuotientPass.ticks DenominatorPass.ticks
      have hr := Nat.sub_le n r
      have hn := Nat.sub_le n 1
      gcongr
    _ = n*(3*SignedCell.budget w + 11*w + 22)+(2*w+16) := by
      unfold DenominatorPass.per
      ring
    _ ≤ _ := by
      rw [Nat.succ_mul n (256*(w+1)^2)]
      exact Nat.add_le_add (Nat.mul_le_mul_left n
        (by unfold SignedCell.budget ProductCell.work; nlinarith)) (by nlinarith)

end Coconut.F3CoefficientRun.RatioRow

namespace Coconut.F3CoefficientRun.Supply

/-! One common width covers both sweeps and every round. In
particular, the quotient rate is charged at full traversal width
even when the requested coefficient is near the top of the table. -/
open DecodePrecisionSchedule (coefficientBits accumulatorBits)
open ConstantParserPrefixCost (binary)
open ParameterEvaluationPrecision (weightBits)
open D3MomentRecordTape (bits_spec)

def envelope (p n f : ℕ) := width p n f 0 + n + slots p n

theorem envelope_le {p n f W : ℕ} (hf : f ≤ W+13) (hh : weightBits p n ≤ W)
    (ha : accumulatorBits p n ≤ W) (hc : coefficientBits n ≤ W) :
    envelope p n f + 1 ≤ 6*(n+2)*(W+17) := by
  have hx := (bits_spec n).2.1
  have hd := Nat.mul_le_mul_right (2*f+16) (Nat.sub_le n 1)
  have hb := Nat.mul_le_mul_left n hf
  dsimp only [envelope,width,FactorLoop.wordCap,QuotientPass.span,ProductPass.span,
    DenominatorPass.cap,DenominatorPass.stride,slots,ellOf,Nat.sub_zero]
  nlinarith

theorem width_rate {A n L : ℕ} (hL : 0 < L) :
    6*(n+2)*(A*((n+2)*L)+17) ≤ (6*(A+17))*(n+2)^2*L := by
  calc
    _ ≤ 6*(n+2)*((A+17)*((n+2)*L)) := by
      apply Nat.mul_le_mul_left
      rw [Nat.add_mul A 17]
      exact Nat.add_le_add le_rfl (Nat.le_mul_of_pos_right 17 (by positivity))
    _ = _ := by ring

theorem unary (c : ℕ) :
    Expand.cost true (binary c) ≤ (c+1)*(c+2)+(c+1)+5 := by
  have hv := congrArg List.length (Expand.value c)
  simp only [Expand.result,↓reduceIte,List.length_replicate] at hv
  have hl : (binary c).length ≤ c+1 := by
    unfold binary
    split
    · simp
    · rw [List.length_reverse]; exact (bits_spec c).2.1.trans (Nat.le_succ _)
  simp only [Expand.cost,↓reduceIte,hv]
  gcongr

theorem widths (p n f r : ℕ) :
    let w := envelope p n f
    let b := ProductPass.span f n
    f ≤ w ∧ b ≤ w ∧ QuotientPass.span b f n ≤ w ∧ DenominatorPass.cap f (n-1) ≤ w ∧
      n ≤ w ∧ weightBits p n+2 ≤ w ∧ coefficientBits n ≤ w ∧ accumulatorBits p n ≤ w ∧
      width p n f r + n + slots p n ≤ w := by
  have mono := Nat.mul_le_mul_right (2*f+4) (Nat.sub_le n r)
  dsimp only [envelope,width,FactorLoop.wordCap,QuotientPass.span,ProductPass.span,
    slots,ellOf,Nat.sub_zero]
  omega

set_option maxHeartbeats 800000 in
theorem prep_le (p n f r : ℕ) :
    prep p n f r ≤ (n+1)*(512*(envelope p n f+1)^2) := by
  let w := envelope p n f
  let b := ProductPass.span f n
  let h := weightBits p n + 2
  let c := coefficientBits n
  let a := accumulatorBits p n
  have ⟨hf,hb,hq,hd,hn,hh,hc,ha,hwidth⟩ := widths p n f r
  have hr := RatioRow.cap_le r hf hb hq hd
  have len : (f-1).bits.length ≤ w := (bits_spec _).2.1.trans ((Nat.sub_le f 1).trans hf)
  have fw : FactorLoop.wordCap n f h r ≤ w := Nat.le_trans
    (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)) hwidth
  have ec : Expand.cost true (binary c) ≤ (w+1)*(w+2)+(w+1)+5 :=
    (unary c).trans (by gcongr)
  have ea : Expand.cost true (binary a) ≤ (w+1)*(w+2)+(w+1)+5 :=
    (unary a).trans (by gcongr)
  have en : Expand.cost false n.bits.reverse ≤ w * 2 + w + 5 := by
    have hw := (bits_spec n).2.1.trans hn
    simp only [Expand.cost,Bool.false_eq_true,↓reduceIte,List.length_reverse]
    gcongr
  have hu : FactorLoop.setupCost n ≤ w*2+w+5+((w+1)*(w+2)+(w+1)+5+(w+1)+1) := by
    unfold FactorLoop.setupCost
    gcongr
  have hv : cost p n ≤ (w+1)*(w+2)+(w+1)+5+
      ((w+1)*(w+2)+(w+1)+5+(w+3+1+1)+1)+1 := by
    unfold cost ellOf
    have hcw : coefficientBits n+3 ≤ w := by
      unfold slots ellOf at hwidth
      unfold w
      omega
    gcongr
  have eq : prep p n f r =
      (f-1).bits.length+f+h+4+1 + RatioRow.cap b f n r +
      ((f-1).bits.length+1+(f+1)+(FactorLoop.wordCap n f h r+
       (FactorLoop.wordCap n f h r+1))+FactorLoop.setupCost n+1) +
      ((f-1).bits.length+2+(n*(f+2)+(n+1)*(b+1))+1) + cost p n := rfl
  rw [eq]
  calc
    _ ≤ w+w+w+4+1 + (n+1)*(256*(w+1)^2) +
        (w+1+(w+1)+(w+(w+1))+(w*2+w+5+((w+1)*(w+2)+(w+1)+5+(w+1)+1))+1) +
        (w+2+(w*(w+2)+(w+1)*(w+1))+1) +
        ((w+1)*(w+2)+(w+1)+5+((w+1)*(w+2)+(w+1)+5+(w+3+1+1)+1)+1) := by
      gcongr
    _ ≤ (n+1)*(512*(w+1)^2) := by ring_nf; omega

open ComputedMomentAccumulator (Records)
open MomentCoefficientMacroCost (runCounted)
open IntegerProductTable (execute)
open ParameterEvaluationPrecision (nodeBits)

/-- The only numerical inputs to this estimate are the four width
inequalities of G.5 and a fixed multiplier for the chosen program. -/
theorem rate_ok {p n A L rate : ℕ}
    (hL : 0 < L) (hRate : 512*(6*(A+17))^2 ≤ rate)
    (ha : accumulatorBits p n ≤ A*((n+2)*L)) (hc : coefficientBits n ≤ A*((n+2)*L))
    (hx : nodeBits p n ≤ A*((n+2)*L)) (hy : weightBits p n ≤ A*((n+2)*L)) :
    512*(envelope p n (D3MomentRecordTape.scaleBits p n+1)+1)^2 ≤ rate*(n+2)^4*L*L := by
  have hf : D3MomentRecordTape.scaleBits p n+1 ≤ A*((n+2)*L)+13 := by
    unfold D3MomentRecordTape.scaleBits
    split <;> omega
  have e := (envelope_le hf hy ha hc).trans (width_rate hL)
  calc
    _ ≤ 512*((6*(A+17))*(n+2)^2*L)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left e 2)
    _ = 512*(6*(A+17))^2*(n+2)^4*L*L := by ring
    _ ≤ _ := by gcongr

/-- Both measured intervals following the evaluation prefix in
delivered, including all marker operations and the padding pass.
This counts local steps. A feedback implementation must still
justify its own factor per instruction. -/
theorem native_le {m p unit i t l : ℕ} (R : Records (m+1)) (r : Fin (m+1))
    (rate : 512*(envelope p (m+1) (R.nodeBits+1)+1)^2 ≤ unit) :
    let n := m+1
    let w := width p n (R.nodeBits+1) r
    let k := prep p n (R.nodeBits+1) r
    i ≤ ProductPass.ticks R.nodeBits n+1 →
    t ≤ allowance (dividerSpan w) n (bridgeCap w+k) →
    l ≤ dividerSpan w+n+1 →
    i+(t+padTicks (slots p n) l) ≤
      (runCounted R.nodeBits (ellOf n) r.val R.nodes R.weightNumerators R.weightBits).2.macros *
        unit := by
  intro n w k hi ht hl
  have h := widths p n (R.nodeBits+1) r
  have row : Rates n w (slots p n) k unit := by
    apply uniform_rates
    · exact (Nat.mul_le_mul_left 512 (Nat.pow_le_pow_left
        (Nat.add_le_add_right h.2.2.2.2.2.2.2.2 1) 2)).trans rate
    · exact (prep_le _ _ _ _).trans (Nat.mul_le_mul_left _ rate)
  have budget : ProductPass.budget R.nodeBits n ≤ unit :=
    (Nat.mul_le_mul_left 512 (Nat.pow_le_pow_left (Nat.add_le_add_right h.2.1 1) 2)).trans rate
  let ns := Array.ofFn R.nodes
  have init := ProductPass.ticks_bound R.nodeBits ns (by simp [ns])
  rw [show ns.size=n by simp [ns,n]] at init
  have work := hi.trans (init.trans (Nat.mul_le_mul_left _ budget))
  have last : padTicks (slots p n) l ≤ outputCap n w (slots p n) := by
    unfold padTicks outputCap
    omega
  have total := Nat.add_le_add work ((Nat.add_le_add ht last).trans (component_cost row))
  apply total.trans
  rw [← Nat.add_mul]
  apply Nat.mul_le_mul_right
  rw [(MomentCoefficientMacroCost.runCounted_macros_le _ _ _ _ _ _).1]
  unfold ns
  rw [IntegerProductTable.writeCount_spec,Array.size_ofFn]
  dsimp only [n]
  omega

end Coconut.F3CoefficientRun.Supply

namespace Coconut.F3CoefficientRun.WriteClock

/-! Observe actual commits without changing a single transition.
At a nonterminal write the cell is complete on the empty emit
probe. The final cell also pays for rewind and buffer release. -/
open ProductCell (Word)
open ProductSweep (State Tape)
open ProductPass (PC)

/-- Number of closed records, independent of their bit lengths. -/
def size : Tape → ℕ
  | [] => 0
  | none::t => size t+1
  | some _::t => size t

theorem size_tape (xs : List Word) : size (ProductSweep.tape xs)=xs.length := by
  have skip (w : Word) (t : Tape) : size (w.map some ++ t)=size t := by
    induction w with
    | nil => rfl
    | cons b w ih => exact ih
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change size (x.reverse.map some ++ none::ProductSweep.tape xs)=_
    rw [skip,size,ih,List.length_cons]

def tri : ℕ → ℕ
  | 0 => 0
  | n+1 => tri n+(n+1)

def sweepRank : State → ℕ
  | .read _ _ _ src _ dst => tri (size src+size dst) + size dst
  | .cell false src dst _ => tri (size src+1+size dst) + size dst
  | .cell true _ dst _ => tri (size dst+1)-1
  | .emit false _ _ _ src dst _ => tri (size src+size dst)+size dst-1
  | .emit true _ _ _ _ dst _ => tri (size dst)-1
  | .rewind _ _ src _ dst | .send _ _ src _ dst => tri (size src+size dst)-1
  | .ready _ _ dst => tri (size dst)-1
  | .fault => 0

def interior : State → Bool
  | .emit false _ _ _ src dst [] => decide (0 < tri (size src+size dst)+size dst)
  | _ => false

def rank : PC → ℕ
  | .openRow _ _ tab | .take _ _ tab _ _ | .restore _ _ tab | .done _ tab => tri (size tab)
  | .release _ _ tab _ _ => tri (size tab)-1
  | .sweep _ _ u => sweepRank u
  | .fault => 0

def commit : PC → Bool
  | .sweep _ _ u => interior u
  | .release _ _ tab [] [] => decide (0 < tri (size tab))
  | _ => false

def dead : PC → Prop
  | .fault | .sweep _ _ .fault => True
  | _ => False

theorem delta (k : ℕ) : k-1 + (if decide (0 < k) then 1 else 0) = k := by
  simp only [decide_eq_true_eq]
  split <;> omega

theorem swept {u v : State} (h : ProductSweep.step u=.tick v) (ok : v≠.fault) :
    sweepRank v=sweepRank u + (if interior u then 1 else 0) := by
  cases u with
  | read a x old src low dst =>
    cases src with
    | nil =>
      cases h
      simp [sweepRank,interior,size,tri]
    | cons g src => cases g <;> cases h <;> rfl
  | cell last src dst pc =>
    rw [ProductSweep.step] at h
    split at h
    · cases h; cases last <;> rfl
    · cases h
      cases last
      · simp only [sweepRank,size,interior,Bool.false_eq_true,↓reduceIte,Nat.add_zero,
          show size src+1+size dst=size src+(size dst+1) by omega]
        omega
      · rfl
    · cases h; contradiction
  | emit last a x low src dst out =>
    cases out with
    | cons d t => cases last <;> cases low <;> cases src <;> cases h <;> rfl
    | nil =>
      cases last with
      | false => cases h; exact (delta _).symm
      | true =>
        cases low <;> cases src <;> cases h
        · simp [sweepRank,interior,size]
        all_goals contradiction
  | rewind a x src tmp dst =>
    cases src with
    | nil =>
      cases tmp <;> cases h
      · simp [sweepRank,interior,size]
      · contradiction
    | cons g src =>
      cases g <;> cases h
      · simp [sweepRank,interior,size,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
      · rfl
  | send a x src tmp dst => cases tmp <;> cases h <;> rfl
  | ready _ _ _ => cases h
  | fault => cases h; contradiction

theorem passed {u v : PC} (h : ProductPass.control u=.tick v) (ok : ¬ dead v) :
    ¬ dead u ∧ rank v=rank u + (if commit u then 1 else 0) := by
  cases u with
  | openRow src rev tab =>
    cases src with
    | nil => cases h; exact ⟨by simp [dead],rfl⟩
    | cons g t =>
      rw [ProductPass.control] at h
      split at h <;> cases h
      · exact ⟨by simp [dead],rfl⟩
      · exact (ok trivial).elim
  | take src rev tab a x =>
    cases src with
    | nil => cases h; exact (ok trivial).elim
    | cons g t =>
      rw [ProductPass.control] at h
      split at h
      · cases h; exact ⟨by simp [dead],rfl⟩
      · split at h <;> cases h
        · simp [dead,rank,commit,ProductSweep.start,sweepRank,size]
        · exact (ok trivial).elim
  | release src rev tab a x =>
    cases a <;> cases x <;> cases h
    · exact ⟨by simp [dead],(delta _).symm⟩
    · exact (ok trivial).elim
    · exact (ok trivial).elim
    · exact ⟨by simp [dead],rfl⟩
  | restore src rev tab =>
    cases rev <;> cases h <;> exact ⟨by simp [dead],rfl⟩
  | done _ _ => cases h
  | fault => cases h; exact (ok trivial).elim
  | sweep src rev s =>
    have good : ¬ dead (.sweep src rev s) := by
      intro bad
      cases s <;> try contradiction
      cases h
      exact ok trivial
    refine ⟨good,?_⟩
    rw [ProductPass.control] at h
    split at h
    · rename_i u e
      cases h
      exact swept e (by rintro rfl; exact ok trivial)
    · rename_i a x tab e
      cases h
      cases s <;> simp [ProductSweep.step] at e
      all_goals try split at e
      all_goals simp_all [rank,commit,sweepRank,interior]
    · cases h
      exact (ok trivial).elim

/-- The non-write suffix contains the reverse walk over the node
record and the one tick from the table exit to the row entry. -/
def prepend : Bool → List ℕ × ℕ → List ℕ × ℕ
  | true, (ts,tail) => (1::ts,tail)
  | false, ([],tail) => ([],tail+1)
  | false, (i::ts,tail) => ((i+1)::ts,tail)

def clock : PC → ℕ → List ℕ × ℕ
  | _, 0 => ([],1)
  | pc,t+1 =>
    match ProductPass.control pc with
    | .tick u => prepend (commit pc) (clock u t)
    | _ => ([],0)

theorem add (b : Bool) (c : List ℕ × ℕ) :
    (prepend b c).1.length = c.1.length+(if b then 1 else 0) ∧
    (prepend b c).1.sum+(prepend b c).2=c.1.sum+c.2+1 := by
  rcases c with ⟨t,e⟩
  cases t <;> cases b <;> simp [prepend] <;> omega

theorem traced {u v : PC} {t : ℕ} (h : Walk ProductPass.control u t v) (last : ¬ dead v) :
    ¬ dead u ∧ rank v=rank u+(clock u t).1.length ∧
      (clock u t).1.sum+(clock u t).2=t+1 := by
  induction h with
  | refl => exact ⟨last,rfl,rfl⟩
  | @next u v z t e _ ih =>
    obtain ⟨valid,amount,time⟩ := ih last
    obtain ⟨safe,more⟩ := passed e valid
    simp only [clock,e]
    obtain ⟨l,s⟩ := add (commit u) (clock v t)
    exact ⟨safe,by omega,by omega⟩

theorem initial (src : Inlet.Tape) :
    rank (.openRow src [] (ProductSweep.tape [[true]]))=1 := rfl

theorem writeCount (s : ℕ) (xs : Array ℤ) :
    tri (xs.size+1)=1+(IntegerProductTable.execute s xs).2.2 := by
  rw [IntegerProductTable.writeCount_spec]
  generalize xs.size=n
  induction n with
  | zero => simp [tri]
  | succ n ih =>
    rw [tri,Finset.sum_range_succ,ih]
    omega

def charge (xs : List ℕ) (tail : ℕ) (j : ℕ) :=
  xs[j]?.getD 0 + if j+1=xs.length then tail else 0

theorem sum_charge (xs : List ℕ) (tail : ℕ) (h : 0 < xs.length) :
    ((List.range xs.length).map (charge xs tail)).sum = xs.sum+tail := by
  induction xs with
  | nil => contradiction
  | cons i xs ih =>
    rw [List.length_cons,List.range_succ_eq_map,List.map_cons,List.map_map,List.sum_cons]
    cases xs with
    | nil => simp [charge]
    | cons j xs =>
      have rest : charge (i::j::xs) tail ∘ Nat.succ = charge (j::xs) tail := by
        funext z
        simp [charge]
      rw [rest,ih (by simp)]
      simp [charge,Nat.add_assoc]


theorem positive (u : PC) (t : ℕ) : ∀ d ∈ (clock u t).1, 0 < d := by
  induction t generalizing u with
  | zero => simp [clock]
  | succ t ih =>
    cases e : ProductPass.control u with
    | tick v =>
      have h := ih v
      generalize w : clock v t = r at h
      rcases r with ⟨ds,k⟩
      simp only [clock,e,w]
      cases ds <;> cases commit u <;> simp [prepend] at h ⊢ <;> first | exact h | exact h.2
    | _ => simp [clock,e]

theorem duration {u v : PC} {t : ℕ} (h : Walk ProductPass.control u t v) (last : ¬ dead v)
    {j : ℕ} (hj : rank u+j < rank v) :
    0 < charge (clock u t).1 (clock u t).2 j := by
  have bound := (traced h last).2.1
  have lt : j < (clock u t).1.length := by omega
  have gt := positive u t (clock u t).1[j] (List.getElem_mem lt)
  unfold charge
  rw [List.getElem?_eq_getElem lt,Option.getD_some]
  exact Nat.add_pos_left gt _

end Coconut.F3CoefficientRun.WriteClock

namespace Coconut.F3CoefficientRun.WriteClock
open ComputedMomentAccumulator (Records)
open ProductCell (Word)
open ProductPass (PC)
open ProductSweep (tape)
open ReferenceLoaderCost (elapsed tableWrites)

/-- The last observed write absorbs the common node-tape restore
and table handoff. No rate or upper bound enters this observer. -/
def charges (src : Inlet.Tape) (i : ℕ) :=
  let c := clock (.openRow src [] (tape [[true]])) (i-1)
  charge c.1 c.2

theorem measured {m : ℕ} (R : Records (m+1)) {src : Inlet.Tape} {i : ℕ} {out : List Word}
    (go : Walk ProductPass.control (.openRow src [] (tape [[true]])) i
      (.done src (tape out))) (count : out.length=m+1+1) :
    elapsed (tableWrites R.nodeBits (Array.ofFn R.nodes) (charges src (i+1)))=i+1 := by
  let c := clock (.openRow src [] (tape [[true]])) i
  obtain ⟨_,amount,time⟩ := traced go (by simp [dead])
  have len : c.1.length=updates R := by
    have exactCount := writeCount R.nodeBits (Array.ofFn R.nodes)
    rw [Array.size_ofFn] at exactCount
    change tri (size (tape out)) = 1+c.1.length at amount
    rw [size_tape,count,exactCount] at amount
    exact (Nat.add_left_cancel amount).symm
  have pos : 0<c.1.length := by
    rw [len,updates,IntegerProductTable.writeCount_spec,Array.size_ofFn,Finset.sum_range_succ]
    omega
  rw [elapsed_eq,work,← len]
  exact (sum_charge c.1 c.2 pos).trans time
end Coconut.F3CoefficientRun.WriteClock

namespace Coconut.F3CoefficientRun.ProductPass
open ProductCell (Word)
open ProductSweep (tape Width Mirrors)
open D3MomentRecordTape (terminal)
open D3MomentRecordTape.Configured (Bank Inputs)
open GeneratedLoaderMomentRecords (records)
open IntegerProductTable (execute)
open ReferenceLoaderCost (elapsed tableWrites)

variable {p m : ℕ} {eps K : ℚ} {B : Type}
    (load : Inlet.Port → Cells → B) (next : B → Request B)
theorem scheduled (L : BosRead.Layout p) (heps : 0 < eps)
    (hK : BosBounds.GainBudget eps K) {a : Bank} (input : Inputs a p (m+1)) :
    let n := m+1
    let R := records p eps K m
    let port := (RecordRun.pins p eps K).output (terminal p eps K n a.c0)
    ∃ i out, Walk (fetch load next) (boot port) i (.use (load port (tape out))) ∧
      Mirrors out (execute R.nodeBits (Array.ofFn R.nodes)).2.1 ∧ out.length=n+1 ∧
      Width (span (R.nodeBits+1) n) out ∧ i ≤ ticks R.nodeBits n + 1 ∧
      elapsed (tableWrites R.nodeBits (Array.ofFn R.nodes) (WriteClock.charges port.nodes i))=i := by
  intro n R port
  obtain ⟨shape,lengths,values⟩ := from_records L heps hK input
  obtain ⟨i,out,go,valid,count,wide,cap⟩ :=
    execute_all R.nodeBits (words p eps K n) lengths (Array.ofFn R.nodes) values
  rw [Array.size_ofFn] at count wide cap
  have run := lift load next port.scale port.weights go
  have src : port.nodes = source (words p eps K n) := congrArg Inlet.Port.nodes shape
  rw [← src] at run
  have measured := WriteClock.measured R go count
  rw [← src] at measured
  refine ⟨i+1,out,?_,valid,count,wide,Nat.succ_le_succ cap,measured⟩
  exact Inlet.join run (show Walk (fetch load next) _ 1 _ from .next rfl .refl)

end Coconut.F3CoefficientRun.ProductPass

namespace Coconut.F3CoefficientRun.Resident

/-! Fix only p and the two approximation parameters in the transition.
The setup, length and round move with the data. At the table-to-row
transition the length and precision frames become the row registers.
The saved input and all other setup slots lie outside the writable row registers. The inductive
types below describe configurations, not a finite alphabet of labels. -/
open Inlet (Tape)
open D3MomentRecordTape.Configured (Bank Inputs)
open D3MomentRecordTape.Configured.Routed.Digital.Executed (stopped advance view openPins)
open D3MomentRecordTape.Configured hiding Tape
open ProductCell (Word)
open ProductSweep (tape Mirrors Width)
open GeneratedLoaderMomentRecords (records)
open ConstantParserPrefixCost (binary)
open DecodePrecisionSchedule (coefficientBits)
open F4ReciprocalBitStream (frame valueLE)
open F1ReturnToNextRequest (magnitudeBits coefficientInteger)
open ComputedMomentAccumulator (computedCoeff)
open IntegerProductTable (execute)

-- Keep the evaluator payload abstract while Lean generates the recursor,
-- then specialize it to precisely the pins of the installed D.3 circuits.
inductive StageCore (Pins : Type) where
  | entry (b : Bank) (q : Tape)
  | evaluation (q : Tape) (u : Pins)
  | table (c : FactorLoop.Constants) (acc scale weights : Tape) (pc : ProductPass.PC)
  | rows (pc : Supply.PC)
  | fault

abbrev Stage (p : ℕ) (eps K : ℚ) := StageCore (Routed.Digital.Executed.Pins p eps K)

def place {p : ℕ} {eps K : ℚ} (c : FactorLoop.Constants) (acc : Tape) : ProductPass.State Supply.PC → Stage p eps K
  | .compute s w u => .table c acc s w u
  | .use pc => .rows pc

def layout (q : Tape) (a : Bank) : FactorLoop.Constants :=
  ⟨a.c0,a.setup 11,q⟩

def fetch (p : ℕ) (eps K : ℚ) : Stage p eps K → Request (Stage p eps K)
  | .entry a q => .tick (.evaluation q (openPins p eps K a.setup a.c0))
  | .evaluation q u =>
    if stopped u then
      .tick (place (layout q u.1) (u.1.setup 12)
        (ProductPass.boot ((RecordRun.pins p eps K).output (view u))))
    else .tick (.evaluation q (@advance p eps K u))
  | .table c acc s w pc =>
    match ProductPass.control pc with
    | .tick v => .tick (.table c acc s w v)
    | .close (.done src tab) => .tick (.rows (Supply.load c acc ⟨s,src,w⟩ tab))
    | _ => .tick (.table c acc s w .fault)
  | .rows pc =>
    match Supply.fetch pc with
    | .tick v => .tick (.rows v)
    | .pair v f => .pair (.rows v) f
    | .close v => .close (.rows v)
  | .fault => .tick .fault

variable {p d m : ℕ} {eps K : ℚ} {l : SharedLength.Bank d}
  {g : Fin 16 ↪ Fin d} {v : Vec d} {z : Word} {setup : Fin 16 → Tape}

theorem eval_walk (q : Tape) (u : Routed.Digital.Executed.Pins p eps K) (k : ℕ)
    (h : ∀ i < k, stopped ((@advance p eps K)^[i] u) = false) :
    Walk (fetch p eps K) (.evaluation q u) k (.evaluation q ((@advance p eps K)^[k] u)) := by
  induction k generalizing u with
  | zero => exact .refl
  | succ k ih =>
    have no : stopped u = false := h 0 (by omega)
    rw [Function.iterate_succ_apply]
    exact .next (by simp [fetch,no]) (ih (@advance p eps K u) (fun i hi => by
      simpa only [Function.iterate_succ_apply] using h (i+1) (by omega)))

theorem table_walk (c : FactorLoop.Constants) (a : Tape)
    {i : ℕ} {u v : ProductPass.State Supply.PC}
    (h : Walk (ProductPass.fetch (Supply.load c a) Supply.fetch) u i v) :
    Walk (fetch p eps K) (place c a u) i (place c a v) := by
  induction h with
  | refl => exact .refl
  | @next x y _ _ e _ ih =>
    refine .next ?_ ih
    cases x with
    | use b =>
      cases k : Supply.fetch b <;> simp [ProductPass.fetch,k] at e
      subst y
      simp [place,fetch,k]
    | compute s w pc =>
      cases k : ProductPass.control pc with
      | tick t =>
        simp [ProductPass.fetch,k] at e
        subst y
        simp [place,fetch,k]
      | pair t f =>
        simp [ProductPass.fetch,k] at e
        subst y
        simp [place,fetch,k]
      | close t =>
        cases t <;> simp [ProductPass.fetch,k] at e <;> subst y <;> simp [place,fetch,k]

theorem rows_walk {u v : Supply.PC} {i : ℕ} (h : Walk Supply.fetch u i v) :
    Walk (fetch p eps K) (.rows u) i (.rows v) := by
  induction h with
  | refl => exact .refl
  | next e _ ih => exact .next (by simp [fetch,e]) ih

def active (I : ℕ → Supply.PC → Prop) (j : ℕ) (u : Stage p eps K) :=
  ∃ v, u=.rows v ∧ I j v

theorem rows_source {r w prep : ℕ} {R : ComputedMomentAccumulator.Records (m+1)}
    {I : ℕ → Supply.PC → Prop} {v : Supply.PC}
    (h : FactorSource R r w prep Supply.fetch I (fun t => t=v)) :
    FactorSource R r w prep (fetch p eps K) (active I) (fun t => t=.rows v) := by
  constructor
  · rintro j _ ⟨u,rfl,hu⟩
    obtain ⟨i,z,t,f,go,lim,send,ok,step⟩ := h.pair j u hu
    exact ⟨i,_,.rows t,f,rows_walk go,lim,by simp [fetch,send],ok,t,rfl,step⟩
  · rintro _ ⟨u,rfl,hu⟩
    obtain ⟨i,z,t,go,lim,send,stop⟩ := h.close u hu
    subst t
    exact ⟨i,_,.rows v,rows_walk go,lim,by simp [fetch,send],rfl⟩

open Supply (width prep startRows final spelling supply initial accFrame Precision)
open ParameterEvaluationPrecision (weightBits)
open D3MomentRecordTape (terminal)

theorem release (L : BosRead.Layout p) (heps : 0 < eps)
    (hK : BosBounds.GainBudget eps K) (r : Fin (m+1)) (q : Tape)
    (hq : Stack.encode q = Stack.encode (ReadDepth.tally r))
    {a : Bank} (input : Inputs a p (m+1)) (cells : List Word)
    (count : cells.length=m+1+1)
    (wide : Width (ProductPass.span ((records p eps K m).nodeBits+1) (m+1)) cells)
    (corr : Mirrors cells (execute (records p eps K m).nodeBits
      (Array.ofFn (records p eps K m).nodes)).2.1) :
    let n := m+1
    let R := records p eps K m
    let w := width p n (R.nodeBits+1) r
    let k := prep p n (R.nodeBits+1) r
    let port := (RecordRun.pins p eps K).output (terminal p eps K n a.c0)
    let f := fetch p eps K
    let z := coefficientInteger R r.val
    ∃ t s raw,
      Delivered f (.rows (startRows n p q port (tape cells))) (.rows (final p n q))
        (List.replicate (slots p n) false) t (padTicks (slots p n) raw.length) s raw
        (magnitudeBits (slots p n) z.natAbs) ∧
      s = decide (z<0) ∧ readWord (ellOf n) s raw = computedCoeff R r ∧
      t ≤ allowance (dividerSpan w) n (bridgeCap w+k) ∧ raw.length ≤ dividerSpan w+n+1 := by
  intro n R w k port f z
  let S := spelling L heps hK m
  have y (j : Fin n) : R.weightBits j ≤ weightBits p n+2 := by
    rw [← S.ylen]
    simp [S,spelling,D3MomentRecordTape.ys,D3MomentRecordTape.digits_length,n]
  have src := FactorLoop.source S q cells r _ y hq count wide corr
  have hosted := supply (p:=p) src
  have control := rows_source (p:=p) (eps:=eps) (K:=K) hosted
  have hp : 0 < p := by have := L.room; omega
  have B := SourcedReferenceLoader.recordBounds L heps hK
    (GeneratedLoaderMomentRecords.generatedEvaluationBounds (n:=m) L heps hK)
  have linkRun := linked control (records_valid hp B).2
  have zero := initial L heps hK input q cells
  obtain ⟨t,endState,s,raw,go,hr,hc,hy,ht,he,_⟩ := coefficient_ready L heps hK r linkRun
    (a:=.pull (.rows (startRows n p q port (tape cells)))) ⟨_,rfl,_,rfl,zero⟩
  have eq : endState = .pull (.rows (final p n q)) := by
    cases endState with
    | pull a => exact congrArg Link.pull hr
    | _ => contradiction
  subst endState
  have pad := to_horner R r p s raw (List.replicate (slots p n) false) hc he
    (by rw [List.length_replicate]; rfl)
  simp only [List.length_replicate,precision_eq] at pad
  exact ⟨t,s,raw,⟨go,pad.2⟩,pad.1,he,ht,hy⟩

def rate (p : ℕ) (eps K : ℚ) (n : ℕ) :=
  1 + Routed.Digital.Executed.perRate p eps K * (n+2)^4 * Nat.clog 2 (n+2)

/-- The very schedule which drives the controller. Each element
includes its D.3 endpoint execution. The stopped configuration
is still live on entry to productInit. -/
def Segment (p : ℕ) (eps K : ℚ) (n : ℕ) (a : Bank) (q : Tape) (ts : List ℕ) : Prop :=
  let u := openPins p eps K a.setup a.c0
  let last := advance^[ts.sum] u
  let port := (RecordRun.pins p eps K).output (terminal p eps K n a.c0)
  ts.length=n ∧
    (∀ j ∈ ts, j ≤ Routed.Digital.Executed.perRate p eps K * (n+2)^4 * Nat.clog 2 (n+2)) ∧
    First advance stopped u ts.sum (a,.go (.halt (D3MomentRecordTape.suffixOut p eps K n 0))) ∧
    view last = terminal p eps K n a.c0 ∧
    Walk (fetch p eps K) (.entry a q) (1+ts.sum) (.evaluation q last) ∧
    fetch p eps K (.evaluation q last) =
      .tick (place (layout q a) (a.setup 12) (ProductPass.boot port)) ∧
    1+ts.sum ≤ visits p n * rate p eps K n

theorem evaluate (L : BosRead.Layout p) (heps : 0 < eps) (hK : BosBounds.GainBudget eps K)
    {a : Bank} (input : Inputs a p (m+1)) (q : Tape) :
    ∃ ts, Segment p eps K (m+1) a q ts := by
  obtain ⟨ts,len,per,first,img,_⟩ := Routed.Digital.Executed.run_spec L heps hK input
  refine ⟨ts,?_⟩
  unfold Segment
  intro u last port
  have still : last.1=a := congrArg Prod.fst first.1
  have stop : stopped last=true := (congrArg Routed.Digital.Executed.stopped first.1).trans first.2.1
  have seen : view last = terminal p eps K (m+1) a.c0 := img
  have go : Walk (fetch p eps K) (.entry a q) (1+ts.sum) (.evaluation q last) := by
    rw [Nat.add_comm]
    exact .next rfl (eval_walk q _ _ first.2.2)
  refine ⟨len,per,first,seen,go,?_,?_⟩
  · simp only [fetch,stop,↓reduceIte,still,seen,port]
  · have cnt : ts.length ≤ visits p (m+1) := by
      rw [len]
      exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    have pos : 0 < visits p (m+1) := (show 0<ts.length by rw [len]; omega).trans_le cnt
    obtain ⟨le,time,ok⟩ := Inlet.widened (rate:=rate p eps K (m+1)) 1 ts pos cnt per le_rfl
    rw [← time] at go ⊢
    exact evaluations_time (Inlet.partition _ go ok) le


section Return
variable {α : Type}

def returnedBit : Control α → Bool
  | .finish _ (.ready _ _) => true
  | _ => false

theorem held (f : α → Signal α) {u : Control α} (h : returnedBit u=true) :
    step f u = u := by
  cases u with
  | finish a x => cases x <;> first | rfl | contradiction
  | _ => contradiction

theorem fresh (f : α → Signal α) {u : Control α} {k : ℕ}
    (h : returnedBit ((step f)^[k] u)=false) :
    ∀ i ≤ k, returnedBit ((step f)^[i] u)=false := by
  intro i hi
  cases e : returnedBit ((step f)^[i] u) with
  | false => rfl
  | true =>
    have fixed := held f e
    rw [← Nat.sub_add_cancel hi,Function.iterate_add_apply,Function.iterate_fixed fixed,e] at h
    contradiction

/-- Remove any trailing stationary steps, keeping the very same
endpoint and the first-visit time of its preceding computation. -/
theorem first_hit {f : α → Signal α} {u : Control α} {t : ℕ} {a : α} {s : Bool}
    {x : Word} (h : (step f)^[t] u = .finish a (.ready s x)) :
    ∃ j ≤ t, (step f)^[j] u = .finish a (.ready s x) ∧
      ∀ i < j, returnedBit ((step f)^[i] u)=false := by
  induction t with
  | zero => exact ⟨0,le_rfl,h,by simp⟩
  | succ t ih =>
    cases e : returnedBit ((step f)^[t] u) with
    | false => exact ⟨t+1,le_rfl,h,fun i hi => fresh f e i (Nat.le_of_lt_succ hi)⟩
    | true =>
      rw [Function.iterate_succ_apply',held f e] at h
      obtain ⟨j,le,q,r⟩ := ih h
      exact ⟨j,Nat.le_succ_of_le le,q,r⟩

theorem prefix_first {f : α → Signal α} {u v : Control α} {k t : ℕ}
    (start : (step f)^[k] u=v) (live : returnedBit v=false)
    (pre : ∀ i < t, returnedBit ((step f)^[i] v)=false) :
    ∀ j < t+k, returnedBit ((step f)^[j] u)=false := by
  intro j hj
  by_cases e : j ≤ k
  · exact fresh f (u:=u) (k:=k) (by rw [start,live]) j e
  rw [← Nat.sub_add_cancel (show k≤j by omega),Function.iterate_add_apply,start]
  exact pre _ (by omega)

end Return

/-- A coefficient call starting from the shared length and the
current round register. The endpoint includes the original
length, both precision tapes and the identical round word. -/
def Result (p : ℕ) (eps K : ℚ) (m : ℕ) (r : Fin (m+1)) (b : Bank) (q : Tape) : Prop :=
    let n := m+1
    let R := records p eps K m
    let f := R.nodeBits+1
    let w := width p n f r
    let k := prep p n f r
    let a := coefficientInteger R r.val
    ∃ (ts : List ℕ) (i t : ℕ) (s : Bool) (raw : Word),
      Segment p eps K n b q ts ∧
      (∀ j < t+(i+(2+ts.sum)), returnedBit ((step (link (fetch p eps K)))^[j]
        (.call (.pull (.entry b q)) false [] []))=false) ∧
      (let port := (RecordRun.pins p eps K).output (terminal p eps K n b.c0)
       ∃ cells : List Word,
        Walk (fetch p eps K)
          (place (layout q b) (b.setup 12) (ProductPass.boot port)) i
          (.rows (startRows n p q port (tape cells))) ∧
        Mirrors cells (execute R.nodeBits (Array.ofFn R.nodes)).2.1 ∧
        cells.length=n+1 ∧ Width (ProductPass.span f n) cells ∧
        Delivered (fetch p eps K) (.rows (startRows n p q port (tape cells)))
          (.rows (final p n q)) (List.replicate (slots p n) false) t
          (padTicks (slots p n) raw.length) s raw (magnitudeBits (slots p n) a.natAbs)) ∧
      Delivered (fetch p eps K) (.entry b q) (.rows (final p n q))
        (List.replicate (slots p n) false) (t+(i+(2+ts.sum))) (padTicks (slots p n) raw.length)
        s raw (magnitudeBits (slots p n) a.natAbs) ∧
      s = decide (a<0) ∧ readWord (ellOf n) s raw = computedCoeff R r ∧
      i ≤ ProductPass.ticks R.nodeBits n+1 ∧
      ReferenceLoaderCost.elapsed (ReferenceLoaderCost.tableWrites R.nodeBits
        (Array.ofFn R.nodes) (WriteClock.charges
          ((RecordRun.pins p eps K).output (terminal p eps K n b.c0)).nodes i))=i ∧
      t ≤ allowance (dividerSpan w) n (bridgeCap w+k) ∧ raw.length ≤ dividerSpan w+n+1 ∧
      ∀ unit, 512*(Supply.envelope p n f+1)^2 ≤ unit →
        i+(t+padTicks (slots p n) raw.length) ≤
          (MomentCoefficientMacroCost.runCounted R.nodeBits (ellOf n) r.val
            R.nodes R.weightNumerators R.weightBits).2.macros*unit

/-- Subsequent rounds read the saved bank without running the
normalizer. The equation for Q is on the actual input lane. -/
theorem on_bank (L : BosRead.Layout p) (heps : 0 < eps)
    (hK : BosBounds.GainBudget eps K) {b : Bank} (input : Inputs b p (m+1))
    (c : b.setup 11 = frame (binary (coefficientBits (m+1))))
    (ac : b.setup 12 = accFrame p (m+1))
    (r : Fin (m+1)) (q : Tape) (hq : Stack.encode q = Stack.encode (ReadDepth.tally r)) :
    Result p eps K m r b q := by
  unfold Result
  intro n R f w k a
  obtain ⟨ts,seg⟩ := evaluate L heps hK input q
  have go := seg.2.2.2.2.1
  have boot := seg.2.2.2.2.2.1
  have prefixRun := Inlet.join go (Walk.next boot Walk.refl)
  rw [show 1+ts.sum+1=2+ts.sum by omega] at prefixRun
  have cq : layout q b = FactorLoop.constants n q := by
    unfold layout
    rw [input.1,c]
    rfl
  rw [cq,ac] at prefixRun
  obtain ⟨i,cells,goTab,corr,count,wide,cap,ledger⟩ :=
    ProductPass.scheduled (startRows n p q) Supply.fetch L heps hK input
  have written := table_walk (p:=p) (eps:=eps) (K:=K)
    (FactorLoop.constants n q) (accFrame p n) goTab
  obtain ⟨t,s,raw,⟨go,pad⟩,sign,value,lim,len⟩ :=
    release L heps hK r q hq input cells count wide corr
  obtain ⟨j,lt,hit,pre⟩ := first_hit go
  have before : (step (link (fetch p eps K)))^[i+(2+ts.sum)]
        (.call (.pull (.entry b q)) false [] []) =
        .call (.pull (.rows (startRows n p q
          ((RecordRun.pins p eps K).output (terminal p eps K n b.c0)) (tape cells)))) false [] [] := by
    rw [Nat.add_comm]
    exact walk_run (Inlet.join prefixRun written)
  refine ⟨ts,i,j,s,raw,seg,prefix_first before rfl pre,⟨cells,?_,corr,count,wide,hit,pad⟩,
    ⟨?_,pad⟩,sign,value,cap,ledger,lt.trans lim,len,
    fun _ rate => Supply.native_le R r rate cap (lt.trans lim) len⟩
  · rw [cq,ac]
    exact written
  rw [Function.iterate_add_apply,before]
  exact hit

/-- The same saved cells can be read on every later entry. The
caller provides the round word and the readouts after RESET. -/
theorem returned (L : BosRead.Layout p) (heps : 0 < eps)
    (hK : BosBounds.GainBudget eps K) {b : Bank} (h : SetupRun.InFrame l g v p (m+1) b.setup)
    (widths : Precision g v p (m+1) b.setup)
    (shared : v (l 2)=Stack.encode b.c0)
    (canon : v (l 2)=Stack.encode (frame (m+1).bits.reverse))
    (r : Fin (m+1)) (q : Tape) (Q : Fin d) (lane : v Q = Stack.encode q)
    (round : v Q = Stack.encode (ReadDepth.tally r.val)) :
    Result p eps K m r b q := by
  have x : b.c0 = frame (m+1).bits.reverse := Stack.encode_injective (shared.symm.trans canon)
  have input : Inputs b p (m+1) :=
    ⟨x,Stack.encode_injective ((h.stored 13 (by decide)).symm.trans h.node),
      Stack.encode_injective ((h.stored 14 (by decide)).symm.trans h.weight),
      Stack.encode_injective ((h.stored 15 (by decide)).symm.trans h.grid)⟩
  exact on_bank L heps hK input
    (Stack.encode_injective ((widths.stored 11 (.inl rfl)).symm.trans widths.coefficient))
    (Stack.encode_injective ((widths.stored 12 (.inr rfl)).symm.trans widths.accumulator))
    r q (lane.symm.trans round)


/-- One fixed transition for every positive length and round. Only
the initial tapes vary. The table and row times are actual durations
of walks following the separately identified D.3 mixed interval. -/
theorem delivered (L : BosRead.Layout p) (heps : 0 < eps)
    (hK : BosBounds.GainBudget eps K) (h : SetupRun.InFrame l g v p (m+1) setup)
    (widths : Precision g v p (m+1) setup)
    (entry : SharedLength.Entry l v z) (box : ScaleBounds.Bounded 1 v)
    (hz : valueLE z.reverse=m+1) (r : Fin (m+1)) (q : Tape) (Q : Fin d)
    (sep : Q ≠ l 2 ∧ Q ≠ l 3) (lane : v Q = Stack.encode q)
    (round : v Q = Stack.encode (ReadDepth.tally r.val)) :
    let n := m+1
    let bank := (SharedLength.pass l)^[SharedLength.ticks z] v
    SharedLength.Valid l v (SharedLength.ticks z) ∧ ScaleBounds.Bounded 1 bank ∧
    bank (l 3)=1 ∧ bank Q=Stack.encode q ∧
    ∃ b : Bank, b.setup=setup ∧ bank (l 2)=Stack.encode b.c0 ∧ Inputs b p n ∧
      Result p eps K m r b q := by
  intro n bank
  obtain ⟨valid,bound,done,_,b,eq,actual,_,input⟩ := SetupRun.lanes h entry box hz
  have keep := (SharedLength.keep l v (SharedLength.ticks z) Q sep.1 sep.2).trans lane
  have c : setup 11 = frame (binary (coefficientBits n)) :=
    Stack.encode_injective ((widths.stored 11 (.inl rfl)).symm.trans widths.coefficient)
  have ac : setup 12 = accFrame p n :=
    Stack.encode_injective ((widths.stored 12 (.inr rfl)).symm.trans widths.accumulator)
  exact ⟨valid,bound,done,keep,b,eq,actual,input,
    on_bank L heps hK input (by rw [eq]; exact c) (by rw [eq]; exact ac)
      r q (lane.symm.trans round)⟩

/-- A common constant for native instructions and the digit interpreter.
The row times now include both endpoint computations. -/
theorem rates {n A L rate : ℕ} (hL : 0 < L)
    (hr : max (512*(6*(A+17))^2) (1+Routed.Digital.Executed.perRate p eps K) ≤ rate)
    (ha : DecodePrecisionSchedule.accumulatorBits p n ≤ A*((n+2)*L))
    (hc : coefficientBits n ≤ A*((n+2)*L))
    (hx : ParameterEvaluationPrecision.nodeBits p n ≤ A*((n+2)*L))
    (hy : weightBits p n ≤ A*((n+2)*L)) (he : Nat.clog 2 (n+2) = L) :
    let scan := rate*(n+2)^4*L
    512*(Supply.envelope p n (D3MomentRecordTape.scaleBits p n+1)+1)^2 ≤ scan*L ∧
      Resident.rate p eps K n ≤ scan := by
  obtain ⟨c,e⟩ := max_le_iff.mp hr
  refine ⟨Supply.rate_ok hL c ha hc hx hy,?_⟩
  unfold Resident.rate
  rw [he]
  calc
    _ ≤ 1*((n+2)^4*L) + Routed.Digital.Executed.perRate p eps K*(n+2)^4*L :=
      Nat.add_le_add_right (Nat.le_mul_of_pos_right 1 (by positivity)) _
    _ = (1+Routed.Digital.Executed.perRate p eps K)*(n+2)^4*L := by ring
    _ ≤ _ := by gcongr

/-- One physical initialization pass followed by the measured table,
row and padding intervals. A bound per local step pays for the latter
intervals. The common rate reserves one extra unit for initialization. -/
theorem with_init {A m macros localUnit unit table tail : ℕ}
    (live : 0 < m) (localTime : m ≤ macros*localUnit)
    (actual : table+tail ≤ A*m) (rate : (A+1)*localUnit ≤ unit) :
    1+table+tail ≤ macros*unit := by
  calc
    _ ≤ 1+A*m := by omega
    _ ≤ (A+1)*m := by rw [Nat.succ_mul A m]; omega
    _ ≤ (A+1)*(macros*localUnit) := Nat.mul_le_mul_left _ localTime
    _ = macros*((A+1)*localUnit) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ rate

theorem split_price (i t u width raw : ℕ) :
    (t+(i+(2+u)))+padTicks width raw =
      (1+u)+1+i+(t+padTicks width raw) ∧
    0 < i+(t+padTicks width raw) := by
  unfold padTicks
  omega

theorem leading_one {c : Bool} {z : Word} (h : c=true) :
    SharedLength.ticks (c::z) = 2 := by
  subst c
  rfl

end Coconut.F3CoefficientRun.Resident

namespace Coconut.F3CoefficientRun.Install

/-! Exact live projection after Install and before RESET. The two
nonconstant lanes are the coefficient magnitude and sign. A caller
can reconstruct all other lanes locally from its phase and unit. -/
open F4EncodedPopGate (encode)
variable {p : ℕ} {l : Bank p} {v : Vec p} {word : List Bool} {s : Bool}

theorem post_lanes (h : Output l v word s) :
    v (l 0) = 1 ∧ v (l 13) = 1 ∧ v (l 4) = encode word ∧
    v (l 12) = (if s then 1 else 0) ∧
    ∀ j : Fin 14, j ≠ 0 → j ≠ 4 → j ≠ 12 → j ≠ 13 → v (l j)=0 := by
  obtain ⟨a,c,b⟩ := h
  have sg : v (l 11)=0 := c _ ⟨11,by decide,by decide,rfl⟩
  have e := a.sign
  rw [sg,add_zero] at e
  refine ⟨a.unit,b,a.dst,e,?_⟩
  intro j h0 h4 h12 h13
  by_cases lo : 5 ≤ j.val
  · exact c _ ⟨j,lo,by omega,rfl⟩
  have one : j=1 ∨ j=2 ∨ j=3 := by omega
  rcases one with rfl | rfl | rfl
  · exact a.width
  · exact a.source
  · exact a.tmp

theorem same_after_reset {y : Vec p} (h : Output l v word s)
    (unit : y (l 0)=1) (done : y (l 13)=1)
    (magnitude : y (l 4)=v (l 4)) (negative : y (l 12)=v (l 12))
    (clear : ∀ j : Fin 14, j ≠ 0 → j ≠ 4 → j ≠ 12 → j ≠ 13 → y (l j)=0) :
    ∀ j, y (l j)=v (l j) := by
  obtain ⟨u,d,_,_,zero⟩ := post_lanes h
  intro j
  by_cases a : j=0
  · subst j; exact unit.trans u.symm
  by_cases b : j=4
  · subst j; exact magnitude
  by_cases c : j=12
  · subst j; exact negative
  by_cases e : j=13
  · subst j; exact done.trans d.symm
  exact (clear j a b c e).trans (zero j a b c e).symm

end Coconut.F3CoefficientRun.Install


namespace Coconut.F3CoefficientRun.Recode

/-! Physical conversion of the actual sign-extended low-bit stack.
The same lanes are subsequently used in Restore. The sixth lane
holds the carry. The fifth signals the last push, after which it
is overwritten by the first source tag in Restore. -/
open FiniteCircuit hiding encode
open F4EncodedPopGate (encode)
open Install (Bank live high)
open Restore (sign)
open NoPECoefficientMultiplyCarry (digit carry)
noncomputable section

variable {p : ℕ} (l : Bank p)

def complement : Groups.Group p 6 where
  A i := if i = l 5 then 0 else basis i
  C := ![basis (l 8) - basis (l 11),basis (l 7) + basis (l 11) - basis (l 0),0,0,0,0]
  D i := if i = l 5 then basis 0 + basis 1 else 0

def write : Groups.Group p 6 where
  A i := if i = l 2 then (10:ℚ) • basis (l 2) - (basis (l 7)+basis (l 8)) - basis (l 8)
    else if i = l 3 then (1/10:ℚ) • (basis (l 3)+basis (l 0)+(basis (l 5)+basis (l 6)))
    else if i = l 5 then basis (l 0) - (basis (l 7)+basis (l 8))
    else if i = l 6 ∨ i = l 7 ∨ i = l 8 then 0 else basis i
  C := ![basis (l 5) + basis (l 6) - basis (l 0),0,0,0,0,0]
  D i := if i = l 3 then (-1/5 : ℚ) • basis 0
    else if i = l 6 then basis 0 else 0

def groups := [F4PopTagGroup.gate (Install.raw l),complement l,write l]
def pass := Groups.run (groups l)
def mid (v : Vec p) := Groups.eval (complement l) (Groups.eval (F4PopTagGroup.gate (Install.raw l)) v)

def outside (i : Fin p) :=
  i ≠ l 2 ∧ i ≠ l 3 ∧ i ≠ l 5 ∧ i ≠ l 6 ∧ i ≠ l 7 ∧ i ≠ l 8

structure Core (l : Bank p) (v : Vec p) (x t : List Bool) (s c : Bool) : Prop where
  core : Restore.Core l v t x s
  carry : v (l 6) = sign c

variable {l} {v : Vec p} {x t : List Bool} {s c : Bool}

theorem keep (h : Core l v x t s c) (i : Fin p) (out : outside l i) :
    pass l v i = v i := by
  obtain ⟨h2,h3,h5,h6,h7,h8⟩ := out
  have a := F4PopTagGroup.preserves (Install.raw l) v h.core.unit i h7 h8
  have b (u : Vec p) : Groups.eval (complement l) u i = u i := by
    change dot ((complement l).A i) u + dot ((complement l).D i) _ = _
    simp [complement,h5]
  have d (u : Vec p) : Groups.eval (write l) u i = u i := by
    change dot ((write l).A i) u + dot ((write l).D i) _ = _
    simp [write,h2,h3,h5,h6,h7,h8]
  exact (d (mid l v)).trans ((b _).trans a)

def inv (x : List Bool) (s : Bool) :=
  relu (high x - sign s) + relu ((live x - high x)+sign s - 1)
def bitCarry (c : Bool) (b : ℝ) := relu (b+sign c-1)
def emit (t : List Bool) (c : Bool) (b : ℝ) :=
  1/10*(encode t+1+(b+sign c)) + (-1/5)*bitCarry c b

theorem mid_spec (h : Core l v x t s c) :
    let u := mid l v
    u (l 0) = 1 ∧ u (l 2) = encode x ∧ u (l 3) = encode t ∧
    u (l 5) = inv x s ∧ u (l 6) = sign c ∧
    u (l 7) + u (l 8) = live x ∧ u (l 8) = high x := by
  intro u
  let z := Groups.eval (F4PopTagGroup.gate (Install.raw l)) v
  have a (i : Fin 14) (h7 : i ≠ 7) (h8 : i ≠ 8) : z (l i) = v (l i) :=
    F4PopTagGroup.preserves (Install.raw l) v h.core.unit _ (by simpa [Install.raw]) (by simpa [Install.raw])
  have b (i : Fin 14) (h5 : i ≠ 5) : u (l i) = z (l i) := by
    change dot ((complement l).A (l i)) z + dot ((complement l).D (l i)) _ = _
    simp [complement,h5]
  have eq : u (l 5) = relu (z (l 8)-z (l 11)) + relu (z (l 7)+z (l 11)-z (l 0)) := by
    change dot ((complement l).A (l 5)) z + dot ((complement l).D (l 5))
        (fun j => relu (dot ((complement l).C j) z)) = _
    simp [complement]
  have tags := Install.tags (Install.raw l) v h.core.unit x h.core.dst
  have t1 : z (l 7) + z (l 8) = live x := tags.1
  have t2 : z (l 8) = high x := tags.2
  have t0 : z (l 7) = live x - high x := by linarith
  have localRead (i : Fin 14) (h5 : i ≠ 5) (h7 : i ≠ 7) (h8 : i ≠ 8) :
      u (l i) = v (l i) := (b i h5).trans (a i h7 h8)
  refine ⟨(localRead 0 (by decide) (by decide) (by decide)).trans h.core.unit,
    (localRead 2 (by decide) (by decide) (by decide)).trans h.core.dst,
    (localRead 3 (by decide) (by decide) (by decide)).trans h.core.src,?_,
    (localRead 6 (by decide) (by decide) (by decide)).trans h.carry,?_,?_⟩
  · unfold inv
    rw [eq,t2,t0,a 11 (by decide) (by decide),a 0 (by decide) (by decide),h.core.neg,h.core.unit]
  · rw [b 7 (by decide),b 8 (by decide)]
    exact t1
  · exact (b 8 (by decide)).trans t2

set_option maxHeartbeats 600000 in
theorem action (h : Core l v x t s c) {y : List Bool} {d : Bool}
    (hd : emit t c (inv x s) = encode y) (hc : bitCarry c (inv x s) = sign d) :
    Core l (pass l v) x.tail y s d ∧
    pass l v (l 5) = 1-live x ∧ pass l v (l 7)=0 ∧ pass l v (l 8)=0 := by
  let u := mid l v
  obtain ⟨unit,src,tmp,g,cf,active,one⟩ := mid_spec h
  have eq (i : Fin 14) : pass l v (l i) =
      dot ((write l).A (l i)) u + dot ((write l).D (l i))
        (fun j => relu (dot ((write l).C j) u)) := rfl
  refine ⟨⟨⟨(keep h _ (by simp +decide [outside])).trans h.core.unit,?_,?_,
    (keep h _ (by simp +decide [outside])).trans h.core.neg⟩,?_⟩,?_,?_,?_⟩
  all_goals simp only [eq]
  all_goals simp +decide only [write,l.injective.eq_iff,↓reduceIte,
    dot_add,dot_smul,dot_basis,dot_sub,dot_zero,add_zero,zero_add]
  all_goals have tagsum : mid l v (l 7) + high x = live x := by rw [←one]; exact active
  all_goals norm_num [u,unit,src,tmp,g,cf,tagsum,one,-smul_add]
  · unfold emit bitCarry at hd
    rw [←hd]
    ring
  · exact Install.pop x
  · exact hc

theorem push (h : Core l v (b::x) t s c) :
    Core l (pass l v) x (digit false (xor b s) c :: t) s (carry false (xor b s) c) ∧
    pass l v (l 5)=0 ∧ pass l v (l 7)=0 ∧ pass l v (l 8)=0 := by
  have d : emit t c (inv (b::x) s) = encode (digit false (xor b s) c :: t) := by
    rw [Install.push,inv,show live (b::x)=1 by simp [live]]
    cases s <;> cases b <;> cases c <;>
      norm_num [inv,emit,bitCarry,live,high,top,sign,relu,NoPECoefficientMultiplyCarry.digit,
        NoPECoefficientDivisionSweep.bit] <;> ring
  have k : bitCarry c (inv (b::x) s) = sign (carry false (xor b s) c) := by
    rw [inv,show live (b::x)=1 by simp [live]]
    cases s <;> cases b <;> cases c <;>
      norm_num [inv,bitCarry,live,high,top,sign,relu,NoPECoefficientMultiplyCarry.carry,
        NoPECoefficientDivisionSweep.bit]
  simpa [live] using action h d k

theorem last (h : Core l v [] t s c) :
    Core l (pass l v) [] (c::t) s false ∧
    pass l v (l 5)=1 ∧ pass l v (l 7)=0 ∧ pass l v (l 8)=0 := by
  have d : emit t c (inv [] s) = encode (c::t) := by
    rw [Install.push]
    cases s <;> cases c <;> norm_num [inv,emit,bitCarry,live,high,top,sign,relu] <;> ring
  have k : bitCarry c (inv [] s) = sign false := by
    cases s <;> cases c <;> norm_num [inv,bitCarry,live,high,top,sign,relu]
  simpa [live] using action h d k

theorem bounded (h : Core l v x t s c) (box : ScaleBounds.Bounded 1 v)
    {x' t' : List Bool} {d : Bool} (out : Core l (pass l v) x' t' s d)
    (flag : pass l v (l 5)=0 ∨ pass l v (l 5)=1) (h7 : pass l v (l 7)=0)
    (h8 : pass l v (l 8)=0) : ScaleBounds.Bounded 1 (pass l v) := by
  have low (b : List Bool) : |encode b| ≤ 1 := by
    obtain ⟨_,_,_,_,u,w⟩ := Install.bit_bounds b
    rwa [abs_of_nonneg u]
  intro i
  by_cases hi : outside l i
  · rw [keep h i hi]
    exact box i
  unfold outside at hi
  simp only [not_and_or,ne_eq,not_not] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl
  · rw [out.core.dst]; exact low _
  · rw [out.core.src]; exact low _
  · rcases flag with e|e <;> norm_num [e]
  · rw [out.carry,abs_of_nonneg (Restore.sign_box _).1]
    exact (Restore.sign_box _).2
  · norm_num [h7]
  · norm_num [h8]

/-- The output flag stays low until the final pass. The last pass
pushes the carry, with empty source, even for an input of length
zero. No decoding of the temporary is needed to start Restore. -/
theorem run (h : Core l v x t s c) (box : ScaleBounds.Bounded 1 v)
    {tmp : List Bool} (spec : finishStep^[x.length+1] (.convert s c x t) = .trim s tmp) :
    let k := x.length+1
    let w := (pass l)^[k] v
    (∀ i < k, ScaleBounds.Bounded 1 ((pass l)^[i] v)) ∧
    (∀ i < x.length, (pass l)^[i+1] v (l 5)=0) ∧
    ScaleBounds.Bounded 1 w ∧ w (l 5)=1 ∧ Restore.Core l w tmp [] s ∧
    ∀ j i, j ≤ k → outside l i → (pass l)^[j] v i = v i := by
  induction x generalizing v t c with
  | nil =>
    change Finish.trim s (c::t) = _ at spec
    cases spec
    obtain ⟨out,flag,a,b⟩ := last h
    refine ⟨?_,by simp,bounded h box out (Or.inr flag) a b,flag,out.core,?_⟩
    · intro i hi
      have : i=0 := by simp at hi; omega
      subst i
      exact box
    · intro j i hj e
      cases j with
      | zero => rfl
      | succ j => have : j=0 := by simp at hj; omega
                  subst j
                  exact keep h i e
  | cons d x ih =>
    rw [List.length_cons,Function.iterate_succ_apply] at spec
    obtain ⟨out,flag,a,b⟩ := push h
    obtain ⟨earlier,silent,final,done,core,stable⟩ :=
      ih out (bounded h box out (Or.inl flag) a b) spec
    simp only [List.length_cons]
    refine ⟨?_,?_,?_,?_,?_,?_⟩
    · intro i hi
      cases i with
      | zero => exact box
      | succ i => rw [Function.iterate_succ_apply]; exact earlier i (by omega)
    · intro i hi
      cases i with
      | zero => exact flag
      | succ i => rw [Function.iterate_succ_apply]; exact silent i (by omega)
    · rw [Function.iterate_succ_apply]; exact final
    · rw [Function.iterate_succ_apply]; exact done
    · rw [Function.iterate_succ_apply]; exact core
    · intro j i hj e
      cases j with
      | zero => rfl
      | succ j =>
        rw [Function.iterate_succ_apply,stable _ _ (by omega) e,keep h i e]

structure Entry (l : Bank p) (v : Vec p) (marks x : List Bool) (s : Bool) : Prop where
  input : Core l v x [] s s
  width : v (l 1) = encode marks
  out : v (l 4) = 0
  stop : v (l 10) = 0
  dest : v (l 12) = 0
  flag : v (l 13) = 0

theorem to_start {marks tmp : List Bool} (h : Entry l v marks x s)
    (box : ScaleBounds.Bounded 1 v)
    (spec : finishStep^[x.length+1] (.convert s s x []) = .trim s tmp) :
    let k := x.length+1
    let w := (pass l)^[k] v
    (∀ i < k, ScaleBounds.Bounded 1 ((pass l)^[i] v)) ∧
    (∀ i < x.length, (pass l)^[i+1] v (l 5)=0) ∧
    ScaleBounds.Bounded 1 w ∧ w (l 5)=1 ∧ Restore.Start l w marks tmp s := by
  obtain ⟨pre,quiet,bound,done,core,stable⟩ := run h.input box spec
  exact ⟨pre,quiet,bound,done,core,
    (stable _ _ le_rfl (by simp +decide [outside])).trans h.width,
    (stable _ _ le_rfl (by simp +decide [outside])).trans h.out,
    (stable _ _ le_rfl (by simp +decide [outside])).trans h.stop,
    (stable _ _ le_rfl (by simp +decide [outside])).trans h.dest,
    (stable _ _ le_rfl (by simp +decide [outside])).trans h.flag⟩

end
end Coconut.F3CoefficientRun.Recode

namespace Coconut.F3CoefficientRun.Rescale

/-! Pop the paired marks written by the row accumulator. Lane 3 is
empty on the first inactive probe, so it is available as the
destination of the following Recode stage. -/
open FiniteCircuit hiding encode
open F4EncodedPopGate (encode)
open Install (Bank live high)
open Restore (sign)
noncomputable section

variable {p : ℕ} (l : Bank p)

def valuePop := (10:ℚ) • basis (l 2) - (basis (l 7)+basis (l 8)) - basis (l 8)
def write : Groups.Group p 6 where
  A i := if i = l 3 then (10:ℚ) • basis (l 3) - Restore.active l - basis (l 6)
    else if i = l 7 then basis (l 0)-Restore.active l
    else if i = l 2 ∨ i = l 5 ∨ i = l 6 ∨ i = l 8 then 0 else basis i
  C := ![valuePop l + Restore.active l - basis (l 0),basis (l 2)-Restore.active l,
    basis (l 11)-Restore.active l,0,0,0]
  D i := if i = l 2 then basis 0 + basis 1 else if i = l 6 then basis 2 else 0

def groups := [F4PopTagGroup.gate (Restore.src l),F4PopTagGroup.gate (Restore.dst l),write l]
def pass := Groups.run (groups l)

variable {l} {v : Vec p} {x k : List Bool} {s : Bool}

theorem keep (h : Restore.Core l v k x s) (i : Fin p) (out : Recode.outside l i) :
    pass l v i = v i := by
  obtain ⟨h2,h3,h5,h6,h7,h8⟩ := out
  let u := Groups.eval (F4PopTagGroup.gate (Restore.src l)) v
  have a := F4PopTagGroup.preserves (Restore.src l) v h.unit i h5 h6
  have hu : u (l 0)=1 := (F4PopTagGroup.preserves (Restore.src l) v h.unit _
    (by simp [Restore.src]) (by simp [Restore.src])).trans h.unit
  have b := F4PopTagGroup.preserves (Restore.dst l) u hu i h7 h8
  have c (y : Vec p) : Groups.eval (write l) y i = y i := by
    change dot ((write l).A i) y + dot ((write l).D i) _ = _
    simp [write,h2,h3,h5,h6,h7,h8]
  exact (c (Restore.tags l v)).trans (b.trans a)

def next (k x : List Bool) := if k=[] then x else x.tail

theorem select (k x : List Bool) :
    relu (encode x.tail + live k - 1) + relu (encode x-live k) = encode (next k x) := by
  obtain ⟨_,_,_,_,a,b⟩ := Install.bit_bounds x
  obtain ⟨_,_,_,_,c,d⟩ := Install.bit_bounds x.tail
  cases k with
  | nil =>
    have u : live []=0 := by simp [live]
    simp only [u,next,↓reduceIte,add_zero,sub_zero,
      relu_of_nonpos (sub_nonpos.mpr d),relu_of_nonneg a,zero_add]
  | cons g k =>
    have u : live (g::k)=1 := by simp [live]
    rw [u,add_sub_cancel_right,relu_of_nonneg c,relu_of_nonpos (sub_nonpos.mpr b),add_zero]
    simp [next]

set_option maxHeartbeats 700000 in
theorem action (h : Restore.Core l v k x s) :
    Restore.Core l (pass l v) k.tail (next k x) s ∧
    pass l v (l 6)=relu (sign s-live k) ∧ pass l v (l 7)=1-live k ∧
      pass l v (l 5)=0 ∧ pass l v (l 8)=0 := by
  let u := Restore.tags l v
  have a := Restore.tag h
  have one : u (l 8) = high x := by
    let z := Groups.eval (F4PopTagGroup.gate (Restore.src l)) v
    have aux (i : Fin 14) (hi : i ≠ 5) (hj : i ≠ 6) : z (l i) = v (l i) :=
      F4PopTagGroup.preserves (Restore.src l) v h.unit _ (by simpa [Restore.src]) (by simpa [Restore.src])
    exact (Install.tags (Restore.dst l) z ((aux 0 (by decide) (by decide)).trans h.unit) x
      ((aux 2 (by decide) (by decide)).trans h.dst)).2
  have eq (i : Fin 14) : pass l v (l i) =
      dot ((write l).A (l i)) u + dot ((write l).D (l i))
        (fun j => relu (dot ((write l).C j) u)) := rfl
  change Restore.tags l v (l 8) = high x at one
  have ka := a.a
  have xc := a.c
  rw [a.b] at ka
  rw [one] at xc
  refine ⟨⟨(keep h _ (by simp +decide [Recode.outside])).trans h.unit,?_,?_,
    (keep h _ (by simp +decide [Recode.outside])).trans h.neg⟩,?_,?_,?_,?_⟩
  all_goals simp only [eq]
  all_goals simp +decide only [write,Restore.active,valuePop,l.injective.eq_iff,
    show (2 : Fin 6) = Fin.succ 1 from rfl,Matrix.cons_val_one,Matrix.cons_val_succ,↓reduceIte,
    dot_add,dot_smul,dot_basis,dot_sub,dot_zero,add_zero,zero_add]
  all_goals norm_num [u,a.unit,a.src,a.dst,a.neg,ka,a.b,xc,one,-smul_add,Install.pop]
  all_goals exact select k x

theorem bounded (h : Restore.Core l v k x s) (box : ScaleBounds.Bounded 1 v) :
    ScaleBounds.Bounded 1 (pass l v) := by
  obtain ⟨out,c,f,h5,h8⟩ := action h
  have low (b : List Bool) : |encode b| ≤ 1 := by
    obtain ⟨_,_,_,_,u,w⟩ := Install.bit_bounds b
    rwa [abs_of_nonneg u]
  intro i
  by_cases hi : Recode.outside l i
  · rw [keep h i hi]
    exact box i
  unfold Recode.outside at hi
  simp only [not_and_or,ne_eq,not_not] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl
  · rw [out.dst]; exact low _
  · rw [out.src]; exact low _
  · norm_num [h5]
  · rw [c]
    cases k <;> cases s <;> simp [sign,live,relu]
  · rw [f]; cases k <;> simp [live]
  · norm_num [h8]

theorem run (h : Restore.Core l v k x s) (box : ScaleBounds.Bounded 1 v)
    {y : List Bool} (spec : finishStep^[k.length+1] (.drop s x k) = .convert s s y []) :
    let j := k.length+1
    let w := (pass l)^[j] v
    (∀ i < j, ScaleBounds.Bounded 1 ((pass l)^[i] v)) ∧
    (∀ i < k.length, (pass l)^[i+1] v (l 7)=0) ∧
    ScaleBounds.Bounded 1 w ∧ w (l 7)=1 ∧ Recode.Core l w y [] s s ∧
    ∀ t i, t ≤ j → Recode.outside l i → (pass l)^[t] v i = v i := by
  induction k generalizing x v with
  | nil =>
    change Finish.convert s s x [] = _ at spec
    cases spec
    obtain ⟨state,c,flag,_⟩ := action h
    refine ⟨?_,by simp,bounded h box,?_,⟨state,?_⟩,?_⟩
    · intro i hi
      have : i=0 := by simpa using hi
      subst i
      exact box
    · simpa [live] using flag
    · cases s <;> simpa [live,relu,sign] using c
    · intro j i hj e
      cases j with
      | zero => rfl
      | succ j =>
        have : j=0 := by simpa using hj
        subst j
        exact keep h i e
  | cons b k ih =>
    rw [List.length_cons,Function.iterate_succ_apply] at spec
    obtain ⟨state,_,flag,_⟩ := action h
    obtain ⟨pre,silent,final,done,core,stable⟩ := ih state (bounded h box) spec
    simp only [List.length_cons]
    refine ⟨?_,?_,?_,?_,?_,?_⟩
    · intro i hi
      cases i with
      | zero => exact box
      | succ i => rw [Function.iterate_succ_apply]; exact pre i (by omega)
    · intro i hi
      cases i with
      | zero => simpa [live] using flag
      | succ i => rw [Function.iterate_succ_apply]; exact silent i (by omega)
    · rw [Function.iterate_succ_apply]; exact final
    · rw [Function.iterate_succ_apply]; exact done
    · rw [Function.iterate_succ_apply]; exact core
    · intro j i hj e
      cases j with
      | zero => rfl
      | succ j =>
        rw [Function.iterate_succ_apply,stable _ _ (by omega) e,keep h i e]

structure Entry (l : Bank p) (v : Vec p) (marks x k : List Bool) (s : Bool) : Prop where
  input : Restore.Core l v k x s
  width : v (l 1) = encode marks
  out : v (l 4) = 0
  stop : v (l 10) = 0
  dest : v (l 12) = 0
  flag : v (l 13) = 0

theorem to_recode {marks y : List Bool} (h : Entry l v marks x k s)
    (box : ScaleBounds.Bounded 1 v)
    (spec : finishStep^[k.length+1] (.drop s x k) = .convert s s y []) :
    let j := k.length+1
    let w := (pass l)^[j] v
    (∀ i < j, ScaleBounds.Bounded 1 ((pass l)^[i] v)) ∧
    (∀ i < k.length, (pass l)^[i+1] v (l 7)=0) ∧
    ScaleBounds.Bounded 1 w ∧ w (l 7)=1 ∧ Recode.Entry l w marks y s := by
  obtain ⟨pre,quiet,bound,done,core,stable⟩ := run h.input box spec
  exact ⟨pre,quiet,bound,done,core,
    (stable _ _ le_rfl (by simp +decide [Recode.outside])).trans h.width,
    (stable _ _ le_rfl (by simp +decide [Recode.outside])).trans h.out,
    (stable _ _ le_rfl (by simp +decide [Recode.outside])).trans h.stop,
    (stable _ _ le_rfl (by simp +decide [Recode.outside])).trans h.dest,
    (stable _ _ le_rfl (by simp +decide [Recode.outside])).trans h.flag⟩

end
end Coconut.F3CoefficientRun.Rescale

namespace Coconut.F3CoefficientRun.Rescale

/-! Recover the exact entry of the last three passes from the same
Delivered computation. Count the final push only once. -/
open Install (Bank)
open ScaleBounds (Bounded)
variable {α : Type}

def remaining : Finish → ℕ
  | .drop _ x k => k.length+1 + (x.length-k.length+1) + (x.length-k.length+1+1)
  | .convert _ _ x tmp => x.length+1 + (x.length+tmp.length+1+1)
  | .trim _ t | .restore _ t _ => t.length+1
  | .ready _ _ => 0

theorem remaining_step (u : Finish) : remaining u ≤ remaining (finishStep u)+1 := by
  cases u with
  | drop s x k =>
    cases k <;> simp only [remaining,finishStep,List.length_nil,List.length_cons,List.length_tail] <;> omega
  | convert s c x t =>
    cases x <;> simp only [remaining,finishStep,List.length_nil,List.length_cons] <;> omega
  | trim s t =>
    cases t with
    | nil => exact le_rfl
    | cons d t => cases d <;> exact le_rfl
  | restore s t w => cases t <;> exact le_rfl
  | ready => exact Nat.zero_le _

theorem remaining_run {u : Finish} {n : ℕ} {z : Bool} {x : List Bool}
    (h : finishStep^[n] u = .ready z x) : remaining u ≤ n := by
  induction n generalizing u with
  | zero => change u = _ at h; subst u; exact le_rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply] at h
    exact (remaining_step u).trans (Nat.succ_le_succ (ih h))

def active : Control α → Prop
  | .finish _ _ => False
  | _ => True

theorem leave (f : α → Signal α) {u : Control α} (h : active u) :
    active (step f u) ∨ ∃ a s x k, step f u = .finish a (.drop s x k) := by
  cases u with
  | finish => contradiction
  | call a s x k =>
    rw [step]
    cases f a with
    | close a => exact .inr ⟨a,s,x,k,rfl⟩
    | _ => exact .inl trivial
  | row a r =>
    left
    cases r <;> simp [step,active]
    rename_i k g
    cases g <;> trivial

theorem locate (f : α → Signal α) {u : Control α} {a : α} {n : ℕ}
    {z : Bool} {raw : List Bool} (start : active u)
    (h : (step f)^[n] u = .finish a (.ready z raw)) :
    ∃ i s x k t, (step f)^[i] u = .finish a (.drop s x k) ∧
      i+t=n ∧ finishStep^[t] (.drop s x k) = .ready z raw := by
  induction n generalizing u with
  | zero => change u = _ at h; subst u; contradiction
  | succ n ih =>
    rw [Function.iterate_succ_apply] at h
    rcases leave f start with live|⟨b,s,x,k,eq⟩
    · obtain ⟨i,s,x,k,t,atDrop,time,run⟩ := ih live h
      exact ⟨i+1,s,x,k,t,by rw [Function.iterate_succ_apply,atDrop],by omega,run⟩
    rw [eq,finish_lift] at h
    obtain ⟨rfl,run⟩ := Control.finish.inj h
    exact ⟨1,s,x,k,n,eq,by omega,run⟩

theorem phases {n : ℕ} {s z : Bool} {x k raw : List Bool}
    (run : finishStep^[n] (.drop s x k) = .ready z raw) :
    ∃ y t, finishStep^[k.length+1] (.drop s x k) = .convert s s y [] ∧
      finishStep^[y.length+1] (.convert s s y []) = .trim s t ∧
      finishStep^[t.length+1] (.trim s t) = .ready z raw ∧
      k.length+1+(y.length+1)+(t.length+1) ≤ n := by
  obtain ⟨y,h,ly,_⟩ := floor_run s x k
  obtain ⟨w,g,lw,_⟩ := convert_run s s y []
  rw [List.append_nil] at g
  have bound := remaining_run run
  simp only [remaining] at bound
  have cap : w.reverse.length+1+(y.length+1)+(k.length+1) ≤ n := by
    rw [List.length_reverse]; omega
  obtain ⟨z',raw',done,_⟩ := trim_run s w.reverse
  rw [← Nat.sub_add_cancel cap,Function.iterate_add_apply,Function.iterate_add_apply,h,
    Function.iterate_add_apply,g,done,Function.iterate_fixed
      (show finishStep (.ready z' raw') = .ready z' raw' from rfl)] at run
  exact ⟨y,w.reverse,h,g,done.trans run,by omega⟩

theorem from_delivered {fetch : α → Request α} {a b : α}
    {marks raw word : List Bool} {time pad : ℕ} {neg : Bool}
    (h : Delivered fetch a b marks time pad neg raw word) :
    ∃ i s x k y t, (step (link fetch))^[i] (.call (.pull a) false [] []) =
        .finish (.pull b) (.drop s x k) ∧
      i+(k.length+1)+(y.length+1)+(t.length+1) ≤ time ∧
      ∀ {p : ℕ} (l : Bank p) (v : Vec p), Entry l v marks x k s → Bounded 1 v →
        let w := (pass l)^[k.length+1] v
        let u := (Recode.pass l)^[y.length+1] w
        let z := (Restore.pass l)^[t.length+1] u
        Bounded 1 w ∧ Recode.Entry l w marks y s ∧ Bounded 1 u ∧ Restore.Start l u marks t s ∧
        Bounded 1 z ∧ Install.Entry l z marks raw neg ∧
        Install.Output l ((Install.pass l)^[Install.ticks marks.length raw.length] z) word neg := by
  obtain ⟨i,s,x,k,j,atDrop,le,run⟩ :=
    locate (link fetch) (u:=.call (.pull a) false [] []) trivial h.1
  obtain ⟨y,t,e,f,g,cap⟩ := phases run
  refine ⟨i,s,x,k,y,t,atDrop,by omega,?_⟩
  intro p l v entry box w u z
  obtain ⟨_,_,bw,_,hw⟩ := to_recode entry box e
  obtain ⟨_,_,bu,_,hu⟩ := Recode.to_start hw bw f
  obtain ⟨_,bz,_,hz,_⟩ := Restore.to_entry hu bu g
  refine ⟨bw,hw,bu,hu,bz,hz,?_⟩
  rw [(Install.word_unique h.2).2]
  exact (Install.install hz.input).1
end Coconut.F3CoefficientRun.Rescale

namespace Coconut.F3CoefficientRun.Release

/-! The final call before arithmetic right shift still contains the
actual signed accumulator and two marks per row. The same registers
are reused in place by the three fixed local programs and Install. -/
open Install (Bank)
open FiniteCircuit hiding encode
open F4EncodedPopGate (encode)
open ScaleBounds (Bounded)
open ProductCell (Word)
noncomputable section

variable {p : ℕ} (l : Bank p)

def reset (i : Fin p) : Prop := i=l 4 ∨ i=l 5 ∨ i=l 6 ∨ i=l 7 ∨ i=l 8 ∨
  i=l 9 ∨ i=l 10 ∨ i=l 12 ∨ i=l 13

open scoped Classical in
def arm : Groups.Group p 6 where
  A i := if reset l i then 0 else basis i
  C := fun _ => 0
  D := fun _ => 0

def pass := Groups.eval (arm l)

variable {l} {v : Vec p} {m x k : Word} {s : Bool}

structure Read (l : Bank p) (v : Vec p) (m x k : Word) (s : Bool) : Prop where
  unit : v (l 0)=1
  markers : v (l 1)=encode m
  accumulator : v (l 2)=encode x
  scale : v (l 3)=encode k
  negative : v (l 11)=Restore.sign s

open scoped Classical in
theorem lane (l : Bank p) (v : Vec p) (i : Fin p) :
    pass l v i = if reset l i then 0 else v i := by
  change dot ((arm l).A i) v + dot ((arm l).D i) _ = _
  by_cases h : reset l i <;> simp [arm,h]

theorem enter (h : Read l v m x k s) (box : Bounded 1 v) :
    Rescale.Entry l (pass l v) m x k s ∧ Bounded 1 (pass l v) ∧
    ∀ i, Install.Outside l i → pass l v i=v i := by
  refine ⟨⟨⟨?_,?_,?_,?_⟩,?_,?_,?_,?_,?_⟩,?_,?_⟩
  · simpa +decide [lane,reset] using h.unit
  · simpa +decide [lane,reset] using h.scale
  · simpa +decide [lane,reset] using h.accumulator
  · simpa +decide [lane,reset] using h.negative
  · simpa +decide [lane,reset] using h.markers
  · simp [lane,reset]
  · simp [lane,reset]
  · simp [lane,reset]
  · simp [lane,reset]
  · intro i
    rw [lane]
    split
    · norm_num
    · exact box i
  · intro i out
    rw [lane,if_neg]
    unfold reset
    simp [Ne.symm (out 4),Ne.symm (out 5),Ne.symm (out 6),Ne.symm (out 7),
      Ne.symm (out 8),Ne.symm (out 9),Ne.symm (out 10),Ne.symm (out 12),Ne.symm (out 13)]

end

variable {α : Type}
theorem link_close {f : α → Request α} {a : α} {z : Link α}
    (h : link f z=.close (.pull a)) : ∃ u, z=.pull u ∧ f u=.close a := by
  cases z with
  | pull u =>
    cases e : f u <;> simp [link,e] at h
    subst a
    exact ⟨_,rfl,e⟩
  | left | right => rw [link] at h; split at h <;> contradiction
  | wipe _ _ _ _ _ x _ y => cases x <;> cases y <;> cases h
  | divisor _ _ _ _ _ x _ => cases x <;> cases h
  | flip _ _ _ _ x _ _ => cases x <;> cases h
  | restore _ _ _ _ x _ _ => cases x <;> cases h

theorem supply_close {u v : Supply.PC} (h : Supply.fetch u=.close v) : u=v := by
  cases u with
  | rows | coeff | acc => rw [Supply.fetch] at h; split at h <;> contradiction
  | merge _ _ x _ => cases x <;> cases h
  | ready => cases h; rfl
  | fault => cases h

theorem pinned {p : ℕ} {eps K : ℚ} {q : Resident.Stage p eps K} {v : Supply.PC}
    (h : Resident.fetch p eps K q=.close (.rows v)) : q=.rows v := by
  cases q with
  | entry | fault => cases h
  | evaluation | table => rw [Resident.fetch] at h; split at h <;> contradiction
  | rows u =>
    cases e : Supply.fetch u <;> simp [Resident.fetch,e] at h
    cases h
    exact congrArg _ (supply_close e)

/-- Locate the last issued request itself, before the transition
which drops into arithmetic right shift. -/
theorem predecessor {f : α → Signal α} {a : α} {u : Control α} {n : ℕ}
    {neg : Bool} {raw : Word} (start : Rescale.active u)
    (stop : (step f)^[n] u = .finish a (.ready neg raw)) :
    ∃ i z s x k j, (step f)^[i] u = .call z s x k ∧ f z=.close a ∧
      i+1+j=n ∧ finishStep^[j] (.drop s x k) = .ready neg raw := by
  induction n generalizing u with
  | zero => change u = _ at stop; subst u; contradiction
  | succ n ih =>
    rw [Function.iterate_succ_apply] at stop
    by_cases live : Rescale.active (step f u)
    · obtain ⟨i,z,s,x,k,j,e,g,t,h⟩ := ih live stop
      exact ⟨i+1,z,s,x,k,j,by rw [Function.iterate_succ_apply,e],g,by omega,h⟩
    cases u with
    | finish => contradiction
    | row a r =>
      exfalso
      apply live
      cases r <;> simp [step,Rescale.active]
      rename_i k g
      cases g <;> trivial
    | call z s x k =>
      cases e : f z with
      | close b =>
        rw [step,e,finish_lift] at stop
        obtain ⟨rfl,h⟩ := Control.finish.inj stop
        exact ⟨0,z,s,x,k,n,rfl,e,by omega,h⟩
      | tick | enter => simp [step,e,Rescale.active] at live

theorem pre_call {p : ℕ} {eps K : ℚ} {a : Resident.Stage p eps K}
    {c : FactorLoop.Constants} {acc : Inlet.Tape} {marks raw word : Word}
    {time pad : ℕ} {neg : Bool}
    (h : Delivered (Resident.fetch p eps K) a (.rows (.ready c acc marks))
      marks time pad neg raw word) :
    ∃ i s x k j, (step (link (Resident.fetch p eps K)))^[i] (.call (.pull a) false [] []) =
        .call (.pull (.rows (.ready c acc marks))) s x k ∧
      i+1+j=time ∧ finishStep^[j] (.drop s x k) = .ready neg raw := by
  obtain ⟨i,z,s,x,k,j,e,g,t,h⟩ := predecessor
    (f:=link (Resident.fetch p eps K)) (u:=.call (.pull a) false [] []) trivial h.1
  obtain ⟨u,rfl,r⟩ := link_close g
  rw [pinned r] at e
  exact ⟨i,s,x,k,j,e,t,h⟩

theorem outside {d : ℕ} {l : Bank d} {i : Fin d} (e : Install.Outside l i) :
    Recode.outside l i ∧ Restore.Outside l i := by
  have g (j : Fin 14) := Ne.symm (e j)
  exact ⟨⟨g 2,g 3,g 5,g 6,g 7,g 8⟩,g 2,g 3,g 5,g 6,g 7,g 8,g 10,g 11⟩

/-- From the actual final accumulator and two streams of marks,
run the four local programs in the very same 14 cells. The lanes
outside this interval are preserved throughout all four loops.
The extra installation tick is saved, not charged twice. -/
theorem install {p : ℕ} {eps K : ℚ} {a : Resident.Stage p eps K}
    {c : FactorLoop.Constants} {acc : Inlet.Tape} {marks raw word : Word}
    {time pad : ℕ} {neg : Bool}
    (h : Delivered (Resident.fetch p eps K) a (.rows (.ready c acc marks))
      marks time pad neg raw word) :
    ∃ i s x k y t, (step (link (Resident.fetch p eps K)))^[i] (.call (.pull a) false [] []) =
        .call (.pull (.rows (.ready c acc marks))) s x k ∧
      i+1+(k.length+1)+(y.length+1)+(t.length+1)+Install.ticks marks.length raw.length <
        time+pad ∧
      ∀ {d : ℕ} {l : Bank d} {v : Vec d}, Read l v marks x k s → Bounded 1 v →
        let b := pass l v
        let w := (Rescale.pass l)^[k.length+1] b
        let u := (Recode.pass l)^[y.length+1] w
        let z := (Restore.pass l)^[t.length+1] u
        let dst := (Install.pass l)^[Install.ticks marks.length raw.length] z
        Bounded 1 b ∧ Rescale.Entry l b marks x k s ∧
        Bounded 1 w ∧ Recode.Entry l w marks y s ∧
        Bounded 1 u ∧ Restore.Start l u marks t s ∧
        Bounded 1 z ∧ Install.Entry l z marks raw neg ∧
        Bounded 1 dst ∧ Install.Output l dst word neg ∧
        (∀ j, j+1 < Install.ticks marks.length raw.length →
          (Install.pass l)^[j+1] z (l 13)=0) ∧
        ∀ r, Install.Outside l r → dst r=v r := by
  obtain ⟨i,s,x,k,j,atCall,time_eq,run⟩ := pre_call h
  obtain ⟨y,t,e,f,g,cap⟩ := Rescale.phases run
  obtain ⟨saved,word_eq⟩ := Install.word_unique h.2
  refine ⟨i,s,x,k,y,t,atCall,by omega,?_⟩
  intro d l v r box b w u z dst
  obtain ⟨hb,bb,arm_eq⟩ := enter r box
  obtain ⟨_,_,bw,_,hw⟩ := Rescale.to_recode hb bb e
  obtain ⟨_,_,bu,_,hu⟩ := Recode.to_start hw bw f
  obtain ⟨_,bz,_,hz,restore_eq⟩ := Restore.to_entry hu bu g
  obtain ⟨out,wait⟩ := Install.install hz.input
  refine ⟨bb,hb,bw,hw,bu,hu,bz,hz,Install.bounded le_rfl bz hz _ le_rfl,
    word_eq.symm ▸ out,wait,?_⟩
  intro r hr
  obtain ⟨a₁,a₂⟩ := outside hr
  obtain ⟨_,_,_,_,_,rescale_eq⟩ := Rescale.run hb.input bb e
  obtain ⟨_,_,_,_,_,recode_eq⟩ := Recode.run hw.input bw f
  exact (Install.keep _ _ _ _ hr).trans ((restore_eq _ _ a₂).trans
    ((recode_eq _ _ le_rfl a₁).trans ((rescale_eq _ _ le_rfl a₁).trans (arm_eq r hr))))

end Coconut.F3CoefficientRun.Release

namespace Coconut.F3CoefficientRun.ProductInit

/-! A single constant-size linear group transfers the three D.3
readouts unchanged, clears the stopped control and sets openRow.
The initial product table is the constant polynomial 1, written
directly to the table lane. No stack instruction has two pushes. -/
open FiniteCircuit hiding encode
open F4EncodedPopGate (glyph)
open ScaleBounds (Bounded)
open D3MomentRecordTape.Configured
open ProductSweep (tape)
noncomputable section

abbrev Bank (d : ℕ) := Fin 7 ↪ Fin d

def cell : Option Bool → Fin 4
  | some b => glyph b
  | none => 2

theorem first : Stack.encode ((tape [[true]]).map cell)=(23:ℝ)/100 := by
  change Stack.encode ([1,2] : List (Fin 4))=(23:ℝ)/100
  norm_num [Stack.encode,Stack.base,Stack.digit,show (1:Fin 4).val = 1 from rfl,
    show (2:Fin 4).val = 2 from rfl]

variable {d : ℕ} (l : Bank d)
def start : Groups.Group d 1 where
  A i := if i=l 4 then (23/100:ℚ) • basis (l 0)
    else if i=l 5 then 0 else if i=l 6 then basis (l 5) else basis i
  C := fun _ => 0
  D := fun _ => 0

def pass := Groups.eval (start l)

theorem lane (v : Vec d) (i : Fin d) :
    pass l v i = if i=l 4 then 23/100*v (l 0) else if i=l 5 then 0
      else if i=l 6 then v (l 5) else v i := by
  change dot ((start l).A i) v + dot ((start l).D i) _ = _
  simp only [start,dot_zero,add_zero]
  split_ifs <;> norm_num

structure Port (v : Vec d) (u : Inlet.Port) : Prop where
  unit : v (l 0)=1
  scale : v (l 1)=Stack.encode u.scale
  nodes : v (l 2)=Stack.encode u.nodes
  weights : v (l 3)=Stack.encode u.weights

variable {l} {v : Vec d} {p : ℕ} {eps K : ℚ}

theorem boot (z : Routed.Digital.Executed.Pins p eps K) (q : Inlet.Tape) (halt : Routed.Digital.Executed.stopped z=true)
    (read : Port l v ((RecordRun.pins p eps K).output (Routed.Digital.Executed.view z)))
    (arm : v (l 5)=1) (box : Bounded 1 v) :
    let u := (RecordRun.pins p eps K).output (Routed.Digital.Executed.view z)
    let w := pass l v
    Resident.fetch p eps K (.evaluation q z) =
      .tick (Resident.place (Resident.layout q z.1) (z.1.setup 12) (ProductPass.boot u)) ∧
    Port l w u ∧ w (l 4)=Stack.encode ((tape [[true]]).map cell) ∧
    w (l 5)=0 ∧ w (l 6)=1 ∧ Bounded 1 w ∧
    ∀ i, i≠l 4 → i≠l 5 → i≠l 6 → w i=v i := by
  intro u w
  have k (i : Fin d) (a : i≠l 4) (b : i≠l 5) (c : i≠l 6) : w i=v i := by
    rw [show w = pass l v from rfl,lane,if_neg a,if_neg b,if_neg c]
  have tab : w (l 4)=23/100 := by simp [w,lane,read.unit]
  have off : w (l 5)=0 := by simp +decide [w,lane]
  have on : w (l 6)=1 := by simp +decide [w,lane,arm]
  refine ⟨by simp [Resident.fetch,halt,u],⟨?_,?_,?_,?_⟩,tab.trans first.symm,off,on,?_,k⟩
  · exact (k _ (by simp +decide) (by simp +decide) (by simp +decide)).trans read.unit
  · exact (k _ (by simp +decide) (by simp +decide) (by simp +decide)).trans read.scale
  · exact (k _ (by simp +decide) (by simp +decide) (by simp +decide)).trans read.nodes
  · exact (k _ (by simp +decide) (by simp +decide) (by simp +decide)).trans read.weights
  · intro i
    by_cases a : i=l 4
    · rw [a,tab,abs_of_nonneg (by norm_num)]; norm_num
    by_cases b : i=l 5
    · rw [b,off]; norm_num
    by_cases c : i=l 6
    · rw [c,on]; norm_num
    rw [k i a b c]
    exact box i

end
end Coconut.F3CoefficientRun.ProductInit

namespace Coconut.F3CoefficientRun.PackedExit

/-! At the last call, the marker tape, accumulator and the scale
counter are still owned by the stack interpreter. The negative
return label has a one-hot coordinate. Keep these coordinates in
place so that the right-shift group can consume them directly. -/
open C7R6StackTable
open F4EncodedPopGate (glyph)
open ScaleBounds (Bounded)
open ProductCell (Word)
noncomputable section

variable {k q : ℕ}

/-- The two return labels must be different. Stack indices other
than the three indicated here can be any reserved work cells. -/
structure Site (q k : ℕ) where
  tag : Bool ↪ Fin q
  cells : Fin 14 ↪ Fin k

def coord (d : Site q k) (i : Fin 14) : Reg q 4 k :=
  if i=0 then carrier else if i=11 then data (C7R6StackTable.control (d.tag true))
  else if i=10 then data (C7R6StackTable.control (d.tag false)) else data (stack (d.cells i))

def bank (d : Site q k) : Install.Bank (width q 4 k) where
  toFun i := regIndex q 4 k (coord d i)
  inj' := by
    intro i j h
    have eq := (regIndex q 4 k).injective h
    unfold coord at eq
    split_ifs at eq <;> simp_all [carrier,data,C7R6StackTable.control,stack,d.tag.injective.eq_iff,d.cells.injective.eq_iff]

def call (d : Site q k) (c : Config q 4 k) (m x w : Word) (s : Bool) : Prop :=
  c.pc = d.tag s ∧ c.stacks (d.cells 1)=m.map glyph ∧
    c.stacks (d.cells 2)=x.map glyph ∧ c.stacks (d.cells 3)=w.map glyph

theorem read {d : Site q k} {c : Config q 4 k} {m x w : Word} {s : Bool}
    (h : call d c m x w s) (flag : ℝ) :
    Release.Read (bank d) (pack c flag) m x w s := by
  obtain ⟨label,mark,acc,count⟩ := h
  constructor
  · exact pack_carrier _ _
  · exact (pack_stack c flag _).trans (congrArg Stack.encode mark)
  · exact (pack_stack c flag _).trans (congrArg Stack.encode acc)
  · exact (pack_stack c flag _).trans (congrArg Stack.encode count)
  · change pack c flag (regIndex q 4 k (data (C7R6StackTable.control (d.tag true)))) = Restore.sign s
    cases s <;> simp [pack,FiniteCircuit.encode,values,C7R6StackTable.control,label,Machine.oneHot,
      Restore.sign,d.tag.injective.eq_iff]

theorem from_run (P : Program q 4 k) (c : Config q 4 k) (flag : ℝ)
    (bound : |flag| ≤ 1) {d : Site q k} {m x w : Word} {s : Bool} (n : ℕ)
    (h : call d (run P c n) m x w s) :
    let u := C7FixedTrialToRecords.Coupled.logical (groups P) (pack c flag) n
    Release.Read (bank d) u m x w s ∧ Bounded 1 u ∧
      ∀ i, Bounded 1 (Groups.run ((groups P).take i) u) := by
  have ready (z : Config q 4 k) (v : ℝ) (hz : call d z m x w s) (hv : |v| ≤ 1) :
      Release.Read (bank d) (pack z v) m x w s ∧ Bounded 1 (pack z v) ∧
        ∀ i, Bounded 1 (Groups.run ((groups P).take i) (pack z v)) := by
    refine ⟨read hz v,?_,fun i => (prefix_properties P z v hv i).1⟩
    exact (prefix_properties P z v hv 0).1
  cases n with
  | zero => exact ready c flag h bound
  | succ n =>
    dsimp only
    rw [logical_succ]
    exact ready _ _ h (haltValue_bound _ _)

end
end Coconut.F3CoefficientRun.PackedExit

namespace Coconut.F3CoefficientRun.PackedEntry

/-! Map the D.3 completion label to the first openRow label.
The coefficient table starts as [some true, none], two symbols
set by a single affine write. Every other work stack is retained. -/
open C7R6StackTable
open ScaleBounds (Bounded)
noncomputable section
variable {q k : ℕ}

structure Site (q k : ℕ) where
  tag : Bool ↪ Fin q
  cells : Fin 7 ↪ Fin k

def coord (d : Site q k) (i : Fin 7) : Reg q 4 k :=
  if i=0 then carrier else if i=5 then data (C7R6StackTable.control (d.tag false))
  else if i=6 then data (C7R6StackTable.control (d.tag true)) else data (stack (d.cells i))

def bank (d : Site q k) : ProductInit.Bank (width q 4 k) where
  toFun i := regIndex q 4 k (coord d i)
  inj' := by
    intro i j h
    have eq := (regIndex q 4 k).injective h
    unfold coord at eq
    split_ifs at eq <;> simp_all [carrier,data,C7R6StackTable.control,stack,d.tag.injective.eq_iff,d.cells.injective.eq_iff]

def placed (d : Site q k) (c : Config q 4 k) : Config q 4 k :=
  ⟨d.tag true, Function.update c.stacks (d.cells 4)
    ((ProductSweep.tape [[true]]).map ProductInit.cell)⟩

theorem pass {d : Site q k} {c : Config q 4 k} (endTag : c.pc=d.tag false) (v : ℝ) :
    ProductInit.pass (bank d) (pack c v) = pack (placed d c) v := by
  funext i
  obtain ⟨r,rfl⟩ := (regIndex q 4 k).surjective i
  rw [ProductInit.lane]
  have eq (a : Fin 7) :
      regIndex q 4 k r = bank d a ↔ r = coord d a := (regIndex q 4 k).injective.eq_iff
  simp only [eq]
  have tag : d.tag true ≠ d.tag false := d.tag.injective.ne (by decide)
  have tag' := Ne.symm tag
  rcases r with u | ((j | (i | z)) | (t | f))
  · simp [coord,data,pack,FiniteCircuit.encode,frame]
  · by_cases e : j=d.tag false
    · subst j
      simp +decide [coord,data,C7R6StackTable.control,stack,pack,FiniteCircuit.encode,values,Machine.oneHot,
        placed,frame,tag']
    by_cases h : j=d.tag true
    · subst j
      simp +decide [coord,data,C7R6StackTable.control,stack,pack,FiniteCircuit.encode,values,Machine.oneHot,
        placed,frame,carrier,tag,endTag,bank]
    simp +decide [coord,data,C7R6StackTable.control,stack,pack,FiniteCircuit.encode,values,Machine.oneHot,
      placed,frame,e,h,endTag]
  · by_cases e : i=d.cells 4
    · subst i
      simp +decide [coord,data,C7R6StackTable.control,stack,pack,FiniteCircuit.encode,values,placed,frame,
        carrier,ProductInit.first,bank]
    simp +decide [coord,data,C7R6StackTable.control,stack,pack,FiniteCircuit.encode,values,placed,frame,e]
  · simp +decide [coord,data,stack,C7R6StackTable.control,pack,FiniteCircuit.encode,frame,values]
  · simp +decide [coord,data,stack,C7R6StackTable.control,pack,FiniteCircuit.encode,frame]
  · simp +decide [coord,data,stack,C7R6StackTable.control,pack,FiniteCircuit.encode,frame]

def terminal (d : Site q k) (c : Config q 4 k) (u : Inlet.Port) : Prop :=
  c.pc=d.tag false ∧ c.stacks (d.cells 1)=u.scale ∧
    c.stacks (d.cells 2)=u.nodes ∧ c.stacks (d.cells 3)=u.weights

theorem read {d : Site q k} {c : Config q 4 k} {u : Inlet.Port}
    (h : terminal d c u) (flag : ℝ) :
    ProductInit.Port (bank d) (pack c flag) u ∧ pack c flag (bank d 5)=1 := by
  obtain ⟨tag,s,n,w⟩ := h
  refine ⟨⟨pack_carrier _ _,?_,?_,?_⟩,?_⟩
  · exact (pack_stack c flag _).trans (congrArg Stack.encode s)
  · exact (pack_stack c flag _).trans (congrArg Stack.encode n)
  · exact (pack_stack c flag _).trans (congrArg Stack.encode w)
  · change pack c flag (regIndex q 4 k (data (C7R6StackTable.control (d.tag false))))=1
    simp [pack,FiniteCircuit.encode,values,C7R6StackTable.control,tag,Machine.oneHot]

end
end Coconut.F3CoefficientRun.PackedEntry

namespace Coconut.F3CoefficientRun.FrameTable

/-! A four-stack fragment for every framed read in Expand.
Stack 0 initially contains a well-formed MSB frame. Stack 1 is its
reversal buffer. The two remaining stacks alternate as the old and
new expansion, with the current side stored in a control bit. Each
double is split into two pushes, including on the last source bit.
On successful walks the closing marker is followed by the end of
the tape. The table never tests a symbol below the head.
The two exit labels belong to the caller. The stand-alone version
halts on both labels. -/
open C7R6StackTable (Program Rule Act Config)
open F4EncodedPopGate (glyph)
open ProductCell (Word)
open Inlet (Tape)
open F4ReciprocalBitStream (frame)
open Expand (PC)

inductive Tag where
  | start (unary : Bool)
  | read (unary side : Bool)
  | double (digit side : Bool)
  | second (digit side : Bool)
  | back (side : Bool)
  | exit (side : Bool)
  | dead
  deriving DecidableEq, Fintype

structure Instr where
  tag : Tag
  act : Fin 4 → Act 4

def slot (side : Bool) : Fin 4 := if side then 3 else 2

def move (tag : Tag) (a b : Act 4) (side : Bool) (old out : Act 4) : Instr :=
  ⟨tag,fun i => if i=0 then a else if i=1 then b else if i=slot side then out else old⟩

def code : Tag → (Fin 4 → Option (Fin 4)) → Instr
  | .start mode, _ => move (.read mode false) .pop (.push 2) false .keep .keep
  | .read mode side, h =>
    let g := (h 0).getD 3
    if g.val<2 then
      if mode then move (.double (decide (g=1)) (!side)) .pop (.push g) side .keep .keep
      else move (.read false side) .pop (.push g) side .keep (.push g)
    else move (.back side) .pop (.push g) side .keep .keep
  | .double d side, h =>
    if (h (slot (!side))).isSome then
      move (.second d side) .keep .keep side .pop (.push 0)
    else move (.read true side) .keep .keep side .keep (if d then .push 0 else .keep)
  | .second d side, _ => move (.double d side) .keep .keep side .keep (.push 0)
  | .back side, h =>
    match h 1 with
    | some g => move (.back side) (.push g) .pop side .keep .keep
    | none => move (.exit side) .keep .keep side .keep .keep
  | .exit side, _ => move (.exit side) .keep .keep side .keep .keep
  | .dead, _ => move .dead .keep .keep false .keep .keep

structure Registers where
  tag : Tag
  src : Tape
  rev : Tape
  x : Word
  y : Word

def file (tag : Tag) (src rev : Tape) (side : Bool) (old out : Word) : Registers :=
  if side then ⟨tag,src,rev,old,out⟩ else ⟨tag,src,rev,out,old⟩

def files (a : Registers) : Fin 4 → Tape :=
  ![a.src,a.rev,a.x.map glyph,a.y.map glyph]

def assign (b : Bool) : PC → Registers
  | .start mode src => file (.start mode) src [] false [] []
  | .read mode src rev out => file (.read mode b) src rev b [] out
  | .double d src rev old out => file (.double d b) src rev b old out
  | .back src rev out => file (.back b) src rev b [] out
  | .done src out => file (.exit b) src [] b [] out
  | .fault => file .dead [] [] b [] []

def runStep (a : Registers) : Tag × (Fin 4 → Tape) :=
  let r := code a.tag (fun i => (files a i).head?)
  (r.tag,fun i => (r.act i).apply (files a i))

def One (u v : Registers) := runStep u = (v.tag, files v)
def live : Tag → Bool
  | .exit _ | .dead => false
  | _ => true

def Two (u v : Registers) := One u v ∨ ∃ z : Registers, live z.tag=true ∧ One u z ∧ One z v

set_option maxHeartbeats 600000 in
theorem small (b : Bool) {u v : PC} (h : Expand.fetch u=.tick v) (ok : v≠.fault) :
    ∃ c, Two (assign b u) (assign c v) := by
  have ticks {x : PC} (g : Request.tick x=.tick v) : x=v := Request.tick.inj g
  cases u with
  | start mode src =>
    cases src with
    | nil => exact (ok (ticks h).symm).elim
    | cons g src =>
      rw [Expand.fetch] at h
      split at h
      · rename_i e
        subst g
        cases h
        refine ⟨false,.inl ?_⟩
        refine Prod.ext rfl ?_
        funext i
        fin_cases i <;> rfl
      · exact (ok (ticks h).symm).elim
  | read mode src rev w =>
    cases src with
    | nil => exact (ok (ticks h).symm).elim
    | cons g src =>
      rw [Expand.fetch] at h
      split at h
      · rename_i digit
        cases mode
        · cases h
          refine ⟨b,.inl ?_⟩
          have eq : glyph (decide (g=1))=g := by fin_cases g <;> first | rfl | contradiction
          apply Prod.ext
          · cases b <;> simp +decide [runStep,assign,file,code,files,move,digit]
          · funext i
            cases b <;> fin_cases i <;>
              simp +decide [runStep,assign,file,code,files,move,slot,Act.apply,digit,eq]
        · cases h
          refine ⟨!b,.inl ?_⟩
          apply Prod.ext
          · cases b <;> simp +decide [runStep,assign,file,code,files,move,digit] <;> rfl
          · funext i
            cases b <;> fin_cases i <;>
              simp +decide [runStep,assign,file,code,files,move,slot,Act.apply,digit]
      · split at h
        · rename_i e
          obtain ⟨rfl,rfl⟩ := e
          cases h
          refine ⟨b,.inl ?_⟩
          cases b <;> refine Prod.ext rfl ?_ <;> funext i <;> fin_cases i <;> rfl
        · exact (ok (ticks h).symm).elim
  | double d src rev old w =>
    cases old with
    | nil =>
      cases h
      refine ⟨b,.inl ?_⟩
      cases b <;> cases d <;> refine Prod.ext rfl ?_ <;> funext i <;> fin_cases i <;> rfl
    | cons a old =>
      cases h
      refine ⟨b,.inr ⟨file (.second d b) src rev b old (false::w),by cases b <;> rfl,?_,?_⟩⟩
      all_goals cases b <;> refine Prod.ext rfl ?_ <;> funext i <;> fin_cases i <;> rfl
  | back src rev w =>
    cases rev <;> cases h <;> refine ⟨b,.inl ?_⟩
    all_goals cases b <;> refine Prod.ext rfl ?_ <;> funext i <;> fin_cases i <;> rfl
  | done => cases h
  | fault => exact (ok (ticks h).symm).elim

variable {q k : ℕ}

structure Site (q k : ℕ) where
  loc : Fin 4 ↪ Fin k
  tag : Tag ↪ Fin q

def extend (d : Site q k) {α : Type} (a : Fin 4 → α) (base : Fin k → α) (i : Fin k) : α :=
  if i=d.loc 0 then a 0 else if i=d.loc 1 then a 1 else
    if i=d.loc 2 then a 2 else if i=d.loc 3 then a 3 else base i

@[simp] theorem local_read (d : Site q k) {α : Type} (a : Fin 4 → α)
    (base : Fin k → α) (j : Fin 4) : extend d a base (d.loc j)=a j := by
  fin_cases j <;> simp +decide [extend]

theorem other (d : Site q k) {α : Type} (a : Fin 4 → α) (base : Fin k → α)
    {i : Fin k} (e : ∀ j, i≠d.loc j) : extend d a base i=base i := by
  simp [extend,e]

def place (d : Site q k) (base : Fin k → Tape) (a : Registers) :
    Config q 4 k := ⟨d.tag a.tag,extend d (files a) base⟩

def rule (d : Site q k) (t : Tag) (h : Fin k → Option (Fin 4)) : Rule q 4 k :=
  let a := code t (fun j => h (d.loc j))
  ⟨d.tag a.tag,extend d a.act (fun _ => .keep)⟩

def Installed (d : Site q k) (P : Program q 4 k) :=
  ∀ t, live t=true → ∀ h, P.table (d.tag t) h = some (rule d t h)

variable {d : Site q k} {P : Program q 4 k}

theorem one (hp : Installed d P) (base : Fin k → Tape) {a b : Registers}
    (ha : live a.tag=true) (h : One a b) :
    C7R6StackTable.step P (place d base a) = place d base b := by
  have heads : (fun j => (extend d (files a) base (d.loc j)).head?) =
      fun j => (files a j).head? := by funext j; rw [local_read]
  have eq := Prod.mk.inj h
  simp only [C7R6StackTable.step,C7R6StackTable.instruction,place,hp _ ha,rule,heads]
  congr 1
  · exact congrArg d.tag eq.1
  · funext i
    by_cases e : ∃ j, i=d.loc j
    · obtain ⟨j,rfl⟩ := e
      simp only [local_read]
      exact congrFun eq.2 j
    · push Not at e
      rw [other _ _ _ e,other _ _ _ e,other _ _ _ e]
      rfl

def Slice (d : Site q k) (P : Program q 4 k) (base : Fin k → Tape)
    (a b : Registers) (n : ℕ) : Prop :=
  C7R6StackTable.run P (place d base a) n = place d base b ∧
  ∀ i < n, ∃ z : Registers, live z.tag=true ∧ C7R6StackTable.run P (place d base a) i = place d base z

theorem Slice.one_step (hp : Installed d P) (base : Fin k → Tape) {a b : Registers}
    (ha : live a.tag=true) (h : One a b) : Slice d P base a b 1 :=
  ⟨one hp base ha h,fun i hi => by
    have : i=0 := by omega
    subst i
    exact ⟨a,ha,rfl⟩⟩

theorem Slice.join {base : Fin k → Tape} {a b c : Registers} {i j : ℕ}
    (x : Slice d P base a b i) (y : Slice d P base b c j) : Slice d P base a c (i+j) := by
  refine ⟨by rw [C7R6StackTable.run_add,x.1,y.1],?_⟩
  intro t ht
  by_cases h : t < i
  · exact x.2 t h
  obtain ⟨z,g,e⟩ := y.2 (t-i) (by omega)
  exact ⟨z,g,by rw [show t=i+(t-i) by omega,C7R6StackTable.run_add,x.1,e]⟩

def labels : List Tag :=
  [.start false,.start true,.read false false,.read false true,.read true false,.read true true,
   .double false false,.double false true,.double true false,.double true true,
   .second false false,.second false true,.second true false,.second true true,
   .back false,.back true]

theorem present (t : Tag) (h : live t=true) : t ∈ labels := by
  cases t with
  | start b | back b => cases b <;> decide
  | read b c | double b c | second b c => cases b <;> cases c <;> decide
  | exit | dead => contradiction

def attach (d : Site q k) (next : Program q 4 k) : Program q 4 k where
  table i h :=
    match labels.find? (fun t => decide (d.tag t=i)) with
    | none => next.table i h
    | some t => some (rule d t h)

theorem attached (d : Site q k) (next : Program q 4 k) :
    Installed d (attach d next) := by
  intro t ht h
  have find (ts : List Tag) (m : t∈ts) :
      ts.find? (fun s => decide (d.tag s=d.tag t)) = some t := by
    induction ts with
    | nil => contradiction
    | cons s ts ih =>
      by_cases e : s=t
      · subst s
        simp
      · rw [List.find?_cons,decide_eq_false (d.tag.injective.ne e)]
        exact ih ((List.mem_cons.mp m).resolve_left (Ne.symm e))
  simp only [attach,find labels (present t ht)]

theorem exits (d : Site q k) (next : Program q 4 k) (b : Bool) (h : Fin k → Option (Fin 4)) :
    (attach d next).table (d.tag (.exit b)) h = next.table (d.tag (.exit b)) h := by
  simp [attach,labels,d.tag.injective.eq_iff]

theorem walk (hp : Installed d P) (base : Fin k → Tape) {u v : PC} {t : ℕ}
    (walked : Walk Expand.fetch u t v) (ok : v≠.fault) :
    u≠.fault ∧ ∀ b, ∃ n c, Slice d P base (assign b u) (assign c v) n ∧ t≤n ∧ n≤2*t := by
  induction walked with
  | refl =>
    exact ⟨ok,fun b => ⟨0,b,⟨rfl,by simp⟩,le_rfl,le_rfl⟩⟩
  | @next u v w t e _ ih =>
    obtain ⟨hv,tail⟩ := ih ok
    have hu : u≠.fault := by
      intro eq
      subst u
      exact hv (Request.tick.inj e).symm
    refine ⟨hu,?_⟩
    intro b
    have ha : live (assign b u).tag=true := by
      cases u <;> cases b <;> first | rfl | contradiction
    obtain ⟨b',step⟩ := small b e hv
    obtain ⟨i,c,g,lo,hi⟩ := tail b'
    rcases step with h|⟨z,hz,x,y⟩
    · exact ⟨1+i,c,(Slice.one_step hp base ha h).join g,by omega,by omega⟩
    · exact ⟨1+1+i,c,((Slice.one_step hp base ha x).join (Slice.one_step hp base hz y)).join g,
        by omega,by omega⟩

theorem run (hp : Installed d P) (base : Fin k → Tape) (mode : Bool) (u : Word) :
    ∃ n b, 0<n ∧ n ≤ 2*Expand.cost mode u ∧
      Slice d P base (assign false (.start mode (frame u)))
        (assign b (.done (frame u) (Expand.result mode u))) n := by
  obtain ⟨t,h,cap⟩ := Expand.run mode u
  have pos : 0<t := by
    cases t with
    | zero => cases h
    | succ => omega
  obtain ⟨n,b,g,lo,hi⟩ := (walk hp base h (by intro e; cases e)).2 false
  exact ⟨n,b,by omega,by omega,g⟩

def index : Tag → Fin 19
  | .start false => 0
  | .start true => 1
  | .read false false => 2
  | .read false true => 3
  | .read true false => 4
  | .read true true => 5
  | .double false false => 6
  | .double false true => 7
  | .double true false => 8
  | .double true true => 9
  | .second false false => 10
  | .second false true => 11
  | .second true false => 12
  | .second true true => 13
  | .back false => 14
  | .back true => 15
  | .exit false => 16
  | .exit true => 17
  | .dead => 18

def tagIndex : Tag ↪ Fin 19 where
  toFun := index
  inj' := by
    have h : ∀ i j, index i = index j → i=j := by decide
    exact fun {i j} => h i j

def standalone : Site 19 4 := ⟨Function.Embedding.refl _,tagIndex⟩
def terminal : Program 19 4 4 := ⟨fun _ _ => none⟩
def program : Program 19 4 4 := attach standalone terminal

theorem halt (b : Bool) (s : Fin 4 → Tape) :
    C7R6StackTable.halted program ⟨index (.exit b),s⟩ := by
  exact exits standalone terminal b (fun i => (s i).head?)

open C7R6StackTable (groups pack run_succ logical_succ prefix_properties haltValue_bound
  regIndex data stack pack_stack)
open C7FixedTrialToRecords.Coupled (logical)
open ScaleBounds (Bounded)

/-- At the exit label the entire framed source has been restored.
The parity bit in the label selects the active destination. -/
theorem physical (d : Site q k) (next : Program q 4 k) (base : Fin k → Tape)
    (mode : Bool) (u : Word) (flag : ℝ) (bound : |flag| ≤ 1) :
    let P := attach d next
    let c := place d base (assign false (.start mode (frame u)))
    let path := logical (groups P) (pack c flag)
    ∃ n b, 0<n ∧ n≤2*Expand.cost mode u ∧
    (C7R6StackTable.run P c n).pc=d.tag (.exit b) ∧
    (∀ i<n, ∀ j, (C7R6StackTable.run P c i).pc≠d.tag (.exit j)) ∧
    (∀ i≤n, ∀ j, Bounded 1 (Groups.run ((groups P).take j) (path i))) ∧
    (∀ i≤n, ∀ j, (∀ z, j≠d.loc z) →
      path i (regIndex q 4 k (data (stack j)))=Stack.encode (base j)) ∧
    path n (regIndex q 4 k (data (stack (d.loc 0))))=Stack.encode (frame u) ∧
    path n (regIndex q 4 k (data (stack (d.loc 1))))=0 ∧
    path n (regIndex q 4 k (data (stack (d.loc (slot b)))))=
      F4EncodedPopGate.encode (Expand.result mode u) ∧
    path n (regIndex q 4 k (data (stack (d.loc (slot (!b))))))=0 := by
  intro P c path
  obtain ⟨n,b,lo,hi,final,alive⟩ := run (attached d next) base mode u
  have last : C7R6StackTable.run P c n =
      place d base (assign b (.done (frame u) (Expand.result mode u))) := final
  have frame_at (i : ℕ) : ∃ f, |f| ≤ 1 ∧ path i = pack (C7R6StackTable.run P c i) f := by
    cases i with
    | zero => exact ⟨flag,bound,rfl⟩
    | succ i => exact ⟨_,haltValue_bound _ _,logical_succ _ _ _ _⟩
  refine ⟨n,b,lo,hi,?_,?_,?_,?_,?_⟩
  · rw [last]; cases b <;> rfl
  · intro i hi j e
    obtain ⟨z,hz,r⟩ := alive i hi
    change C7R6StackTable.run P c i = _ at r
    rw [r] at e
    have eq : z.tag=.exit j := d.tag.injective e
    rw [eq] at hz
    contradiction
  · intro i _ j
    obtain ⟨f,hf,r⟩ := frame_at i
    rw [r]
    exact (prefix_properties _ _ _ hf j).1
  · intro i hi j out
    obtain ⟨f,_,r⟩ := frame_at i
    rw [r,pack_stack]
    rcases hi.eq_or_lt with e|lt
    · subst i
      rw [last]
      exact congrArg Stack.encode (other _ _ _ out)
    obtain ⟨z,_,h⟩ := alive i lt
    change C7R6StackTable.run P c i = _ at h
    rw [h]
    exact congrArg Stack.encode (other _ _ _ out)
  · obtain ⟨f,_,r⟩ := frame_at n
    rw [r,last]
    simp only [pack_stack,place,local_read]
    cases b <;> exact ⟨rfl,rfl,rfl,rfl⟩

end Coconut.F3CoefficientRun.FrameTable

namespace Coconut.F3CoefficientRun.ProductBlock

/-! Four calls of the native TM2 compiler, sharing nine arbitrary stack
slots. The two restored operands stay put. The ports named save, out,
keep are rewired between calls by the finite labels alone. A distinct
no-edit transition executes each return branch of ProductCell.request. -/

open Turing C7R6StackTable
open NativeStackCompiler (Bank Heads boolCodec wire store entry encode Segment)
open NoPECoefficientMultiplyCarry (Port Reg ports)
open ProductCell (Word product firstTicks)

set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

abbrev Copy := NoPECoefficientFactorCopy.table
abbrev Times := NoPECoefficientMultiplyOuter.table
abbrev Local := Fin 9 → Word

set_option backward.isDefEq.respectTransparency false in
inductive Part where | ca | cx | ml | mr
  deriving DecidableEq, Fintype

inductive Address where
  | copy (side : Bool) (u : NativeStackCompiler.PC Copy)
  | mul (side : Bool) (u : NativeStackCompiler.PC Times)
  | jump (j : Part)
  | out
  deriving Fintype

structure Site (q k : ℕ) where
  lane : Fin 9 ↪ Fin k
  pc : Address ↪ Fin q

variable {q k : ℕ}

def slot : Part → Port → Fin 9
  | .ca, .x => 4 | .ca, .y => 5 | .ca, .save => 2 | .ca, .out => 0 | .ca, .keep => 3
  | .cx, .x => 4 | .cx, .y => 6 | .cx, .save => 3 | .cx, .out => 1 | .cx, .keep => 7
  | .ml, .x => 4 | .ml, .y => 2 | .ml, .save => 7 | .ml, .out => 8 | .ml, .keep => 5
  | .mr, .x => 5 | .mr, .y => 3 | .mr, .save => 7 | .mr, .out => 8 | .mr, .keep => 6

def port (d : Site q k) (j : Part) : Port ↪ Fin k where
  toFun z := d.lane (slot j z)
  inj' := by
    intro i u e
    have h := d.lane.injective e
    cases j <;> cases i <;> cases u <;> first | rfl | contradiction

def pair (r : Bool) := if r then Part.cx else Part.ca
def side (r : Bool) := if r then Part.mr else Part.ml

def cp (d : Site q k) (r : Bool) : NativeStackCompiler.PC Copy ↪ Fin q where
  toFun a := d.pc (.copy r a)
  inj' := fun _ _ e => (Address.copy.inj (d.pc.injective e)).2

def mp (d : Site q k) (r : Bool) : NativeStackCompiler.PC Times ↪ Fin q where
  toFun a := d.pc (.mul r a)
  inj' := fun _ _ e => (Address.mul.inj (d.pc.injective e)).2

def ret (d : Site q k) (j : Part) (_ : Reg) := d.pc (.jump j)

def first : Part → Address
  | .ca => .copy false (entry Copy .scan NoPECoefficientFactorCopy.reg)
  | .cx => .copy true (entry Copy .scan NoPECoefficientFactorCopy.reg)
  | .ml => .mul false (entry Times none NoPECoefficientFactorCopy.reg)
  | .mr => .mul true (entry Times none NoPECoefficientFactorCopy.reg)

def after : Part → Address
  | .ca => first .cx
  | .cx => first .ml
  | .ml => first .mr
  | .mr => .out

def code (d : Site q k) (next : Program q 4 k) : Address → Heads k → Option (Rule q 4 k)
  | .copy r u, top => some (NativeStackCompiler.rule boolCodec Copy (port d (pair r))
      (cp d r) (ret d (pair r)) u top)
  | .mul r u, top => some (NativeStackCompiler.rule boolCodec Times (port d (side r))
      (mp d r) (ret d (side r)) u top)
  | .jump j, _ => some ⟨d.pc (after j),fun _ => .keep⟩
  | .out, top => next.table (d.pc .out) top

noncomputable def attach (d : Site q k) (next : Program q 4 k) : Program q 4 k :=
  ⟨Function.extend d.pc (code d next) next.table⟩

def Installed (d : Site q k) (P : Program q 4 k) :=
  ∀ i, i ≠ Address.out → P.table (d.pc i) = code d P i

theorem attached (d : Site q k) (next : Program q 4 k) : Installed d (attach d next) := by
  intro i h
  unfold attach
  rw [show (⟨Function.extend d.pc (code d next) next.table⟩ : Program q 4 k).table (d.pc i) =
    code d next i from d.pc.injective.extend_apply _ _ _]
  cases i <;> first | rfl | contradiction

theorem exit_unchanged (d : Site q k) (next : Program q 4 k) :
    (attach d next).table (d.pc .out) = next.table (d.pc .out) :=
  d.pc.injective.extend_apply (code d next) next.table .out

theorem elsewhere (d : Site q k) (next : Program q 4 k) (i : Fin q)
    (off : ∀ z, d.pc z ≠ i) : (attach d next).table i = next.table i :=
  Function.extend_apply' _ _ _ (by rintro ⟨z,e⟩; exact off z e)

noncomputable def file (d : Site q k) (base : Bank k) (f : Local) : Bank k :=
  Function.extend d.lane (fun i => wire boolCodec (f i)) base

@[simp] theorem file_read (d : Site q k) (base : Bank k) (f : Local) (i : Fin 9) :
    file d base f (d.lane i) = wire boolCodec (f i) :=
  d.lane.injective.extend_apply _ _ _

theorem file_off (d : Site q k) (base : Bank k) (f : Local) (i : Fin k)
    (off : ∀ z, d.lane z ≠ i) : file d base f i = base i :=
  Function.extend_apply' _ _ _ (by rintro ⟨z,e⟩; exact off z e)

theorem mounted (d : Site q k) (j : Part) (base : Bank k) (f g : Local) (s : Port → Word)
    (take : ∀ i, s i = g (slot j i))
    (skip : ∀ a, (∀ i, slot j i ≠ a) → f a = g a) :
    store boolCodec (port d j) (file d base f) s = file d base g := by
  funext i
  by_cases h : ∃ u, port d j u = i
  · obtain ⟨u,rfl⟩ := h
    rw [NativeStackCompiler.store_at,take]
    exact (file_read d base g (slot j u)).symm
  have ext (u) : port d j u ≠ i := fun e => h ⟨u,e⟩
  rw [NativeStackCompiler.store_away _ _ _ _ _ ext]
  by_cases e : ∃ a, d.lane a = i
  · obtain ⟨a,rfl⟩ := e
    rw [file_read,file_read,skip a (fun u eq => ext u (congrArg d.lane eq))]
  have other (u) : d.lane u ≠ i := fun z => e ⟨u,z⟩
  rw [file_off _ _ _ _ other,file_off _ _ _ _ other]

noncomputable def pos (d : Site q k) (base : Bank k) (a : Address) (f : Local) :
    Config q 4 k := ⟨d.pc a,file d base f⟩

/-- Each constructor covers one local transition. Bounds on the
number of table steps are imposed separately at every transition. -/
inductive Steps (d : Site q k) (P : Program q 4 k) :
    Config q 4 k → Config q 4 k → ℕ → ℕ → Prop where
  | idle {x} : Steps d P x x 0 0
  | one {x y t} (lo : 0 < t) (hi : t ≤ 16) (run_eq : run P x t = y)
      (live : ∀ j < t, (∃ z, z ≠ Address.out ∧ (run P x j).pc = d.pc z) ∧ ¬ halted P (run P x j))
      (outside : ∀ j ≤ t, ∀ i, (∀ u, d.lane u ≠ i) → (run P x j).stacks i = x.stacks i) :
      Steps d P x y 1 t
  | join {x y z n m t u} : Steps d P x y n t → Steps d P y z m u → Steps d P x z (n+m) (t+u)

def Path (d : Site q k) (P : Program q 4 k) (x y : Config q 4 k) (n : ℕ) : Prop :=
  ∃ t, Steps d P x y n t

variable {d : Site q k} {P : Program q 4 k} {x y z : Config q 4 k} {n m t : ℕ}

theorem Path.join (a : Path d P x y n) (b : Path d P y z m) : Path d P x z (n+m) := by
  obtain ⟨i,u⟩ := a
  obtain ⟨j,v⟩ := b
  exact ⟨i+j,u.join v⟩

theorem jump (h : Installed d P) (base : Bank k) (j : Part) (f : Local) :
    Path d P (pos d base (.jump j) f) (pos d base (after j) f) 1 := by
  have eq : run P (pos d base (.jump j) f) 1 = pos d base (after j) f := by
    rw [run_succ,run_zero]
    simp only [C7R6StackTable.step,instruction,pos,h (.jump j) (by simp),code,Act.apply]
  refine ⟨1,.one (by decide) (by decide) eq ?_ ?_⟩
  · intro i hi
    obtain rfl : i=0 := by omega
    refine ⟨⟨.jump j,by simp,rfl⟩,?_⟩
    simp [halted,instruction,pos,h (.jump j) (by simp),code]
  intro i hi a _
  rcases show i=0 ∨ i=1 by omega with rfl|rfl
  · rfl
  rw [eq]; rfl

/-- Native labels, including the half-decoded bit, are finite.
Refine each actual TM2 step before concatenating the step intervals. -/
theorem native {Λ : Type} (M : NativeStackCompiler.Table Port Bool Λ Reg)
    (j : Part) (labels : NativeStackCompiler.PC M ↪ Fin q)
    (inside : ∀ a, ∃ z, z ≠ Address.out ∧ labels a = d.pc z)
    (inst : NativeStackCompiler.Installed boolCodec M (port d j) labels (ret d j) P)
    (bound : ∀ a, NativeStackCompiler.primitiveCount (M a) ≤ 8)
    (base : Bank k)
    {u v : NativeStackCompiler.State Port Bool Λ Reg} {r : ℕ}
    (h : NativeStackCompiler.follow M u r = some v) :
    Path d P (encode boolCodec M (port d j) labels (ret d j) base u)
      (encode boolCodec M (port d j) labels (ret d j) base v) r := by
  induction r generalizing v with
  | zero => cases Option.some.inj h; exact ⟨0,.idle⟩
  | succ r ih =>
    rw [NativeStackCompiler.follow_succ] at h
    cases e : NativeStackCompiler.follow M u r with
    | none => rw [e] at h; cases h
    | some w =>
      rw [e,Option.bind_some] at h
      obtain ⟨i,lo,hi,go,last,off⟩ :=
        NativeStackCompiler.step_sim boolCodec (ret d j) inst bound base h
      refine (ih e).join ⟨i,.one lo hi go ?_ ?_⟩
      · intro a ha
        obtain ⟨⟨b,eq⟩,l⟩ := last a ha
        obtain ⟨z,zok,zt⟩ := inside b
        exact ⟨⟨z,zok,eq.trans zt⟩,l⟩
      exact fun l hl b out => off l hl b (fun u => out (slot j u))

theorem copyTrace (s : NoPECoefficientFactorCopy.State) (r : ℕ) :
    NativeStackCompiler.follow Copy s r = NoPECoefficientFactorCopy.run r s := by
  induction r generalizing s with
  | zero => rfl
  | succ r ih =>
    rw [NativeStackCompiler.follow_succ,ih,NoPECoefficientFactorCopy.run_add]
    cases NoPECoefficientFactorCopy.run r s <;> simp [NoPECoefficientFactorCopy.run,Copy]

theorem mulTrace (s : Mul.State) (r : ℕ) :
    NativeStackCompiler.follow Times s r = Mul.run r s := by
  induction r generalizing s with
  | zero => rfl
  | succ r ih =>
    rw [NativeStackCompiler.follow_succ,ih,NoPECoefficientMultiplyOuter.run_add]
    cases Mul.run r s <;> simp [Mul.run,Times]

theorem copyCost (i : NoPECoefficientFactorCopy.PC) :
    NativeStackCompiler.primitiveCount (Copy i) ≤ 8 := by
  cases i <;> decide

theorem timesCost (i : NoPECoefficientMultiplyOuter.Label) :
    NativeStackCompiler.primitiveCount (Times i) ≤ 8 := by
  have eq (s : NoPECoefficientMultiplyOuter.Instr) :
      NativeStackCompiler.primitiveCount s = NoPECoefficientMultiplyOuter.primitiveCount s := by
    induction s <;> simp_all only [NativeStackCompiler.primitiveCount,
      NoPECoefficientMultiplyOuter.primitiveCount]
  rw [eq]
  exact NoPECoefficientMultiplyOuter.bounded_table i

theorem copy (h : Installed d P) (base : Bank k) (r : Bool)
    (a x y : Word) (f g : Local)
    (input : ∀ i, ports [] [] x a y i = f (slot (pair r) i))
    (output : ∀ i, ports [] a.reverse x a y i = g (slot (pair r) i))
    (preserve : ∀ z, (∀ i, slot (pair r) i ≠ z) → f z = g z) :
    Path d P (pos d base (first (pair r)) f) (pos d base (.jump (pair r)) g)
      (NoPECoefficientFactorCopy.clock a) := by
  have go := native (P:=P) (d:=d) Copy (pair r) (cp d r)
    (fun u => ⟨.copy r u,by simp,rfl⟩)
    (fun u top => congrFun (h (.copy r u) (by simp)) top)
    copyCost (file d base f) ((copyTrace _ _).trans (NoPECoefficientFactorCopy.reaches a x y))
  have s := mounted d (pair r) base f f _ input (fun _ _ => rfl)
  have t := mounted d (pair r) base f g _ output preserve
  change Path d P ⟨d.pc (.copy r (entry Copy .scan NoPECoefficientFactorCopy.reg)),
    store boolCodec (port d (pair r)) (file d base f) (ports [] [] x a y)⟩
    ⟨d.pc (.jump (pair r)),store boolCodec (port d (pair r)) (file d base f)
      (ports [] a.reverse x a y)⟩ _ at go
  rw [s,t] at go
  cases r <;> exact go

theorem times (h : Installed d P) (base : Bank k) (r : Bool)
    (a x : Word) (f g : Local)
    (input : ∀ i, ports [] x [] [] a.reverse i = f (slot (side r) i))
    (output : ∀ i, ports (product a x) x [] [] [] i = g (slot (side r) i))
    (preserve : ∀ z, (∀ i, slot (side r) i ≠ z) → f z = g z) :
    Path d P (pos d base (first (side r)) f) (pos d base (.jump (side r)) g)
      (Mul.clock x a.reverse []) := by
  have go := native (P:=P) (d:=d) Times (side r) (mp d r)
    (fun u => ⟨.mul r u,by simp,rfl⟩)
    (fun u top => congrFun (h (.mul r u) (by simp)) top)
    timesCost (file d base f) ((mulTrace _ _).trans (Mul.multiply a.reverse x).1)
  have s := mounted d (side r) base f f _ input (fun _ _ => rfl)
  have t := mounted d (side r) base f g _ output preserve
  change Path d P ⟨d.pc (.mul r (entry Times none NoPECoefficientFactorCopy.reg)),
    store boolCodec (port d (side r)) (file d base f) (ports [] x [] [] a.reverse)⟩
    ⟨d.pc (.jump (side r)),store boolCodec (port d (side r)) (file d base f)
      (ports (product a x) x [] [] [])⟩ _ at go
  rw [s,t] at go
  cases r <;> exact go

def nine (a b c d e f g h i : Word) (k : Fin 9) : Word :=
  match k.val with
  | 0 => a | 1 => b | 2 => c | 3 => d | 4 => e
  | 5 => f | 6 => g | 7 => h | _ => i

def input (a x low old : Word) : Local := nine a x low old [] [] [] [] []
def output (a x low old : Word) : Local :=
  nine a x low old (product a low) (product x old) [] [] []

/-- The two copies place the reversed words in lanes 5 and 6. The
first multiplier consumes lane 5, freeing it as the second output.
The two multiplier scratch lanes 7 and 8 are shared and end empty. -/
theorem products (h : Installed d P) (base : Bank k) (a x low old : Word) :
    Path d P (pos d base (first .ca) (input a x low old))
      (pos d base .out (output a x low old)) (firstTicks a x low old) := by
  let f : Local := nine a x low old [] a.reverse [] [] []
  let g : Local := nine a x low old [] a.reverse x.reverse [] []
  let v : Local := nine a x low old (product a low) [] x.reverse [] []
  have c := copy h base false a low old (input a x low old) f (by intro i; cases i <;> rfl)
    (by intro i; cases i <;> rfl) (by
      intro z e
      fin_cases z
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · exact (e .y rfl).elim
      · rfl
      · rfl
      · rfl)
  have b := copy h base true x old [] f g (by intro i; cases i <;> rfl)
    (by intro i; cases i <;> rfl) (by
      intro z e
      fin_cases z
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · exact (e .y rfl).elim
      · rfl
      · rfl)
  have l := times h base false a low g v (by intro i; cases i <;> rfl)
    (by intro i; cases i <;> rfl) (by
      intro z e
      fin_cases z
      · rfl
      · rfl
      · rfl
      · rfl
      · exact (e .x rfl).elim
      · exact (e .keep rfl).elim
      · rfl
      · rfl
      · rfl)
  have r := times h base true x old v (output a x low old) (by intro i; cases i <;> rfl)
    (by intro i; cases i <;> rfl) (by
      intro z e
      fin_cases z
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · exact (e .x rfl).elim
      · exact (e .keep rfl).elim
      · rfl
      · rfl)
  rw [show firstTicks a x low old =
    NoPECoefficientFactorCopy.clock a + (1 + (NoPECoefficientFactorCopy.clock x +
    (1 + (Mul.clock low a.reverse [] + (1 + (Mul.clock old x.reverse [] + 1)))))) by
      unfold firstTicks; omega]
  exact c.join ((jump h base .ca f).join (b.join ((jump h base .cx g).join
    (l.join ((jump h base .ml v).join (r.join (jump h base .mr (output a x low old))))))))


theorem Steps.bounds (s : Steps d P x y n t) :
    n ≤ t ∧ t ≤ 16*n ∧ run P x t = y ∧
      (∀ j < t, (∃ z, z ≠ Address.out ∧ (run P x j).pc = d.pc z) ∧ ¬ halted P (run P x j)) ∧
      ∀ j ≤ t, ∀ i, (∀ u, d.lane u ≠ i) → (run P x j).stacks i = x.stacks i := by
  induction s with
  | idle =>
    refine ⟨le_rfl,le_rfl,rfl,by simp,?_⟩
    intro j h i _
    obtain rfl := Nat.eq_zero_of_le_zero h
    rfl
  | one lo hi hit live ext => exact ⟨lo,hi,hit,live,ext⟩
  | @join x y z n m t u _ _ a b =>
    obtain ⟨lt,ht,e,l,f⟩ := a
    obtain ⟨lu,hu,g,r,h⟩ := b
    refine ⟨by omega,by omega,by rw [run_add,e,g],?_,?_⟩
    · intro i hi
      by_cases eq : i < t
      · exact l _ eq
      rw [show i=t+(i-t) by omega,run_add,e]
      exact r _ (by omega)
    intro i hi j off
    by_cases eq : i ≤ t
    · exact f _ eq _ off
    rw [show i=t+(i-t) by omega,run_add,e,h _ (by omega) j off,← e]
    exact f _ le_rfl _ off

/-- Input-independent addresses, including in a larger caller.
The exit belongs to the caller. No command at that label has fired. -/
theorem physical (d : Site q k) (next : Program q 4 k) (base : Bank k) (a x low old : Word) :
    let P := attach d next
    let c := pos d base (first .ca) (input a x low old)
    let y := pos d base .out (output a x low old)
    let n := firstTicks a x low old
    ∃ t, Steps d P c y n t ∧ n ≤ t ∧ t ≤ 16*n ∧ run P c t = y ∧
      (∀ i < t, (run P c i).pc ≠ d.pc .out) ∧
      Groups.run (NativeStackCompiler.passes P t) (pack c 0) = pack y 0 ∧
      ∀ j ≤ 3*t,
        let u := Groups.run ((NativeStackCompiler.passes P t).take j) (pack c 0)
        ScaleBounds.Bounded 1 u ∧ u (regIndex q 4 k carrier) = 1 ∧
        (∀ i, u (regIndex q 4 k (data i)) = values (run P c (j/3)) 0 i) ∧
        ∀ i, (∀ z, d.lane z ≠ i) →
          u (regIndex q 4 k (data (stack i))) = Stack.encode (base i) := by
  intro P c y n
  obtain ⟨t,s⟩ := products (attached d next) base a x low old
  obtain ⟨lo,hi,e,l,keep⟩ := s.bounds
  have live (i) (h : i<t) : ¬ halted P (run P c i) := (l i h).2
  have done : run P c t = y := e
  refine ⟨t,s,lo,hi,done,?_,by rw [NativeStackCompiler.passes_run P c t live,done],?_⟩
  · intro i hi eq
    obtain ⟨z,other,hz⟩ := (l i hi).1
    exact other (d.pc.injective (hz.symm.trans eq))
  intro j hj
  rw [NativeStackCompiler.partial_groups P c t j live hj]
  intro u
  obtain ⟨bound,unit⟩ := prefix_properties P (run P c (j/3)) 0 (by simp) (j%3)
  have same := NativeStackCompiler.inside P (run P c (j/3)) (j%3) (by omega)
  refine ⟨bound,unit,same,?_⟩
  intro i off
  rw [show u (regIndex q 4 k (data (stack i))) = _ from same (stack i)]
  change Stack.encode ((run P c (j/3)).stacks i) = _
  exact congrArg Stack.encode ((keep (j/3) (by omega) i off).trans (file_off _ _ _ i off))

noncomputable def site : Site (Fintype.card Address) 9 :=
  ⟨Function.Embedding.refl _,(Fintype.equivFin Address).toEmbedding⟩

noncomputable def program : Program (Fintype.card Address) 4 9 :=
  attach site ⟨fun _ _ => none⟩

/-- Only strict internal labels are overlaid. In particular, a caller
can supply the erase instruction at the return label. -/
def inside (d : Site q k) (i : Fin q) : Prop :=
  ∃ z, z ≠ Address.out ∧ i = d.pc z

theorem exit_free (d : Site q k) : ¬ inside d (d.pc .out) := by
  rintro ⟨z,h,e⟩
  exact h (d.pc.injective e.symm)

noncomputable def overlay (d : Site q k) (host : ParallelStore.Table q 4 k)
    (next : Program q 4 k) : ParallelStore.Table q 4 k := by
  classical
  exact ParallelStore.install host (attach d next) (inside d)

theorem overlays (d : Site q k) (host : ParallelStore.Table q 4 k) (next : Program q 4 k) :
    ParallelStore.On (overlay d host next) (attach d next) (inside d) ∧
      (overlay d host next).code (d.pc .out) = host.code (d.pc .out) := by
  classical
  exact ⟨ParallelStore.installed _ _ _,ParallelStore.install_off _ _ _ (exit_free d)⟩

/-- Replay in a common parallel table after disjoint installations.
The input slots, both product words and all bypassed stack encodings
refer to that single run. Each local step covers at most 48 groups. -/
theorem parallel {host : ParallelStore.Table q 4 k} (d : Site q k)
    (next : Program q 4 k) (agree : ParallelStore.On host (attach d next) (inside d))
    (base : Bank k) (a x low old : Word) :
    let P := attach d next
    let c := pos d base (first .ca) (input a x low old)
    let y := pos d base .out (output a x low old)
    let n := firstTicks a x low old
    ∃ t, Steps d P c y n t ∧ n ≤ t ∧ (ParallelStore.steps host t).length = 3*t ∧
      3*t ≤ 48*n ∧ ParallelStore.Walk host (run P c) t ∧ run P c t = y ∧
      (∀ i < t, (run P c i).pc ≠ d.pc .out) ∧
      Groups.run (ParallelStore.steps host t) (pack c 0) = pack y 0 ∧
      ∀ j ≤ 3*t,
        let u := Groups.run ((ParallelStore.steps host t).take j) (pack c 0)
        ScaleBounds.Bounded 1 u ∧ u (regIndex q 4 k carrier) = 1 ∧
        (∀ i, u (regIndex q 4 k (data i)) = values (run P c (j/3)) 0 i) ∧
        ∀ i, (∀ z, d.lane z ≠ i) →
          u (regIndex q 4 k (data (stack i))) = Stack.encode (base i) := by
  intro P c y n
  obtain ⟨t,s,lo,hi,e,early,_,pre⟩ := physical d next base a x low old
  have stay : ∀ i < t, inside d (run P c i).pc ∧ ¬ halted P (run P c i) := s.bounds.2.2.2.1
  have go := ParallelStore.inherited agree c t stay
  refine ⟨t,s,lo,ParallelStore.length _ _,?_,go,e,early,?_,?_⟩
  · change 3*t ≤ 48*firstTicks a x low old
    omega
  · exact (ParallelStore.at_exit agree c t stay).trans (congrArg (fun z => pack z 0) e)
  intro j hj
  rw [ParallelStore.replay agree (NativeStackCompiler.passes P) rfl (fun _ => rfl)
    c t (fun i h => (stay i h).1) 0 j]
  exact pre j hj

end Coconut.F3CoefficientRun.ProductBlock

namespace Coconut.F3CoefficientRun.ProductBlock

/-! Count each instruction tree once. In particular the product state's
unbounded stack data never enter the cardinality of Address. -/
open NoPECoefficientMultiplyCarry (Port Reg)
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

abbrev Offset {Λ : Type} (M : NativeStackCompiler.Table Port Bool Λ Reg) :=
  (i : Λ) × Fin (NativeStackCompiler.span (M i))

theorem pc_card {Λ : Type} [Fintype Λ]
    (M : NativeStackCompiler.Table Port Bool Λ Reg) :
    Fintype.card (NativeStackCompiler.PC M) =
      Fintype.card (Offset M) * (36 * 3) := by
  change Fintype.card (Offset M × Reg × Option Bool) = _
  rw [Fintype.card_prod, Fintype.card_prod,
    show Fintype.card Reg = 36 by decide,
    show Fintype.card (Option Bool) = 3 by decide]

theorem copy_card : Fintype.card (NativeStackCompiler.PC Copy) = 1404 := by
  rw [pc_card, show Fintype.card (Offset Copy) = 13 by decide]

theorem times_card : Fintype.card (NativeStackCompiler.PC Times) = 3564 := by
  rw [pc_card, show Fintype.card (Offset Times) = 33 by decide]

abbrev Rep (X Y : Type) := (Bool × X) ⊕ (Bool × Y) ⊕ Part ⊕ Unit

def repEquiv : Address ≃ Rep (NativeStackCompiler.PC Copy)
    (NativeStackCompiler.PC Times) where
  toFun
    | .copy b u => .inl (b,u)
    | .mul b u => .inr (.inl (b,u))
    | .jump j => .inr (.inr (.inl j))
    | .out => .inr (.inr (.inr ()))
  invFun
    | .inl (b,u) => .copy b u
    | .inr (.inl (b,u)) => .mul b u
    | .inr (.inr (.inl j)) => .jump j
    | .inr (.inr (.inr _)) => .out
  left_inv a := by cases a <;> rfl
  right_inv a := by
    rcases a with ⟨b,u⟩ | ⟨b,u⟩ | j | ⟨⟩ <;> rfl

theorem rep_card (X Y : Type) [Fintype X] [Fintype Y] :
    Fintype.card (Rep X Y) =
      2 * Fintype.card X + (2 * Fintype.card Y + (4 + 1)) := by
  simp only [Rep, Fintype.card_sum, Fintype.card_prod, Fintype.card_bool,
    show Fintype.card Part = 4 by decide,
    show Fintype.card Unit = 1 by decide]

theorem address_card : Fintype.card Address = 9941 := by
  rw [Fintype.card_congr repEquiv, rep_card, copy_card, times_card]

end Coconut.F3CoefficientRun.ProductBlock

namespace Coconut.F3CoefficientRun.FrontSpace

/-! One local address space for the D.3 and F.3 front end.
D counts labels before the handoff. Take D = dCount Q once the
fixed endpoint library size Q is chosen. The reservations below
are explicit capacities, independent of the reader bound. The
number of Reg coordinates is computed after the two blocks are
combined. In particular, the branch flags see *all* stack heads. -/

open C7R6StackTable
noncomputable section

def dCount (Q : ℕ) : ℕ :=
  16 + 4096 + 2*D3MomentRecordTape.Configured.Floor.Physical.Standalone.count +
    (104*(Q+5)+31) + 2

def q (D : ℕ) := D + 2^80
abbrev k := 185

/-- Prefix reserved for the ratio bank and its three local flags. -/
def R (a : ℕ) := a+3
def J (D a : ℕ) := R a + width (q D) 4 k + 64

/-- Offsets between the countdown and the pulse space. No part of
the temporary frame needs a persistent address in this layout. -/
def E (C D a : ℕ) := C+31+J D a
def S (C D a : ℕ) := E C D a+29
def U (C D a : ℕ) := S C D a+512

theorem extent (C D a : ℕ) :
    U C D a+32 = C+2+(602+J D a) := by
  unfold U S E
  omega

theorem slots (D a : ℕ) :
    J D a = R a + (2+q D+7*k+q D*5^k) + (18+14+32) := by
  unfold J width branches
  rw [show (4:ℕ)+1 = 5 from rfl]
  omega

/-- A slice in a larger address space, possibly starting at zero. -/
def slice {n m : ℕ} (b : ℕ) (fit : b+m ≤ n) : Fin m ↪ Fin n where
  toFun i := ⟨b+i.val,by omega⟩
  inj' := by
    intro i j h
    have e : b+i.val=b+j.val := congrArg Fin.val h
    exact Fin.ext (Nat.add_left_cancel e)

variable {C D a N : ℕ}

/-- Single injection of the entire front into any sufficiently
large caller. N may be instantiated *after* J has been determined. -/
def embed (fit : C+2+(602+J D a) ≤ N) : Fin (J D a) ↪ Fin N :=
  slice (C+31) (by omega)

def ratio (D a : ℕ) : Fin (R a) ↪ Fin (J D a) := slice 0 (by unfold J; omega)
def regs (D a : ℕ) : Fin (width (q D) 4 k) ↪ Fin (J D a) :=
  slice (R a) (by unfold J; omega)
def tmp (D a : ℕ) : Fin 64 ↪ Fin (J D a) :=
  slice (R a + width (q D) 4 k) le_rfl

def reg (fit : C+2+(602+J D a) ≤ N) : Reg (q D) 4 k ↪ Fin N :=
  ((regIndex (q D) 4 k).toEmbedding.trans (regs D a)).trans (embed fit)

theorem intervals (fit : C+2+(602+J D a) ≤ N) (i : Fin (R a))
    (x : Reg (q D) 4 k) (j : Fin 64) :
    C+30 < (embed fit (ratio D a i)).val ∧
    (embed fit (ratio D a i)).val < (reg fit x).val ∧
    (reg fit x).val < (embed fit (tmp D a j)).val ∧
    (embed fit (tmp D a j)).val < E C D a ∧ U C D a+32 ≤ N := by
  have e := (regIndex (q D) 4 k x).isLt
  rw [extent]
  change C+30 < C+31+(0+i.val) ∧
    C+31+(0+i.val) < C+31+(R a+(regIndex (q D) 4 k x).val) ∧
    C+31+(R a+(regIndex (q D) 4 k x).val) < C+31+(R a+width (q D) 4 k+j.val) ∧
    C+31+(R a+width (q D) 4 k+j.val) < E C D a ∧ _
  unfold E
  unfold J at fit ⊢
  omega

/-- The first four stacks are reserved before the eleven D.3 ports. -/
def main : Fin 11 ↪ Fin k := slice 4 (by decide)
def dStack : Fin 89 ↪ Fin k := slice 0 (by decide)
def fStack : Fin 96 ↪ Fin k := slice 89 (by decide)
def dTag (D : ℕ) : Fin D ↪ Fin (q D) := slice 0 (by unfold q; omega)

def flags (D : ℕ) (exit : Bool) : Bool ↪ Fin (q D) where
  toFun s := ⟨D+(if exit then 2 else 0)+(if s then 1 else 0),by
    unfold q
    split_ifs <;> omega⟩
  inj' := by
    intro x y h
    have e := congrArg Fin.val h
    cases x <;> cases y <;> simp at e ⊢

def entryIndex (i : Fin 7) : ℕ :=
  if 1 ≤ i.val ∧ i.val ≤ 3 then 7+i.val else 165+i.val

def entry (D : ℕ) : PackedEntry.Site (q D) k where
  tag := flags D false
  cells := {
    toFun := fun i => ⟨entryIndex i,by unfold entryIndex k; split <;> omega⟩
    inj' := by
      intro i j h
      have e : entryIndex i = entryIndex j := congrArg Fin.val h
      unfold entryIndex at e
      split_ifs at e <;> apply Fin.ext <;> omega }

def exit (D : ℕ) : PackedExit.Site (q D) k where
  tag := flags D true
  cells := slice (89+62) (by decide)

theorem handoff (D : ℕ) :
    ((entry D).tag false).val = D ∧ ((entry D).tag true).val = D+1 ∧
    ((exit D).tag false).val = D+2 ∧ ((exit D).tag true).val = D+3 ∧
    (entry D).cells 1 = main 4 ∧ (entry D).cells 2 = main 5 ∧
    (entry D).cells 3 = main 6 ∧ (entry D).cells 4 = fStack 80 :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem separate (i : Fin D) (j : Fin 89) (b : Bool) (t : Fin 96) :
    dTag D i ≠ (entry D).tag b ∧ dTag D i ≠ (exit D).tag b ∧
    dStack j ≠ fStack t := by
  refine ⟨?_,?_,?_⟩ <;> intro eq
  · have h : 0+i.val = D+0+(if b then 1 else 0) := congrArg Fin.val eq
    omega
  · have h : 0+i.val = D+2+(if b then 1 else 0) := congrArg Fin.val eq
    omega
  · have h : 0+j.val = 89+t.val := congrArg Fin.val eq
    omega

/-- The terminal label test and the three unmodified D.3 port words
are exactly the observations consumed by the first group. -/
theorem terminal {c : Config (q D) 4 k} {u : Inlet.Port} :
    PackedEntry.terminal (entry D) c u ↔
      c.pc.val = D ∧ c.stacks (main 4) = u.scale ∧
      c.stacks (main 5) = u.nodes ∧ c.stacks (main 6) = u.weights := by
  unfold PackedEntry.terminal
  rw [Fin.ext_iff]
  rfl

theorem at_first {c : Config (q D) 4 k} {u : Inlet.Port}
    (tag : c.pc.val = D) (scale : c.stacks (main 4) = u.scale)
    (nodes : c.stacks (main 5) = u.nodes) (weights : c.stacks (main 6) = u.weights)
    (v : ℝ) :
    let l := PackedEntry.bank (entry D)
    let b := PackedEntry.placed (entry D) c
    ProductInit.Port l (pack c v) u ∧ pack c v (l 5) = 1 ∧
    ProductInit.pass l (pack c v) = pack b v ∧ b.pc.val = D+1 ∧
    b.stacks (fStack 80) = ((ProductSweep.tape [[true]]).map ProductInit.cell) ∧
    (∀ j, b.stacks (dStack j) = c.stacks (dStack j)) ∧
    (∀ j, j ≠ 80 → b.stacks (fStack j) = c.stacks (fStack j)) := by
  have h : PackedEntry.terminal (entry D) c u := terminal.mpr ⟨tag,scale,nodes,weights⟩
  obtain ⟨port,on⟩ := PackedEntry.read h v
  refine ⟨port,on,PackedEntry.pass h.1 v,rfl,?_,?_,?_⟩
  · exact Function.update_self (fStack 80) _ c.stacks
  · intro j
    have neq : dStack j ≠ fStack 80 := by
      intro eq
      have e : 0+j.val = 89+(80 : Fin 96).val := congrArg Fin.val eq
      omega
    exact Function.update_of_ne neq _ _
  · intro j hj
    exact Function.update_of_ne (fStack.injective.ne hj) _ _

theorem at_exit {c : Config (q D) 4 k} {m x w : ProductCell.Word} {s : Bool}
    (tag : c.pc.val = D+2+(if s then 1 else 0))
    (marks : c.stacks (fStack 63) = m.map F4EncodedPopGate.glyph)
    (acc : c.stacks (fStack 64) = x.map F4EncodedPopGate.glyph)
    (scale : c.stacks (fStack 65) = w.map F4EncodedPopGate.glyph)
    (v : ℝ) :
    Release.Read (PackedExit.bank (exit D)) (pack c v) m x w s := by
  exact PackedExit.read (d := exit D) (c := c) (m := m) (x := x) (w := w) (s := s)
    ⟨Fin.ext tag,marks,acc,scale⟩ v

/-- A label window starts after the handoff and both signed returns.
The four framing stacks and nine product stacks are disjoint from
each other, from the row engine, and from the stored source frames. -/
def frame (D : ℕ) : FrameTable.Site (q D) k where
  tag := FrameTable.tagIndex.trans (slice (D+4) (by unfold q; omega))
  loc := (slice 9 (show 9+4 ≤ 96 by decide)).trans fStack

def mulIndex : ProductBlock.Address ↪ Fin 9941 :=
  (Fintype.equivFinOfCardEq ProductBlock.address_card).toEmbedding

def prod (D : ℕ) : ProductBlock.Site (q D) k where
  pc := mulIndex.trans (slice (D+23) (by unfold q; omega))
  lane := (slice 0 (show 0+9 ≤ 96 by decide)).trans fStack

def rowPort : Fin 8 ↪ Fin k := (slice 36 (show 36+8 ≤ 96 by decide)).trans fStack
def rowPC (D : ℕ) : Fin (2^23) ↪ Fin (q D) := slice (D+2^24) (by unfold q; omega)
def signedPair {n : ℕ} (b : ℕ) (fit : b+2 ≤ n) : Bool ↪ Fin n where
  toFun s := ⟨b+(if s then 1 else 0),by split <;> omega⟩
  inj' := by
    intro i j h
    have e := congrArg Fin.val h
    cases i <;> cases j <;> simp at e ⊢

def rowRet (D : ℕ) : Bool ↪ Fin (q D) := signedPair (D+2^24+2^23) (by unfold q; omega)

theorem label_order (D : ℕ) (s b : Bool) (i : FrameTable.Tag)
    (a : ProductBlock.Address) (j : Fin (2^23)) :
    ((entry D).tag s).val < ((exit D).tag b).val ∧
    ((exit D).tag b).val < ((frame D).tag i).val ∧
    ((frame D).tag i).val < ((prod D).pc a).val ∧
    ((prod D).pc a).val < (rowPC D j).val ∧
    (rowPC D j).val < (rowRet D s).val := by
  change D+0+(if s then 1 else 0) < D+2+(if b then 1 else 0) ∧
    D+2+(if b then 1 else 0) < D+4+(FrameTable.tagIndex i).val ∧
    D+4+(FrameTable.tagIndex i).val < D+23+(mulIndex a).val ∧
    D+23+(mulIndex a).val < D+2^24+j.val ∧
    D+2^24+j.val < D+2^24+2^23+(if s then 1 else 0)
  split_ifs <;> omega

theorem stack_order (D : ℕ) (i : Fin 89) (a : Fin 9) (j : Fin 4)
    (r : Fin 8) (b : Fin 14) :
    (dStack i).val < ((prod D).lane a).val ∧
    ((prod D).lane a).val < ((frame D).loc j).val ∧
    ((frame D).loc j).val < (rowPort r).val ∧
    (rowPort r).val < (fStack 44).val ∧
    (fStack 61).val < ((exit D).cells b).val ∧
    ((exit D).cells b).val < ((entry D).cells 4).val := by
  change 0+i.val < 89+(0+a.val) ∧ 89+(0+a.val) < 89+(9+j.val) ∧
    89+(9+j.val) < 89+(36+r.val) ∧ 89+(36+r.val) < 133 ∧
    150 < 151+b.val ∧ 151+b.val < 169
  omega

end
end Coconut.F3CoefficientRun.FrontSpace

namespace Coconut.F3CoefficientRun.FrontSpace

/-! Install the initial write, the frame reader and the product block
together in a caller-supplied parallel table. The two reader exits and
the product return stay available to the caller. The initial write at
the D.3 return uses the two-symbol literal [1,2] and has exactly the
effect of ProductInit.pass on the whole packed vector. -/
open C7R6StackTable
open ParallelStore (Table RuleX Short Walk)
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

variable {D : ℕ}
abbrev Host (D : ℕ) := Table (q D) 4 k
abbrev Aux (D : ℕ) := Program (q D) 4 k

def init (D : ℕ) : RuleX (q D) 4 k where
  pc := (entry D).tag true
  write i := if i = (entry D).cells 4 then ⟨[1,2],.empty⟩ else ⟨[],.copy i⟩

def reading (D : ℕ) (i : Fin (q D)) : Prop :=
  ∃ t, FrameTable.live t = true ∧ i = (frame D).tag t

def reader (P : Host D) (A : Aux D) : Host D := by
  classical
  exact ParallelStore.install P (FrameTable.attach (frame D) A) (reading D)

def pair (P : Host D) (A : Aux D) := ProductBlock.overlay (prod D) (reader P A) A

def mount (P : Host D) (A : Aux D) : Host D where
  code i h := if i=(entry D).tag false then some (init D) else (pair P A).code i h

theorem ranges (i : Fin (q D)) :
    (reading D i → D+4 ≤ i.val ∧ i.val < D+23) ∧
    (ProductBlock.inside (prod D) i → D+23 ≤ i.val ∧ i.val < D+9964) := by
  constructor
  · rintro ⟨t,_,rfl⟩
    change D+4 ≤ D+4+(FrameTable.tagIndex t).val ∧ D+4+(FrameTable.tagIndex t).val < _
    omega
  · rintro ⟨t,_,rfl⟩
    change D+23 ≤ D+23+(mulIndex t).val ∧ D+23+(mulIndex t).val < _
    omega

theorem others (P : Host D) (A : Aux D) (i : Fin (q D))
    (ne : i ≠ (entry D).tag false) (nr : ¬reading D i)
    (np : ¬ProductBlock.inside (prod D) i) :
    (mount P A).code i = P.code i := by
  classical
  funext h
  simp only [mount,pair,ProductBlock.overlay,reader,ParallelStore.install,
    if_neg ne,if_neg np,if_neg nr]

theorem outside (P : Host D) (A : Aux D) (i : Fin (q D))
    (off : i.val < D ∨ D+9964 ≤ i.val) : (mount P A).code i = P.code i := by
  obtain ⟨a,b⟩ := ranges i
  apply others
  · intro e
    have z : i.val = D := congrArg Fin.val e
    omega
  · intro e
    have := a e
    omega
  · intro e
    have := b e
    omega

theorem preserves (P : Host D) (A : Aux D) (j : Fin D) (i : Fin (2^23)) (z : Bool) :
    let T := mount P A
    T.code (dTag D j) = P.code (dTag D j) ∧
    T.code (rowPC D i) = P.code (rowPC D i) ∧
    T.code (rowRet D z) = P.code (rowRet D z) := by
  refine ⟨outside P A _ (.inl ?_),outside P A _ (.inr ?_),outside P A _ (.inr ?_)⟩
  · change 0+j.val < D
    omega
  · change D+9964 ≤ D+2^24+i.val
    omega
  · change D+9964 ≤ D+2^24+2^23+(if z then 1 else 0)
    omega

theorem installed (P : Host D) (A : Aux D) :
    let T := mount P A
    ParallelStore.On T (FrameTable.attach (frame D) A) (reading D) ∧
    ParallelStore.On T (ProductBlock.attach (prod D) A) (ProductBlock.inside (prod D)) := by
  classical
  constructor
  · intro i hi h
    have low := (ranges i).1 hi
    have ne : i ≠ (entry D).tag false := by
      intro e
      have w : i.val = D := congrArg Fin.val e
      omega
    have np : ¬ProductBlock.inside (prod D) i := by
      intro e
      have := (ranges i).2 e
      omega
    simp only [mount,pair,ProductBlock.overlay,reader,ParallelStore.install,
      if_neg ne,if_neg np,if_pos hi]
  · intro i hi h
    have low := (ranges i).2 hi
    have ne : i ≠ (entry D).tag false := by
      intro e
      have w : i.val = D := congrArg Fin.val e
      omega
    simp only [mount,pair,ProductBlock.overlay,ParallelStore.install,if_neg ne,if_pos hi]

theorem calls (P : Host D) (A : Aux D) (b : Bool) :
    let T := mount P A
    T.code ((frame D).tag (.exit b)) = P.code ((frame D).tag (.exit b)) ∧
    T.code ((prod D).pc .out) = P.code ((prod D).pc .out) := by
  have f : ((frame D).tag (.exit b)).val = D+4+(FrameTable.tagIndex (.exit b)).val := rfl
  have p : ((prod D).pc .out).val = D+23+(mulIndex .out).val := rfl
  constructor
  · apply others
    · intro e
      have h : ((frame D).tag (.exit b)).val = D := congrArg Fin.val e
      omega
    · rintro ⟨t,ht,e⟩
      have et := (frame D).tag.injective e
      subst t
      contradiction
    · intro e
      have := (ranges _).2 e
      omega
  · apply others
    · intro e
      have h : ((prod D).pc .out).val = D := congrArg Fin.val e
      omega
    · intro e
      have := (ranges _).1 e
      omega
    · exact ProductBlock.exit_free _

theorem short {H : ℕ} {P : Host D} (base : Short P H) (A : Aux D) :
    Short (mount P A) (max 2 H) := by
  classical
  have r : Short (reader P A) (max 1 H) := ParallelStore.installed_short base _ _
  have p : Short (pair P A) (max 1 (max 1 H)) := ParallelStore.installed_short r _ _
  intro b i
  by_cases h : b.1=(entry D).tag false
  · simp only [ParallelStore.edit,ParallelStore.decode,mount,if_pos h,init]
    split <;> simp
  · simpa only [ParallelStore.edit,ParallelStore.decode,mount,if_neg h] using
      (p b i).trans (show max 1 (max 1 H) ≤ max 2 H by omega)

theorem init_file (D : ℕ) (b : ParallelStore.Bank 4 k) :
    (fun i => ((init D).write i).read b) =
      Function.update b ((entry D).cells 4) ((ProductSweep.tape [[true]]).map ProductInit.cell) := by
  funext i
  by_cases e : i = (entry D).cells 4
  · subst i
    rw [Function.update_self]
    simp only [init,if_true]
    rfl
  · rw [Function.update_of_ne e]
    simp only [init,if_neg e]
    rfl

theorem initial (P : Host D) (A : Aux D) (c : Config (q D) 4 k)
    (endTag : c.pc = (entry D).tag false) :
    let T := mount P A
    let out := PackedEntry.placed (entry D) c
    ParallelStore.next T c = out ∧ ¬halted T.control c ∧
    (ParallelStore.bundle T).length = 3 ∧
    Groups.run (ParallelStore.bundle T) (pack c 0) =
      ProductInit.pass (PackedEntry.bank (entry D)) (pack c 0) ∧
    (∀ j, let v := Groups.run ((ParallelStore.bundle T).take j) (pack c 0)
      (∀ i, |v i| ≤ 1) ∧ v (regIndex (q D) 4 k carrier) = 1) ∧
    ∀ j < 3, ∀ i, Groups.run ((ParallelStore.bundle T).take j) (pack c 0)
      (regIndex (q D) 4 k (data i)) = values c 0 i := by
  intro T out
  have hit : T.code c.pc (fun i => (c.stacks i).head?) = some (init D) := by
    simp only [T,mount,if_pos endTag]
  obtain ⟨st,live,run⟩ := ParallelStore.write_at (b := c.stacks) hit
  rw [init_file] at st run
  rw [PackedEntry.pass endTag]
  exact ⟨st,live,ParallelStore.bundle_length _,run,
    ParallelStore.all_prefix _ _ _ (by simp),ParallelStore.visible _ _⟩

end
end Coconut.F3CoefficientRun.FrontSpace

namespace Coconut.F3CoefficientRun.FrontSpace
open C7R6StackTable
open FrameTable (assign place)
noncomputable section
variable {D : ℕ}

/-- Direct argument for the row machine's internal/return separation. -/
theorem row_separate (i : Fin (2^23)) (s : Bool) :
    rowPC D i ≠ rowRet D s := by
  intro e
  have h : D+2^24+i.val = D+2^24+2^23+(if s then 1 else 0) := congrArg Fin.val e
  omega

/-- Transfer a framed read to the common table, preserving the exact
input, exit side and all physical prefixes. The length only bounds the
execution and does not select the iteration count. -/
theorem read_run (P : Host D) (A : Aux D) (base : ParallelStore.Bank 4 k)
    (mode : Bool) (u : ProductCell.Word) :
    let T := mount P A
    let d := FrontSpace.frame D
    let M := FrameTable.attach d A
    let c := place d base (assign false (.start mode (F4ReciprocalBitStream.frame u)))
    let x := run M c
    ∃ n b, 0<n ∧ n≤2*Expand.cost mode u ∧ ParallelStore.Walk T x n ∧
      x n = place d base (assign b (.done (F4ReciprocalBitStream.frame u)
        (Expand.result mode u))) ∧
      (∀ j<n, ∀ z, (x j).pc ≠ d.tag (.exit z)) ∧
      (ParallelStore.steps T n).length = 3*n ∧
      Groups.run (ParallelStore.steps T n) (pack c 0) = pack (x n) 0 ∧
      ∀ j ≤ 3*n,
        let v := Groups.run ((ParallelStore.steps T n).take j) (pack c 0)
        (∀ i, |v i| ≤ 1) ∧ v (regIndex (q D) 4 k carrier) = 1 ∧
        (∀ i, v (regIndex (q D) 4 k (data i)) = values (x (j/3)) 0 i) ∧
        ∀ i, (∀ a, i≠d.loc a) → v (regIndex (q D) 4 k (data (stack i))) =
          Stack.encode (base i) := by
  intro T d M c x
  have ins : FrameTable.Installed d M := FrameTable.attached _ _
  obtain ⟨n,b,lo,hi,last,early⟩ := FrameTable.run ins base mode u
  have stay (j : ℕ) (hj : j<n) : reading D (x j).pc ∧ ¬halted M (x j) := by
    obtain ⟨z,live,e⟩ := early j hj
    change x j = place d base z at e
    rw [e]
    refine ⟨⟨z.tag,live,rfl⟩,?_⟩
    simp only [halted,instruction,place,ins _ live,reduceCtorEq,not_false_eq_true]
  have walk := ParallelStore.inherited (installed P A).1 c n stay
  obtain ⟨out,pre⟩ := ParallelStore.physical walk
  refine ⟨n,b,lo,hi,walk,last,?_,ParallelStore.length _ _,out,?_⟩
  · intro j hj z h
    obtain ⟨t,live,e⟩ := early j hj
    change x j = place d base t at e
    rw [e] at h
    have f : t.tag = .exit z := d.tag.injective h
    rw [f] at live
    contradiction
  · intro j hj v
    obtain ⟨box,one,view⟩ := pre j hj
    refine ⟨box,one,view,?_⟩
    intro i off
    refine (view (stack i)).trans ?_
    change Stack.encode ((x (j/3)).stacks i) = _
    apply congrArg Stack.encode
    rcases (show j/3 ≤ n by omega).eq_or_lt with e|e
    · change x n = _ at last
      rw [e,last]
      exact FrameTable.other _ _ _ off
    · obtain ⟨t,_,eq⟩ := early _ e
      change x (j/3) = place d base t at eq
      rw [eq]
      exact FrameTable.other _ _ _ off

end
end Coconut.F3CoefficientRun.FrontSpace

namespace Coconut.F3CoefficientRun.FrontSpace
open C7R6StackTable
open ParallelStore (steps physical)
open D3MomentRecordTape.Configured
noncomputable section

variable {D n : ℕ} {P : Host D} {x : ℕ → Config (q D) 4 k}

theorem before (A : Aux D) (path : ParallelStore.Walk P x n)
    (internal : ∀ i<n, (x i).pc.val < D) : ParallelStore.Walk (mount P A) x n := by
  intro i hi
  obtain ⟨st,live⟩ := path i hi
  have eq := outside P A (x i).pc (Or.inl (internal i hi))
  constructor
  · rw [← st,ParallelStore.apply_next,ParallelStore.apply_next,eq]
  · simpa only [halted,instruction,ParallelStore.Table.control,eq] using live

/-- The D.3 prefix is replayed on the very table that writes the initial
polynomial. Every strict group prefix has the return coordinate zero.
The first arm, the valuation of the three tapes and the successor of
Resident.fetch refer to the same state. The final three groups are
charged to productInit, separately from the preceding 3*n groups. -/
theorem transfer {p : ℕ} {eps K : ℚ} (A : Aux D)
    (path : ParallelStore.Walk P x n) (internal : ∀ i<n, (x i).pc.val < D)
    (z : Routed.Digital.Executed.Pins p eps K) (round : Inlet.Tape)
    (halt : Routed.Digital.Executed.stopped z=true)
    (arrive : PackedEntry.terminal (entry D) (x n)
      ((RecordRun.pins p eps K).output (Routed.Digital.Executed.view z))) :
    let T := mount P A
    let l := PackedEntry.bank (entry D)
    let u := (RecordRun.pins p eps K).output (Routed.Digital.Executed.view z)
    let v := pack (x 0) 0
    let w := Groups.run (steps T (n+1)) v
    ParallelStore.Walk T x n ∧ (steps T n).length = 3*n ∧ (steps T (n+1)).length = 3*n+3 ∧
    (∀ j < 3*n, let y := Groups.run ((steps T n).take j) v
      ScaleBounds.Bounded 1 y ∧ y (l 0) = 1 ∧ y (l 5) = 0 ∧
      ∀ i, y (regIndex (q D) 4 k (data i)) = values (x (j/3)) 0 i) ∧
    Groups.run (steps T n) v = pack (x n) 0 ∧ (pack (x n) 0) (l 5)=1 ∧
    Resident.fetch p eps K (.evaluation round z) =
      .tick (Resident.place (Resident.layout round z.1) (z.1.setup 12) (ProductPass.boot u)) ∧
    w = pack (PackedEntry.placed (entry D) (x n)) 0 ∧
    ProductInit.Port l w u ∧ w (l 4)=Stack.encode ((ProductSweep.tape [[true]]).map ProductInit.cell) ∧
    w (l 5)=0 ∧ w (l 6)=1 ∧ ScaleBounds.Bounded 1 w ∧
    ∀ i, i≠l 4 → i≠l 5 → i≠l 6 → w i=pack (x n) 0 i := by
  intro T l u v w
  have go := before A path internal
  obtain ⟨endpt,pre⟩ := physical go
  obtain ⟨read,armed⟩ := PackedEntry.read arrive 0
  have box : ScaleBounds.Bounded 1 (pack (x n) 0) :=
    (ParallelStore.all_prefix T (x n) 0 (by simp) 0).1
  obtain ⟨tick,res⟩ := ProductInit.boot z round halt read armed box
  have done : w = ProductInit.pass l (pack (x n) 0) := by
    unfold w v T
    rw [ParallelStore.steps_last,Groups.run_append,endpt]
    exact (initial P A (x n) arrive.1).2.2.2.1
  refine ⟨go,ParallelStore.length _ _,by rw [ParallelStore.length,Nat.mul_succ],
    ?_,endpt,armed,tick,done.trans (PackedEntry.pass arrive.1 0),?_⟩
  · intro j hj y
    obtain ⟨bound,one,view⟩ := pre j hj.le
    refine ⟨bound,one,?_,view⟩
    have ne : (x (j/3)).pc ≠ (entry D).tag false := by
      intro eq
      have h : (x (j/3)).pc.val = D := congrArg Fin.val eq
      exact (internal (j/3) (by omega)).ne h
    refine (view (C7R6StackTable.control ((entry D).tag false))).trans ?_
    simp [values,C7R6StackTable.control,Machine.oneHot,Ne.symm ne]
  · rw [done]
    exact res

end
end Coconut.F3CoefficientRun.FrontSpace
