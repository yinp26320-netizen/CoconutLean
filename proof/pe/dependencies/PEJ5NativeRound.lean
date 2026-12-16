import PEJ5NativeLayerTail

/-! Appendix J.1 and J.4–J.6. Native floor division on the two fields of
one scaled rational and the unary precision tape. All input bit widths
include any high padding actually supplied by the producer. -/
namespace CoconutDecember.PEJ5NativeRound

open PEJ5NativeLayerTail
open PEJ3CacheRoundCodes (RationalWord)

inductive Port
  | num | den | grid | out | stream | rem | divisor | z | rx | ry | rz | carry | tmp
  deriving DecidableEq

instance : Fintype Port :=
  ⟨{.num, .den, .grid, .out, .stream, .rem, .divisor, .z, .rx, .ry, .rz, .carry, .tmp},
    by intro a; cases a <;> decide⟩

def regs (num den grid out stream rem divisor z rx ry rz carry tmp : Tape) : Mem Port
  | .num => num
  | .den => den
  | .grid => grid
  | .out => out
  | .stream => stream
  | .rem => rem
  | .divisor => divisor
  | .z => z
  | .rx => rx
  | .ry => ry
  | .rz => rz
  | .carry => carry
  | .tmp => tmp

def unary (s : ℕ) : Tape := List.replicate s (some true)

def frame (w : RationalWord) (s : ℕ) (out : Tape) : Mem Port :=
  regs (Static.signed w.numerator) (Static.signed (false, w.denominator)) (unary s)
    out [] [] [] [] [] [] [] [] []

def work (w : RationalWord) (s : ℕ) (stream q r : List Bool) : Mem Port :=
  regs (Static.signed w.numerator) (Static.signed (false, w.denominator)) (unary s)
    (q.map some) (stream.map some) (field r) (field (w.denominator ++ [false]))
    [] [] [] [] [] []

def testBit : Option Cell → Bool
  | some (some _) => true
  | _ => false

def top : Option Cell → Bool
  | some (some b) => b
  | _ => false

def read (k : Port) (f : Bool → Cmd Port) : Cmd Port := .test k top (f true) (f false)

theorem read_run {m n : Mem Port} {k : Port} {f : Bool → Cmd Port}
    {b : Bool} {t : ℕ} (h : top (m k).head? = b)
    (run : Exec (f b) m n t) : Exec (read k f) m n (1+t) := by
  cases b
  · exact .no h run
  · exact .yes h run

theorem push_to {m n : Mem Port} {k : Port} {c : Cell}
    (h : Function.update m k (c :: m k) = n) : Exec (.push k c) m n 1 := by
  subst n
  exact .push _ _ _

theorem pop_to {m n : Mem Port} {k : Port}
    (h : Function.update m k (m k).tail = n) : Exec (.pop k) m n 1 := by
  subst n
  exact .pop _ _

end CoconutDecember.PEJ5NativeRound

namespace CoconutDecember.PEJ5NativeRound.Prep

open PEJ5NativeLayerTail
open PEJ3CacheRoundCodes (RationalWord)
open Function (update)
open private zeros_exec from PEJ5NativeLayerTail

local infixr:55 " ;;ₚ " => Cmd.seq

/-- Move the denominator bits aside while allocating one remainder bit
per input digit, including every high padding zero. -/
private def countDen : Cmd Port :=
  .loop .den testBit (read .den fun b =>
    .pop .den ;;ₚ .push .tmp (some b) ;;ₚ .push .rem (some false))

private def bank (w : RationalWord) (s : ℕ) (z d r v t : Tape) : Mem Port :=
  regs (Static.signed w.numerator) d (unary s) [] z r v [] [] [] [] [] t

private theorem countDen_exec (w : RationalWord) (s : ℕ) (z : Tape) (ds : List Bool)
    (r t : Tape) :
    Exec countDen (bank w s z (field ds) r [] t)
      (bank w s z [none] (List.replicate ds.length (some false) ++ r) []
        (ds.reverse.map some ++ t)) (5*ds.length+1) := by
  induction ds generalizing r t with
  | nil => exact .stop rfl
  | cons b ds ih =>
    have h := ih (some false :: r) (some b :: t)
    rw [show 5*(b :: ds).length+1 = 1+(1+(1+(1+1)))+(5*ds.length+1) by
      rw [List.length_cons]; omega]
    refine Exec.more (n := bank w s z (field ds) (some false :: r) [] (some b :: t))
      rfl (read_run (b := b) rfl ?_) ?_
    · refine Exec.seq (n := bank w s z (field ds) r [] t)
        (pop_to (by funext i; cases i <;> rfl)) ?_
      exact Exec.seq (n := bank w s z (field ds) r [] (some b :: t))
        (push_to (by funext i; cases i <;> rfl)) (push_to (by funext i; cases i <;> rfl))
    · rw [List.length_cons, List.replicate_add, List.reverse_cons, List.map_append,
        List.append_assoc, List.append_assoc]
      exact h

private def prepareDen : Cmd Port :=
  .pop .den ;;ₚ .push .rem none ;;ₚ countDen ;;ₚ
  .push .divisor none ;;ₚ .push .divisor (some false) ;;ₚ
  Static.restore .tmp .den .divisor ;;ₚ .push .den (some false)

private theorem prepareDen_exec (w : RationalWord) (s : ℕ) (xs : List Bool) :
    Exec prepareDen
      (bank w s (xs.map some) (Static.signed (false,w.denominator)) [] [] [])
      (work w s xs [] (List.replicate w.denominator.length false))
      (10*w.denominator.length+7) := by
  let d := w.denominator
  let B := bank w s (xs.map some)
  let r : Tape := List.replicate d.length (some false) ++ [none]
  let t := d.reverse.map some
  rw [show 10*w.denominator.length+7 = 1+(1+(5*d.length+1+
    (1+(1+(5*d.reverse.length+1+1))))) by rw [List.length_reverse]; unfold d; omega]
  refine Exec.seq (n := B (field d) [] [] []) (pop_to (by funext i; cases i <;> rfl)) ?_
  refine Exec.seq (n := B (field d) [none] [] []) (push_to (by funext i; cases i <;> rfl)) ?_
  have h := countDen_exec w s (xs.map some) d [none] []
  rw [List.append_nil] at h
  refine Exec.seq h ?_
  refine Exec.seq (n := B [none] r [none] t) (push_to (by funext i; cases i <;> rfl)) ?_
  refine Exec.seq (n := B [none] r [some false,none] t)
    (push_to (by funext i; cases i <;> rfl)) ?_
  refine Exec.seq (Static.restore_exec (a := Port.tmp) (b := .den) (c := .divisor)
    (by decide) (by decide) (by decide) _ d.reverse rfl) ?_
  apply push_to
  rw [List.reverse_reverse]
  funext i
  cases i <;> first | rfl | simp [work, B, bank, regs, r, d, field, Static.signed]

/-- Copy the scaled magnitude in most significant bit first order, with
the unary grid supplying exactly the trailing low zeros of the dividend. -/
private def dividend : Cmd Port :=
  Out.zeros .grid .tmp .stream (some true) ;;ₚ
  Static.copy .num .tmp .rx ;;ₚ .pop .rx ;;ₚ Read.flip .rx .stream ;;ₚ .pop .rx

private theorem dividend_exec (w : RationalWord) (s : ℕ) :
    Exec dividend (frame w s [])
      (bank w s ((w.numerator.2.reverse ++ List.replicate s false).map some)
        (Static.signed (false,w.denominator)) [] [] [])
      (7*s+2 + (9*w.numerator.2.length+12 + (1+(4*w.numerator.2.length+1+1)))) := by
  let m := update (frame w s []) Port.stream (List.replicate s (some false))
  have h := zeros_exec Port.grid Port.tmp Port.stream (by decide) (by decide) (by decide)
    (some true) s (frame w s []) rfl rfl
  change Exec _ _ (update _ _ (List.replicate s (some false) ++ [])) _ at h
  rw [List.append_nil] at h
  refine Exec.seq h ?_
  refine Exec.seq (Static.copy_exec Port.num Port.tmp Port.rx (by decide)
    (by decide) (by decide) w.numerator m rfl rfl rfl) ?_
  refine Exec.seq (n := update m Port.rx (field w.numerator.2))
    (pop_to (by funext i; cases i <;> rfl)) ?_
  refine Exec.seq (Read.flip_exec Port.rx Port.stream (by decide)
    w.numerator.2 _ [none] rfl rfl) ?_
  apply pop_to
  rw [List.map_append, List.map_replicate]
  funext i
  cases i <;> rfl

def code : Cmd Port := dividend ;;ₚ prepareDen

theorem run (w : RationalWord) (s : ℕ) :
    ∃ t, t ≤ 200*(w.numerator.2.length+w.denominator.length+s+1) ∧
      Exec code (frame w s []) (work w s (w.numerator.2.reverse ++ List.replicate s false)
        [] (List.replicate w.denominator.length false)) t := by
  refine ⟨_, ?_, Exec.seq (dividend_exec w s) (prepareDen_exec w s _)⟩
  omega

end CoconutDecember.PEJ5NativeRound.Prep

namespace CoconutDecember.PEJ5NativeRound.Div

open PEJ5NativeLayerTail
open PEJ3CacheRoundCodes (RationalWord)
open PEJ3BitSubtract (subtractBits subtract_spec value)
open PEJ3LongDivision (unsigned unsignedBits)
open private PEJ3LongDivision.extendDen PEJ3LongDivision.zeroLike PEJ3LongDivision.loop
  PEJ3LongDivision.step PEJ3LongDivision.selection PEJ3LongDivision.trim
  PEJ3LongDivision.trim_length PEJ3LongDivision.selection_length from PEJ3LongDivision
open private PEJ3SignedSubtract.align from PEJ3SignedSubtract
open private pass pass_run packed passClock scanClock from PEJ5NativeLayerTail

local infixr:55 " ;;ᵣ " => Cmd.seq

def pins : Arithmetic.Port ↪ Port where
  toFun
    | .x => .rem
    | .y => .divisor
    | .z => .z
    | .rx => .rx
    | .ry => .ry
    | .rz => .rz
    | .carry => .carry
  inj' := by intro u v h; cases u <;> cases v <;> first | rfl | cases h

def stage (w : RationalWord) (s : ℕ) (xs q rem : List Bool) (z : Tape) (diff : List Bool) : Mem Port :=
  regs (Static.signed w.numerator) (Static.signed (false, w.denominator)) (unary s)
    (q.map some) (xs.map some) (field rem) (field (w.denominator ++ [false]))
    z [] [] (diff.map some) [] []

private theorem same_align (x y : List Bool) (e : x.length = y.length) :
    PEJ3SignedSubtract.align x y = (x,y) := by
  induction x generalizing y with
  | nil => cases y with
    | nil => rfl
    | cons => simp at e
  | cons b xs ih =>
    cases y with
    | nil => simp at e
    | cons c ys =>
      simp only [List.length_cons, Nat.succ.injEq] at e
      rw [PEJ3SignedSubtract.align, ih ys e]

private theorem view (m : Mem Port) (a : Mem Arithmetic.Port) :
    overlay pins m a = regs (m .num) (m .den) (m .grid) (m .out) (m .stream)
      (a .x) (a .y) (a .z) (a .rx) (a .ry) (a .rz) (a .carry) (m .tmp) := by
  funext i
  cases i with
  | rem => exact overlay_at pins m a .x
  | divisor => exact overlay_at pins m a .y
  | z => exact overlay_at pins m a .z
  | rx => exact overlay_at pins m a .rx
  | ry => exact overlay_at pins m a .ry
  | rz => exact overlay_at pins m a .rz
  | carry => exact overlay_at pins m a .carry
  | _ => exact overlay_away pins m a (by intro k; cases k <;> decide)

/-- Compare and subtract on the restored equal-width operands. The spare
high bit is present on both tapes. The first result bit is the borrow. -/
def compareSub : Cmd Port := (pass (some false)).rename pins

theorem compareSub_run (w : RationalWord) (s : ℕ) (xs q x : List Bool)
    (hx : x.length = w.denominator.length + 1) :
    let d := subtractBits x (w.denominator ++ [false]) false
    Exec compareSub (work w s xs q x)
      (stage w s xs q x [some d.2] d.1.reverse) (21*x.length+11) := by
  let den := w.denominator ++ [false]
  have len : x.length = den.length := by simp [den,hx]
  have r := (pass_run (some false) x den).rename pins (work w s xs q x)
  rw [view, view, packed, same_align x den len] at r
  have ticks : passClock x.length den.length = 21*x.length+11 := by
    rw [← len, passClock, scanClock, max_self]; omega
  rw [ticks] at r
  exact r


private def drain (k : Port) := Cmd.loop k testBit (.pop k)

private theorem drain_diff (w : RationalWord) (s : ℕ) (xs q x diff : List Bool) :
    Exec (drain .rz) (stage w s xs q x [] diff) (stage w s xs q x [] []) (2*diff.length+1) := by
  induction diff with
  | nil => exact .stop rfl
  | cons a as ih =>
    rw [List.length_cons, show 2*(as.length+1)+1 = 1+1+(2*as.length+1) by omega]
    refine .more rfl (pop_to ?_) ih
    funext i; cases i <;> rfl

private theorem drain_rem (w : RationalWord) (s : ℕ) (xs q x diff : List Bool) :
    Exec (drain .rem) (stage w s xs q x [] diff) (stage w s xs q [] [] diff) (2*x.length+1) := by
  induction x with
  | nil => exact .stop rfl
  | cons a as ih =>
    rw [List.length_cons, show 2*(as.length+1)+1 = 1+1+(2*as.length+1) by omega]
    refine .more rfl (pop_to ?_) ih
    funext i; cases i <;> rfl

private theorem flip_rem (w : RationalWord) (s : ℕ) (xs q x : List Bool) :
    Exec (Read.flip .rem .rz) (stage w s xs q x [] [])
      (stage w s xs q [] [] x.reverse) (4*x.length+1) := by
  have run := Read.flip_exec Port.rem .rz (by decide) x (stage w s xs q x [] []) [none] rfl rfl
  have e : Function.update (Function.update (stage w s xs q x [] []) Port.rem [none]) Port.rz
      (x.reverse.map some ++ stage w s xs q x [] [] .rz) = stage w s xs q [] [] x.reverse := by
    change Function.update _ _ (x.reverse.map some ++ []) = _
    rw [List.append_nil]
    funext i; cases i <;> rfl
  rw [e] at run
  exact run

private def selectWord : Cmd Port :=
  .test .z top
    (.pop .z ;;ᵣ .push .out (some false) ;;ᵣ drain .rz ;;ᵣ Read.flip .rem .rz)
    (.pop .z ;;ᵣ .push .out (some true) ;;ᵣ drain .rem)

private theorem select_run (w : RationalWord) (s : ℕ) (xs q x diff : List Bool)
    (b : Bool) (len : diff.length = x.length) :
    ∃ t, t ≤ 6*x.length+5 ∧ Exec selectWord (stage w s xs q x [some b] diff.reverse)
      (stage w s xs ((!b) :: q) [] [] (if b then x else diff).reverse) t := by
  cases b with
  | false =>
    refine ⟨1+(1+(1+(2*x.length+1))), by omega, .no rfl
      (.seq (.pop _ _) (.seq (push_to ?_) (drain_rem w s xs (true::q) x diff.reverse)))⟩
    funext i; cases i <;> rfl
  | true =>
    refine ⟨1+(1+(1+((2*diff.reverse.length+1)+(4*x.length+1)))),
      by rw [List.length_reverse]; omega, .yes rfl
      (.seq (.pop _ _) (.seq (push_to ?_) (.seq (drain_diff w s xs (false::q) x diff.reverse)
        (flip_rem w s xs (false::q) x))))⟩
    funext i; cases i <;> rfl

private theorem trim_tail (x : List Bool) :
    x.reverse.tail.reverse = PEJ3LongDivision.trim x := by
  induction x with
  | nil => rfl
  | cons a xs ih =>
    cases xs with
    | nil => rfl
    | cons b bs =>
      have h : (b::bs).reverse ≠ [] := by simp
      have eq (u : List Bool) (hu : u ≠ []) : (u ++ [a]).tail = u.tail ++ [a] := by
        cases u with
        | nil => contradiction
        | cons => rfl
      rw [List.reverse_cons, eq _ h, List.reverse_append, ih]
      rfl

private def restore : Cmd Port := .pop .rz ;;ᵣ Read.flip .rz .rem

private theorem restore_run (w : RationalWord) (s : ℕ) (xs q x : List Bool) :
    ∃ t, t ≤ 4*x.length+2 ∧ Exec restore (stage w s xs q [] [] x.reverse)
      (work w s xs q (PEJ3LongDivision.trim x)) t := by
  let l := x.reverse.tail
  have r := Read.flip_exec Port.rz .rem (by decide) l (stage w s xs q [] [] l) [] rfl
    (by change l.map some = _; rw [List.append_nil])
  have e : Function.update (Function.update (stage w s xs q [] [] l) Port.rz []) Port.rem
      (l.reverse.map some ++ stage w s xs q [] [] l .rem) =
      work w s xs q (PEJ3LongDivision.trim x) := by
    rw [show l.reverse = PEJ3LongDivision.trim x from trim_tail x]
    funext i; cases i <;> rfl
  rw [e] at r
  refine ⟨1+(4*l.length+1), by simp [l]; omega, .seq (pop_to ?_) r⟩
  funext i
  cases i <;> try rfl
  change (x.reverse.map some).tail = l.map some
  simp [l]



/-- A shift, one restoring subtraction, quotient write, and removal
of the high guard. The input stream is most significant bit first. -/
def body : Cmd Port := read .stream fun b =>
  .pop .stream ;;ᵣ .push .rem (some b) ;;ᵣ compareSub ;;ᵣ selectWord ;;ᵣ restore

private theorem step_run (w : RationalWord) (s : ℕ) (b : Bool) (xs q r : List Bool)
    (hr : r.length = w.denominator.length) :
    let p := PEJ3LongDivision.step (w.denominator ++ [false]) b r
    p.2.length = w.denominator.length ∧
    ∃ t, t ≤ 60*(w.denominator.length+1) ∧
      Exec body (work w s (b::xs) q r) (work w s xs (p.1::q) p.2) t := by
  let x := b :: r
  let den := w.denominator ++ [false]
  let d := subtractBits x den false
  have hx : x.length = w.denominator.length+1 := by simp [x,hr]
  have hden : den.length = r.length+1 := by simp [den,hr]
  have hh : x.length = den.length := hden.symm
  have hl : d.1.length = x.length := (subtract_spec x den false hh).1
  have sel := PEJ3LongDivision.selection_length den b r hden
  constructor
  · change (PEJ3LongDivision.trim (PEJ3LongDivision.selection den b r).2).length = _
    rw [PEJ3LongDivision.trim_length, sel, hr]; omega
  obtain ⟨u, hu, eu⟩ := select_run w s xs q x d.1 d.2 hl
  obtain ⟨v, hv, ev⟩ := restore_run w s xs ((!d.2)::q) (if d.2 then x else d.1)
  have hsel : (if d.2 then x else d.1).length = r.length+1 := sel
  refine ⟨1+(1+(1+((21*x.length+11)+(u+v)))), by omega, ?_⟩
  refine read_run (b := b) rfl (.seq (.pop _ _) (.seq (push_to ?_)
    (.seq (compareSub_run w s xs q x hx) (.seq eu ev))))
  funext i; cases i <;> rfl

def code : Cmd Port := .loop .stream testBit body

private theorem loop_run (w : RationalWord) (s : ℕ) (xs q r : List Bool)
    (hr : r.length = w.denominator.length) :
    let p := PEJ3LongDivision.loop (w.denominator ++ [false]) xs q r
    ∃ t, t ≤ xs.length*(70*(w.denominator.length+1))+1 ∧
      Exec code (work w s xs q r) (work w s [] p.1 p.2) t := by
  induction xs generalizing q r with
  | nil => exact ⟨1, by simp, .stop rfl⟩
  | cons b xs ih =>
    let p := PEJ3LongDivision.step (w.denominator ++ [false]) b r
    obtain ⟨hp,u,hu,eu⟩ := step_run w s b xs q r hr
    obtain ⟨v,hv,ev⟩ := ih (p.1::q) p.2 hp
    refine ⟨1+u+v, ?_, .more rfl eu ev⟩
    rw [List.length_cons, Nat.succ_mul]; omega

private theorem extend_eq (xs : List Bool) : PEJ3LongDivision.extendDen xs = xs ++ [false] := by
  induction xs <;> simp [PEJ3LongDivision.extendDen, *]

private theorem zeros_eq (xs : List Bool) :
    PEJ3LongDivision.zeroLike xs = List.replicate xs.length false := by
  induction xs <;> simp [PEJ3LongDivision.zeroLike, List.replicate_succ, *]

theorem run (w : RationalWord) (s : ℕ) (xs : List Bool) :
    let p := unsigned xs w.denominator
    ∃ t, t ≤ xs.length*(70*(w.denominator.length+1))+1 ∧
      Exec code (work w s xs [] (List.replicate w.denominator.length false))
        (work w s [] p.quotient p.remainder) t := by
  have h := loop_run w s xs [] (List.replicate w.denominator.length false) (by simp)
  rw [← extend_eq, ← zeros_eq] at h
  rw [← zeros_eq]
  exact h

end CoconutDecember.PEJ5NativeRound.Div

namespace CoconutDecember.PEJ5NativeRound.Finish

open PEJ5NativeLayerTail
open PEJ3CacheRoundCodes (RationalWord)
open PEJ3SignedFloor (hasNonzero rippleBits)
open PEJ3WeightBitCost (trimBits trimBits_suffix trimBits_spec)

local infixr:55 " ;;ᶠ " => Cmd.seq

/-- The sign is present even for zero. High padding is removed before
deciding whether a negative sign should be emitted. -/
def result (negative : Bool) (q r : List Bool) : Tape :=
  let bs := trimBits (rippleBits (hasNonzero r && negative) q)
  ((negative && !bs.isEmpty) :: bs).map some

private def st (w : RationalWord) (s : ℕ) (out rem div carry tmp : Tape) : Mem Port :=
  regs (Static.signed w.numerator) (Static.signed (false,w.denominator)) (unary s)
    out [] rem div [] [] [] [] carry tmp

private def wipe : Cmd Port := .loop .divisor Option.isSome (.pop .divisor)

private theorem wipe_run (w : RationalWord) (s : ℕ) (out rem div : Tape) :
    Exec wipe (st w s out rem div [] []) (st w s out rem [] [] []) (2*div.length+1) := by
  induction div with
  | nil => exact .stop rfl
  | cons b bs ih =>
    rw [show 2*(b::bs).length+1 = 1+1+(2*bs.length+1) by
      simp only [List.length_cons]; omega]
    refine .more (by rfl) (pop_to ?_) ih
    funext k
    cases k <;> rfl

private def scanBody : Cmd Port :=
  read .rem fun b => read .carry fun a =>
    .pop .rem ;;ᶠ .pop .carry ;;ᶠ .push .carry (some (b || a))

private def scan : Cmd Port := .loop .rem testBit scanBody

private theorem scan_step (w : RationalWord) (s : ℕ) (out : Tape) (r : List Bool)
    (b a : Bool) :
    Exec scanBody (st w s out (field (b :: r)) [] [some a] [])
      (st w s out (field r) [] [some (b || a)] []) 5 := by
  refine read_run (b := b) (t := 4) (by rfl) ?_
  refine read_run (b := a) (t := 3) (by rfl) ?_
  refine .seq (.pop _ _) (.seq (.pop _ _) (push_to ?_))
  funext k
  cases k <;> rfl

private theorem scan_run (w : RationalWord) (s : ℕ) (out : Tape) (r : List Bool)
    (a : Bool) :
    Exec scan (st w s out (field r) [] [some a] [])
      (st w s out [none] [] [some (hasNonzero r || a)] []) (6*r.length+1) := by
  induction r generalizing a with
  | nil => exact .stop rfl
  | cons b r ih =>
    rw [show 6*(b::r).length+1 = 1+5+(6*r.length+1) by
      simp only [List.length_cons]; omega]
    rw [hasNonzero, Bool.or_assoc]
    exact .more (by rfl) (scan_step w s out r b a) (ih (b || a))

private def selectCarry : Cmd Port :=
  .pop .rem ;;ᶠ read .carry fun nonzero => read .num fun negative =>
    .pop .carry ;;ᶠ .push .carry (some (nonzero && negative))

private theorem selectCarry_run (w : RationalWord) (s : ℕ) (out : Tape) (nz : Bool) :
    Exec selectCarry (st w s out [none] [] [some nz] [])
      (st w s out [] [] [some (nz && w.numerator.1)] []) 5 := by
  refine .seq (t := 4) (.pop _ _) ?_
  refine read_run (b := nz) (t := 3) (by rfl) ?_
  refine read_run (b := w.numerator.1) (t := 2) (by rfl) ?_
  refine .seq (.pop _ _) (push_to ?_)
  funext k
  cases k <;> rfl

private def bumpBody : Cmd Port :=
  read .out fun b => read .carry fun c =>
    .pop .out ;;ᶠ .pop .carry ;;ᶠ .push .carry (some (b && c)) ;;ᶠ
      .push .tmp (some (xor b c))

private def bump : Cmd Port := .loop .out testBit bumpBody

private theorem bump_step (w : RationalWord) (s : ℕ) (q : List Bool) (t : Tape)
    (b c : Bool) :
    Exec bumpBody (st w s ((b::q).map some) [] [] [some c] t)
      (st w s (q.map some) [] [] [some (b && c)] (some (xor b c)::t)) 6 := by
  refine read_run (b := b) (t := 5) (by rfl) ?_
  refine read_run (b := c) (t := 4) (by rfl) ?_
  refine .seq (.pop _ _) (.seq (.pop _ _) (.seq (.push _ _ _) (push_to ?_)))
  funext k
  cases k <;> rfl

private def overflow : Cmd Port :=
  read .carry fun c =>
    .pop .carry ;;ᶠ (if c then .push .tmp (some true) else .skip)

private theorem overflow_run (w : RationalWord) (s : ℕ) (t : Tape) (c : Bool) :
    Exec overflow (st w s [] [] [] [some c] t)
      (st w s [] [] [] [] ((rippleBits c []).reverse.map some ++ t)) 3 := by
  refine read_run (b := c) (t := 2) (by rfl) ?_
  cases c
  · refine .seq (pop_to ?_) (.skip _)
    funext k
    cases k <;> rfl
  · refine .seq (.pop _ _) (push_to ?_)
    funext k
    cases k <;> rfl

private theorem bump_run (w : RationalWord) (s : ℕ) (q : List Bool) (c : Bool) (t : Tape) :
    ∃ mid ticks, ticks = 7*q.length+1 ∧
      Exec bump (st w s (q.map some) [] [] [some c] t) mid ticks ∧
      Exec overflow mid
        (st w s [] [] [] [] ((rippleBits c q).reverse.map some ++ t)) 3 := by
  induction q generalizing c t with
  | nil => exact ⟨_,1,rfl,.stop rfl,overflow_run w s t c⟩
  | cons b q ih =>
    obtain ⟨mid,_,rfl,run,done⟩ := ih (b && c) (some (xor b c)::t)
    refine ⟨mid,1+6+(7*q.length+1),by simp only [List.length_cons]; omega,
      .more (by rfl) (bump_step w s q t b c) run, ?_⟩
    simpa only [rippleBits, List.reverse_cons, List.map_append, List.append_assoc,
      List.map_cons, List.map_nil, List.cons_append, List.nil_append] using done

private def strip : Cmd Port :=
  .loop .tmp (fun c => c == some (some false)) (.pop .tmp)

private theorem strip_run (w : RationalWord) (s : ℕ) (xs : List Bool)
    (can : PEJ3BinaryWidths.Canonical xs) (n : ℕ) :
    Exec strip (st w s [] [] [] [] ((List.replicate n false ++ xs.reverse).map some))
      (st w s [] [] [] [] (xs.reverse.map some)) (2*n+1) := by
  induction n with
  | zero =>
    rcases can with rfl | ⟨low, rfl⟩
    · exact .stop rfl
    · rw [List.reverse_append]
      exact .stop rfl
  | succ n ih =>
    rw [List.replicate_succ, show 2*(n+1)+1 = 1+1+(2*n+1) by omega]
    refine .more (by rfl) (pop_to ?_) ih
    funext k
    cases k <;> rfl

private def transfer : Cmd Port :=
  .loop .tmp testBit (read .tmp fun b => .pop .tmp ;;ᶠ .push .out (some b))

private theorem transfer_run (w : RationalWord) (s : ℕ) (xs : List Bool) (out : Tape) :
    Exec transfer (st w s out [] [] [] (xs.map some))
      (st w s (xs.reverse.map some ++ out) [] [] [] []) (4*xs.length+1) := by
  induction xs generalizing out with
  | nil => exact .stop rfl
  | cons b xs ih =>
    rw [show 4*(b::xs).length+1 = 1+3+(4*xs.length+1) by
      simp only [List.length_cons]; omega]
    simp only [List.reverse_cons, List.map_append, List.append_assoc, List.map_cons,
      List.map_nil, List.cons_append, List.nil_append]
    refine .more (by rfl) ?_ (ih (some b :: out))
    refine read_run (b := b) (t := 2) (by rfl) ?_
    refine .seq (.pop _ _) (push_to ?_)
    funext k
    cases k <;> rfl

private def addSign : Cmd Port :=
  read .num fun neg =>
    .test .out testBit (.push .out (some neg)) (.push .out (some false))

private theorem sign_run (w : RationalWord) (s : ℕ) (xs : List Bool) :
    Exec addSign (st w s (xs.map some) [] [] [] [])
      (frame w s (((w.numerator.1 && !xs.isEmpty) :: xs).map some)) 3 := by
  refine read_run (b := w.numerator.1) (t := 2) (by rfl) ?_
  cases xs
  · refine .no (by rfl) (push_to ?_)
    funext k
    cases k <;> simp [st, frame, regs]
  · refine .yes (by rfl) (push_to ?_)
    funext k
    cases k <;> simp [st, frame, regs]

private def tidy : Cmd Port := strip ;;ᶠ transfer ;;ᶠ addSign

private theorem tidy_run (w : RationalWord) (s : ℕ) (bits : List Bool) :
    ∃ t, t ≤ 6*bits.length+5 ∧
      Exec tidy (st w s [] [] [] [] (bits.reverse.map some))
        (frame w s (((w.numerator.1 && !(trimBits bits).isEmpty) :: trimBits bits).map some)) t := by
  obtain ⟨n,eq⟩ := trimBits_suffix bits
  let xs := trimBits bits
  have h0 : bits.reverse.map some = (List.replicate n false ++ xs.reverse).map some := by
    simpa only [List.reverse_append, List.reverse_replicate, xs] using
      congrArg (fun l : List Bool => l.reverse.map some) eq
  have len : bits.length = xs.length+n := by
    simpa only [List.length_append, List.length_replicate, xs] using congrArg List.length eq
  have ht := transfer_run w s xs.reverse []
  rw [List.reverse_reverse, List.append_nil, List.length_reverse] at ht
  rw [h0]
  refine ⟨_, ?_, .seq (strip_run w s xs (trimBits_spec bits).2.1 n)
    (.seq ht (sign_run w s xs))⟩
  omega

/-- Clear the divisor, compute the floor correction, canonicalize the magnitude
and emit the unframed signed result. No input port is written. -/
def code : Cmd Port :=
  wipe ;;ᶠ .push .carry (some false) ;;ᶠ scan ;;ᶠ selectCarry ;;ᶠ bump ;;ᶠ overflow ;;ᶠ tidy

theorem run (w : RationalWord) (s : ℕ) (q r : List Bool) :
    ∃ t, t ≤ 200*(w.denominator.length+q.length+r.length+1) ∧
      Exec code (work w s [] q r) (frame w s (result w.numerator.1 q r)) t := by
  let d := field (w.denominator ++ [false])
  have wd := wipe_run w s (q.map some) (field r) d
  have hpush : Exec (.push .carry (some false)) (st w s (q.map some) (field r) [] [] [])
      (st w s (q.map some) (field r) [] [some false] []) 1 := by
    refine push_to ?_
    funext k
    cases k <;> rfl
  have hscan := scan_run w s (q.map some) r false
  rw [Bool.or_false] at hscan
  have hsel := selectCarry_run w s (q.map some) (hasNonzero r)
  obtain ⟨mid,t,eq,hb,ho⟩ := bump_run w s q (hasNonzero r && w.numerator.1) []
  rw [List.append_nil] at ho
  obtain ⟨time,ht,tid⟩ := tidy_run w s (rippleBits (hasNonzero r && w.numerator.1) q)
  have run := Exec.seq wd (.seq hpush (.seq hscan (.seq hsel (.seq hb (.seq ho tid)))))
  refine ⟨_, ?_, run⟩
  have step : (rippleBits (hasNonzero r && w.numerator.1) q).length ≤ q.length+1 :=
    (PEJ3SignedFloor.ripple_spec (hasNonzero r && w.numerator.1) q).2.2
  have len : d.length = w.denominator.length+2 := by simp [d, field]
  omega

end CoconutDecember.PEJ5NativeRound.Finish

namespace CoconutDecember.PEJ5NativeRound

open PEJ5NativeLayerTail
open PEJ5WindowMachineTime StoredFrames
open PEJ3BitSubtract (value)
open PEJ3CacheRoundCodes (RationalWord roundData roundData_correct CanonicalSigned)
open PEJ3BirthValueTape (decodeSigned)
open private reverseInto_eq prependZeros_eq copyBits_eq from PEJ3GridOperands

/-- The table is fixed independently of both operand lengths and the precision. -/
def program : Cmd Port := .seq Prep.code (.seq Div.code Finish.code)

/-- Total physical input cells including the two signs, both field
delimiters, high padding, and every marker on the unary grid. -/
def width (w : RationalWord) (s : ℕ) : ℕ :=
  w.numerator.2.length + w.denominator.length + s + 4

theorem width_eq (w : RationalWord) (s : ℕ) :
    width w s = (frame w s [] .num).length + (frame w s [] .den).length +
      (frame w s [] .grid).length := by
  simp [width, frame, regs, Static.signed, field, unary]
  omega

/-- This is exactly the unframed input of the lane writer. -/
def output (w : RationalWord) (s : ℕ) : Tape :=
  (signedBody (roundData (List.replicate s ()) w).1).map some

private theorem output_eq (w : RationalWord) (s : ℕ) :
    let xs := w.numerator.2.reverse ++ List.replicate s false
    let p := PEJ3LongDivision.unsigned xs w.denominator
    output w s = Finish.result w.numerator.1 p.quotient p.remainder := by
  have h : PEJ3GridOperands.prepare w.numerator.2 w.denominator (List.replicate s ()) [] =
      (w.numerator.2.reverse ++ List.replicate s false, w.denominator) := by
    simp [PEJ3GridOperands.prepare, reverseInto_eq, prependZeros_eq, copyBits_eq]
  unfold output roundData PEJ3BitDivision.divideGrid
  rw [h]
  rfl

theorem output_spec (w : RationalWord) (s : ℕ) (hd : 0 < value w.denominator) :
    ∃ z, output w s = (signedBody z).map some ∧ CanonicalSigned z ∧
      decodeSigned z = PEJ3BornWords.birthNum s w.getValue ∧
      z.2.length ≤ w.numerator.2.length + s + 1 := by
  have h := roundData_correct (List.replicate s ()) w hd
  exact ⟨_, rfl, h.2, by simpa only [List.length_replicate] using h.1, Width.round_length s w hd⟩

/-- Native transitions, including restoring both operand tapes, zero
padding from the unary tape, and disposal of all temporary cells. -/
theorem round_exec (w : RationalWord) (s : ℕ) (hd : 0 < value w.denominator) :
    ∃ t, t ≤ 700*(width w s)^2 ∧
      Exec program (frame w s []) (frame w s (output w s)) t := by
  let xs := w.numerator.2.reverse ++ List.replicate s false
  let p := PEJ3LongDivision.unsigned xs w.denominator
  obtain ⟨a,ha,ea⟩ := Prep.run w s
  obtain ⟨b,hb,eb⟩ := Div.run w s xs
  obtain ⟨c,hc,ec⟩ := Finish.run w s p.quotient p.remainder
  have len := (PEJ3LongDivision.unsigned_spec xs w.denominator hd).2.2
  have hq : p.quotient.length = xs.length := len.1
  have hr : p.remainder.length = w.denominator.length := len.2.1
  have hx : xs.length = w.numerator.2.length + s := by simp [xs]
  have hmul : xs.length * (70*(w.denominator.length+1)) ≤ 70*(width w s)^2 := by
    rw [pow_two, Nat.mul_left_comm 70]
    exact Nat.mul_le_mul (by unfold width; omega) (by unfold width; omega)
  have hw : width w s ≤ (width w s)^2 := by
    rw [pow_two]
    exact Nat.le_mul_of_pos_right _ (by unfold width; omega)
  refine ⟨a+(b+c), ?_, ?_⟩
  · unfold width at *
    omega
  · rw [output_eq]
    exact .seq ea (.seq eb ec)

theorem cost_cubic (w : RationalWord) (s : ℕ) :
    700*(width w s)^2 ≤ 700*(width w s)^3 := by
  apply Nat.mul_le_mul_left
  rw [show (3 : ℕ) = 2+1 by rfl, pow_succ]
  exact Nat.le_mul_of_pos_right _ (by unfold width; omega)

section Installed

set_option synthInstance.maxSize 512
set_option maxHeartbeats 1000000

open Turing MachineCost EntryMachine Schedule145
variable {d D : ℕ} {net : Fin D → I4.LayerWeights d}
variable {I W R Y C : Type}
variable [Fintype I] [Fintype W] [DecidableEq I] [DecidableEq W]
  [Fintype R] [Fintype Y] [Fintype C]

variable (cfg : Recognizer net) (entry : R) (resume : Option (Fin D) → Y)
  (init : Driver.CellStore C) (test : Driver.CellStore C → Bool)
  (pos : R → Driver.Code (Bank.Aux net I W) (Driver.Loop (Plan.Stage D (R ⊕ Y))) (Driver.CellStore C))
  (layer : Y → Driver.Code (Bank.Aux net I W) (Driver.Loop (Plan.Stage D (R ⊕ Y))) (Driver.CellStore C))

/-- Start at the caller's actual stack bank. Only the designated output
port differs at return, including when the input is signed zero. -/
theorem round_runs (p : Port ↪ W) (tags : Fin program.span ↪ Y)
    (ret : Driver.Addr (Driver.Loop (Plan.Stage D (R ⊕ Y))))
    (hcode : ∀ j, layer (tags j) = Native.instructions p program tags ret j)
    (m : Mem (Ports (Bank.Aux net I W))) (saved : Driver.CellStore C)
    (w : RationalWord) (s : ℕ) (hd : 0 < value w.denominator)
    (hin : m ∘ Native.ports p = frame w s []) :
    ∃ t, t ≤ 700*(width w s)^3 ∧
      Runs (Driver.machine cfg (Plan.layout cfg (Bank.assemble entry resume init test pos layer))).step
        ⟨some (Bank.layer (D := D) (R := R) (tags ⟨0,program.span_pos⟩)), (none,saved), m⟩
        ⟨some ret, (none,saved), Function.update m (Native.ports p .out) (output w s)⟩ t := by
  obtain ⟨t,ht,run⟩ := round_exec w s hd
  have h := Native.installed_runs cfg entry resume init test pos layer p program tags ret
    hcode m saved run
  have h0 : overlay (Native.ports p) m (frame w s []) = m := by
    rw [← hin, overlay_self]
  have h1 : frame w s (output w s) = Function.update (frame w s []) .out (output w s) := by
    funext k; cases k <;> rfl
  unfold Cmd.atPC at h
  rw [h1, ← overlay_write, h0] at h
  exact ⟨t, ht.trans (cost_cubic w s), h⟩

open PEJ3AffineToBirthCache (affineCoordinate affineCoordinate_spec)
open PEJ5FramedRowAndCache (fractionOf fractionOf_positive)
open LayerFrames (normalizeLane)

/-- The two source fields belong to the very same affine product that
`normalizeLane` uses. The affine computation and installation of the code
are caller responsibilities. The normalized numerator is ready for
`Out` without a delimiter, and the caller still owns the unary grid. -/
theorem scaled_runs (p : Port ↪ W) (tags : Fin program.span ↪ Y)
    (ret : Driver.Addr (Driver.Loop (Plan.Stage D (R ⊕ Y))))
    (hcode : ∀ j, layer (tags j) = Native.instructions p program tags ret j)
    (m : Mem (Ports (Bank.Aux net I W))) (saved : Driver.CellStore C)
    (inverse centered : RationalWord) (s : ℕ)
    (hi : 0 < value inverse.denominator) (hc : 0 < value centered.denominator) :
    let scaled := affineCoordinate (d := 1) (fun _ => inverse) (fun _ => centered) (fractionOf 0)
    m ∘ Native.ports p = frame scaled.word s [] →
      ∃ t, t ≤ 700*(width scaled.word s)^3 ∧
        Runs (Driver.machine cfg (Plan.layout cfg (Bank.assemble entry resume init test pos layer))).step
          ⟨some (Bank.layer (D := D) (R := R) (tags ⟨0,program.span_pos⟩)), (none,saved), m⟩
          ⟨some ret, (none,saved), Function.update m (Native.ports p .out)
            ((signedBody (normalizeLane s inverse centered).word.numerator).map some)⟩ t := by
  intro scaled hin
  have hd := (affineCoordinate_spec (d := 1) (fun _ => inverse) (fun _ => centered)
    (fractionOf 0) (fun _ => hi) (fun _ => hc) (fractionOf_positive _)).1
  exact round_runs cfg entry resume init test pos layer p tags ret hcode m saved scaled.word s hd hin

end Installed

/-- Pin layout for the scalar socket used by the layer unroller. Its
four public tapes are distinct from all nine private stacks. -/
def socket : Port ↪ Link.RoundPin ⊕ Fin 9 where
  toFun
    | .num => .inl .num
    | .den => .inl .den
    | .grid => .inl .grid
    | .out => .inl .out
    | .stream => .inr 0
    | .rem => .inr 1
    | .divisor => .inr 2
    | .z => .inr 3
    | .rx => .inr 4
    | .ry => .inr 5
    | .rz => .inr 6
    | .carry => .inr 7
    | .tmp => .inr 8
  inj' := by intro i j h; cases i <;> cases j <;> first | rfl | cases h

/-- The scale panel supplies a common bound on each field and the grid.
The conversion charges both signs and both delimiters even at zero. -/
theorem socket_exec {g B : ℕ} {w : RationalWord} (hd : 0 < value w.denominator)
    (hw : LayerOutputResidual.Fits w B) (hg : g ≤ B) :
    ∃ ticks ≤ 11200*(B+1)^3, Exec (program.rename socket)
      (Link.roundInput (Fin 9) g w) (Link.roundOutput (Fin 9) g w) ticks := by
  obtain ⟨t,ht,run⟩ := round_exec w g hd
  have h := run.rename socket (Link.roundInput (Fin 9) g w)
  have h0 : overlay socket (Link.roundInput (Fin 9) g w) (frame w g []) =
      Link.roundInput (Fin 9) g w := by
    have e : frame w g [] = Link.roundInput (Fin 9) g w ∘ socket := by
      funext k; cases k <;> rfl
    rw [e, overlay_self]
  have h1 : frame w g (output w g) = Function.update (frame w g []) .out (output w g) := by
    funext k; cases k <;> rfl
  have h2 : Function.update (Link.roundInput (Fin 9) g w) (socket .out) (output w g) =
      Link.roundOutput (Fin 9) g w := by
    funext k
    rcases k with k|k
    · cases k <;> rfl
    · rfl
  rw [h1, ← overlay_write, h0, h2] at h
  refine ⟨t, ht.trans ?_, h⟩
  have bound : width w g ≤ 4*(B+1) := by
    obtain ⟨hn,hdn⟩ := hw
    unfold width
    omega
  calc
    _ ≤ 700*(4*(B+1))^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left bound 2)
    _ = 11200*(B+1)^2 := by rw [mul_pow, ← Nat.mul_assoc]; rfl
    _ ≤ 11200*(B+1)^3 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by decide))

/-- Pass this concrete implementation to `Link.layer_of_native_exec`,
or use `roundOne.toFloor d` to unroll just the final grid divisions. -/
def roundOne : Link.RoundOne where
  T := Fin 9
  C := 11200
  code := program.rename socket
  run := socket_exec

end CoconutDecember.PEJ5NativeRound
