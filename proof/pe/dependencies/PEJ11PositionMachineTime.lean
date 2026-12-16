import Mathlib.Data.Nat.Size
import PEJ11FirstStop
import PEJ11RowOffset
import PEJ11SeriesBridge
import PEJ3FramedHeadBitTime
import PEJ3PhysicalTableBuild
import PEJ3SignedCompare
import PEJ5WindowMachineTime

/-!
# Geometric position evaluation on binary words and physical tapes

This module computes the certified odd-series offset on the scheduler's
zero-based row and that row's precision. The word-level specification returns
the canonical frame of the same call to Position.evaluate. The physical
contracts record the precise entry and exit cursors and costs of each tape
operation or controller.
-/

namespace CoconutDecember.PEJ11PositionMachineTime

open J5
open PEJ3ScoreTape (Cell Cursor)
open PEJ3BitSubtract (value)
open PEJ5WindowMachineTime.MachineCost (Runs)

namespace Precision

/-- The numerator of the reciprocal tolerance, with the coefficient
denominator left separate. The scheduler passes a zero-based row number. -/
def target (C : ℚ) (i q : ℕ) : ℕ :=
  (2 * C.num.toNat * (i + 2)^3) * 2^q

theorem bits_le_iff (C : ℚ) (hC : 0 < C) (i q b : ℕ) :
    peLogBits q (i + 1) C ≤ b ↔ target C i q ≤ C.den * 2^b := by
  rw [peLogBits_le_iff _ _ _ _ hC]
  unfold peLogTolerance rowUnit
  have hp : (0 : ℚ) < 2 * C * ((↑(i+1) : ℚ) + 1)^3 := by positivity
  have hd : (0 : ℚ) < C.den := by exact_mod_cast C.den_pos
  have hcn : 0 ≤ C.num := Rat.num_nonneg.mpr hC.le
  have hCq : ((C.num.toNat : ℕ) : ℚ) / (C.den : ℚ) = C := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hcn, Rat.num_div_den]
  rw [div_div, div_le_div_iff₀ (by positivity : (0 : ℚ) < 2^b)
    (by positivity : (0 : ℚ) < 2^q * (2*C*((↑(i+1) : ℚ)+1)^3))]
  have hprod : (2 : ℚ)^q * (2*C*((↑(i+1) : ℚ)+1)^3) =
      (target C i q : ℚ) / C.den := by
    apply (eq_div_iff hd.ne').2
    have hnum : C * (C.den : ℚ) = (C.num.toNat : ℚ) :=
      (div_eq_iff hd.ne').1 hCq |>.symm
    unfold target
    push_cast
    rw [show (↑i + 1 + 1 : ℚ) = ↑i + 2 by ring]
    calc
      _ = (2^q * (2 * (↑i+2)^3)) * (C * (C.den : ℚ)) := by ring
      _ = _ := by rw [hnum]; ring
  rw [one_mul, one_mul, hprod, div_le_iff₀ hd]
  norm_cast
  rw [Nat.mul_comm]

abbrev Search := PEJ3FixedTape.ThresholdSearch.Config
open PEJ3FixedTape.ThresholdSearch (frame tick run tickBound written)
open PEJ3FramedHeadBitTime.Precision (shift)

/-- All scheduler-owned tapes are represented literally, so preservation
includes both their tape contents and their head positions. -/
structure State (k : ℕ) where
  search : Search
  other : Fin k → Cursor

def next {k : ℕ} (s : State k) : Option (State k) :=
  some {s with search := tick s.search}

private theorem runs_of_run {k n : ℕ} (before after : Search) (other : Fin k → Cursor)
    (h : run n before = after) : Runs next (⟨before, other⟩ : State k) ⟨after, other⟩ n := by
  have hs : ∀ n, (fun x : Option (State k) => x.bind next)^[n] (some ⟨before, other⟩) =
      some ⟨run n before, other⟩ := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih]
      have hrun : run (n+1) before = tick (run n before) := by
        unfold run
        rw [PEJ3FixedStack.Call.run_add]
        rfl
      simp [next, hrun]
  unfold Runs
  rw [hs, h]

/-- From the actual LSB words for the two cross-multiplication operands
the fixed comparator and doubling controller commits precisely the required
number of precision markers. The least exponent is found on tape, including
an equality at the initial or any later comparison. -/
theorem search_runs (C : ℚ) (hC : 0 < C) (i q : ℕ)
    (xs ys : List Bool) (hx : value xs = target C i q) (hy : value ys = C.den)
    (xp xt reserve yp yt : List Cell) (out : Cursor) (hreserve : xs.length ≤ reserve.length)
    {k : ℕ} (other : Fin k → Cursor) :
    let bits := peLogBits q (i+1) C
    let src : State k := ⟨⟨.one,.start, frame xs xp xt, frame ys (reserve ++ yp) yt,out⟩,other⟩
    let dst : State k := ⟨⟨.one,.halt,frame xs xp xt,
      frame (shift bits ys) (reserve.drop bits ++ yp) yt,written bits out⟩,other⟩
    ∃ ticks ≤ tickBound xs.length ys.length 1 xs.length, Runs next src dst ticks := by
  have hBase : 0 < value ys := hy ▸ C.den_pos
  obtain ⟨found,ticks,_,ht,hfit,hearly,hrun⟩ :=
    PEJ3FixedTape.ThresholdSearch.search_positive .one xs ys xp xt reserve yp yt out
      (by simpa [PEJ3FixedTape.ThresholdSearch.Stride.width] using hreserve) hBase
  simp only [PEJ3FixedTape.ThresholdSearch.Stride.width, one_mul, hx, hy] at ht hfit hearly hrun
  let bits := peLogBits q (i+1) C
  have hle : bits ≤ found.markers.length := (bits_le_iff C hC i q _).2 hfit
  have hge : found.markers.length ≤ bits := by
    by_contra! hl
    have hgood := (bits_le_iff C hC i q bits).1 (Nat.le_refl _)
    exact (Nat.not_lt_of_ge hgood) (hearly bits hl)
  have hbits : found.markers.length = bits := Nat.le_antisymm hge hle
  rw [hbits] at hrun
  exact ⟨ticks,ht,runs_of_run _ _ other hrun⟩

end Precision
end CoconutDecember.PEJ11PositionMachineTime

namespace CoconutDecember.PEJ11PositionMachineTime.Precision

open J5
open PEJ3BitSubtract (value)
open PEJ3BitAdd (add add_value add_length_le)
open PEJ3BitMultiply (mul mul_value mul_length_le)
open PEJ3WeightEncode (encode encode_value)
open PEJ3FramedHeadBitTime.Precision (shift shift_value shift_length search search_width_spec)

/-- Bit arithmetic on the scheduler's two unsigned LSB words.
The scratch target is padded by the requested precision before the search. -/
def prepare (C : ℚ) (row precision : List Bool) : List Bool :=
  let x := add row [false,true]
  let coefficient := encode (2*C.num.toNat)
  shift (value precision) (mul coefficient (mul (mul x x) x))

theorem prepare_value (C : ℚ) (row precision : List Bool) :
    value (prepare C row precision) = target C (value row) (value precision) := by
  simp only [prepare, target, shift_value, add_value, mul_value, encode_value]
  have htwo : value [false,true] = 2 := rfl
  rw [htwo]
  ring

theorem prepare_width (C : ℚ) (row precision : List Bool) :
    (prepare C row precision).length ≤
      value precision + (encode (2*C.num.toNat)).length + 10*(row.length+3) := by
  let x := add row [false,true]
  have hx : x.length ≤ row.length+3 := by
    have h := add_length_le row [false,true]
    dsimp [x]
    simp only [List.length_cons, List.length_nil] at h
    omega
  have hxx := mul_length_le x x
  have hx3 := mul_length_le (mul x x) x
  have hc := mul_length_le (encode (2*C.num.toNat)) (mul (mul x x) x)
  simp only [prepare, shift_length]
  change (mul (encode (2*C.num.toNat)) (mul (mul x x) x)).length + _ ≤ _
  omega

structure PreparedTolerance where
  exponent : List Bool
  reciprocal : List Bool
  deriving DecidableEq, Repr

/-- The bit-level specification uses the same successive comparisons as
the physical precision search. Its output exponent is little-endian. -/
def tolerance (C : ℚ) (row precision : List Bool) : Option PreparedTolerance := do
  let xs := prepare C row precision
  let found ← search xs 1 xs.length (encode C.den)
  return ⟨found.bits, shift found.markers.length [true]⟩

theorem tolerance_spec (C : ℚ) (hC : 0 < C) (row precision : List Bool) :
    let b := peLogBits (value precision) (value row+1) C
    tolerance C row precision = some ⟨encode b, shift b [true]⟩ := by
  let xs := prepare C row precision
  have hpos : 0 < value (encode C.den) := by rw [encode_value]; exact C.den_pos
  obtain ⟨found,hfound,_,hbits,_,hfit,hearlier,_⟩ :=
    search_width_spec xs 1 (encode C.den) (by decide) hpos
  simp only [Nat.one_mul, encode_value, xs, prepare_value] at hfit hearlier
  let b := peLogBits (value precision) (value row+1) C
  have hle : b ≤ found.markers.length := (bits_le_iff _ hC _ _ _).2 hfit
  have hge : found.markers.length ≤ b := by
    by_contra! hb
    exact (Nat.not_lt_of_ge ((bits_le_iff _ hC _ _ _).1 (Nat.le_refl b))) (hearlier b hb)
  have heq : found.markers.length = b := Nat.le_antisymm hge hle
  unfold tolerance
  dsimp only
  rw [show search (prepare C row precision) 1 (prepare C row precision).length (encode C.den) = some found from hfound]
  simp [hbits,heq,b]

#guard (tolerance (1/32) [] []).any (fun t => t.exponent == [] && t.reciprocal == [true])
#guard (tolerance 1 [] []).any (fun t => t.exponent == [false,false,true])
#guard (tolerance 1 [false,true] [true]).any (fun t => value t.exponent == 8)

end CoconutDecember.PEJ11PositionMachineTime.Precision

namespace CoconutDecember.PEJ11PositionMachineTime.Precision.Unary

open PEJ3ScoreTape (Cell Cursor encodeWord)
open PEJ3BitSubtract (digit value)
open PEJ3TapeWrite (writeRight)
open PEJ3FixedStack.Call (run run_add)

inductive Phase where
  | start | borrow | rewind | restoreZero | halt | fail
  deriving DecidableEq, Repr

instance : Finite Phase := by
  let code : Phase → Fin 6
    | .start => 0
    | .borrow => 1
    | .rewind => 2
    | .restoreZero => 3
    | .halt => 4
    | .fail => 5
  exact Finite.of_injective code (by
    intro a b h
    cases a <;> cases b <;> simp_all [code])

structure State where
  phase : Phase
  counter : Cursor
  output : Cursor
  deriving DecidableEq, Repr

/-- A unary zero is emitted for each successful physical decrement.
When the binary word is already zero, the attempted borrow is rolled back. -/
def tick (s : State) : State :=
  match s.phase with
  | .start =>
    match s.counter.right with
    | .sign false :: rest => ⟨.borrow, ⟨.sign false :: s.counter.left, rest⟩, s.output⟩
    | _ => {s with phase := .fail}
  | .borrow =>
    match s.counter.right with
    | .bit false :: _ => ⟨.borrow,writeRight (.bit true) s.counter,s.output⟩
    | .bit true :: _ => ⟨.rewind,writeRight (.bit false) s.counter,s.output⟩
    | .stop :: _ => {s with phase := .restoreZero}
    | _ => {s with phase := .fail}
  | .rewind =>
    match s.counter.left with
    | .bit b :: rest => ⟨.rewind,⟨rest,.bit b :: s.counter.right⟩,s.output⟩
    | .sign false :: rest =>
      ⟨.start,⟨rest,.sign false :: s.counter.right⟩,writeRight (.bit false) s.output⟩
    | _ => {s with phase := .fail}
  | .restoreZero =>
    match s.counter.left with
    | .bit true :: rest => ⟨.restoreZero,⟨rest,.bit false :: s.counter.right⟩,s.output⟩
    | .sign false :: rest => ⟨.halt,⟨rest,.sign false :: s.counter.right⟩,s.output⟩
    | _ => {s with phase := .fail}
  | .halt | .fail => s

def frame (xs : List Bool) (past tail : List Cell) : Cursor :=
  ⟨past,encodeWord (false,xs) ++ tail⟩

private def bits (xs : List Bool) (tail : List Cell) : List Cell :=
  xs.map Cell.bit ++ .stop :: tail

@[simp] private theorem bits_cons (x : Bool) (xs : List Bool) (t : List Cell) :
    bits (x::xs) t = .bit x :: bits xs t := rfl

private theorem rewind_prefix (front : List Bool) (p rest : List Cell) (out : Cursor) :
    run tick front.length ⟨.rewind, ⟨front.map Cell.bit ++ p, rest⟩,out⟩ =
      ⟨.rewind,⟨p,(front.reverse.map Cell.bit) ++ rest⟩,out⟩ := by
  induction front generalizing rest with
  | nil => rfl
  | cons b bs ih =>
    rw [List.length_cons, run]
    change run tick bs.length ⟨.rewind,⟨bs.map Cell.bit ++ p,.bit b :: rest⟩,out⟩ = _
    rw [ih]
    simp

private theorem restore_prefix (n : ℕ) (p rest : List Cell) (out : Cursor) :
    run tick n ⟨.restoreZero,⟨List.replicate n (.bit true) ++ p,rest⟩,out⟩ =
      ⟨.restoreZero,⟨p,List.replicate n (.bit false) ++ rest⟩,out⟩ := by
  induction n generalizing rest with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, List.cons_append, run]
    change run tick n ⟨.restoreZero,⟨List.replicate n (.bit true) ++ p,.bit false :: rest⟩,out⟩ = _
    rw [ih]
    simp only [List.replicate_succ', List.append_assoc, List.singleton_append]

private theorem consume_false (n : ℕ) (p rest : List Cell) (out : Cursor) :
    run tick n ⟨.borrow,⟨p,List.replicate n (.bit false) ++ rest⟩,out⟩ =
      ⟨.borrow,⟨List.replicate n (.bit true) ++ p,rest⟩,out⟩ := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, List.cons_append, run]
    change run tick n ⟨.borrow,⟨.bit true :: p,List.replicate n (.bit false) ++ rest⟩,out⟩ = _
    rw [ih]
    simp only [List.replicate_succ', List.append_assoc, List.singleton_append]

private theorem zero_or_leading_zeros (xs : List Bool) :
    xs = List.replicate xs.length false ∨
      ∃ m rest, xs = List.replicate m false ++ true :: rest := by
  induction xs with
  | nil => exact Or.inl rfl
  | cons b bs ih =>
    cases b
    · rcases ih with h | ⟨m, rest, h⟩
      · left
        simp only [List.length_cons, List.replicate_succ, List.cons.injEq, true_and]
        exact h
      · exact Or.inr ⟨m+1,rest,by simp [List.replicate_succ, h]⟩
    · exact Or.inr ⟨0,bs,rfl⟩

private theorem value_zeroes (m : ℕ) : value (List.replicate m false) = 0 := by
  induction m with
  | zero => rfl
  | succ m ih => simp [List.replicate_succ, value, digit, ih]

private theorem decrement_value (m : ℕ) (rest : List Bool) :
    value (List.replicate m true ++ false :: rest) + 1 =
      value (List.replicate m false ++ true :: rest) := by
  induction m with
  | zero => simp [value, digit, Nat.add_comm]
  | succ m ih =>
    simp only [List.replicate_succ, List.cons_append, value, digit]
    omega

private theorem zero_cycle (m : ℕ) (p t : List Cell) (out : Cursor) :
    run tick (1+m+1+m+1) ⟨.start,frame (List.replicate m false) p t,out⟩ =
      ⟨.halt,frame (List.replicate m false) p t,out⟩ := by
  rw [run_add _ (1+m+1+m), run_add _ (1+m+1), run_add _ (1+m), run_add _ 1]
  have hstart : run tick 1 ⟨.start,frame (List.replicate m false) p t,out⟩ =
      ⟨.borrow,⟨.sign false :: p, bits (List.replicate m false) t⟩,out⟩ := by
    simp [run,tick,frame,encodeWord,bits,List.append_assoc]
  rw [hstart]
  simp only [bits, List.map_replicate]
  rw [consume_false]
  change run tick 1 (run tick m ⟨.restoreZero,⟨List.replicate m (.bit true) ++ .sign false :: p,
    .stop :: t⟩,out⟩) = _
  rw [restore_prefix]
  simp [run,tick,frame,encodeWord,List.map_replicate,List.append_assoc]

private theorem nonzero_cycle (m : ℕ) (xs : List Bool) (p t : List Cell) (out : Cursor) :
    run tick (1+m+1+(m+1)+1)
      ⟨.start,frame (List.replicate m false ++ true::xs) p t,out⟩ =
    ⟨.start,frame (List.replicate m true ++ false::xs) p t,writeRight (.bit false) out⟩ := by
  rw [run_add _ (1+m+1+(m+1)), run_add _ (1+m+1), run_add _ (1+m), run_add _ 1]
  have hstart : run tick 1 ⟨.start,frame (List.replicate m false ++ true::xs) p t,out⟩ =
      ⟨.borrow,⟨.sign false :: p, bits (List.replicate m false ++ true::xs) t⟩,out⟩ := by
    simp [run,tick,frame,encodeWord,bits,List.append_assoc]
  rw [hstart]
  simp only [bits, List.map_append, List.map_replicate, List.map_cons, List.append_assoc]
  rw [consume_false]
  change run tick 1 (run tick (m+1) ⟨.rewind,
    ⟨.bit false :: (List.replicate m (.bit true) ++ .sign false :: p), bits xs t⟩,out⟩) = _
  have hr := rewind_prefix (false :: List.replicate m true) (.sign false :: p) (bits xs t) out
  simp only [List.length_cons, List.map_cons, List.map_replicate, List.cons_append,
    List.reverse_cons, List.reverse_replicate, List.map_append, List.length_replicate] at hr
  rw [hr]
  simp [frame,encodeWord,bits,List.append_assoc]
  rfl

def emitted (q : ℕ) (out : Cursor) : Cursor :=
  (PEJ3TapeWrite.writeCells (List.replicate q (.bit false)) out).1

/-- Starting at a signed LSB word, every microstep is a local tape action.
The source word is a scratch copy. It ends at the same sign cell with the
original width, holding zero, and the output head is after exactly q zeros. -/
theorem expand (xs : List Bool) (p t : List Cell) (out : Cursor) :
    ∃ n ≤ (value xs + 1) * (2*xs.length + 4),
      run tick n ⟨.start,frame xs p t,out⟩ =
        ⟨.halt,frame (List.replicate xs.length false) p t,emitted (value xs) out⟩ := by
  obtain ⟨q,hq⟩ : ∃ q, value xs = q := ⟨_,rfl⟩
  induction q generalizing xs out with
  | zero =>
    rcases zero_or_leading_zeros xs with h | ⟨m,r,h⟩
    · refine ⟨1+xs.length+1+xs.length+1, by rw [hq]; simp; omega, ?_⟩
      have hz := zero_cycle xs.length p t out
      change _ = _
      conv_lhs => rw [h]
      simpa [hq, emitted, PEJ3TapeWrite.writeCells] using hz
    · have hv := decrement_value m r
      rw [← h,hq] at hv
      omega
  | succ q ih =>
    rcases zero_or_leading_zeros xs with h | ⟨m,r,h⟩
    · rw [h,value_zeroes] at hq
      omega
    · subst xs
      let next := List.replicate m true ++ false::r
      have hv : value next = q := by
        have := decrement_value m r
        change value next + 1 = _ at this
        omega
      have he : next.length = (List.replicate m false ++ true::r).length := by simp [next]
      obtain ⟨n,hn,hr⟩ := ih next (writeRight (.bit false) out) hv
      refine ⟨(1+m+1+(m+1)+1)+n, ?_, ?_⟩
      · have hsmall : 1+m+1+(m+1)+1 ≤ 2*next.length+4 := by simp [next]; omega
        rw [hv] at hn
        rw [hq, ← he, Nat.succ_mul]
        omega
      · rw [run_add, nonzero_cycle, hr, hq, ← he, hv]
        rfl

end CoconutDecember.PEJ11PositionMachineTime.Precision.Unary

namespace CoconutDecember.PEJ11PositionMachineTime.Precision.Dyadic

open PEJ3ScoreTape (Cell Cursor encodeWord)
open PEJ3TapeWrite (writeRight writeCells_spec)
open PEJ3FixedStack.Call (run run_add)
open PEJ3FixedTape.ThresholdSearch (written)

inductive Phase where
  | enter | copy | close | rewind | halt | fail
  deriving DecidableEq, Repr

structure State where
  phase : Phase
  marks : Cursor
  output : Cursor
  deriving DecidableEq, Repr

/-- Read the unary search receipt backwards from its physical stop.
Emit the positive dyadic power and park at its sign. -/
def tick (s : State) : State :=
  match s.phase with
  | .enter =>
    match s.marks.left with
    | .stop :: left =>
      ⟨.copy,⟨left,.stop :: s.marks.right⟩,writeRight (.sign false) s.output⟩
    | _ => {s with phase := .fail}
  | .copy =>
    match s.marks.left with
    | .bit true :: left =>
      ⟨.copy,⟨left,.bit true :: s.marks.right⟩,writeRight (.bit false) s.output⟩
    | .origin :: _ => {s with phase := .close, output := writeRight (.bit true) s.output}
    | _ => {s with phase := .fail}
  | .close => {s with phase := .rewind, output := writeRight .stop s.output}
  | .rewind =>
    match s.output.left with
    | .bit b :: left => {s with output := ⟨left,.bit b :: s.output.right⟩}
    | .stop :: left => {s with output := ⟨left,.stop :: s.output.right⟩}
    | .sign false :: left => {s with phase := .halt, output := ⟨left,.sign false :: s.output.right⟩}
    | _ => {s with phase := .fail}
  | .halt | .fail => s

def powerBits (b : ℕ) : List Bool := List.replicate b false ++ [true]

theorem powerBits_value (b : ℕ) : PEJ3BitSubtract.value (powerBits b) = 2^b := by
  have h := PEJ3FramedHeadBitTime.Precision.shift_value b [true]
  change PEJ3BitSubtract.value (powerBits b) = 1 * 2^b at h
  simpa only [Nat.one_mul] using h

private theorem replicate_front {α : Type} (n : ℕ) (a : α) (t : List α) :
    List.replicate n a ++ a :: t = a :: (List.replicate n a ++ t) := by
  have h : (List.replicate n a ++ [a]) ++ t = a :: (List.replicate n a ++ t) := by
    rw [← List.replicate_succ',List.replicate_succ]
    rfl
  simpa only [List.append_assoc,List.singleton_append] using h

private theorem copy_all (b : ℕ) (mp mt op ot : List Cell) :
    run tick b ⟨.copy,⟨List.replicate b (.bit true) ++ mp,mt⟩,⟨op,ot⟩⟩ =
      ⟨.copy,⟨mp,List.replicate b (.bit true) ++ mt⟩,
        ⟨List.replicate b (.bit false) ++ op,ot.drop b⟩⟩ := by
  induction b generalizing mt op ot with
  | zero => rfl
  | succ b ih =>
    rw [List.replicate_succ, List.cons_append, run]
    change run tick b ⟨.copy,⟨List.replicate b (.bit true) ++ mp,.bit true :: mt⟩,
      writeRight (.bit false) ⟨op,ot⟩⟩ = _
    rw [PEJ3TapeWrite.writeRight_spec,ih]
    simp only [List.replicate_succ', List.append_assoc, List.singleton_append, List.drop_drop,
      Nat.add_comm]
    rw [replicate_front b (Cell.bit true)]
    rfl

private theorem rewind_zeros (b : ℕ) (mp : Cursor) (op ot : List Cell) :
    run tick b ⟨.rewind,mp,⟨List.replicate b (.bit false) ++ op,ot⟩⟩ =
      ⟨.rewind,mp,⟨op,List.replicate b (.bit false) ++ ot⟩⟩ := by
  induction b generalizing ot with
  | zero => rfl
  | succ b ih =>
    rw [List.replicate_succ, List.cons_append, run]
    change run tick b ⟨.rewind,mp,⟨List.replicate b (.bit false) ++ op,.bit false :: ot⟩⟩ = _
    rw [ih]
    rw [replicate_front]
    rfl

set_option maxHeartbeats 2000000 in
/-- The stopping precision Search state supplies the marker tape
directly. No bound is supplied to this transition map. -/
theorem atSign (b : ℕ) (mp mt op ot : List Cell) :
    run tick (2*b+6) ⟨.enter,written b ⟨.origin :: mp,mt⟩,⟨op,ot⟩⟩ =
      ⟨.halt,⟨.origin :: mp,List.replicate b (.bit true) ++ .stop :: mt.drop (b+1)⟩,
        ⟨op,encodeWord (false,powerBits b) ++ ot.drop (b+3)⟩⟩ := by
  have hc : written b ⟨.origin :: mp,mt⟩ =
      ⟨.stop :: (List.replicate b (.bit true) ++ .origin :: mp),mt.drop (b+1)⟩ := by
    simp [written,writeCells_spec,List.length_append,List.reverse_append,List.reverse_replicate]
  rw [hc,show 2*b+6 = ((1+b)+4)+b+1 by omega,
    run_add _ (((1+b)+4)+b) 1,run_add _ ((1+b)+4) b,run_add _ (1+b) 4,run_add _ 1 b]
  have he : run tick 1 ⟨.enter,⟨.stop :: (List.replicate b (.bit true) ++ .origin :: mp),mt.drop (b+1)⟩,⟨op,ot⟩⟩ =
      ⟨.copy,⟨List.replicate b (.bit true) ++ .origin :: mp,.stop :: mt.drop (b+1)⟩,
        ⟨.sign false :: op,ot.drop 1⟩⟩ := by
    simp [run,tick,PEJ3TapeWrite.writeRight_spec]
  rw [he]
  rw [copy_all]
  let marker : Cursor := ⟨.origin :: mp,List.replicate b (.bit true) ++ .stop :: mt.drop (b+1)⟩
  have hw : run tick 4 ⟨.copy,marker,⟨List.replicate b (.bit false) ++ .sign false :: op,(ot.drop 1).drop b⟩⟩ =
      ⟨.rewind,marker,⟨List.replicate b (.bit false) ++ .sign false :: op,
        .bit true :: .stop :: (((ot.drop 1).drop b).drop 1).drop 1⟩⟩ := by
    simp [run,tick,marker,PEJ3TapeWrite.writeRight_spec]
  rw [hw]
  rw [rewind_zeros]
  simp only [List.drop_drop]
  change State.mk .halt marker ⟨op,.sign false :: (List.replicate b (.bit false) ++
    .bit true :: .stop :: ot.drop (1+b+1+1))⟩ = _
  have hd : 1+b+1+1 = b+3 := by omega
  rw [hd]
  simp [marker, encodeWord, powerBits,List.map_replicate,List.append_assoc]

end CoconutDecember.PEJ11PositionMachineTime.Precision.Dyadic

namespace CoconutDecember.PEJ11PositionMachineTime.Precision

open J5
open PEJ3ScoreTape (Cell Cursor encodeWord)
open PEJ3BitSubtract (value value_lt_pow)
open PEJ3FixedStack.Call (run run_add lift_until)
open PEJ5WindowMachineTime.MachineCost (Runs)
open PEJ3FixedTape.ThresholdSearch (frame written tickBound)
open PEJ3FramedHeadBitTime.Precision (shift)

abbrev ComparePhase := PEJ3FixedTape.ThresholdSearch.Phase

private def compareCode : ComparePhase → Fin 10 × Bool
  | .start => (0,false)
  | .compare b => (1,b)
  | .rewindTarget b => (2,b)
  | .rewindBase b => (3,b)
  | .grow v => (4,match v with | .one => false | .two => true)
  | .writeSign v => (5,match v with | .one => false | .two => true)
  | .writeZero v => (6,match v with | .one => false | .two => true)
  | .mark => (7,false)
  | .finish => (8,false)
  | .halt => (9,false)
  | .reject => (9,true)

private theorem compareCode_injective : Function.Injective compareCode := by
  intro a b h
  cases a <;> cases b <;> simp_all [compareCode]
  all_goals rename_i x y; cases x <;> cases y <;> simp_all

private def emitCode : Dyadic.Phase → Fin 6
  | .enter => 0
  | .copy => 1
  | .close => 2
  | .rewind => 3
  | .halt => 4
  | .fail => 5

private theorem emitCode_injective : Function.Injective emitCode := by
  intro a b h
  cases a <;> cases b <;> simp_all [emitCode]

inductive Controller where
  | compare (phase : ComparePhase)
  | emit (phase : Dyadic.Phase)

instance : Finite Controller := by
  let code : Controller → (Fin 10 × Bool) ⊕ Fin 6
    | .compare p => .inl (compareCode p)
    | .emit p => .inr (emitCode p)
  apply Finite.of_injective code
  intro a b h
  cases a <;> cases b <;> simp only [code, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at h
  · rw [compareCode_injective h]
  · rw [emitCode_injective h]

structure Config (k : ℕ) where
  phase : Controller
  target : Cursor
  base : Cursor
  marks : Cursor
  power : Cursor
  other : Fin k → Cursor

private def inSearch {k : ℕ} (other : Fin k → Cursor) (power : Cursor) (s : Search) : Config k :=
  ⟨.compare s.phase,s.target,s.base,s.markers,power,other⟩

private def inEmit {k : ℕ} (other : Fin k → Cursor) (target base : Cursor)
    (s : Dyadic.State) : Config k :=
  ⟨.emit s.phase,target,base,s.marks,s.output,other⟩

def controlTick {k : ℕ} (s : Config k) : Config k :=
  match s.phase with
  | .compare .halt => {s with phase := .emit .enter}
  | .compare ph =>
    inSearch s.other s.power (PEJ3FixedTape.ThresholdSearch.tick
      ⟨.one,ph,s.target,s.base,s.marks⟩)
  | .emit ph =>
    inEmit s.other s.target s.base (Dyadic.tick ⟨ph,s.marks,s.power⟩)

def controlStep {k : ℕ} (s : Config k) : Option (Config k) := some (controlTick s)

private theorem asRuns {A : Type} (tick : A → A) (n : ℕ) (s : A) :
    Runs (fun s => some (tick s)) s (run tick n s) n := by
  unfold Runs
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, run]
    exact ih _

/-- The fixed controller switches from least-exponent search to emitting
the dyadic word on the same tapes and under the same clock. -/
theorem preparedTolerance_runs (C : ℚ) (hC : 0 < C) (i q : ℕ)
    (xs ys : List Bool) (hx : value xs = target C i q) (hy : value ys = C.den)
    (xp xt reserve yp yt mp mt op ot : List Cell) (hreserve : xs.length ≤ reserve.length)
    {k : ℕ} (other : Fin k → Cursor) :
    let b := peLogBits q (i+1) C
    let a := frame xs xp xt
    let d := frame ys (reserve++yp) yt
    let dest := ⟨op,ot⟩
    let src : Config k := ⟨.compare .start,a,d,⟨.origin :: mp,mt⟩,dest,other⟩
    let dst : Config k := ⟨.emit .halt,a,frame (shift b ys) (reserve.drop b++yp) yt,
      ⟨.origin :: mp,List.replicate b (.bit true) ++ .stop :: mt.drop (b+1)⟩,
      ⟨op,encodeWord (false,Dyadic.powerBits b) ++ ot.drop (b+3)⟩,other⟩
    ∃ ticks ≤ tickBound xs.length ys.length 1 xs.length + 2*xs.length+7,
      Runs controlStep src dst ticks := by
  let b := peLogBits q (i+1) C
  let a := frame xs xp xt
  let d := frame ys (reserve++yp) yt
  let d' := frame (shift b ys) (reserve.drop b++yp) yt
  let m : Cursor := ⟨.origin :: mp,mt⟩
  let dest : Cursor := ⟨op,ot⟩
  let s : Search := ⟨.one,.start,a,d,m⟩
  let e : Search := ⟨.one,.halt,a,d',written b m⟩
  have hBase : 0 < value ys := hy ▸ C.den_pos
  obtain ⟨found,t,_,ht,hfit,hearly,hrun⟩ :=
    PEJ3FixedTape.ThresholdSearch.search_positive .one xs ys xp xt reserve yp yt m
      (by simpa [PEJ3FixedTape.ThresholdSearch.Stride.width] using hreserve) hBase
  simp only [PEJ3FixedTape.ThresholdSearch.Stride.width, one_mul, hx, hy] at ht hfit hearly hrun
  have hle : b ≤ found.markers.length := (bits_le_iff C hC i q _).2 hfit
  have hge : found.markers.length ≤ b := by
    by_contra! hl
    exact (Nat.not_lt_of_ge ((bits_le_iff C hC i q b).1 (Nat.le_refl _))) (hearly b hl)
  rw [show found.markers.length = b from Nat.le_antisymm hge hle] at hrun
  change run PEJ3FixedTape.ThresholdSearch.tick t s = e at hrun
  let compareTick := PEJ3FixedTape.ThresholdSearch.tick
  have stride (x : Search) : (compareTick x).stride = x.stride := by
    cases x with
    | mk _ ph x y m =>
      cases ph <;> simp only [compareTick,PEJ3FixedTape.ThresholdSearch.tick]
      all_goals split <;> rfl
  -- Use stride one only: this is a fixed precision controller.
  let oneTape := {x : Search // x.stride = .one}
  let subTick (x : oneTape) : oneTape := ⟨compareTick x.val, (stride x.val).trans x.2⟩
  let emb (x : oneTape) := inSearch other dest x.val
  have subRun : ∀ n (c : oneTape), (run subTick n c).val = run compareTick n c.val := by
    intro n
    induction n with
    | zero => intro c; rfl
    | succ n ih => intro c; exact ih (subTick c)
  let cs : oneTape := ⟨s,rfl⟩
  obtain ⟨u,hu,h⟩ := lift_until subTick controlTick
    (fun c : oneTape => c.val.phase = .halt) emb
    (by intro c h; apply Subtype.ext; change compareTick c.val = c.val;
        simp [compareTick,PEJ3FixedTape.ThresholdSearch.tick,h])
    (by
      intro x hn
      rcases x with ⟨⟨str,ph,target,base,marks⟩,hs⟩
      change str = .one at hs
      subst str
      cases ph <;> first | contradiction | rfl)
    t cs
  change run controlTick u (inSearch other dest s) =
    inSearch other dest (run subTick t cs).val at h
  rw [subRun,show cs.val = s from rfl,hrun] at h
  have hswitch : controlTick (inSearch other dest e) =
      inEmit other a d' ⟨.enter,written b m,dest⟩ := rfl
  have hemit : run controlTick (2*b+6) (inEmit other a d' ⟨.enter,written b m,dest⟩) =
      inEmit other a d' (run Dyadic.tick (2*b+6) ⟨.enter,written b m,dest⟩) := by
    have aux : ∀ n st, run controlTick n (inEmit other a d' st) =
        inEmit other a d' (run Dyadic.tick n st) := by
      intro n
      induction n with
      | zero => intro st; rfl
      | succ n ih => intro st; exact ih (Dyadic.tick st)
    exact aux _ _
  have hb : b ≤ xs.length := by
    apply (bits_le_iff C hC i q _).2
    rw [← hx,← hy]
    exact (value_lt_pow xs).le.trans (Nat.le_mul_of_pos_left _ hBase)
  have hclock : u+1+(2*b+6) ≤ tickBound xs.length ys.length 1 xs.length+2*xs.length+7 := by omega
  refine ⟨_,hclock,?_⟩
  have hrun' := asRuns controlTick (u+1+(2*b+6)) (inSearch other dest s)
  rw [run_add _ (u+1),run_add _ u 1,h] at hrun'
  change Runs controlStep (inSearch other dest s)
    (run controlTick (2*b+6) (controlTick (inSearch other dest e))) _ at hrun'
  rw [hswitch,hemit,Dyadic.atSign b mp mt op ot] at hrun'
  exact hrun'

end CoconutDecember.PEJ11PositionMachineTime.Precision

namespace CoconutDecember.PEJ11PositionMachineTime.Precision.Cubic

open PEJ3ScoreTape (Cell Cursor)
open PEJ3FixedTape
open PEJ3FixedTape.Threshold (unsigned placed buffer shiftFrame multiply)
open PEJ3PhysicalHorner
open PEJ3BitSubtract (value)
open PEJ3FixedStack.Physical (Represents)
open PEJ3BitAdd (add)
open PEJ3BitMultiply (mul mul_length_le)
open PEJ3WeightEncode (encode)

abbrev At (t : Cursor) (w : List Bool) := ∃ p r, t = unsigned w p r
abbrev Buffer (t : Cursor) := ∃ p r, t = buffer p r
abbrev Clean (b : Product.Banks) := ∀ j, Represents (b.read j) []

structure Work where
  plus : Cursor
  second : Cursor
  square : Cursor
  cube : Cursor
  numerator : Cursor
  bank : Product.Banks

structure Result where
  row : Cursor
  coefficient : Cursor
  numerator : Cursor
  bank : Product.Banks
  moves : ℕ

def operands (C : ℚ) (row : List Bool) : List Bool :=
  let x := add row [false,true]
  mul (encode (2*C.num.toNat)) (mul (mul x x) x)

def productClock (C : ℚ) (row : List Bool) : ℕ :=
  let x := add row [false,true]
  let x₂ := mul x x
  let x₃ := mul x₂ x
  Product.ticksBound x.length x.length + Product.ticksBound x₂.length x.length +
    Product.ticksBound (encode (2*C.num.toNat)).length x₃.length

/-- An actual origin-framed add, a copy to make the two square input
tapes distinct, and three observed physical products. -/
def observe (fuel : List Unit) (row two coefficient : Cursor) (w : Work) : Option Result := do
  let x ← Add.runAtOrigin row two w.plus false false
  let dx ← shiftFrame [] x.output w.second
  let (s, ts) ← multiply fuel dx.source dx.target w.square w.bank
  let (c, tc) ← multiply fuel s.target s.acc w.cube s.banks
  let (n, tn) ← multiply fuel coefficient c.target w.numerator c.banks
  return ⟨x.leftInput, n.acc, n.target, n.banks, x.totalMoves + dx.traffic.moves + ts + tc + tn⟩

private theorem add_at (row two dest : Cursor) (bits : List Bool)
    (hr : At row bits) (ht : At two [false,true]) (hd : Buffer dest) :
    ∃ r, Add.runAtOrigin row two dest false false = some r ∧
      r.leftInput = row ∧ At r.output (add bits [false,true]) ∧
      r.totalMoves ≤ 6*max bits.length 2+16 := by
  obtain ⟨rp,rt,rfl⟩ := hr
  obtain ⟨tp,tt,rfl⟩ := ht
  obtain ⟨dp,dt,rfl⟩ := hd
  have h := Add.runAtOrigin_framed bits [false,true] false false false false rp rt tp tt dp dt
  change Add.runAtOrigin (unsigned bits rp rt) (unsigned [false,true] tp tt) (buffer dp dt) false false = _ at h
  refine ⟨_,h,rfl,⟨dp,_,rfl⟩,?_⟩
  exact Add.runAtOrigin_moves_le bits [false,true] false false false rp rt tp tt dp dt h

private theorem copy_at (src dst : Cursor) (x : List Bool) (hs : At src x) (hd : Buffer dst) :
    ∃ r, shiftFrame [] src dst = some r ∧ r.source = src ∧ At r.target x ∧
      r.traffic.moves = 4*x.length+12 := by
  obtain ⟨sp,sr,rfl⟩ := hs
  obtain ⟨dp,dr,rfl⟩ := hd
  have h := Threshold.shiftFrame_framed [] x sp sr dp dr
  refine ⟨_,h,rfl,⟨dp,_,rfl⟩,?_⟩
  rfl

private theorem mul_at (fuel : List Unit) (a b : List Bool) (x y z : Cursor)
    (banks : Product.Banks) (hx : At x a) (hy : At y b) (hz : Buffer z) (hb : Clean banks)
    (hf : Product.ticksBound a.length b.length ≤ fuel.length) :
    ∃ r t, multiply fuel x y z banks = some (r,t) ∧
      r.acc = x ∧ r.score = y ∧ At r.target (mul a b) ∧ Clean r.banks ∧
      t ≤ Product.ticksBound a.length b.length := by
  obtain ⟨xp,xr,rfl⟩ := hx
  obtain ⟨yp,yr,rfl⟩ := hy
  obtain ⟨zp,zr,rfl⟩ := hz
  obtain ⟨p,t,h,_,ha,hs,ho,hc,ht⟩ :=
    Threshold.multiply_framed fuel a b xp xr yp yr zp zr banks hb hf
  exact ⟨p,t,h,ha,hs,⟨zp,_,ho⟩,hc,ht⟩

theorem observe_framed (C : ℚ) (bits : List Bool) (fuel : List Unit)
    (row two coeff : Cursor) (w : Work) (hr : At row bits) (ht : At two [false,true])
    (hc : At coeff (encode (2*C.num.toNat))) (hp : Buffer w.plus) (hd : Buffer w.second)
    (hs : Buffer w.square) (hcu : Buffer w.cube) (hn : Buffer w.numerator)
    (hb : Clean w.bank) (hf : productClock C bits ≤ fuel.length) :
    ∃ r, observe fuel row two coeff w = some r ∧ r.row = row ∧
      r.coefficient = coeff ∧ At r.numerator (operands C bits) ∧ Clean r.bank ∧
      r.moves ≤ productClock C bits + 6*max bits.length 2 + 4*(add bits [false,true]).length + 28 := by
  let x := add bits [false,true]
  let x₂ := mul x x
  let x₃ := mul x₂ x
  change Product.ticksBound x.length x.length + Product.ticksBound x₂.length x.length +
    Product.ticksBound (encode (2*C.num.toNat)).length x₃.length ≤ _ at hf
  obtain ⟨v,hv,hrow,hx,hadd⟩ := add_at row two w.plus bits hr ht hp
  obtain ⟨d,hh,hds,hdd,hm⟩ := copy_at v.output w.second x hx hd
  have hdx : At d.source x := hds ▸ hx
  obtain ⟨s,ts,hrun,hsa,_,hsv,hsb,hst⟩ := mul_at fuel x x d.source d.target w.square w.bank
    hdx hdd hs hb (by omega)
  have hsa' : At s.acc x := hsa ▸ hdx
  obtain ⟨c,tc,hcrun,_,_,hcv,hcb,hct⟩ := mul_at fuel x₂ x s.target s.acc w.cube s.banks
    hsv hsa' hcu hsb (by omega)
  obtain ⟨n,tn,hnrun,hna,_,hnv,hnb,hnt⟩ :=
    mul_at fuel _ x₃ coeff c.target w.numerator c.banks hc hcv hn hcb (by omega)
  refine ⟨⟨v.leftInput,n.acc,n.target,n.banks,v.totalMoves + d.traffic.moves + ts + tc + tn⟩,
    ?_,hrow,hna,hnv,hnb,?_⟩
  · simp [observe,hv,hh,hrun,hcrun,hnrun]
  · change v.totalMoves + d.traffic.moves + ts + tc + tn ≤ _
    change _ ≤ (Product.ticksBound x.length x.length + Product.ticksBound x₂.length x.length +
      Product.ticksBound (encode (2*C.num.toNat)).length x₃.length) +
      6*max bits.length 2 + 4*x.length + 28
    omega

theorem shifted_value (C : ℚ) (i q : List Bool) :
    value (PEJ3FramedHeadBitTime.Precision.shift (value q) (operands C i)) =
      target C (value i) (value q) := prepare_value C i q

end CoconutDecember.PEJ11PositionMachineTime.Precision.Cubic

namespace CoconutDecember.PEJ11PositionMachineTime.Precision.Padding

open PEJ3ScoreTape (Cell Cursor encodeWord)
open PEJ3TapeWrite (writeRight)
open PEJ3FramedHeadBitTime.Precision (shift)
open PEJ5WindowMachineTime.MachineCost (Runs)

inductive Phase where
  | enter | copy | back | zeros | halt
  deriving DecidableEq, Repr

instance : Finite Phase := by
  let code : Phase → Fin 5
    | .enter => 0
    | .copy => 1
    | .back => 2
    | .zeros => 3
    | .halt => 4
  exact Finite.of_injective code (by
    intro a b h
    cases a <;> cases b <;> simp_all [code])

structure State (k : ℕ) where
  phase : Phase
  source : Cursor
  output : Cursor
  side : Fin k → Cursor

/-- At the terminal stop the output write stays put so rewinding starts directly
on the copied bits. The source sign marks the end of the paired rewind. -/
def step {k : ℕ} (s : State k) : Option (State k) :=
  match s.phase with
  | .enter =>
    match s.source.right with
    | .sign false :: t =>
      some ⟨.copy,⟨.sign false :: s.source.left,t⟩,s.output,s.side⟩
    | _ => none
  | .copy =>
    match s.source.right with
    | .bit b :: t =>
      some ⟨.copy,⟨.bit b :: s.source.left,t⟩,writeRight (.bit b) s.output,s.side⟩
    | .stop :: _ => some ⟨.back,s.source,⟨s.output.left,.stop :: s.output.right.tail⟩,s.side⟩
    | _ => none
  | .back =>
    match s.source.left with
    | .bit b :: p =>
      match s.output.left with
      | c :: u => some ⟨.back,⟨p,.bit b::s.source.right⟩,⟨u,c::s.output.right⟩,s.side⟩
      | [] => none
    | .sign false :: p =>
      some ⟨.zeros,⟨p,.sign false :: s.source.right⟩,s.output,s.side⟩
    | _ => none
  | .zeros =>
    match s.output.left with
    | .bit false :: p =>
      some ⟨.zeros,s.source,⟨p,.bit false :: s.output.right⟩,s.side⟩
    | .sign false :: p =>
      some ⟨.halt,s.source,⟨p,.sign false :: s.output.right⟩,s.side⟩
    | _ => none
  | .halt => none

private theorem one {k n : ℕ} {s t u : State k}
    (hs : step s = some t) (ht : Runs step t u n) : Runs step s u (n+1) := by
  unfold Runs at ht ⊢
  rw [Function.iterate_succ_apply]
  simpa only [Option.bind_some,hs] using ht

private theorem thenRun {k n m : ℕ} {s t u : State k}
    (hs : Runs step s t m) (ht : Runs step t u n) : Runs step s u (m+n) := by
  unfold Runs at *
  rw [Nat.add_comm, Function.iterate_add_apply,hs,ht]

private theorem copy_bits {k : ℕ} (xs : List Bool) (p t u v : List Cell)
    (side : Fin k → Cursor) :
    let b := xs.map Cell.bit
    Runs step ⟨.copy,⟨p,b ++ .stop :: t⟩,⟨u,v⟩,side⟩
      ⟨.back,⟨b.reverse++p,.stop :: t⟩,⟨b.reverse++u,.stop :: (v.drop xs.length).tail⟩,side⟩
      (xs.length+1) := by
  induction xs generalizing p u v with
  | nil => exact one rfl rfl
  | cons b xs ih =>
    have hs := one (s:=State.mk .copy ⟨p,.bit b :: (xs.map Cell.bit ++ .stop :: t)⟩
      ⟨u,v⟩ side) rfl (ih (.bit b::p) (.bit b::u) v.tail)
    simpa [List.reverse_cons,List.append_assoc,List.drop_tail] using hs

private theorem back_bits {k : ℕ} (xs : List Bool) (p t u v : List Cell)
    (side : Fin k → Cursor) :
    let b := xs.map Cell.bit
    Runs step ⟨.back,⟨b.reverse ++ .sign false :: p,t⟩,⟨b.reverse++u,v⟩,side⟩
      ⟨.zeros,⟨p,.sign false :: (b++t)⟩,⟨u,b++v⟩,side⟩ (xs.length+1) := by
  induction xs using List.reverseRecOn generalizing t v with
  | nil => exact one rfl rfl
  | append_singleton xs b ih =>
    let before := (xs.map Cell.bit).reverse
    have hs := one (s:=State.mk .back ⟨.bit b :: (before ++ .sign false :: p),t⟩
      ⟨.bit b :: (before++u),v⟩ side) rfl (ih (.bit b::t) (.bit b::v))
    simpa [before,List.append_assoc] using hs

private theorem rewind_zeros {k : ℕ} (q : ℕ) (src : Cursor) (u v : List Cell)
    (side : Fin k → Cursor) :
    let z := List.replicate q (Cell.bit false)
    Runs step ⟨.zeros,src,⟨z ++ .sign false :: u,v⟩,side⟩
      ⟨.halt,src,⟨u,.sign false :: (z++v)⟩,side⟩ (q+1) := by
  induction q generalizing v with
  | zero => exact one rfl rfl
  | succ q ih =>
    let z := List.replicate q (Cell.bit false)
    have h := one (s:=State.mk .zeros src ⟨.bit false :: (z ++ .sign false :: u),v⟩ side)
      rfl (ih (.bit false::v))
    have eqz : z ++ .bit false :: v = .bit false :: (z ++ v) := by
      calc
        _ = List.replicate (q+1) (Cell.bit false) ++ v := by
          rw [List.replicate_succ',List.append_assoc]; rfl
        _ = _ := by rw [List.replicate_succ]; rfl
    simp only [List.replicate_succ,List.cons_append]
    dsimp only [z] at h eqz
    simpa only [eqz] using h

/-- Consume the actual unary emitter's cursor immediately following the sign and
q low zeros, overwrite the remaining cells with the magnitude and its stop, and
return to the original target sign. The input frame and all side tapes are restored. -/
theorem emitted_shift_runs {k : ℕ} (q : ℕ) (xs : List Bool)
    (p t u old : List Cell) (side : Fin k → Cursor) :
    let src := Unary.frame xs p t
    let dst := Unary.emitted q (writeRight (.sign false) ⟨u,old⟩)
    let w := encodeWord (false,shift q xs)
    Runs step ⟨.enter,src,dst,side⟩
      ⟨.halt,src,⟨u,w ++ old.drop w.length⟩,side⟩ (2*xs.length+q+4) := by
  let z := List.replicate q (Cell.bit false)
  let dstp := z ++ .sign false :: u
  let dstr := (old.tail).drop q
  let b := xs.map Cell.bit
  let rest := (dstr.drop xs.length).tail
  let src : Cursor := ⟨p,.sign false :: (b ++ .stop :: t)⟩
  have hf := copy_bits xs (.sign false::p) t dstp dstr side
  have hb := back_bits xs p (.stop::t) dstp (.stop::rest) side
  have hz := rewind_zeros q src u (b ++ .stop::rest) side
  have h := one (s:=State.mk .enter src ⟨dstp,dstr⟩ side) rfl (thenRun (thenRun hf hb) hz)
  simpa [src,Unary.frame,Unary.emitted,PEJ3TapeWrite.writeCells_spec,writeRight,
    b,z,dstp,dstr,rest,encodeWord,shift,List.append_assoc,List.drop_drop,← List.drop_one,
    two_mul,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using h

end CoconutDecember.PEJ11PositionMachineTime.Precision.Padding

namespace CoconutDecember.PEJ11PositionBudget

open J5 PELogSeries PEJ11ProductSum
open PEJ11TailTest (cursor)

/-- Zero-based binary position length and the *value* of the requested precision. -/
def inputUnits (i q : ℕ) : ℕ := i.size + q + 1

def linearCoefficient (B C : ℚ) : ℕ :=
  (block B + 1) * (guardBits (2*C) + guardBits (B+1) + (argument B).den + C.num.natAbs + C.den + 8)

def units (B C : ℚ) (i q : ℕ) : ℕ := linearCoefficient B C * inputUnits i q

/-- The same quadratic bound accommodates all the raw integer registers;
the coefficient depends only on the fixed rational data. -/
def width (B C : ℚ) (i q : ℕ) : ℕ := 32 * (units B C i q + 1)^2

theorem row_bits_bound (C : ℚ) (hC : 0 < C) (i q : ℕ) :
    peLogBits q (i+1) C ≤ q + (guardBits (2*C) + 3 * (i.size+1)) := by
  apply (peLogBits_le_iff _ _ _ _ hC).2
  have hc := guardBits_spec (2*C)
  have hp : 0 < (2:ℕ)^i.size := by positivity
  have hi : i+2 ≤ (2:ℕ)^(i.size+1) := by
    rw [Nat.pow_succ]
    have := Nat.lt_size_self i
    omega
  have hj : (((i+1 : ℕ) : ℚ) + 1) ≤ (2:ℚ)^(i.size+1) := by exact_mod_cast hi
  have hcube := pow_le_pow_left₀ (by positivity : 0 ≤ ((i+1 : ℕ) : ℚ)+1) hj 3
  unfold peLogTolerance rowUnit
  rw [div_div, pow_add]
  apply one_div_le_one_div_of_le (by positivity)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [pow_add, Nat.mul_comm 3 (i.size+1), pow_mul]
  exact mul_le_mul hc hcube (by positivity) (by positivity)

theorem row_linear (B C : ℚ) (hB : 1 < B) (hC : 0 < C) (i q : ℕ) :
    let b := peLogBits q (i+1) C
    let M := units B C i q
    b ≤ M ∧ terms B hB b ≤ M ∧ termCap B b ≤ M ∧
      i.size ≤ M ∧ (argument B).den ≤ M := by
  let a := guardBits (2*C) + guardBits (B+1) + (argument B).den + C.num.natAbs + C.den
  let n := inputUnits i q
  let b := peLogBits q (i+1) C
  have hn : 1 ≤ n := by dsimp [n, inputUnits]; omega
  have hq := row_bits_bound C hC i q
  have ha : a ≤ a*n := by simpa using Nat.mul_le_mul_left a hn
  have hb : b + guardBits (B+1) ≤ (a+8)*n := by
    rw [Nat.add_mul]
    dsimp [a,n,inputUnits,b] at *
    omega
  have hscale : (a+8)*n ≤ units B C i q := by
    change _ ≤ ((block B+1)*(a+8))*n
    rw [Nat.mul_assoc]
    exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have hcap : termCap B b ≤ units B C i q := by
    change block B * (b + guardBits (B+1)) ≤ ((block B+1)*(a+8))*n
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul (Nat.le_succ _) hb
  have hival : i.size ≤ (a+8)*n := by
    exact (show i.size ≤ n by dsimp [n,inputUnits]; omega).trans
      (Nat.le_mul_of_pos_left _ (by omega))
  have hv : (argument B).den ≤ (a+8)*n := by
    exact (show (argument B).den ≤ a+8 by dsimp [a]; omega).trans
      (Nat.le_mul_of_pos_right _ hn)
  exact ⟨(Nat.le_add_right _ _).trans (hb.trans hscale),
    (terms_le_cap B hB b).trans hcap, hcap, hival.trans hscale, hv.trans hscale⟩

theorem argument_num_lt_den (B : ℚ) (hB : 1 < B) :
    (argument B).num.toNat < (argument B).den := by
  let z := argument B
  obtain ⟨hp, hlt⟩ := argument_bounds B hB
  have hn : 0 ≤ z.num := Rat.num_nonneg.mpr hp.le
  have hz : (z.num.toNat : ℚ) / (z.den : ℚ) = z := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hn, Rat.num_div_den]
  have hd : (0:ℚ) < z.den := by exact_mod_cast z.den_pos
  exact_mod_cast (show (z.num.toNat:ℚ) < z.den from by
    simpa using (div_lt_iff₀ hd).mp (hz.trans_lt hlt))

theorem size_mul_le (a b : ℕ) : (a*b).size ≤ a.size + b.size := by
  apply Nat.size_le.mpr
  rw [Nat.pow_add]
  exact lt_of_le_of_lt (Nat.mul_le_mul_left a (Nat.lt_size_self b).le)
    (Nat.mul_lt_mul_of_pos_right (Nat.lt_size_self a) (by positivity))

theorem size_pow_le (a b : ℕ) : (a^b).size ≤ a.size*b+1 := by
  apply Nat.size_le.mpr
  have h := Nat.pow_le_pow_left (Nat.lt_size_self a).le b
  rw [← Nat.pow_mul] at h
  exact h.trans_lt (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))

private theorem size_le_value (a : ℕ) : a.size ≤ a := Nat.size_le.mpr Nat.lt_two_pow_self

/-- The two products actually compared by the inclusive integer tail test. -/
def tailOperands (u v b k : ℕ) : ℕ × ℕ :=
  let c := cursor u v k
  ((2*c.numPow*v^2)*2^b, c.odd*c.denPow*(v^2-u^2))

theorem tailOperands_test (u v b k : ℕ) :
    PEJ11TailTest.accept (2^b) (u^2) (v^2) (cursor u v k) =
      decide ((tailOperands u v b k).1 ≤ (tailOperands u v b k).2) := rfl

private theorem tail_size {u v b k M : ℕ} (hu : u ≤ v) (hv : v ≤ M) (hb : b ≤ M)
    (hk : k ≤ M) :
    (tailOperands u v b k).1.size ≤ 32*(M+1)^2 ∧
    (tailOperands u v b k).2.size ≤ 32*(M+1)^2 := by
  let t := 2*k+1
  have ht : t ≤ 2*M+1 := by dsimp [t]; omega
  have huv := (size_le_value u).trans (hu.trans hv)
  have hvv := (size_le_value v).trans hv
  have hp (x : ℕ) (hx : x.size ≤ M) :
      (x^t).size ≤ M*(2*M+1)+1 :=
    (size_pow_le x t).trans (Nat.add_le_add_right (Nat.mul_le_mul hx ht) _)
  have hsq : (v^2).size ≤ M*2+1 :=
    (size_pow_le v 2).trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ hvv) _)
  have hdif := (Nat.size_le_size (Nat.sub_le (v^2) (u^2))).trans hsq
  have hdiff := size_mul_le (t*v^t) (v^2-u^2)
  have hright := size_mul_le t (v^t)
  have hleft := size_mul_le (2*u^t*v^2) (2^b)
  have hlv := size_mul_le (2*u^t) (v^2)
  have hlu := size_mul_le 2 (u^t)
  have htwo : (2:ℕ).size=2 := by decide
  rw [Nat.size_pow] at hleft
  have hpu := hp u huv
  have hpv := hp v hvv
  have hst := (size_le_value t).trans ht
  simp only [tailOperands, PEJ11TailTest.cursor_at]
  change (2*u^t*v^2*2^b).size ≤ _ ∧ (t*v^t*(v^2-u^2)).size ≤ _
  constructor <;> nlinarith only [hleft, hlv, hlu, htwo, hpu, hsq, hb, hdiff, hright, hpv, hdif, hst]



/-- During precision selection, testing exponent t uses a single comparison
after clearing the fixed coefficient's positive denominator. -/
def precisionOperands (C : ℚ) (i q t : ℕ) : ℕ × ℕ :=
  (2^q * (2*C.num.toNat) * (i+2)^3, 2^t * C.den)

structure RegisterBounds (C : ℚ) (u v b i q R W : ℕ) : Prop where
  precision : ∀ t ≤ b, (precisionOperands C i q t).1.size ≤ W ∧
      (precisionOperands C i q t).2.size ≤ W
  constants : (2^b).size ≤ W ∧ (u^2).size ≤ W ∧ (v^2).size ≤ W
  test : ∀ k ≤ R, (tailOperands u v b k).1.size ≤ W ∧ (tailOperands u v b k).2.size ≤ W
  cursor : ∀ k ≤ R, let c := PEJ11TailTest.cursor u v k
    c.odd.size ≤ W ∧ c.numPow.size ≤ W ∧ c.denPow.size ≤ W
  product : ∀ k ≤ R, let p := productSum u v k
    p.1.size ≤ W ∧ p.2.size ≤ W ∧ (i*p.1).size ≤ W
  accumulator : ∀ k < R, let s := nonempty u v k
    s.num.size ≤ W ∧ s.den.size ≤ W ∧ s.weight.size ≤ W
  /-- Scratch integers in the nonempty successor clause, before the final
  assignment to the next numerator, denominator and running weight. -/
  update : ∀ k, k+1 < R → let s := nonempty u v k; let odd := 2*k+3
    (v^2*odd).size ≤ W ∧ (u^2*odd).size ≤ W ∧
    (s.num*(v^2*odd)).size ≤ W ∧ (2*s.weight).size ≤ W ∧ (2*s.weight*u^2).size ≤ W ∧
    (s.weight*u^2).size ≤ W

private theorem coefficient_parts (B C : ℚ) (i q : ℕ) :
    C.num.natAbs ≤ units B C i q ∧ C.den ≤ units B C i q ∧ q ≤ units B C i q := by
  let a := guardBits (2*C) + guardBits (B+1) + (argument B).den + C.num.natAbs + C.den + 8
  have ha : 0 < a := by dsimp [a]; omega
  have hblock : 0 < block B+1 := Nat.succ_pos _
  have h1 : inputUnits i q ≤ units B C i q :=
    Nat.le_mul_of_pos_left _ (Nat.mul_pos hblock ha)
  have h2 : a ≤ units B C i q :=
    (Nat.le_mul_of_pos_left _ hblock).trans
      (Nat.le_mul_of_pos_right _ (show 0 < inputUnits i q by dsimp [inputUnits]; omega))
  have hn : C.num.natAbs ≤ a := by dsimp [a]; omega
  have hd : C.den ≤ a := by dsimp [a]; omega
  exact ⟨hn.trans h2, hd.trans h2, (show q ≤ inputUnits i q by dsimp [inputUnits]; omega).trans h1⟩

private theorem precision_size {C : ℚ} {i q t M : ℕ} (hi : i.size ≤ M) (hq : q ≤ M)
    (ht : t ≤ M) (hn : C.num.natAbs ≤ M) (hd : C.den ≤ M) :
    (precisionOperands C i q t).1.size ≤ 32*(M+1)^2 ∧
    (precisionOperands C i q t).2.size ≤ 32*(M+1)^2 := by
  have hi2 : (i+2).size ≤ i.size+2 := by
    apply Nat.size_le.mpr
    rw [Nat.pow_add]
    have := Nat.lt_size_self i
    have hp : 0 < 2^i.size := by positivity
    omega
  have hc : C.num.toNat ≤ C.num.natAbs := by cases C.num <;> simp
  have hs := (size_le_value C.num.toNat).trans (hc.trans hn)
  have hv := (size_le_value C.den).trans hd
  have h1 := size_mul_le 2 C.num.toNat
  have h2 := size_mul_le (2^q) (2*C.num.toNat)
  have h3 := size_mul_le (2^q*(2*C.num.toNat)) ((i+2)^3)
  have h4 := size_mul_le (2^t) C.den
  have h5 := size_pow_le (i+2) 3
  rw [show (2:ℕ).size = 2 by decide] at h1
  rw [Nat.size_pow] at h2 h4
  dsimp only [precisionOperands]
  constructor <;> nlinarith only [h1,h2,h3,h4,h5,hi2,hi,hq,ht,hs,hv]

/-- The horizon is the explicit cap from the executable search. This also
covers every test through its *first* successful candidate and R=0. -/
theorem row_registers (B C : ℚ) (hB : 1 < B) (hC : 0 < C) (i q : ℕ) :
    let z := argument B
    let b := peLogBits q (i+1) C
    RegisterBounds C z.num.toNat z.den b i q (termCap B b) (width B C i q) := by
  let u := (argument B).num.toNat
  let v := (argument B).den
  let b := peLogBits q (i+1) C
  let R := termCap B b
  let M := units B C i q
  let F := stepBits v R * R + 1
  change RegisterBounds C u v b i q R (32*(M+1)^2)
  obtain ⟨hb, _, hR, hi, hv⟩ := row_linear B C hB hC i q
  change b ≤ M at hb
  change R ≤ M at hR
  change i.size ≤ M at hi
  change v ≤ M at hv
  have huv : u ≤ v := (argument_num_lt_den B hB).le
  have hs : stepBits v R ≤ 3*M+9 := by
    unfold stepBits
    have := Nat.log2_le_self (v+1)
    have := Nat.log2_le_self (R+3)
    omega
  have hF : F ≤ (3*M+9)*M+1 := Nat.add_le_add_right (Nat.mul_le_mul hs hR) _
  have hsizeU := (size_le_value u).trans (huv.trans hv)
  have hsizeV := (size_le_value v).trans hv
  have hsq (x : ℕ) (hx : x.size ≤ M) : (x^2).size ≤ 2*M+1 := by
    have := size_pow_le x 2
    omega
  have huu := hsq u hsizeU
  have hvv := hsq v hsizeV
  have hmax : F ≤ 32*(M+1)^2 := by nlinarith only [hF]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht
    obtain ⟨hn,hd,hq⟩ := coefficient_parts B C i q
    exact precision_size hi hq (ht.trans hb) hn hd
  · rw [Nat.size_pow]
    exact ⟨by nlinarith only [hb], by nlinarith only [huu], by nlinarith only [hvv]⟩
  · exact fun k hk => tail_size huv hv hb (hk.trans hR)
  · intro k hk
    rw [PEJ11TailTest.cursor_at]
    have ht : 2*k+1 ≤ 2*M+1 := by omega
    have hpow (x : ℕ) (hx : x.size ≤ M) : (x^(2*k+1)).size ≤ M*(2*M+1)+1 :=
      (size_pow_le _ _).trans (Nat.add_le_add_right (Nat.mul_le_mul hx ht) _)
    have h1 := (size_le_value (2*k+1)).trans ht
    have h2 := hpow u hsizeU
    have h3 := hpow v hsizeV
    exact ⟨by nlinarith only [h1], by nlinarith only [h2], by nlinarith only [h3]⟩
  · intro k hk
    obtain ⟨hn,hd⟩ := productSum_width u v R k huv hk
    have hN : (productSum u v k).1.size ≤ F := Nat.size_le.mpr hn
    have hD : (productSum u v k).2.size ≤ F := Nat.size_le.mpr hd
    have hm := size_mul_le i (productSum u v k).1
    exact ⟨hN.trans hmax, hD.trans hmax, by nlinarith only [hm, hN, hF, hi]⟩
  · intro k hk
    obtain ⟨hn,hd,hw⟩ := nonempty_width u v R k huv hk
    exact ⟨(Nat.size_le.mpr hn).trans hmax, (Nat.size_le.mpr hd).trans hmax,
      (Nat.size_le.mpr hw).trans hmax⟩
  · intro k hk
    obtain ⟨hn,_,hw⟩ := nonempty_width u v R k huv (by omega)
    have hN : (nonempty u v k).num.size ≤ F := Nat.size_le.mpr hn
    have hW : (nonempty u v k).weight.size ≤ F := Nat.size_le.mpr hw
    have hodd : (2*k+3).size ≤ 2*M+3 := (size_le_value _).trans (by omega)
    have h1 := size_mul_le (v^2) (2*k+3)
    have h2 := size_mul_le (u^2) (2*k+3)
    have h3 := size_mul_le (nonempty u v k).num (v^2*(2*k+3))
    have h4 := size_mul_le 2 (nonempty u v k).weight
    have h5 := size_mul_le (2*(nonempty u v k).weight) (u^2)
    rw [show (2:ℕ).size = 2 by decide] at h4
    exact ⟨by nlinarith only [h1,hvv,hodd], by nlinarith only [h2,huu,hodd],
      by nlinarith only [h3,hN,h1,hvv,hodd,hF], by nlinarith only [h4,hW,hF],
      by nlinarith only [h4,h5,hW,hF,huu],
      by nlinarith only [size_mul_le (nonempty u v k).weight (u^2),hW,hF,huu]⟩

theorem width_le_fixed_quadratic (B C : ℚ) (i q : ℕ) :
    width B C i q ≤ (32 * (linearCoefficient B C + 1)^2) * (inputUnits i q)^2 := by
  have hN : 1 ≤ inputUnits i q := by unfold inputUnits; omega
  have h : units B C i q + 1 ≤ (linearCoefficient B C + 1)*inputUnits i q := by
    simp only [units, Nat.add_mul, Nat.one_mul]
    omega
  unfold width
  calc 32 * (units B C i q+1)^2 ≤ 32 * ((linearCoefficient B C+1)*inputUnits i q)^2 :=
         Nat.mul_le_mul_left 32 (Nat.pow_le_pow_left h 2)
       _ = _ := by ring

/-- Specialize the uniform cap to the search's actual first hit. -/
theorem firstStop_registers (B C : ℚ) (hB : 1 < B) (hC : 0 < C) (i q : ℕ) :
    let z := argument B
    let b := peLogBits q (i+1) C
    ∃ R, PEJ11FirstStop.firstStop B b = some R ∧ R ≤ units B C i q ∧
      RegisterBounds C z.num.toNat z.den b i q R (width B C i q) := by
  dsimp only
  let b := peLogBits q (i+1) C
  have hR := terms_le_cap B hB b
  obtain ⟨_, hr, _⟩ := row_linear B C hB hC i q
  have h := row_registers B C hB hC i q
  refine ⟨terms B hB b, PEJ11FirstStop.firstStop_eq_terms B hB b, hr,
    ⟨h.precision, h.constants, fun k hk => h.test k (hk.trans hR),
     fun k hk => h.cursor k (hk.trans hR), fun k hk => h.product k (hk.trans hR),
     fun k hk => h.accumulator k (hk.trans_le hR), fun k hk => h.update k (hk.trans_le hR)⟩⟩



end CoconutDecember.PEJ11PositionBudget

namespace CoconutDecember.PEJ11PositionMachineTime.Output

open PEJ3ScoreTape (Cell Cursor encodeWord encodeWord_length)
open PEJ3CacheRoundCodes (RationalWord encodeRational)
open PEJ5WindowMachineTime.MachineCost (Runs)
open PEJ3TapeWrite (writeRight)

inductive Phase where
  | sign (den : Bool) | bits (den : Bool) | rewind (den : Bool) | halt
  deriving DecidableEq, Repr, Fintype

structure State (k : ℕ) where
  phase : Phase
  numerator : Cursor
  denominator : Cursor
  output : Cursor
  side : Fin k → Cursor

private def active : Phase → Bool
  | .sign d | .bits d | .rewind d => d
  | .halt => false

private def afterCopy (den : Bool) : Phase := if den then .rewind true else .sign true
private def afterRewind (den : Bool) : Phase := if den then .rewind false else .halt

private def pack {k : ℕ} (den : Bool) (phase : Phase) (src other dst : Cursor)
    (side : Fin k → Cursor) : State k :=
  if den then ⟨phase, other, src, dst, side⟩ else ⟨phase, src, other, dst, side⟩

/-- This microstep inspects the source cell being copied, or the two left stack tops
being restored. No magnitude or loop counter is stored in finite control. -/
private def localStep (phase : Phase) (src dst : Cursor) : Option (Phase × Cursor × Cursor) :=
  match phase with
  | .sign d =>
    match src.right with
    | .sign b :: tail =>
      some (.bits d, ⟨.sign b :: src.left,tail⟩, writeRight (.sign b) dst)
    | _ => none
  | .bits d =>
    match src.right with
    | .bit b :: tail =>
      some (.bits d, ⟨.bit b :: src.left,tail⟩, writeRight (.bit b) dst)
    | .stop :: tail =>
      some (afterCopy d, ⟨.stop :: src.left,tail⟩, writeRight .stop dst)
    | _ => none
  | .rewind d =>
    match src.left, dst.left with
    | a :: p, b :: u =>
      let back := fun phase => some (phase, Cursor.mk p (a :: src.right), Cursor.mk u (b :: dst.right))
      match a with
      | .sign _ => back (afterRewind d)
      | .bit _ | .stop => back (.rewind d)
      | _ => none
    | _, _ => none
  | .halt => none

def step {k : ℕ} (s : State k) : Option (State k) := do
  let d := active s.phase
  let src := if d then s.denominator else s.numerator
  let other := if d then s.numerator else s.denominator
  let (next, src', dst') ← localStep s.phase src s.output
  return pack d next src' other dst' s.side

private theorem local_run {k : ℕ} {d : Bool} {ph ph' : Phase} {src dst src' dst' : Cursor}
    (other : Cursor) (side : Fin k → Cursor) (hd : active ph = d)
    (hs : localStep ph src dst = some (ph',src',dst')) :
    step (pack d ph src other dst side) = some (pack d ph' src' other dst' side) := by
  cases d <;> simp [step,pack,hd,hs]

private theorem prepend {k : ℕ} {s t u : State k} {n : ℕ}
    (hs : step s = some t) (ht : Runs step t u n) : Runs step s u (n+1) := by
  unfold Runs at ht ⊢
  rw [Function.iterate_succ_apply]
  simpa only [Option.bind_some,hs] using ht

private theorem join {k : ℕ} {s t u : State k} {m n : ℕ}
    (hs : Runs step s t m) (ht : Runs step t u n) : Runs step s u (m+n) := by
  unfold Runs at *
  rw [Nat.add_comm, Function.iterate_add_apply,hs,ht]

private theorem forwardBits {k : ℕ} (d : Bool) (bs : List Bool)
    (p r u v : List Cell) (other : Cursor) (side : Fin k → Cursor) :
    let w := bs.map Cell.bit ++ [.stop]
    Runs step (pack d (.bits d) ⟨p,w++r⟩ other ⟨u,v⟩ side)
      (pack d (afterCopy d) ⟨w.reverse++p,r⟩ other ⟨w.reverse++u,v.drop w.length⟩ side)
      w.length := by
  induction bs generalizing p u v with
  | nil =>
    cases v <;> exact prepend (local_run other side rfl rfl) rfl
  | cons b bs ih =>
    let w := bs.map Cell.bit ++ [.stop]
    have hs := local_run (d:=d) (ph:=.bits d) (src:=⟨p,.bit b :: (w++r)⟩)
      (dst:=⟨u,v⟩) other side rfl (by rfl)
    have ht := prepend hs (ih (.bit b::p) (.bit b::u) v.tail)
    simpa [w, List.reverse_cons, List.append_assoc, List.drop_tail] using ht

private theorem copyFrame {k : ℕ} (d neg : Bool) (bs : List Bool)
    (p r u v : List Cell) (other : Cursor) (side : Fin k → Cursor) :
    let w := encodeWord (neg,bs)
    Runs step (pack d (.sign d) ⟨p,w++r⟩ other ⟨u,v⟩ side)
      (pack d (afterCopy d) ⟨w.reverse++p,r⟩ other ⟨w.reverse++u,v.drop w.length⟩ side)
      w.length := by
  let w := bs.map Cell.bit ++ [.stop]
  have hs := local_run (d:=d) (ph:=.sign d) (src:=⟨p,.sign neg :: (w++r)⟩)
    (dst:=⟨u,v⟩) other side rfl (by rfl)
  have ht := prepend hs (forwardBits d bs (.sign neg::p) r (.sign neg::u) v.tail other side)
  simpa [w,encodeWord,List.reverse_cons,List.append_assoc,List.drop_tail] using ht

private theorem rewindBits {k : ℕ} (d neg : Bool) (bs : List Bool)
    (p r u v : List Cell) (other : Cursor) (side : Fin k → Cursor) :
    let w := .sign neg :: bs.map Cell.bit
    Runs step (pack d (.rewind d) ⟨w.reverse++p,r⟩ other ⟨w.reverse++u,v⟩ side)
      (pack d (afterRewind d) ⟨p,w++r⟩ other ⟨u,w++v⟩ side) w.length := by
  induction bs using List.reverseRecOn generalizing r v with
  | nil => exact prepend (local_run other side rfl rfl) rfl
  | append_singleton bs b ih =>
    let w : List Cell := .sign neg :: bs.map Cell.bit
    have hs := local_run (d:=d) (ph:=.rewind d) (src:=⟨.bit b :: (w.reverse++p),r⟩)
      (dst:=⟨.bit b :: (w.reverse++u),v⟩) other side rfl (by rfl)
    have ht := prepend hs (ih (.bit b :: r) (.bit b :: v))
    simpa [w,List.reverse_cons,List.append_assoc] using ht

private theorem rewindFrame {k : ℕ} (d neg : Bool) (bs : List Bool)
    (p r u v : List Cell) (other : Cursor) (side : Fin k → Cursor) :
    let w := encodeWord (neg,bs)
    Runs step (pack d (.rewind d) ⟨w.reverse++p,r⟩ other ⟨w.reverse++u,v⟩ side)
      (pack d (afterRewind d) ⟨p,w++r⟩ other ⟨u,w++v⟩ side) w.length := by
  let w : List Cell := .sign neg :: bs.map Cell.bit
  have hs := local_run (d:=d) (ph:=.rewind d) (src:=⟨.stop :: (w.reverse++p),r⟩)
    (dst:=⟨.stop :: (w.reverse++u),v⟩) other side rfl (by rfl)
  have ht := prepend hs (rewindBits d neg bs p (.stop::r) u (.stop::v) other side)
  simpa [w,encodeWord,List.reverse_cons,List.append_assoc] using ht

def framed (negative : Bool) (xs : List Bool) (p r : List Cell) : Cursor :=
  ⟨p,encodeWord (negative,xs) ++ r⟩

/-- The two input heads and every side tape are restored; the output head finishes on
the numerator sign. Its prefix and the cells beyond the overwritten output survive. -/
theorem encodeRational_runs {k : ℕ} (neg : Bool) (num den : List Bool)
    (np nr dp dr outPast old : List Cell) (side : Fin k → Cursor) :
    let n := framed neg num np nr
    let d := framed false den dp dr
    let cells := encodeRational ⟨(neg,num),den⟩
    Runs step (State.mk (.sign false) n d ⟨outPast,old⟩ side)
      (State.mk .halt n d ⟨outPast,cells ++ old.drop cells.length⟩ side)
      (2*(num.length+den.length+4)) := by
  let n := encodeWord (neg,num)
  let d := encodeWord (false,den)
  let nc : Cursor := ⟨n.reverse++np,nr⟩
  let u := n.reverse++outPast
  let t := old.drop n.length
  let rest := t.drop d.length
  have h1 := copyFrame false neg num np nr outPast old (framed false den dp dr) side
  have h2 := copyFrame true false den dp dr u t nc side
  have h3 := rewindFrame true false den dp dr u rest nc side
  have h4 := rewindFrame false neg num np nr outPast (d++rest) (framed false den dp dr) side
  have h := join (join (join h1 h2) h3) h4
  simpa [n,d,nc,u,t,rest,framed,pack,afterCopy,afterRewind,encodeRational,
    List.append_assoc,List.drop_drop, two_mul, Nat.add_assoc,
    Nat.add_left_comm,Nat.add_comm] using h

/-- When the two reduced components of a rational are supplied on separate tapes,
the output is the framed evaluator's canonical fraction in twice its encoded width. -/
theorem fractionOf_runs {k : ℕ} (x : ℚ)
    (np nr dp dr outPast old : List Cell) (side : Fin k → Cursor) :
    let w := PEJ5FramedRowAndCache.fractionOf x
    let n := framed w.numerator.1 w.numerator.2 np nr
    let d := framed false w.denominator dp dr
    let cells := encodeRational w
    Runs step (State.mk (.sign false) n d ⟨outPast,old⟩ side)
      (State.mk .halt n d ⟨outPast,cells ++ old.drop cells.length⟩ side)
      (2*(x.num.natAbs.size+x.den.size+4)) := by
  let w := PEJ5FramedRowAndCache.fractionOf x
  have size (a : ℕ) : (PEJ3WeightEncode.encode a).length = a.size := Nat.size_eq_bits_len a
  simpa [w,PEJ5FramedRowAndCache.fractionOf,PEJ3ScoreBitInput.encodeSigned,size] using
    encodeRational_runs w.numerator.1 w.numerator.2 w.denominator np nr dp dr outPast old side

end CoconutDecember.PEJ11PositionMachineTime.Output

namespace CoconutDecember.PEJ11PositionMachine.Series

open PEJ3BitSubtract (value)
open PEJ3WeightEncode (encode encode_value encode_canonical)
open PEJ3WeightBitCost (trimBits trimBits_spec)
open PEJ3PhysicalTableBuild (trimBits_eq_encode)
open PEJ11ProductSum (productSum nonempty)
open PEJ11TailTest (cursor)

abbrev Bits := List Bool

/-- Arithmetic writes a canonical little-endian bit string. Trimming bounds
the next input length by its value even when the ripple pass emitted padding. -/
def plus (x y : Bits) : Bits := trimBits (PEJ3BitAdd.add x y)
def times (x y : Bits) : Bits := trimBits (PEJ3BitMultiply.mul x y)

theorem plus_eq (x y : Bits) : plus x y = encode (value x + value y) := by
  rw [plus,trimBits_eq_encode,PEJ3BitAdd.add_value]

theorem times_eq (x y : Bits) : times x y = encode (value x * value y) := by
  rw [times,trimBits_eq_encode,PEJ3BitMultiply.mul_value]

structure BaseWords where
  u : Bits
  v : Bits
  uSq : Bits
  vSq : Bits
  gap : Bits

/-- Constants installed once for the fixed geometric base. -/
def baseWords (u v : ℕ) : BaseWords :=
  ⟨encode u,encode v,encode (u^2),encode (v^2),encode (v^2-u^2)⟩

structure Registers where
  order : Bits
  odd : Bits
  numPower : Bits
  denPower : Bits
  num : Bits
  den : Bits
  weight : Bits
  initial : Bool
  deriving DecidableEq, Repr

def initial (c : BaseWords) : Registers :=
  ⟨[],[true],c.u,c.v,[],[true],[],true⟩

def comparison (c : BaseWords) (tol : Bits) (s : Registers) : Bits × Bits :=
  let left := times (times (plus s.numPower s.numPower) c.vSq) tol
  let right := times (times s.odd s.denPower) c.gap
  (left, right)

def accepts (c : BaseWords) (tol : Bits) (s : Registers) : Bool :=
  let args := comparison c tol s
  PEJ3SignedCompare.le (false,args.1) (false,args.2)

/-- Advance the three tail registers and consume exactly the term that was
just tested. The shared scale and weighted power feed the next accumulator. -/
def advance (c : BaseWords) (s : Registers) : Registers :=
  let out := if s.initial then (plus c.u c.u, c.v, c.u) else
      let d := times c.vSq s.odd
      let t := times s.weight c.uSq
      (plus (times s.num d) (plus t t), times s.den d, times t s.odd)
  ⟨plus s.order [true],plus s.odd [false,true],times s.numPower c.uSq,times s.denPower c.vSq,
    out.1,out.2.1,out.2.2,false⟩

/-- The specification pairs the first omitted power with the accumulator of
the preceding terms. No partial sums are recomputed by the running program. -/
def expected (u v r : ℕ) : Registers :=
  let t := cursor u v r
  let p := productSum u v r
  ⟨encode r,encode t.odd,encode t.numPow,encode t.denPow,encode p.1,encode p.2,
    encode (match r with | 0 => 0 | n+1 => (nonempty u v n).weight), decide (r=0)⟩

theorem initial_expected (u v : ℕ) : initial (baseWords u v) = expected u v 0 := by
  simp [initial,baseWords,expected,cursor,productSum,show encode 1 = [true] from by decide]

theorem advance_expected (u v r : ℕ) :
    advance (baseWords u v) (expected u v r) = expected u v (r+1) := by
  cases r with
  | zero =>
    simp [advance,baseWords,expected,PEJ11TailTest.cursor,PEJ11TailTest.advance,
      PEJ11ProductSum.nonempty,PEJ11ProductSum.productSum,plus_eq,times_eq,encode_value,
      PEJ3BitSubtract.value,PEJ3BitSubtract.digit,two_mul]
  | succ r =>
    simp only [advance,baseWords,expected,PEJ11TailTest.cursor_at,PEJ11ProductSum.productSum,
      Nat.succ_ne_zero,decide_false, Bool.false_eq_true, if_false,plus_eq,times_eq,encode_value]
    simp only [PEJ3BitSubtract.value,PEJ3BitSubtract.digit]
    congr 1 <;> congr 1 <;> simp [PEJ11ProductSum.nonempty,PEJ11ProductSum.advance,
      Nat.mul_add,Nat.pow_add,Nat.add_assoc,Nat.mul_assoc] <;> ring_nf <;> simp

theorem comparison_expected (u v r : ℕ) (tol : Bits) :
    let c := cursor u v r
    comparison (baseWords u v) tol (expected u v r) =
      (encode ((2*c.numPow*v^2)*value tol), encode (c.odd*c.denPow*(v^2-u^2))) := by
  simp [comparison,baseWords,expected,times_eq,plus_eq,encode_value,two_mul]

theorem accepts_expected (u v r : ℕ) (tol : Bits) :
    accepts (baseWords u v) tol (expected u v r) =
      PEJ11TailTest.accept (value tol) (u^2) (v^2) (cursor u v r) := by
  apply Bool.eq_iff_iff.mpr
  rw [accepts,comparison_expected,PEJ3SignedCompare.le_iff]
  simp [PEJ3SignedSubtract.decode,encode_value,PEJ11TailTest.accept]
  exact_mod_cast Iff.rfl

/-- Only an unsuccessful check consumes one unit of the remaining cap. -/
def scan (c : BaseWords) (tol : Bits) : ℕ → Registers → Option Registers
  | 0, s => if accepts c tol s then some s else none
  | n+1, s => if accepts c tol s then some s else scan c tol n (advance c s)

theorem scan_at (u v : ℕ) (tol : Bits) (fuel r : ℕ) :
    scan (baseWords u v) tol fuel (expected u v r) =
      (PEJ11FirstStop.scan (value tol) (u^2) (v^2) fuel r (cursor u v r)).map (expected u v) := by
  induction fuel generalizing r with
  | zero =>
    simp only [scan,PEJ11FirstStop.scan,accepts_expected]
    split <;> rfl
  | succ fuel ih =>
    simp only [scan,PEJ11FirstStop.scan,accepts_expected]
    split
    · rfl
    · rw [advance_expected,ih]
      rfl

/-- The dyadic word may be padded, since the comparison reads its value. -/
theorem scan_first (B : ℚ) (hB : 1<B) (b : ℕ) (tol : Bits) (htol : value tol = 2^b) :
    let z := PELogSeries.argument B
    let c := baseWords z.num.toNat z.den
    scan c tol (PELogSeries.termCap B b) (initial c) =
      some (expected z.num.toNat z.den (PELogSeries.terms B hB b)) := by
  dsimp only
  rw [initial_expected,scan_at,htol]
  change (PEJ11FirstStop.firstStop B b).map _ = _
  rw [PEJ11FirstStop.firstStop_eq_terms]
  rfl

/-- A check occurs even at a zero remaining cap. The counter is kept
separate from the bit-string operands of the arithmetic circuit. -/
def visits (c : BaseWords) (tol : Bits) : ℕ → Registers → ℕ
  | 0, _ => 1
  | n+1, s => if accepts c tol s then 1 else 1 + visits c tol n (advance c s)

private theorem visits_to (u v : ℕ) (tol : Bits) (target : ℕ)
    (hit : accepts (baseWords u v) tol (expected u v target) = true)
    (miss : ∀ j < target, accepts (baseWords u v) tol (expected u v j) = false)
    (fuel r : ℕ) (lo : r ≤ target) (hi : target ≤ r+fuel) :
    visits (baseWords u v) tol fuel (expected u v r) = target-r+1 := by
  induction fuel generalizing r with
  | zero => simp [visits]; omega
  | succ fuel ih =>
    by_cases h : r = target
    · subst r
      simp [visits,hit]
    · have hr : r < target := by omega
      simp only [visits,miss r hr,Bool.false_eq_true,if_false,advance_expected]
      rw [ih (r+1) (by omega) (by omega)]
      omega

theorem first_visits (B : ℚ) (hB : 1<B) (b : ℕ) (tol : Bits) (htol : value tol = 2^b) :
    let z := PELogSeries.argument B
    let c := baseWords z.num.toNat z.den
    visits c tol (PELogSeries.termCap B b) (initial c) = PELogSeries.terms B hB b + 1 := by
  dsimp only
  rw [initial_expected]
  let R := PELogSeries.terms B hB b
  obtain ⟨hit,miss⟩ := PELogSeries.terms_spec B hB b
  have gate (j : ℕ) :
      accepts (baseWords (PELogSeries.argument B).num.toNat (PELogSeries.argument B).den) tol
        (expected (PELogSeries.argument B).num.toNat (PELogSeries.argument B).den j) = true ↔
      PELogSeries.tailBound B j ≤ J5.rowUnit b := by
    rw [accepts_expected,htol]
    exact PEJ11FirstStop.cursorAccept_iff B hB b j
  exact visits_to _ _ tol R ((gate R).2 hit)
    (fun j hj => Bool.eq_false_iff.mpr fun h => (not_le_of_gt (miss j hj)) ((gate j).1 h))
    _ 0 (Nat.zero_le _) (by simpa using PELogSeries.terms_le_cap B hB b)

theorem output_fraction (B : ℚ) (hB : 1<B) (b : ℕ) (tol : Bits) (htol : value tol = 2^b) :
    let z := PELogSeries.argument B
    let c := baseWords z.num.toNat z.den
    ∃ out, scan c tol (PELogSeries.termCap B b) (initial c) = some out ∧
      value out.order = PELogSeries.terms B hB b ∧ 0 < value out.den ∧
      (value out.num : ℚ) / (value out.den : ℚ) = PELogSeries.logSeries B (value out.order) := by
  let z := PELogSeries.argument B
  let r := PELogSeries.terms B hB b
  refine ⟨expected z.num.toNat z.den r, scan_first B hB b tol htol, ?_⟩
  simp only [expected,encode_value]
  exact ⟨rfl,(PEJ11ProductSum.productSum_value _ _ _ z.den_pos).1,
    PEJ11SeriesBridge.productSum_eq_logSeries B hB r⟩

/-- Uniform register width, with the fixed denominator separated from the
series horizon. Its growth at fixed base is O((R+1) log(R+2)). -/
def registerBound (v R : ℕ) : ℕ :=
  max (2*R+1) (max ((v.log2+1)*(2*R+1)) (PEJ11ProductSum.stepBits v R*R+1)) + 1

private theorem length_of_value_le {n e : ℕ} (h : n ≤ 2^e) :
    (encode n).length ≤ e+1 :=
  PEJ3BinaryWidths.length_le_of_value_le_pow (encode_canonical n) (by rw [encode_value]; exact h)

/-- This bounds the actual lengths after canonical output writes, including
the power registers used by the first-omitted-term comparison. -/
theorem register_width (u v cap r : ℕ) (hu : u ≤ v) (hr : r ≤ cap) :
    let s := expected u v r
    let W := registerBound v cap
    s.order.length ≤ W ∧ s.odd.length ≤ W ∧ s.numPower.length ≤ W ∧ s.denPower.length ≤ W ∧
      s.num.length ≤ W ∧ s.den.length ≤ W ∧ s.weight.length ≤ W := by
  let e := 2*cap+1
  let p := (v.log2+1)*e
  let a := PEJ11ProductSum.stepBits v cap*cap+1
  have leW₁ : e+1 ≤ registerBound v cap := by unfold registerBound e; omega
  have leW₂ : p+1 ≤ registerBound v cap := by unfold registerBound p e; omega
  have leW₃ : a+1 ≤ registerBound v cap := by unfold registerBound a; omega
  have ho : 2*r+1 ≤ e := by unfold e; omega
  have hpv : v^(2*r+1) ≤ 2^p := by
    calc
      v^(2*r+1) ≤ (2^(v.log2+1))^(2*r+1) := Nat.pow_le_pow_left Nat.lt_log2_self.le _
      _ = 2^((v.log2+1)*(2*r+1)) := (Nat.pow_mul ..).symm
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ ho)
  have hpu : u^(2*r+1) ≤ 2^p := (Nat.pow_le_pow_left hu _).trans hpv
  obtain ⟨hn,hd⟩ := PEJ11ProductSum.productSum_width u v cap r hu hr
  have hwt : (match r with | 0 => 0 | n+1 => (nonempty u v n).weight) ≤ 2^a := by
    cases r with
    | zero => exact Nat.zero_le _
    | succ r => exact (PEJ11ProductSum.nonempty_width u v cap r hu (by omega)).2.2.le
  simp only [expected,PEJ11TailTest.cursor_at]
  exact ⟨(length_of_value_le ((by omega : r ≤ e).trans Nat.lt_two_pow_self.le)).trans leW₁,
    (length_of_value_le (ho.trans Nat.lt_two_pow_self.le)).trans leW₁,
    (length_of_value_le hpu).trans leW₂,(length_of_value_le hpv).trans leW₂,
    (length_of_value_le hn.le).trans leW₃,(length_of_value_le hd.le).trans leW₃,
    (length_of_value_le hwt).trans leW₃⟩

end CoconutDecember.PEJ11PositionMachine.Series

namespace CoconutDecember.PEJ11PositionMachine.Series.PhysicalGate

open PEJ3ScoreTape (Cursor Cell)
open PEJ3PhysicalHorner
open PEJ3FixedTape
open PEJ3FixedStack.Physical (Represents)
open PEJ3BitMultiply (mul)
open PEJ3BitSubtract (value)

abbrev At (t : Cursor) (w : Bits) := ∃ past tail, t = Threshold.unsigned w past tail
abbrev Buffer (t : Cursor) := ∃ past tail, t = Threshold.buffer past tail
abbrev Clean (b : Product.Banks) := ∀ i, Represents (b.read i) []

/-- Each product consumes the actual frames returned by the preceding call,
and the same six multiplication work tapes return to their empty state. -/
private theorem multiply_at (fuel : List Unit) (a b : Bits) (x y z : Cursor) (banks : Product.Banks)
    (hx : At x a) (hy : At y b) (hz : Buffer z) (hc : Clean banks)
    (hf : Product.ticksBound a.length b.length ≤ fuel.length) :
    ∃ r k, Threshold.multiply fuel x y z banks = some (r,k) ∧
      At r.target (mul a b) ∧ Clean r.banks ∧ r.acc = x ∧ r.score = y ∧
      k ≤ Product.ticksBound a.length b.length := by
  obtain ⟨xp,xr,rfl⟩ := hx
  obtain ⟨yp,yr,rfl⟩ := hy
  obtain ⟨zp,zr,rfl⟩ := hz
  obtain ⟨r,k,hs,_,ha,hb,ho,clean,ht⟩ :=
    Threshold.multiply_framed fuel a b xp xr yp yr zp zr banks hc hf
  exact ⟨r,k,hs,⟨zp,_,ho⟩,clean,ha,hb,ht⟩

structure Inputs where
  numPower : Cursor
  twiceVSq : Cursor
  tolerance : Cursor
  odd : Cursor
  denPower : Cursor
  gap : Cursor

structure Work where
  leftInner : Cursor
  leftFinal : Cursor
  rightInner : Cursor
  rightFinal : Cursor
  banks : Product.Banks

structure Products where
  left : Cursor
  right : Cursor
  banks : Product.Banks
  ticks : ℕ

def products (fuel : List Unit) (i : Inputs) (w : Work) : Option Products := do
  let (l₁,t₁) ← Threshold.multiply fuel i.numPower i.twiceVSq w.leftInner w.banks
  let (l₂,t₂) ← Threshold.multiply fuel l₁.target i.tolerance w.leftFinal l₁.banks
  let (r₁,t₃) ← Threshold.multiply fuel i.odd i.denPower w.rightInner l₂.banks
  let (r₂,t₄) ← Threshold.multiply fuel r₁.target i.gap w.rightFinal r₁.banks
  return ⟨l₂.target,r₂.target,r₂.banks,t₁+t₂+t₃+t₄⟩

structure GateWords where
  numPower : Bits
  twiceVSq : Bits
  tolerance : Bits
  odd : Bits
  denPower : Bits
  gap : Bits

def Inputs.atWords (i : Inputs) (w : GateWords) : Prop :=
  At i.numPower w.numPower ∧ At i.twiceVSq w.twiceVSq ∧ At i.tolerance w.tolerance ∧
  At i.odd w.odd ∧ At i.denPower w.denPower ∧ At i.gap w.gap

def Work.ready (work : Work) : Prop :=
  Buffer work.leftInner ∧ Buffer work.leftFinal ∧ Buffer work.rightInner ∧
  Buffer work.rightFinal ∧ Clean work.banks

def GateWords.left (w : GateWords) := mul (mul w.numPower w.twiceVSq) w.tolerance
def GateWords.right (w : GateWords) := mul (mul w.odd w.denPower) w.gap

/-- Sum of the four existing physical product tick bounds on the returned
raw bit strings, including word restoration and transfer to output. -/
def clock (w : GateWords) : ℕ :=
  Product.ticksBound w.numPower.length w.twiceVSq.length +
  Product.ticksBound (mul w.numPower w.twiceVSq).length w.tolerance.length +
  Product.ticksBound w.odd.length w.denPower.length +
  Product.ticksBound (mul w.odd w.denPower).length w.gap.length

theorem products_framed (fuel : List Unit) (i : Inputs) (work : Work) (w : GateWords)
    (hi : i.atWords w) (hw : work.ready) (hf : clock w ≤ fuel.length) :
    ∃ res, products fuel i work = some res ∧ At res.left w.left ∧ At res.right w.right ∧
      Clean res.banks ∧ res.ticks ≤ clock w := by
  obtain ⟨hn,hv,ht,ho,hd,hg⟩ := hi
  obtain ⟨wl,wl',wr,wr',hb⟩ := hw
  unfold clock at hf
  obtain ⟨l,k₁,hl,hlOut,h₁,_,_,hk₁⟩ := multiply_at fuel _ _ _ _ _ _ hn hv wl hb (by omega)
  obtain ⟨l',k₂,hl',hlOut',h₂,_,_,hk₂⟩ := multiply_at fuel _ _ _ _ _ _ hlOut ht wl' h₁ (by omega)
  obtain ⟨r,k₃,hr,hrOut,h₃,_,_,hk₃⟩ := multiply_at fuel _ _ _ _ _ _ ho hd wr h₂ (by omega)
  obtain ⟨r',k₄,hr',hrOut',h₄,_,_,hk₄⟩ := multiply_at fuel _ _ _ _ _ _ hrOut hg wr' h₃ (by omega)
  refine ⟨⟨l'.target,r'.target,r'.banks,k₁+k₂+k₃+k₄⟩,?_,hlOut',hrOut',h₄,?_⟩
  · simp [products,hl,hl',hr,hr']
  · dsimp only
    unfold clock
    omega

/-- The comparison controller receives both actual product cursors,
skips their origin markers, and returns to both frame heads at the decision. -/
def branchEntry (x y marker : Cursor) : Option ThresholdSearch.Config := do
  let a ← PEJ3ScratchStage.advanceOrigin x
  let b ← PEJ3ScratchStage.advanceOrigin y
  return ⟨.one,.start,a,b,marker⟩

theorem branch_framed {x y : Cursor} {a b : Bits} (hx : At x a) (hy : At y b) (marker : Cursor) :
    ∃ cfg, branchEntry x y marker = some cfg ∧
      ThresholdSearch.run (ThresholdSearch.round a b) cfg =
        { cfg with phase := if PEJ3FramedHeadBitTime.Precision.fits a b then .finish else .grow .one } := by
  obtain ⟨xp,xr,rfl⟩ := hx
  obtain ⟨yp,yr,rfl⟩ := hy
  exact ⟨_,rfl,ThresholdSearch.round_framed .one a b (.origin::xp) xr (.origin::yp) yr marker⟩

/-- Connect the physical product and comparison stages at one iteration
of the J.11 cursor, including equality. No division is performed. -/
theorem branch_for_registers (u v r : ℕ) (tol : Bits) (i : Inputs) (work : Work)
    (fuel : List Unit) (marker : Cursor) :
    let s := expected u v r
    let w : GateWords := ⟨s.numPower,PEJ3WeightEncode.encode (2*v^2),tol,s.odd,s.denPower,
      PEJ3WeightEncode.encode (v^2-u^2)⟩
    i.atWords w → work.ready → clock w ≤ fuel.length →
    ∃ res cfg, products fuel i work = some res ∧ Clean res.banks ∧ res.ticks ≤ clock w ∧
      branchEntry res.left res.right marker = some cfg ∧
      ThresholdSearch.run (ThresholdSearch.round w.left w.right) cfg =
        {cfg with phase := if PEJ11TailTest.accept (value tol) (u^2) (v^2) (PEJ11TailTest.cursor u v r)
          then .finish else .grow .one} := by
  dsimp only
  intro hi hw hf
  obtain ⟨res,hr,hx,hy,hc,ht⟩ := products_framed fuel i work _ hi hw hf
  obtain ⟨cfg,he,hb⟩ := branch_framed hx hy marker
  refine ⟨res,cfg,hr,hc,ht,he,?_⟩
  rw [hb]
  let w : GateWords := ⟨(expected u v r).numPower,PEJ3WeightEncode.encode (2*v^2),tol,
    (expected u v r).odd,(expected u v r).denPower,PEJ3WeightEncode.encode (v^2-u^2)⟩
  have heq : PEJ3FramedHeadBitTime.Precision.fits w.left w.right =
      PEJ11TailTest.accept (value tol) (u^2) (v^2) (PEJ11TailTest.cursor u v r) := by
    apply Bool.eq_iff_iff.mpr
    rw [PEJ3FramedHeadBitTime.Precision.fits_iff]
    simp only [w,GateWords.left,GateWords.right,expected,PEJ3BitMultiply.mul_value,
      PEJ3WeightEncode.encode_value,PEJ11TailTest.accept,decide_eq_true_eq]
    simp only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]
  rw [heq]

end CoconutDecember.PEJ11PositionMachine.Series.PhysicalGate

namespace CoconutDecember.PEJ11PositionMachine.Series.PhysicalAdvance

open PhysicalGate PEJ3FixedTape PEJ3PhysicalHorner
open PEJ3ScoreTape (Cursor Cell)
open PEJ3BitMultiply (mul)

inductive Slot where
  | order | odd | numPower | denPower | num | den | weight
  | u | v | uSq | vSq | one | two
  | scale | scaledWeight | leftTerm | rightTerm
  | nextOrder | nextOdd | nextNumPower | nextDenPower | nextNum | nextDen | nextWeight
  deriving DecidableEq, Repr

inductive Op where | add | mul deriving DecidableEq, Repr
structure Instr where
  op : Op
  dest : Slot
  left : Slot
  right : Slot
  deriving DecidableEq, Repr

abbrev Files := Slot → Cursor
abbrev Words := Slot → Bits

structure TapeState where
  files : Files
  banks : Product.Banks

def Represents (s : TapeState) (w : Words) : Prop :=
  (∀ n, At (s.files n) (w n)) ∧ Clean s.banks

def Op.word : Op → Bits → Bits → Bits
  | .add => plus
  | .mul => times

def wordStep (i : Instr) (w : Words) : Words :=
  Function.update w i.dest (i.op.word (w i.left) (w i.right))

def wordRun (is : List Instr) (w : Words) := is.foldl (fun w i => wordStep i w) w

def ticksNeeded (i : Instr) (w : Words) :=
  match i.op with
  | .add => 0
  | .mul => Product.ticksBound (w i.left).length (w i.right).length

def allowance : List Instr → Words → ℕ
  | [], _ => 0
  | i::is, w => max (ticksNeeded i w) (allowance is (wordStep i w))

/-- Store the physically restored operand heads as well as the overwritten
destination. The instruction list assigns different tapes to the three roles. -/
def restore (s : TapeState) (i : Instr) (left right : Cursor) : TapeState :=
  ⟨Function.update (Function.update s.files i.left left) i.right right,s.banks⟩

private theorem restore_same (s : TapeState) (i : Instr) :
    restore s i (s.files i.left) (s.files i.right) = s := by
  cases s with
  | mk f b =>
    simp [restore]

def write (s : TapeState) (dest : Slot) (out : Cursor) (banks : Product.Banks) : TapeState :=
  ⟨Function.update s.files dest out,banks⟩

/-- The multiply stage trims the frame written by the six-bank product
program. Each call starts both input heads and the output head at origins. -/
def perform (fuel : List Unit) (i : Instr) (s : TapeState) : Option TapeState :=
  let x := s.files i.left
  let y := s.files i.right
  let z := s.files i.dest
  match i.op with
  | .add => do
    let a ← AddTrim.run x y z false
    return write (restore s i a.addReceipt.leftInput a.addReceipt.rightInput) i.dest a.output s.banks
  | .mul => do
    let (p,_) ← Threshold.multiply fuel x y z s.banks
    let (out,_) ← Trim.runAtOrigin p.target
    return write (restore s i p.acc p.score) i.dest out p.banks

private theorem write_spec (s : TapeState) (w : Words) (h : Represents s w) (a : Slot)
    {out : Cursor} {b : Bits} (hb : At out b) {banks : Product.Banks} (hc : Clean banks) :
    Represents (write s a out banks) (Function.update w a b) := by
  refine ⟨fun j => ?_,hc⟩
  by_cases hj : j=a
  · subst j
    simpa [write] using hb
  · simpa [write,Function.update_of_ne hj] using h.1 j

private theorem add_at (a b : Bits) (x y z : Cursor) (hx : At x a) (hy : At y b) (hz : Buffer z) :
    ∃ r, AddTrim.run x y z false = some r ∧ At r.output (plus a b) ∧
      r.addReceipt.leftInput = x ∧ r.addReceipt.rightInput = y := by
  obtain ⟨xp,xr,rfl⟩ := hx
  obtain ⟨yp,yr,rfl⟩ := hy
  obtain ⟨zp,zr,rfl⟩ := hz
  obtain ⟨r,hr,he⟩ := Option.map_eq_some_iff.mp (AddTrim.run_framed a b false xp xr yp yr zp zr)
  have old := AddTrim.run_resets a b false xp xr yp yr zp zr hr
  exact ⟨r,hr,⟨zp,_,congrArg Prod.fst he⟩,old.1,old.2.1⟩

private theorem mul_at (fuel : List Unit) (a b : Bits) (x y z : Cursor) (banks : Product.Banks)
    (hx : At x a) (hy : At y b) (hz : Buffer z) (hc : Clean banks)
    (hf : Product.ticksBound a.length b.length ≤ fuel.length) :
    ∃ r k out traffic, Threshold.multiply fuel x y z banks = some (r,k) ∧
      Trim.runAtOrigin r.target = some (out,traffic) ∧ At out (times a b) ∧
      Clean r.banks ∧ r.acc = x ∧ r.score = y := by
  obtain ⟨xp,xr,rfl⟩ := hx
  obtain ⟨yp,yr,rfl⟩ := hy
  obtain ⟨zp,zr,rfl⟩ := hz
  obtain ⟨r,k,hr,_,hl,hy,ht,hclean,_⟩ :=
    Threshold.multiply_framed fuel a b xp xr yp yr zp zr banks hc hf
  have hg := Trim.runAtOrigin_framed false (mul a b) zp (zr.drop ((mul a b).length+2))
  exact ⟨r,k,_,_,hr,by rw [ht]; exact hg,⟨zp,_,rfl⟩,hclean,hl,hy⟩

theorem perform_spec (fuel : List Unit) (i : Instr) (s : TapeState) (w : Words)
    (h : Represents s w) (hf : ticksNeeded i w ≤ fuel.length) :
    ∃ next, perform fuel i s = some next ∧ Represents next (wordStep i w) := by
  obtain ⟨past,tail,hz⟩ := h.1 i.dest
  have hd : Buffer (s.files i.dest) := ⟨past,_,hz⟩
  cases hop : i.op with
  | add =>
    obtain ⟨r,hr,out,hl,hy⟩ := add_at _ _ _ _ _ (h.1 i.left) (h.1 i.right) hd
    refine ⟨write s i.dest r.output s.banks, ?_, ?_⟩
    · simp [perform,hop,hr,hl,hy,restore_same]
    · simpa only [wordStep,hop,Op.word] using (write_spec s w h i.dest out h.2)
  | mul =>
    obtain ⟨r,k,out,traffic,hr,ht,hout,hc,hl,hy⟩ := mul_at fuel _ _ _ _ _ _
      (h.1 i.left) (h.1 i.right) hd h.2 (by simpa [ticksNeeded,hop] using hf)
    refine ⟨write s i.dest out r.banks, ?_, ?_⟩
    · simp [perform,hop,hr,ht,hl,hy,restore_same]
    · simpa only [wordStep,hop,Op.word] using (write_spec s w h i.dest hout hc)

def execute (fuel : List Unit) : List Instr → TapeState → Option TapeState
  | [], s => some s
  | i::is, s => (perform fuel i s).bind (execute fuel is)

theorem execute_spec (fuel : List Unit) (is : List Instr) (s : TapeState) (w : Words)
    (h : Represents s w) (hf : allowance is w ≤ fuel.length) :
    ∃ next, execute fuel is s = some next ∧ Represents next (wordRun is w) := by
  induction is generalizing s w with
  | nil => exact ⟨s,rfl,h⟩
  | cons i is ih =>
    obtain ⟨m,hm,hmw⟩ := perform_spec fuel i s w h ((le_max_left _ _).trans hf)
    obtain ⟨q,hq,hqw⟩ := ih m _ hmw ((le_max_right _ _).trans hf)
    exact ⟨q,by simp [execute,hm,hq],hqw⟩

def common : List Instr :=
  [⟨.add,.nextOrder,.order,.one⟩, ⟨.add,.nextOdd,.odd,.two⟩,
   ⟨.mul,.nextNumPower,.numPower,.uSq⟩, ⟨.mul,.nextDenPower,.denPower,.vSq⟩]

def plan (initial : Bool) : List Instr :=
  common ++ (if initial then [⟨.mul,.nextNum,.u,.two⟩] else
    [⟨.mul,.scale,.vSq,.odd⟩, ⟨.mul,.scaledWeight,.weight,.uSq⟩,
     ⟨.mul,.leftTerm,.num,.scale⟩, ⟨.mul,.rightTerm,.scaledWeight,.two⟩,
     ⟨.add,.nextNum,.leftTerm,.rightTerm⟩, ⟨.mul,.nextDen,.den,.scale⟩,
     ⟨.mul,.nextWeight,.scaledWeight,.odd⟩])

theorem plan_distinct (first : Bool) : ∀ i ∈ plan first,
    i.left ≠ i.right ∧ i.dest ≠ i.left ∧ i.dest ≠ i.right := by
  cases first <;> decide

def inputs (c : BaseWords) (s : Registers) (scratch : Words) : Words
  | .order => s.order | .odd => s.odd | .numPower => s.numPower | .denPower => s.denPower
  | .num => s.num | .den => s.den | .weight => s.weight
  | .u => c.u | .v => c.v | .uSq => c.uSq | .vSq => c.vSq
  | .one => [true] | .two => [false,true]
  | j => scratch j

def outputWords (first : Bool) (w : Words) : Registers :=
  ⟨w .nextOrder,w .nextOdd,w .nextNumPower,w .nextDenPower,w .nextNum,
    w (if first then .v else .nextDen),w (if first then .u else .nextWeight),false⟩

private theorem double_eq (w : Bits) : times w [false,true] = plus w w := by
  simp [times_eq,plus_eq,PEJ3BitSubtract.value,PEJ3BitSubtract.digit,Nat.mul_two]

set_option maxHeartbeats 600000 in
theorem plan_word (c : BaseWords) (s : Registers) (scratch : Words) :
    outputWords s.initial (wordRun (plan s.initial) (inputs c s scratch)) = advance c s := by
  cases h : s.initial <;>
    simp [h,outputWords,wordRun,plan,common,wordStep,Op.word,inputs,advance,
      Function.update, double_eq]

/-- A whole unsuccessful test advances both cursor powers and all three
sum registers on the same physical work banks. All seven output heads
are at the origins of their next framed words. -/
theorem round_advance (c : BaseWords) (s : Registers) (scratch : Words) (phys : TapeState)
    (fuel : List Unit) (h : Represents phys (inputs c s scratch))
    (hf : allowance (plan s.initial) (inputs c s scratch) ≤ fuel.length) :
    ∃ next words, execute fuel (plan s.initial) phys = some next ∧
      Represents next words ∧ outputWords s.initial words = advance c s := by
  obtain ⟨next,he,hv⟩ := execute_spec fuel (plan s.initial) phys _ h hf
  exact ⟨next,_,he,hv,plan_word c s scratch⟩

end CoconutDecember.PEJ11PositionMachine.Series.PhysicalAdvance

namespace CoconutDecember.PEJ11PositionMachine.Series.PhysicalAdvance

open PEJ3PhysicalHorner

/-- One spare cell accommodates the carry at zero width. -/
def Fits (w : Words) (W : ℕ) := ∀ j, (w j).length + 1 ≤ W

theorem wordStep_fits (i : Instr) (w : Words) (W : ℕ) (hw : Fits w W) :
    Fits (wordStep i w) (3*W) := by
  intro j
  by_cases heq : j = i.dest
  · subst j
    have hl := hw i.left
    have hr := hw i.right
    cases h : i.op with
    | add =>
      have ht := (PEJ3WeightBitCost.trimBits_spec (PEJ3BitAdd.add (w i.left) (w i.right))).2.2.1
      have ha := PEJ3BitAdd.add_length_le (w i.left) (w i.right)
      simp only [wordStep,Function.update_self,h,Op.word,plus]
      omega
    | mul =>
      have ht := (PEJ3WeightBitCost.trimBits_spec (PEJ3BitMultiply.mul (w i.left) (w i.right))).2.2.1
      have hm := PEJ3BitMultiply.mul_length_le (w i.left) (w i.right)
      simp only [wordStep,Function.update_self,h,Op.word,times]
      omega
  · simp only [wordStep,Function.update_of_ne heq]
    have := hw j
    omega

theorem wordRun_fits (is : List Instr) (w : Words) (W : ℕ) (hw : Fits w W) :
    Fits (wordRun is w) (3^is.length*W) := by
  induction is generalizing w W with
  | nil => simpa [wordRun] using hw
  | cons i is ih =>
    simpa only [wordRun,List.foldl_cons,List.length_cons,pow_succ,Nat.mul_assoc] using
      ih (wordStep i w) (3*W) (wordStep_fits i w W hw)

theorem productClock_mono {a b A B : ℕ} (ha : a ≤ A) (hb : b ≤ B) :
    Product.ticksBound a b ≤ Product.ticksBound A B := by
  unfold Product.ticksBound
  gcongr

private theorem ticksNeeded_le (i : Instr) (w : Words) (W : ℕ) (hw : Fits w W) :
    ticksNeeded i w ≤ Product.ticksBound W W := by
  cases h : i.op with
  | add => simp [ticksNeeded,h]
  | mul =>
    rw [ticksNeeded,h]
    exact productClock_mono (by have := hw i.left; omega) (by have := hw i.right; omega)

theorem allowance_le (is : List Instr) (w : Words) (W : ℕ) (hw : Fits w W) :
    allowance is w ≤ Product.ticksBound (3^is.length*W) (3^is.length*W) := by
  induction is generalizing w W with
  | nil => simp [allowance]
  | cons i is ih =>
    rw [allowance]
    apply max_le
    · have bigger : W ≤ 3^(i::is).length*W := Nat.le_mul_of_pos_left _ (by positivity)
      exact (ticksNeeded_le i w W hw).trans (productClock_mono bigger bigger)
    · simpa only [List.length_cons,pow_succ,Nat.mul_assoc] using
        ih (wordStep i w) (3*W) (wordStep_fits i w W hw)

/-- A quadratic in the initial word width bounds the fuel required by every
serialized product in a geometric-series round, including transient words. -/
def roundFuel (W : ℕ) := Product.ticksBound (3^11*W) (3^11*W)

theorem round_allowance_le (first : Bool) (w : Words) (W : ℕ) (hw : Fits w W) :
    allowance (plan first) w ≤ roundFuel W := by
  have hlen : (plan first).length ≤ 11 := by cases first <;> decide
  have hmax : 3^(plan first).length*W ≤ 3^11*W := by gcongr; norm_num
  exact (allowance_le (plan first) w W hw).trans (productClock_mono hmax hmax)

end CoconutDecember.PEJ11PositionMachine.Series.PhysicalAdvance

namespace CoconutDecember.PEJ11PositionMachine.Series.PhysicalAdvance

/-- Two extra instructions initialize the two accumulators that otherwise
would share the constant tapes at the first bank change. -/
def bankPlan (first : Bool) : List Instr := plan first ++ if first then
  [⟨.mul,.nextDen,.v,.one⟩,⟨.mul,.nextWeight,.u,.one⟩] else []

def swapBank : Slot → Slot
  | .order => .nextOrder | .nextOrder => .order
  | .odd => .nextOdd | .nextOdd => .odd
  | .numPower => .nextNumPower | .nextNumPower => .numPower
  | .denPower => .nextDenPower | .nextDenPower => .denPower
  | .num => .nextNum | .nextNum => .num
  | .den => .nextDen | .nextDen => .den
  | .weight => .nextWeight | .nextWeight => .weight
  | j => j

theorem swapBank_involutive : Function.Involutive swapBank := by
  intro i
  cases i <;> rfl

def swapFiles (s : TapeState) : TapeState := ⟨s.files ∘ swapBank,s.banks⟩

theorem swapFiles_spec (s : TapeState) (w : Words) (h : Represents s w) :
    Represents (swapFiles s) (w ∘ swapBank) := ⟨fun i => h.1 (swapBank i),h.2⟩

theorem bankPlan_distinct (first : Bool) : ∀ i ∈ bankPlan first,
    i.left ≠ i.right ∧ i.dest ≠ i.left ∧ i.dest ≠ i.right := by
  cases first <;> decide

private theorem mul_one (n : ℕ) : times (PEJ3WeightEncode.encode n) [true] =
    PEJ3WeightEncode.encode n := by
  simp [times_eq,PEJ3WeightEncode.encode_value,PEJ3BitSubtract.value,PEJ3BitSubtract.digit]

set_option maxHeartbeats 1200000 in
theorem bankPlan_word (u v r : ℕ) (scratch : Words) :
    let c := baseWords u v
    let s := expected u v r
    let result := wordRun (bankPlan s.initial) (inputs c s scratch) ∘ swapBank
    result = inputs c (expected u v (r+1)) result := by
  dsimp only
  rw [← advance_expected]
  funext i
  cases h : (expected u v r).initial <;> cases i <;>
    simp [h,advance,bankPlan,plan,common,wordRun,wordStep,inputs,Op.word,
      Function.update,Function.comp_apply,swapBank,baseWords,mul_one,
      show ∀ x, times x [false,true] = plus x x by
        intro x; simp [times_eq,plus_eq,PEJ3BitSubtract.value,PEJ3BitSubtract.digit,Nat.mul_two]]

/-- Any registered stale buffer can be the next output. Switching bank labels
after the real writes is a permutation of physical tapes, including at order zero. -/
theorem bankRound (u v r : ℕ) (scratch : Words) (phys : TapeState) (fuel : List Unit)
    (h : Represents phys (inputs (baseWords u v) (expected u v r) scratch))
    (hf : allowance (bankPlan (expected u v r).initial)
      (inputs (baseWords u v) (expected u v r) scratch) ≤ fuel.length) :
    ∃ next fresh, execute fuel (bankPlan (expected u v r).initial) phys = some next ∧
      Represents (swapFiles next) (inputs (baseWords u v) (expected u v (r+1)) fresh) := by
  obtain ⟨next,hr,hn⟩ := execute_spec fuel _ phys _ h hf
  let result := wordRun (bankPlan (expected u v r).initial)
    (inputs (baseWords u v) (expected u v r) scratch) ∘ swapBank
  refine ⟨next,result,hr,?_⟩
  exact congrArg (Represents (swapFiles next)) (bankPlan_word u v r scratch) ▸
    swapFiles_spec _ _ hn

theorem bankAllowance_le (first : Bool) (w : Words) (W : ℕ) (hw : Fits w W) :
    allowance (bankPlan first) w ≤ roundFuel W := by
  have hlen : (bankPlan first).length ≤ 11 := by cases first <;> decide
  have hmax : 3^(bankPlan first).length*W ≤ 3^11*W := by gcongr; norm_num
  exact (allowance_le (bankPlan first) w W hw).trans (productClock_mono hmax hmax)

end CoconutDecember.PEJ11PositionMachine.Series.PhysicalAdvance

namespace CoconutDecember.PEJ11PhysicalReduction

open PEJ3ScoreTape (Cell Cursor)
open PEJ3PhysicalPrimitive (Traffic)
open PEJ3BitSubtract (value)
open PEJ3PhysicalDivider

/-- Copy a stop-delimited LSB stream onto a tape with opposite orientation.
The target head is at the cell immediately left of its stop.  Each digit
moves the source one cell, writes the target, and moves the target left. -/
def reverseFrom : (input past : List Cell) → Cursor → Option (Cursor × Cursor × Traffic)
  | .stop :: rest, past, dst => some (⟨past,.stop::rest⟩,dst,⟨1,0,0⟩)
  | .bit b :: rest, past, dst =>
      (reverseFrom rest (.bit b :: past) ⟨dst.left.tail,.bit b :: dst.right⟩).map
        fun (s,d,t) => (s,d,⟨t.reads+1,t.writes+1,t.moves+2⟩)
  | _, _, _ => none

theorem reverseFrom_framed (bits : List Bool) (past tail : List Cell) (dst : Cursor) :
    reverseFrom (bits.map Cell.bit ++ .stop::tail) past dst =
      some (⟨(bits.map Cell.bit).reverse ++ past,.stop::tail⟩,
        ⟨dst.left.drop bits.length,(bits.map Cell.bit).reverse ++ dst.right⟩,
        ⟨bits.length+1,bits.length,2*bits.length⟩) := by
  induction bits generalizing past dst with
  | nil => cases dst; rfl
  | cons b bs ih =>
    simp only [List.map_cons, List.cons_append, reverseFrom]
    rw [ih]
    simp [List.reverse_cons, List.append_assoc, List.drop_tail, Nat.mul_add]

structure Result where
  input : Cursor
  prepared : Prepare.Config
  division : Loop.Stream
  traffic : Traffic

/-- Marker-driven unsigned Euclidean division. Both operands enter low bit
first. The copy tape initially presents its stop to the right. All four
setup work tapes and the quotient destination have caller-supplied frames. -/
def divide (num copy : Cursor) (setup : Prepare.Config) (quot : Cursor) :
    Option Result := do
  let (original, msb, turn) ← reverseFrom num.right num.left copy
  let (p, stage) ← Prepare.run setup
  let (division, work) ← Loop.runStopped
    ⟨msb,p.wide,p.denominator,p.trial,p.remainder,quot⟩
  return ⟨original,p,division,(turn.add stage).add work⟩

theorem divide_framed (num den : List Bool) (hpos : 0 < value den)
    (np nt cp ct sp st dp ds wp ws tp ts rp rs qp qt : List Cell) :
    let w := den.length
    let n := num.length
    let setup : Prepare.Config :=
      ⟨.copy,Prepare.ready sp den st,⟨.origin::dp,ds⟩,⟨.origin::wp,ws⟩,
        ⟨.origin::tp,ts⟩,⟨.origin::rp,rs⟩⟩
    ∃ out q r, divide ⟨np,num.map Cell.bit ++ .stop::nt⟩ ⟨cp,.stop::ct⟩ setup
        ⟨.origin::qp,qt⟩ = some out ∧
      out.input = ⟨(num.map Cell.bit).reverse ++ np,.stop::nt⟩ ∧
      out.prepared.source = Prepare.ready sp den st ∧
      out.division.quotient = ⟨q.map Cell.bit ++ .origin::qp,qt.drop n⟩ ∧
      out.division.remainder = ⟨r.map Cell.bit ++ .origin::rp,rs.drop w⟩ ∧
      q.length = n ∧ r.length = w ∧ value q = value num / value den ∧
      value r = value num % value den ∧ value r < value den ∧
      Nat.gcd (value den) (value r) = Nat.gcd (value num) (value den) ∧
      out.traffic = ⟨n+1+(2*w+2)+(n*(7*w+16)+1),
        n+(4*w+6)+n*(3*w+3),2*n+(9*w+14)+n*(10*w+10)⟩ := by
  dsimp only
  let reserve := List.replicate (den.length+1) false
  let words := PEJ3LongDivision.unsignedBits num.reverse den
  have hStage := Prepare.prepare_framed den sp st dp ds wp ws tp ts rp rs
  dsimp only at hStage
  have hReady := Prepare.run_matches _ _ (by rw [hStage])
  rw [hStage] at hReady
  have hCopy := reverseFrom_framed num np nt (⟨cp,.stop::ct⟩ : Cursor)
  obtain ⟨lw,lt,_,_,hDivision⟩ :=
    Loop.runStopped_unsigned_framed num.reverse den reserve reserve hpos
      (by simp [reserve]) (by simp [reserve]) (cp.drop num.length) ct
      wp (ws.drop (den.length+2)) dp (ds.drop (den.length+2)) tp (ts.drop (den.length+2))
      rp (rs.drop den.length) qp qt
  simp only [List.length_reverse, List.map_reverse, List.reverse_reverse] at hDivision
  have hs := PEJ3LongDivision.unsigned_spec num.reverse den hpos
  change value words.1 = _ ∧ value words.2 = _ ∧ words.1.length = _ ∧ words.2.length = _ ∧ _ at hs
  simp only [PEJ3LongDivision.valueMSB,List.reverse_reverse,List.length_reverse] at hs
  unfold divide
  rw [hCopy]
  dsimp only [bind,Option.bind]
  rw [hReady]
  dsimp only [bind,Option.bind]
  simp only [reserve,Loop.ready,Prepare.ready] at hDivision ⊢
  rw [hDivision]
  refine ⟨_,words.1,words.2,rfl,rfl,rfl,rfl,rfl,hs.2.2.1,hs.2.2.2.1,
    hs.1,hs.2.1,?_,?_,rfl⟩
  · rw [hs.2.1]
    exact Nat.mod_lt _ hpos
  · rw [hs.2.1, Nat.gcd_comm (value den), ← Nat.gcd_rec, Nat.gcd_comm]


namespace NextDenominator

open PEJ3TapeWrite (writeRight)
open PEJ5WindowMachineTime.MachineCost (Runs)

inductive Phase
  | copy (nonzero : Bool) | rewind (nonzero : Bool) | done (nonzero : Bool)
  deriving DecidableEq, Repr

/-- The source has its low bit on the left, exactly where the restoring
divider parks its remainder. The target holds an arbitrary stale frame.
Copy with OR, install an actual stop, then rewind to the target origin. -/
structure State (k : Nat) where
  phase : Phase
  src : Cursor
  dst : Cursor
  other : Fin k → Cursor

def tick {k : Nat} (s : State k) : Option (State k) := do
  match s.phase with
  | .copy nz =>
    match s.src.left with
    | .bit b :: past =>
      return {s with
        phase := .copy (nz || b)
        src := ⟨past,.bit b::s.src.right⟩
        dst := writeRight (.bit b) s.dst}
    | .origin :: _ =>
      return {s with phase := .rewind nz, dst := ⟨s.dst.left,.stop::s.dst.right.tail⟩}
    | _ => none
  | .rewind nz =>
    match s.dst.left with
    | .bit b :: past =>
      return {s with dst := ⟨past,.bit b::s.dst.right⟩}
    | .origin :: _ => return {s with phase := .done nz}
    | _ => none
  | .done _ => none

private theorem prepend {k : Nat} {x y z : State k} {n : Nat} (h : tick x = some y)
    (hs : Runs tick y z n) : Runs tick x z (n+1) := by
  unfold Runs at *
  rw [Function.iterate_succ_apply]
  simpa only [Option.bind_some, h] using hs

private theorem rewind_runs {k : Nat} (nz : Bool) (bits : List Bool)
    (src : Cursor) (past right : List Cell) (others : Fin k → Cursor) :
    Runs tick ⟨.rewind nz,src,⟨bits.map Cell.bit ++ .origin::past,right⟩,others⟩
      ⟨.done nz,src,⟨.origin::past,(bits.map Cell.bit).reverse ++ right⟩,others⟩
      (bits.length + 1) := by
  induction bits generalizing right with
  | nil => rfl
  | cons b bs ih =>
    have h := prepend (x := (⟨.rewind nz,src,⟨.bit b :: (bs.map Cell.bit ++ .origin::past),right⟩,others⟩ : State k))
      (y := ⟨.rewind nz,src,⟨bs.map Cell.bit ++ .origin::past,.bit b::right⟩,others⟩)
      rfl (ih (.bit b::right))
    simpa only [List.nil_append,List.length_cons,List.map_cons, List.cons_append, List.reverse_cons, List.append_assoc, List.singleton_append]
      using h

private theorem phases_run {k : Nat} (bits prior : List Bool) (nz : Bool)
    (sp sr dp dr : List Cell) (others : Fin k → Cursor) :
    let dst : Cursor := ⟨(prior.map Cell.bit).reverse ++ .origin::dp,dr⟩
    let src : Cursor := ⟨bits.map Cell.bit ++ .origin::sp,sr⟩
    Runs tick ⟨.copy nz,src,dst,others⟩
      ⟨.done (nz || bits.any id),⟨.origin::sp,(bits.map Cell.bit).reverse ++ sr⟩,
        Prepare.ready dp (prior ++ bits) (dr.drop (bits.length+1)), others⟩
      (2*bits.length+prior.length+2) := by
  induction bits generalizing prior nz sr dr with
  | nil =>
    have h := rewind_runs nz prior.reverse (⟨.origin::sp,sr⟩ : Cursor) dp
      (.stop :: dr.tail) others
    have h' := prepend (x := (⟨.copy nz,⟨.origin::sp,sr⟩,
      ⟨(prior.map Cell.bit).reverse ++ .origin::dp,dr⟩,others⟩ : State k))
      (y := ⟨.rewind nz,⟨.origin::sp,sr⟩,
        ⟨(prior.map Cell.bit).reverse ++ .origin::dp,.stop::dr.tail⟩,others⟩) rfl
      (by simpa only [List.map_reverse,List.reverse_reverse] using h)
    simpa [Prepare.ready] using h'
  | cons b bs ih =>
    have h := ih (prior ++ [b]) (nz || b) (.bit b :: sr) dr.tail
    simp only [List.map_append,List.map_singleton,List.reverse_append,List.reverse_singleton,
      List.singleton_append,List.length_append,List.length_singleton] at h
    dsimp only at h ⊢
    have h' := prepend (x := (⟨.copy nz,
      ⟨.bit b::(bs.map Cell.bit ++ .origin::sp),sr⟩,
      ⟨(prior.map Cell.bit).reverse ++ .origin::dp,dr⟩,others⟩ : State k))
      (y := ⟨.copy (nz || b),⟨bs.map Cell.bit ++ .origin::sp,.bit b::sr⟩,
        ⟨.bit b :: ((prior.map Cell.bit).reverse ++ .origin::dp),dr.tail⟩,others⟩) rfl h
    simp [List.reverse_cons,List.append_assoc,List.drop_tail,Bool.or_assoc,
      Nat.mul_add,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] at h' ⊢
    convert h' using 1
    omega

/-- A divider remainder becomes the next positive divisor or a certified
all-zero exit. The test visits padded high zero bits as well. -/
theorem runs {k : Nat} (rem : List Bool) (sp sr dp dr : List Cell) (other : Fin k → Cursor) :
    Runs tick (⟨.copy false,⟨rem.map Cell.bit ++ .origin::sp,sr⟩,⟨.origin::dp,dr⟩,other⟩ : State k)
      ⟨.done (decide (0 < value rem)), ⟨.origin::sp,(rem.map Cell.bit).reverse ++ sr⟩,
        Prepare.ready dp rem (dr.drop (rem.length+1)),other⟩ (2*rem.length+2) := by
  have hAny : rem.any id = decide (0 < value rem) := by
    induction rem with
    | nil => rfl
    | cons b bs ih =>
      cases b <;> simp [value, PEJ3BitSubtract.digit, ih]
  simpa [hAny] using phases_run rem [] false sp sr dp dr other

end NextDenominator

private def sample (num den : List Bool) : Option (List Cell × List Cell × Traffic) := do
  let blank : Cursor := ⟨[.origin],[]⟩
  let s ← divide (Prepare.ready [] num []) ⟨[],[.stop]⟩
    ⟨.copy,Prepare.ready [] den [],blank,blank,blank,blank⟩ blank
  return (s.division.quotient.left,s.division.remainder.left,s.traffic)

#guard sample [false,true,false,true] [true,true] =
  some ([.bit true,.bit true,.bit false,.bit false,.origin],
    [.bit true,.bit false,.origin],⟨132,54,160⟩)
#guard sample [true,true] [true,true] =
  some ([.bit true,.bit false,.origin],[.bit false,.bit false,.origin],⟨70,34,96⟩)
#guard sample [] [true,false] =
  some ([.origin],[.bit false,.bit false,.origin],⟨8,14,32⟩)

end CoconutDecember.PEJ11PhysicalReduction

namespace CoconutDecember.PEJ11PhysicalReduction

open PEJ3ScoreTape (Cell Cursor)
open PEJ3PhysicalPrimitive (Traffic)
open PEJ3PhysicalDivider
open PEJ3BitSubtract (value)
open PEJ5WindowMachineTime.MachineCost (Runs)

namespace NextDenominator

def drive {k : Nat} (s : State k) : Option ((State k) × Nat) := do
  match s.phase with
  | .done _ => return (s,0)
  | _ =>
    let t ← tick s
    let (e,n) ← drive t
    return (e,n+1)
partial_fixpoint

private theorem drive_of_runs {k : Nat} {n : Nat} {x y : State k}
    (hy : ∃ b, y.phase = .done b) (h : Runs tick x y n) : drive x = some (y,n) := by
  induction n generalizing x with
  | zero =>
    change some x = some y at h
    obtain ⟨rfl⟩ := Option.some.inj h
    obtain ⟨b,hb⟩ := hy
    rw [drive, hb]
    rfl
  | succ n ih =>
    unfold Runs at h
    rw [Function.iterate_succ_apply] at h
    rcases he : tick x with _ | z
    · have hn : (fun q : Option (State k) => q.bind tick)^[n] none = none :=
        Function.iterate_fixed (f := fun q : Option (State k) => q.bind tick) rfl n
      change (fun q : Option (State k) => q.bind tick)^[n] (tick x) = some y at h
      rw [he, hn] at h
      contradiction
    · change (fun q : Option (State k) => q.bind tick)^[n] (tick x) = some y at h
      rw [he] at h
      have hrecurse := ih h
      rw [drive]
      cases hp : x.phase with
      | copy nz | rewind nz => simp [he,hrecurse]
      | done b => simp [tick,hp] at he

theorem drive_framed {k : Nat} (rem : List Bool) (sp sr dp dr : List Cell) (other : Fin k → Cursor) :
    drive (⟨.copy false,⟨rem.map Cell.bit ++ .origin::sp,sr⟩,⟨.origin::dp,dr⟩,other⟩ : State k) =
      some (⟨.done (decide (0 < value rem)), ⟨.origin::sp,(rem.map Cell.bit).reverse ++ sr⟩,
        Prepare.ready dp rem (dr.drop (rem.length+1)),other⟩,2*rem.length+2) :=
  drive_of_runs ⟨_,rfl⟩ (runs rem sp sr dp dr other)

end NextDenominator

structure Workspace where
  a : Cursor
  b : Cursor
  copy : Cursor
  denominator : Cursor
  wide : Cursor
  trial : Cursor
  remainder : Cursor
  quotient : Cursor
  deriving DecidableEq, Repr

def startRound (s : Workspace) : Option Result :=
  divide s.a s.copy ⟨.copy,s.b,s.denominator,s.wide,s.trial,s.remainder⟩ s.quotient

def ops (t : Traffic) := t.reads+t.writes+t.moves

def round (s : Workspace) : Option (Workspace × Bool × Nat) := do
  let d ← startRound s
  let (a,_,aw) ← Loop.sweep false d.input d.input
  let (q,_,qw) ← Loop.sweep false d.division.quotient d.division.quotient
  let (den,w) ← NextDenominator.drive
    (⟨.copy false,d.division.remainder,a,fun i : Fin 0 => i.elim0⟩ : NextDenominator.State 0)
  let .done nz := den.phase | none
  let next : Workspace := ⟨d.prepared.source,den.dst,d.division.numerator,
    d.division.denominator,d.division.wide,d.division.trial,den.src,q⟩
  return (next,nz,ops d.traffic+ops aw+ops qw+4*w+1)

def stack (past right : List Cell) : Cursor := ⟨.origin::past,right⟩
def stopped (left right : List Cell) : Cursor := ⟨left,.stop::right⟩

structure Frames where
  ap : List Cell
  atail : List Cell
  bp : List Cell
  bt : List Cell
  cp : List Cell
  ct : List Cell
  dp : List Cell
  dt : List Cell
  wp : List Cell
  wt : List Cell
  tp : List Cell
  tt : List Cell
  rp : List Cell
  rt : List Cell
  qp : List Cell
  qt : List Cell
  deriving Inhabited, DecidableEq, Repr

def framed (num den : List Bool) (f : Frames) : Workspace :=
  ⟨Prepare.ready f.ap num f.atail,Prepare.ready f.bp den f.bt,stopped f.cp f.ct,
    stack f.dp f.dt,stack f.wp f.wt,stack f.tp f.tt,stack f.rp f.rt,stack f.qp f.qt⟩

def roundBudget (n w : Nat) :=
  (n+1+(2*w+2)+(n*(7*w+16)+1) + (n+(4*w+6)+n*(3*w+3)) + (2*n+(9*w+14)+n*(10*w+10))) +
    ((n+1)+0+n) + ((n+1)+0+n) + 4*(2*w+2) + 1

theorem round_framed (num den : List Bool) (hpos : 0 < value den) (f : Frames) :
    let words := PEJ3LongDivision.unsignedBits num.reverse den
    ∃ nextFrame, round (framed num den f) =
      some (framed den words.2 nextFrame, decide (0 < value words.2),
        roundBudget num.length den.length) := by
  rcases f with ⟨ap,atail,bp,bt,cp,ct,dp,dt,wp,wt,tp,tt,rp,rt,qp,qt⟩
  dsimp only
  let reserve := List.replicate (den.length+1) false
  let words := PEJ3LongDivision.unsignedBits num.reverse den
  have hs := PEJ3LongDivision.unsigned_spec num.reverse den hpos
  change value words.1 = _ ∧ value words.2 = _ ∧ words.1.length = _ ∧ words.2.length = _ ∧ _ at hs
  simp only [PEJ3LongDivision.valueMSB,List.reverse_reverse,List.length_reverse] at hs
  have hStage := Prepare.prepare_framed den bp bt dp dt wp wt tp tt rp rt
  dsimp only at hStage
  have hReady := Prepare.run_matches _ _ (by rw [hStage])
  rw [hStage] at hReady
  have hCopy := reverseFrom_framed num (.origin::ap) atail (stopped cp ct)
  obtain ⟨lw,lt,_,_,hDivision⟩ :=
    Loop.runStopped_unsigned_framed num.reverse den reserve reserve hpos
      (by simp [reserve]) (by simp [reserve]) (cp.drop num.length) ct
      wp (wt.drop (den.length+2)) dp (dt.drop (den.length+2)) tp (tt.drop (den.length+2))
      rp (rt.drop den.length) qp qt
  simp only [List.length_reverse,List.map_reverse,List.reverse_reverse,Loop.ready,reserve] at hDivision
  unfold round startRound divide framed
  dsimp only [Prepare.ready,stack,stopped] at hCopy ⊢
  rw [hCopy]
  dsimp only [bind,Option.bind,pure,Pure.pure]
  dsimp only [Prepare.ready] at hReady
  rw [hReady]
  dsimp only [bind,Option.bind,pure,Pure.pure]
  rw [hDivision]
  dsimp only [bind,Option.bind,pure,Pure.pure]
  have ha := Loop.sweep_framed false num.reverse ap (.stop::atail)
    (⟨(num.map Cell.bit).reverse ++ .origin::ap,.stop::atail⟩ : Cursor)
  simp only [List.map_reverse,List.reverse_reverse,List.length_reverse,Bool.false_eq_true,
    ↓reduceIte] at ha
  rw [ha]
  dsimp only [bind,Option.bind,pure,Pure.pure]
  have hq := Loop.sweep_framed false words.1 qp (qt.drop num.length)
    (⟨words.1.map Cell.bit ++ .origin::qp,qt.drop num.length⟩ : Cursor)
  simp only [Bool.false_eq_true,↓reduceIte,hs.2.2.1] at hq
  dsimp only [words] at hq
  rw [hq]
  dsimp only [bind,Option.bind,pure,Pure.pure]
  have hd := NextDenominator.drive_framed words.2 rp (rt.drop den.length) ap
    (num.map Cell.bit ++ .stop::atail) (fun i : Fin 0 => i.elim0)
  simp only [hs.2.2.2.1] at hd
  dsimp only [words] at hd
  rw [hd]
  refine ⟨⟨bp,bt,ap,(num.map Cell.bit ++ .stop::atail).drop (den.length+1),
    num.map Cell.bit ++ cp.drop num.length,ct,dp,
    (den++[false]).map Cell.bit ++ .stop :: dt.drop (den.length+2),wp,
    lw.map Cell.bit ++ .stop :: wt.drop (den.length+2),tp,
    lt.map Cell.bit ++ .stop :: tt.drop (den.length+2),rp,
    (words.2.map Cell.bit).reverse ++ rt.drop den.length,qp,
    (words.1.map Cell.bit).reverse ++ qt.drop num.length⟩,?_⟩
  rfl

end CoconutDecember.PEJ11PhysicalReduction

namespace CoconutDecember.PEJ11PhysicalReduction

open PEJ3ScoreTape (Cell Cursor)
open PEJ3BitSubtract (value)
open PEJ3PhysicalDivider

/-- The zero test from the physically returned remainder controls recursion.
No integer or width in the mathematical specification is an argument. -/
def euclid (s : Workspace) : Option (Workspace × Nat) := do
  let (t,again,now) ← round s
  if again then
    let (last,later) ← euclid t
    return (last,now+later)
  else return (t,now)
partial_fixpoint

private theorem euclid_stop {s t : Workspace} {now : Nat}
    (h : round s = some (t,false,now)) : euclid s = some (t,now) := by
  rw [euclid,h]
  rfl

private theorem euclid_continue {s t u : Workspace} {now later : Nat}
    (h : round s = some (t,true,now)) (h' : euclid t = some (u,later)) :
    euclid s = some (u,now+later) := by
  rw [euclid,h]
  dsimp only [bind,Option.bind, ↓reduceIte]
  rw [h']
  rfl

private def remWord (a b : List Bool) := (PEJ3LongDivision.unsignedBits a.reverse b).2

private theorem rem_specs (a b : List Bool) (hb : 0 < value b) :
    value (remWord a b) = value a % value b ∧ (remWord a b).length = b.length ∧
      Nat.gcd (value a) (value b) = Nat.gcd (value b) (value (remWord a b)) := by
  have hs := PEJ3LongDivision.unsigned_spec a.reverse b hb
  simp only [PEJ3LongDivision.valueMSB_reverse] at hs
  have hr : value (remWord a b) = value a % value b := hs.2.1
  refine ⟨hr, hs.2.2.2.1,?_⟩
  rw [hr,Nat.gcd_comm (value a),Nat.gcd_rec,Nat.gcd_comm]

private theorem two_remainders (a b : Nat) (hb : 0 < b) (hr : 0 < a % b) :
    2*(b % (a%b)) < b := by
  let r := a%b
  change 2*(b%r) < b
  have hl : r < b := Nat.mod_lt _ hb
  by_cases h : 2*r ≤ b
  · have hm : b%r < r := Nat.mod_lt _ hr
    omega
  · have hd : b/r = 1 := Nat.div_eq_of_lt_le (by omega : 1*r ≤ b) (by omega : b < (1+1)*r)
    have hm := Nat.mod_add_div b r
    rw [hd,Nat.mul_one] at hm
    omega

private theorem budget_mono {n w m : Nat} (hn : n ≤ m) (hw : w ≤ m) :
    roundBudget n w ≤ roundBudget m m := by unfold roundBudget; gcongr

/-- Every recursive call operates on the eight cursors left by the previous
one. The witness records their physical frames at the first zero remainder. -/
private theorem euclid_bound (j m : Nat) (a b : List Bool) (f : Frames) (hb : 0 < value b)
    (hv : value b < 2^j) (ha : a.length ≤ m) (hlen : b.length ≤ m) :
    ∃ g z frame ticks, euclid (framed a b f) = some (framed g z frame,ticks) ∧
      value g = Nat.gcd (value a) (value b) ∧ value z = 0 ∧
      g.length ≤ m ∧ z.length ≤ m ∧ ticks ≤ (2*j) * roundBudget m m := by
  induction j generalizing a b f with
  | zero => simp at hv; omega
  | succ j ih =>
    let r := remWord a b
    let t := remWord b r
    obtain ⟨f1,h1⟩ := round_framed a b hb f
    change round (framed a b f) = some (framed b r f1,decide (0 < value r),_) at h1
    obtain ⟨hrv,hrl,hg⟩ := rem_specs a b hb
    change value r = _ at hrv
    change r.length = _ at hrl
    change _ = Nat.gcd (value b) (value r) at hg
    have cb1 := budget_mono ha hlen
    by_cases hr : 0 < value r
    · simp only [hr,decide_true] at h1
      obtain ⟨f2,h2⟩ := round_framed b r hr f1
      change round (framed b r f1) = some (framed r t f2,decide (0 < value t),_) at h2
      obtain ⟨htv,htl,hg2⟩ := rem_specs b r hr
      change value t = _ at htv
      change t.length = _ at htl
      change _ = Nat.gcd (value r) (value t) at hg2
      have cb2 := budget_mono hlen (hrl ▸ hlen : r.length ≤ m)
      have fall : 2*value t < value b := by
        rw [htv,hrv]
        exact two_remainders _ _ hb (hrv ▸ hr)
      by_cases ht : 0 < value t
      · simp only [ht,decide_true] at h2
        have hnext : value t < 2^j := by rw [pow_succ] at hv; omega
        obtain ⟨g,z,frame,ticks,he,hgfinal,hz,hlenG,hlenZ,hbound⟩ :=
          ih r t f2 ht hnext (hrl ▸ hlen) (htl ▸ hrl ▸ hlen)
        refine ⟨g,z,frame,_,euclid_continue h1 (euclid_continue h2 he),
          hgfinal.trans (hg.trans hg2).symm,hz,hlenG,hlenZ,?_⟩
        calc
          _ ≤ roundBudget m m + (roundBudget m m + (2*j)*roundBudget m m) :=
            Nat.add_le_add cb1 (Nat.add_le_add cb2 hbound)
          _ = _ := by ring
      · have hz : value t = 0 := by omega
        simp only [ht,decide_false] at h2
        refine ⟨r,t,f2,_,euclid_continue h1 (euclid_stop h2),?_,hz,hrl ▸ hlen,htl ▸ hrl ▸ hlen,?_⟩
        · rw [hg,hg2,hz,Nat.gcd_zero_right]
        · calc
            _ ≤ roundBudget m m + roundBudget m m := Nat.add_le_add cb1 cb2
            _ ≤ _ := by rw [Nat.mul_succ,Nat.add_mul]; omega
    · have hz : value r = 0 := by omega
      simp only [hr,decide_false] at h1
      refine ⟨b,r,f1,_,euclid_stop h1,?_,hz,hlen,hrl ▸ hlen,?_⟩
      · rw [hg,hz,Nat.gcd_zero_right]
      · calc
          _ ≤ roundBudget m m := cb1
          _ ≤ _ := by rw [Nat.mul_succ,Nat.add_mul]; omega

theorem euclid_framed (a b : List Bool) (f : Frames) (hb : 0 < value b) :
    let m := max a.length b.length
    ∃ g z frame ticks, euclid (framed a b f) = some (framed g z frame,ticks) ∧
      value g = Nat.gcd (value a) (value b) ∧ value z = 0 ∧
      g.length ≤ m ∧ z.length ≤ m ∧ ticks ≤ (2*b.length) * roundBudget m m :=
  euclid_bound b.length _ a b f hb (PEJ3BitSubtract.value_lt_pow b)
    (Nat.le_max_left ..) (Nat.le_max_right ..)

end CoconutDecember.PEJ11PhysicalReduction

namespace CoconutDecember.PEJ11PositionMachineTime.Reduction

open PEJ3BitSubtract (value)
open PEJ3LongDivision (unsigned unsigned_spec valueMSB_reverse)
open PEJ3WeightBitCost (trimBits)
open PEJ3WeightEncode (encode encode_value)
open PEJ3PhysicalTableBuild (trimBits_eq_encode)
open PEJ3CacheRoundCodes (RationalWord)

def remainder (a b : List Bool) : List Bool :=
  (unsigned a.reverse b).remainder

theorem remainder_value (a b : List Bool) (hb : 0 < value b) :
    value (remainder a b) = value a % value b := by
  simpa [remainder] using (unsigned_spec a.reverse b hb).2.1

/-- Two Euclidean divisions per loop iteration. Consecutive remainders
halve the second argument, so the initial width supplies a sufficient cap. -/
def gcdBits : ℕ → List Bool → List Bool → List Bool
  | 0, a, _ => trimBits a
  | n+1, a, b =>
    if b.any id then
      let r := remainder a b
      if r.any id then gcdBits n r (remainder b r) else trimBits b
    else trimBits a

private theorem any_iff (a : List Bool) : a.any id = true ↔ 0 < value a := by
  induction a with
  | nil => simp [value]
  | cons x a ih => cases x <;> simp [value, PEJ3BitSubtract.digit, ih] 

private theorem two_remainders (a b : ℕ) (hb : 0 < b) (hr : 0 < a%b) :
    2 * (b % (a%b)) < b := by
  let r := a%b
  change 2 * (b % r) < b
  have hlt : r < b := Nat.mod_lt a hb
  by_cases h : 2*r ≤ b
  · have hm : b % r < r := Nat.mod_lt b hr
    omega
  · have hd : b < 2*r := by omega
    have hq : b/r = 1 := Nat.div_eq_of_lt_le (by omega : 1*r ≤ b) (by omega : b < (1+1)*r)
    have hmod := Nat.mod_add_div b r
    rw [hq, Nat.mul_one] at hmod
    omega

theorem gcdBits_spec (fuel : ℕ) (a b : List Bool) (h : value b < 2^fuel) :
    gcdBits fuel a b = encode (Nat.gcd (value a) (value b)) := by
  induction fuel generalizing a b with
  | zero =>
    have hb : value b = 0 := by simpa using h
    simp [gcdBits, trimBits_eq_encode, hb]
  | succ fuel ih =>
    by_cases hb : 0 < value b
    · have hab := (any_iff b).2 hb
      let r := remainder a b
      have hr := remainder_value a b hb
      change value r = value a % value b at hr
      have hg : Nat.gcd (value a) (value b) = Nat.gcd (value b) (value r) := by
        rw [hr, Nat.gcd_comm (value a) (value b), Nat.gcd_rec, Nat.gcd_comm]
      by_cases hp : 0 < value r
      · have hstep : 2 * value (remainder b r) < value b := by
          rw [remainder_value b r hp, hr]
          exact two_remainders _ _ hb (hr ▸ hp)
        have hlt : value (remainder b r) < 2^fuel := by
          rw [pow_succ] at h
          omega
        have hg' : Nat.gcd (value b) (value r) = Nat.gcd (value r) (value (remainder b r)) := by
          rw [remainder_value b r hp, Nat.gcd_comm (value b) (value r), Nat.gcd_rec, Nat.gcd_comm]
        simp only [gcdBits, hab, if_true]
        change (if r.any id then gcdBits fuel r (remainder b r) else trimBits b) = _
        rw [if_pos ((any_iff r).2 hp), ih _ _ hlt, hg, hg']
      · have hzero : value r = 0 := by omega
        have hbit : r.any id = false := Bool.eq_false_iff.mpr fun h => hp ((any_iff r).1 h)
        simp only [gcdBits, hab, if_true]
        change (if r.any id then gcdBits fuel r (remainder b r) else trimBits b) = _
        rw [if_neg (by simp [hbit]), trimBits_eq_encode, hg,hzero,Nat.gcd_zero_right]
    · have hz : value b = 0 := by omega
      have hbit : b.any id = false := Bool.eq_false_iff.mpr fun h => hb ((any_iff b).1 h)
      simp [gcdBits, hbit, trimBits_eq_encode, hz]

/-- Reduce the nonpositive J.11 numerator. The sign is canonical for
zero, and the divisions consume the gcd words produced by the loop. -/
def normalize (num den : List Bool) : RationalWord :=
  let g := gcdBits den.length num den
  let n := trimBits (unsigned num.reverse g).quotient
  let d := trimBits (unsigned den.reverse g).quotient
  ⟨(!n.isEmpty,n),d⟩

/-- The frame layout agreed with the position caller. -/
def ratWord (r : ℚ) : RationalWord := ⟨(decide (r.num < 0), encode r.num.natAbs), encode r.den⟩

theorem normalize_spec (num den : List Bool) (hd : 0 < value den) :
    normalize num den = ratWord (mkRat (-(value num : ℤ)) (value den)) := by
  let n := value num
  let d := value den
  let g := Nat.gcd n d
  have hg : gcdBits den.length num den = encode g :=
    gcdBits_spec _ _ _ (PEJ3BitSubtract.value_lt_pow den)
  have hgp : 0 < value (encode g) := by rw [encode_value]; exact Nat.gcd_pos_of_pos_right _ hd
  have hn := (unsigned_spec num.reverse (encode g) hgp).1
  have hden := (unsigned_spec den.reverse (encode g) hgp).1
  simp only [valueMSB_reverse, encode_value] at hn hden
  unfold normalize ratWord
  rw [hg]
  simp only [trimBits_eq_encode, hn,hden]
  have hnum : (mkRat (-(n : ℤ)) d).num = -((n/g : ℕ) : ℤ) := by
    rw [Rat.num_mkRat, if_neg hd.ne', Int.natAbs_neg, Int.natAbs_natCast, Nat.gcd_comm d n]
    have hv : (↑g : ℤ) ∣ ↑n := by exact_mod_cast Nat.gcd_dvd_left n d
    rw [Int.neg_ediv_of_dvd hv, Int.natCast_ediv]
  have hdm : (mkRat (-(n : ℤ)) d).den = d/g := by
    rw [Rat.den_mkRat, if_neg hd.ne', Int.natAbs_neg, Int.natAbs_natCast, Nat.gcd_comm d n]
  change _ = (⟨(decide ((mkRat (-(n : ℤ)) d).num < 0), _),_⟩ : RationalWord)
  rw [hnum,hdm,Int.natAbs_neg,Int.natAbs_natCast]
  have hsign : (!(encode (n/g)).isEmpty) = decide (-((n/g : ℕ) : ℤ) < 0) := by
    cases hz : encode (n/g) with
    | nil =>
      have kv := encode_value (n/g)
      rw [hz] at kv
      have hzero : n/g = 0 := kv.symm
      rw [hzero]
      decide
    | cons x xs =>
      have hk : 0 < n/g := by
        by_contra! h
        have hz0 : n/g = 0 := Nat.eq_zero_of_le_zero h
        rw [hz0] at hz
        contradiction
      have hneg : -((n/g : ℕ) : ℤ) < 0 := neg_neg_of_pos (by exact_mod_cast hk)
      rw [decide_eq_true hneg]
      rfl
  change (⟨((!(encode (n/g)).isEmpty), encode (n/g)), encode (d/g)⟩ : RationalWord) = _
  rw [hsign]

end CoconutDecember.PEJ11PositionMachineTime.Reduction

namespace CoconutDecember.PEJ11PositionMachineTime

open J5
open PEJ3BitSubtract (value)
open PEJ3BitMultiply (mul mul_value)
open PEJ3WeightEncode (encode encode_value)
open PEJ3FramedHeadBitTime.Precision (shift shift_value)
open PEJ3CacheRoundCodes (RationalWord encodeRational)
open PEJ5FramedOnlineEvaluator (Position PositionResult PositionWork)

abbrev SeriesWords := PEJ11PositionMachine.Series.Registers

structure WordResult where
  offset : RationalWord
  series : SeriesWords

/-- The bit-word computation from the two supplied scheduler words.
The cap here controls a proved bit-word evaluator. Physical machine clocks
are certified separately. -/
def positionWords (B C : ℚ) (row precision : List Bool) : Option WordResult := do
  let tol ← Precision.tolerance C row precision
  let z := PELogSeries.argument B
  let base := PEJ11PositionMachine.Series.baseWords z.num.toNat z.den
  let regs ← PEJ11PositionMachine.Series.scan base tol.reciprocal
    (PELogSeries.termCap B (value tol.exponent))
    (PEJ11PositionMachine.Series.initial base)
  return ⟨Reduction.normalize (mul row regs.num) regs.den, regs⟩

theorem positionWords_spec (B C : ℚ) (hB : 1 < B) (hC : 0 < C)
    (a k0 len i : ℕ) (row precision : List Bool)
    (hi : value row = i) (hq : value precision = rowPrecision a k0 len (i+1)) :
    ∃ out ref, positionWords B C row precision = some out ∧
      (Position.geometric B C).evaluate a k0 len i = some ref ∧
      out.offset = Reduction.ratWord ref.offset ∧
      ref.work = ⟨value out.series.order+1,value out.series.order⟩ := by
  let b := peLogBits (rowPrecision a k0 len (i+1)) (i+1) C
  let r := PELogSeries.terms B hB b
  let z := PELogSeries.argument B
  let base := PEJ11PositionMachine.Series.baseWords z.num.toNat z.den
  let regs := PEJ11PositionMachine.Series.expected z.num.toNat z.den r
  let p := PEJ11ProductSum.productSum z.num.toNat z.den r
  have htol : Precision.tolerance C row precision = some ⟨encode b, shift b [true]⟩ := by
    simpa only [hq,hi,b] using Precision.tolerance_spec C hC row precision
  have hpw : value (shift b [true]) = 2^b := by rw [shift_value]; change 1 * 2^b = 2^b; simp
  have hseries : PEJ11PositionMachine.Series.scan base (shift b [true])
      (PELogSeries.termCap B b) (PEJ11PositionMachine.Series.initial base) = some regs :=
    PEJ11PositionMachine.Series.scan_first B hB b _ hpw
  have hd : 0 < p.2 := (PEJ11ProductSum.productSum_value _ _ _ z.den_pos).1
  have hvd : value regs.den = p.2 := by simp [regs, p, PEJ11PositionMachine.Series.expected, encode_value]
  have hvn : value regs.num = p.1 := by simp [regs, p, PEJ11PositionMachine.Series.expected, encode_value]
  let offset := mkRat (-(↑(i * p.1) : ℤ)) p.2
  have hoff : -(↑i * ((p.1 : ℚ) / (p.2 : ℚ))) = offset := by
    dsimp only [offset]
    rw [Rat.mkRat_eq_div]
    push_cast
    ring
  refine ⟨⟨Reduction.normalize (mul row regs.num) regs.den,regs⟩, ⟨offset,⟨r+1,r⟩⟩,?_,?_,?_,?_⟩
  · unfold positionWords
    rw [htol]
    change (do
      let regs ← PEJ11PositionMachine.Series.scan base (shift b [true])
        (PELogSeries.termCap B (value (encode b))) (PEJ11PositionMachine.Series.initial base)
      some (⟨Reduction.normalize (mul row regs.num) regs.den, regs⟩ : WordResult)) = _
    rw [encode_value,hseries]
    rfl
  · simp only [Position.evaluate, PEJ11FirstStop.firstStop_eq_terms B hB, Option.map_some]
    change some (⟨-(↑(i+1-1) * ((p.1 : ℚ) / (p.2 : ℚ))),⟨r+1,r⟩⟩ : PositionResult) = _
    rw [Nat.add_sub_cancel,hoff]
  · rw [Reduction.normalize_spec _ _ (hvd ▸ hd), mul_value,hi,hvn,hvd]
  · simp [regs, PEJ11PositionMachine.Series.expected, encode_value]

end CoconutDecember.PEJ11PositionMachineTime

namespace CoconutDecember.PEJ11PositionMachineTime

open J5 I4
open PEJ5WindowMachineTime
open PEJ6CertifiedPositionWindow (positionCoefficient positionCoefficient_pos)
open PEJ3WeightEncode (encode)
open PEJ3BitSubtract (value)

/-- Match the actual window invocation, including its row-dependent input q,
the first-stop work count, and the reduced fraction width. -/
theorem positionWords_window {d L : ℕ} {net : Fin L → LayerWeights d}
    (cfg : Recognizer net) (w : List Bool) (H : ℕ) (B : ℚ) (hB : 1 < B)
    (hm : cfg.encoding = .geometric B) (i : ℕ) (hi : i < windowLength w H)
    (row prec : List Bool) (hrow : value row = i)
    (hprec : value prec = rowPrecision cfg.a cfg.k0 w.length (i+1)) :
    let C := positionCoefficient net cfg.eps
      (PEJ6StandardOnlineTrajectory.standardBaseline (standardModel cfg w) B)
    let cap := PELogSeries.termCap B
      (Q cfg w H + (Nat.clog 2 (2*C) + 3*Nat.clog 2 (windowLength w H+1)))
    ∃ out ref, positionWords B C row prec = some out ∧
      (position cfg w).evaluate cfg.a cfg.k0 w.length i = some ref ∧
      out.offset = PEJ5FramedRowAndCache.fractionOf ref.offset ∧
      ref.work.seriesTerms ≤ cap ∧ ref.work.tailChecks = ref.work.seriesTerms + 1 ∧
      ref.offset.num.natAbs.size ≤ PEJ11PositionBudget.width B C i (value prec) ∧
      ref.offset.den.size ≤ PEJ11PositionBudget.width B C i (value prec) := by
  let C := positionCoefficient net cfg.eps
    (PEJ6StandardOnlineTrajectory.standardBaseline (standardModel cfg w) B)
  let q := rowPrecision cfg.a cfg.k0 w.length (i+1)
  let b := peLogBits q (i+1) C
  let r := PELogSeries.terms B hB b
  have hCn : 0 < C := positionCoefficient_pos net cfg.eps _
  have hC : (0 : ℚ) < C := by exact_mod_cast hCn
  have mode : position cfg w = .geometric B C := by simp [position,hm,C]
  obtain ⟨out,ref,hw,heval,href,_⟩ :=
    positionWords_spec B C hB hC cfg.a cfg.k0 w.length i row prec hrow hprec
  have he : (position cfg w).evaluate cfg.a cfg.k0 w.length i = some ref :=
    mode ▸ heval
  obtain ⟨actual,ha,hchecks,hcap,_⟩ := geometric_position_iterations cfg w H B hB hm i hi
  have e : actual = ref := Option.some.inj (ha.symm.trans he)
  subst actual
  obtain ⟨_,_,hnum,hden⟩ := geometric_position_fraction cfg w B hB hm i he
  have hR : ref.work.seriesTerms = r := by
    obtain ⟨other,ho,hcount⟩ :=
      PEJ5FramedOnlineEvaluator.Position.evaluate_geometric_work B C cfg.a cfg.k0 w.length i hB
    have eq : other = ref := Option.some.inj (ho.symm.trans heval)
    subst other
    exact congrArg PEJ5FramedOnlineEvaluator.PositionWork.seriesTerms hcount
  have hbounds := PEJ11PositionBudget.row_registers B C hB hC i q
  have hwid := hbounds.product r (PELogSeries.terms_le_cap B hB b)
  refine ⟨out,ref,hw,he,href,hcap,hchecks,?_,?_⟩
  · rw [hprec]
    rw [hR] at hnum
    exact (Nat.size_le_size hnum).trans hwid.2.2
  · rw [hprec]
    rw [hR] at hden
    exact (Nat.size_le_size hden).trans hwid.2.1

end CoconutDecember.PEJ11PositionMachineTime

namespace CoconutDecember.PEJ11PositionMachineTime.Precision

open PEJ3ScoreTape (Cell Cursor encodeWord)
open PEJ3TapeWrite (writeRight)
open PEJ3BitSubtract (value)
open PEJ3FixedStack.Call (run lift_until)
open PEJ5WindowMachineTime.MachineCost (Runs)
open PEJ3FramedHeadBitTime.Precision (shift)

inductive ScalePhase
  | start
  | unary (phase : Unary.Phase)
  | pad (phase : Padding.Phase)
  deriving DecidableEq

instance : Finite ScalePhase := by
  let code : ScalePhase → Unit ⊕ Unary.Phase ⊕ Padding.Phase
    | .start => .inl ()
    | .unary p => .inr (.inl p)
    | .pad p => .inr (.inr p)
  exact Finite.of_injective code (by intro a b h; cases a <;> cases b <;> simp_all [code])

structure ScaleState (k : ℕ) where
  phase : ScalePhase
  qCopy : Cursor
  magnitude : Cursor
  output : Cursor
  other : Fin k → Cursor

private def inUnary {k : ℕ} (magnitude : Cursor) (other : Fin k → Cursor) (s : Unary.State) :
    ScaleState k := ⟨.unary s.phase,s.counter,magnitude,s.output,other⟩

private def inPad {k : ℕ} (qCopy : Cursor) (s : Padding.State k) : ScaleState k :=
  ⟨.pad s.phase,qCopy,s.source,s.output,s.side⟩

/-- A single fixed controller for the actual binary countdown and
the write of the shifted magnitude. -/
def scaleStep {k : ℕ} (s : ScaleState k) : Option (ScaleState k) :=
  match s.phase with
  | .start =>
    some {s with phase := .unary .start, output := writeRight (.sign false) s.output}
  | .unary .halt => some {s with phase := .pad .enter}
  | .unary p => some (inUnary s.magnitude s.other (Unary.tick ⟨p,s.qCopy,s.output⟩))
  | .pad p => (Padding.step ⟨p,s.magnitude,s.output,s.other⟩).map (inPad s.qCopy)

private theorem runs_join {A : Type} {next : A → Option A} {a b c : A} {m n : ℕ}
    (h₁ : Runs next a b m) (h₂ : Runs next b c n) : Runs next a c (m+n) := by
  unfold Runs at *
  rw [Nat.add_comm, Function.iterate_add_apply, h₁,h₂]

private theorem unary_replay {k : ℕ} (x y : Unary.State) (src : Cursor)
    (other : Fin k → Cursor) (n : ℕ) (h : run Unary.tick n x = y) :
    ∃ t ≤ n, Runs scaleStep (inUnary src other x) (inUnary src other y) t := by
  induction n generalizing x with
  | zero => subst y; exact ⟨0,le_rfl,rfl⟩
  | succ n ih =>
    by_cases ht : x.phase = .halt
    · have hx : Unary.tick x = x := by simp [Unary.tick,ht]
      rw [PEJ3FixedStack.Call.run_fixed _ _ hx] at h
      subst y
      exact ⟨0,Nat.zero_le _,rfl⟩
    · obtain ⟨m,hm,hr⟩ := ih (Unary.tick x) h
      have hs : scaleStep (inUnary src other x) =
          some (inUnary src other (Unary.tick x)) := by
        rcases x with ⟨p,q,o⟩
        cases p <;> first | contradiction | rfl
      refine ⟨1+m,by omega,?_⟩
      exact runs_join (show Runs scaleStep _ _ 1 from hs) hr

private theorem pad_replay {k : ℕ} (qc : Cursor) {n : ℕ} {a b : Padding.State k}
    (h : Runs Padding.step a b n) : Runs scaleStep (inPad qc a) (inPad qc b) n := by
  let lift : Option (Padding.State k) → Option (ScaleState k) := Option.map (inPad qc)
  have sim (x : Option (Padding.State k)) :
      (lift x).bind scaleStep = lift (x.bind Padding.step) := by
    cases x <;> rfl
  have iter (n : ℕ) (x : Option (Padding.State k)) :
      (fun t : Option (ScaleState k) => t.bind scaleStep)^[n] (lift x) =
        lift ((fun t : Option (Padding.State k) => t.bind Padding.step)^[n] x) := by
    induction n generalizing x with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply, sim, ih]
  unfold Runs at *
  change _ = some b at h
  have hi := iter n (some a)
  rw [h] at hi
  exact hi

/-- From the binary precision copy and the unshifted numerator on two
actual tapes, the actual run produces the shifted significance frame.
Every side cursor is unchanged, including any retained original q tape. -/
theorem scale_runs {k : ℕ} (qBits xs : List Bool)
    (qp qt xp xt op ot : List Cell) (side : Fin k → Cursor) :
    let q := value qBits
    let c := Unary.frame qBits qp qt
    let x := Unary.frame xs xp xt
    let data := encodeWord (false,shift q xs)
    ∃ ticks ≤ (q+1)*(2*qBits.length+4) + 2*xs.length+q+6,
      Runs scaleStep (ScaleState.mk .start c x ⟨op,ot⟩ side)
        (ScaleState.mk (.pad .halt) (Unary.frame (List.replicate qBits.length false) qp qt) x
          ⟨op,data ++ ot.drop data.length⟩ side) ticks := by
  let q := value qBits
  let c := Unary.frame qBits qp qt
  let x := Unary.frame xs xp xt
  let out : Cursor := ⟨op,ot⟩
  let started := writeRight (.sign false) out
  let fin := Unary.frame (List.replicate qBits.length false) qp qt
  obtain ⟨n,hn,hr⟩ := Unary.expand qBits qp qt started
  obtain ⟨m,hm,hs⟩ := unary_replay _ _ x side n hr
  have h0 : Runs scaleStep (ScaleState.mk .start c x out side) (inUnary x side ⟨.start,c,started⟩) 1 := rfl
  have h1 : Runs scaleStep (inUnary x side ⟨.halt,fin,Unary.emitted q started⟩)
      (inPad fin ⟨.enter,x,Unary.emitted q started,side⟩) 1 := rfl
  have h2 := pad_replay fin (Padding.emitted_shift_runs q xs xp xt op ot side)
  exact ⟨1+m+1+(2*xs.length+q+4), by omega,runs_join (runs_join (runs_join h0 hs) h1) h2⟩

end CoconutDecember.PEJ11PositionMachineTime.Precision

namespace CoconutDecember.PEJ11PositionMachineTime.Precision

open J5
open PEJ3ScoreTape (Cell Cursor encodeWord)
open PEJ3BitSubtract (value)
open PEJ3FramedHeadBitTime.Precision (shift shift_value shift_length)
open PEJ3FixedTape.ThresholdSearch (frame tickBound)
open PEJ5WindowMachineTime.MachineCost (Runs)

inductive TolerancePhase
  | scale (phase : ScalePhase)
  | search (phase : Controller)

instance : Finite TolerancePhase :=
  Finite.of_injective (fun p => match p with
    | .scale ph => (Sum.inl ph : ScalePhase ⊕ Controller)
    | .search ph => .inr ph) (by intro a b h; cases a <;> cases b <;> simp_all)

structure ToleranceState (k : ℕ) where
  phase : TolerancePhase
  qCopy : Cursor
  magnitude : Cursor
  target : Cursor
  base : Cursor
  marks : Cursor
  power : Cursor
  side : Fin k → Cursor

private def scaleView {k : ℕ} (base marks power : Cursor) (s : ScaleState k) : ToleranceState k :=
  ⟨.scale s.phase,s.qCopy,s.magnitude,s.output,base,marks,power,s.other⟩

private def searchView {k : ℕ} (qc mag : Cursor) (s : Config k) : ToleranceState k :=
  ⟨.search s.phase,qc,mag,s.target,s.base,s.marks,s.power,s.other⟩

/-- The transition from padding to search changes only the finite label.
In particular, the search reads the very frame written by the padder. -/
def toleranceStep {k : ℕ} (s : ToleranceState k) : Option (ToleranceState k) :=
  match s.phase with
  | .scale (.pad .halt) => some {s with phase := .search (.compare .start)}
  | .scale p =>
    (scaleStep ⟨p,s.qCopy,s.magnitude,s.target,s.side⟩).map (scaleView s.base s.marks s.power)
  | .search p =>
    (controlStep ⟨p,s.target,s.base,s.marks,s.power,s.side⟩).map (searchView s.qCopy s.magnitude)

private theorem lifted {A B : Type} {localStep : A → Option A} {next : B → Option B}
    (view : A → B) (sim : ∀ {x y}, localStep x = some y → next (view x) = some (view y))
    {a b : A} {n : ℕ} (h : Runs localStep a b n) : Runs next (view a) (view b) n := by
  induction n generalizing a with
  | zero =>
    change some a = some b at h
    cases h
    rfl
  | succ n ih =>
    unfold Runs at h ⊢
    rw [Function.iterate_succ_apply] at h ⊢
    cases hs : localStep a with
    | none =>
      have hdead := Function.iterate_fixed
        (f := fun t : Option A => t.bind localStep) (show none.bind localStep = none from rfl) n
      simp only [Option.bind_some, hs, hdead, reduceCtorEq] at h
    | some a' =>
      rw [Option.bind_some,hs] at h
      rw [Option.bind_some,sim hs]
      exact ih h

private theorem joinRuns {A : Type} {f : A → Option A} {a b c : A} {m n : ℕ}
    (h : Runs f a b m) (g : Runs f b c n) : Runs f a c (m+n) := by
  unfold Runs at *
  rw [Nat.add_comm, Function.iterate_add_apply, h,g]

/-- The fixed precision controller receives the unscaled integer
numerator and the binary precision copy. It computes the dyadic frame from
those tapes and leaves the numerator frame and other lanes at their
original cursors. The base and reserve are scratch owned by this routine. -/
theorem tolerance_from_unscaled_runs (C : ℚ) (hC : 0 < C) (i : ℕ)
    (xs qBits ys : List Bool) (hx : value xs = 2*C.num.toNat*(i+2)^3)
    (hy : value ys = C.den) (qp qt xp xt op ot reserve yp yt mp mt pp pt : List Cell)
    (hreserve : xs.length + value qBits ≤ reserve.length) {k : ℕ} (side : Fin k → Cursor) :
    let q := value qBits
    let b := peLogBits q (i+1) C
    let c := Unary.frame qBits qp qt
    let x := Unary.frame xs xp xt
    let d := frame ys (reserve++yp) yt
    let marks : Cursor := ⟨.origin :: mp,mt⟩
    let power : Cursor := ⟨pp,pt⟩
    let tx := shift q xs
    let targetCells := encodeWord (false,tx)
    let src : ToleranceState k := ⟨.scale .start,c,x,⟨op,ot⟩,d,marks,power,side⟩
    let dst : ToleranceState k := ⟨.search (.emit .halt),
      Unary.frame (List.replicate qBits.length false) qp qt, x,
      frame tx op (ot.drop targetCells.length),
      frame (shift b ys) (reserve.drop b++yp) yt,
      ⟨.origin :: mp,List.replicate b (.bit true) ++ .stop :: mt.drop (b+1)⟩,
      ⟨pp,encodeWord (false,Dyadic.powerBits b) ++ pt.drop (b+3)⟩,side⟩
    ∃ ticks ≤ (q+1)*(2*qBits.length+4) + 2*xs.length+q+7 +
      tickBound tx.length ys.length 1 tx.length + 2*tx.length+7, Runs toleranceStep src dst ticks := by
  let q := value qBits
  let c := Unary.frame qBits qp qt
  let c' := Unary.frame (List.replicate qBits.length false) qp qt
  let x := Unary.frame xs xp xt
  let d := frame ys (reserve++yp) yt
  let m : Cursor := ⟨.origin::mp,mt⟩
  let p : Cursor := ⟨pp,pt⟩
  let tx := shift q xs
  let a := frame tx op (ot.drop (encodeWord (false,tx)).length)
  let mid : ScaleState k := ⟨.pad .halt,c',x,a,side⟩
  let ins : Config k := ⟨.compare .start,a,d,m,p,side⟩
  have hv : value tx = target C i q := by rw [shift_value,hx]; rfl
  have hroom : tx.length ≤ reserve.length := by rw [shift_length]; exact hreserve
  obtain ⟨n,hn,hs⟩ := scale_runs qBits xs qp qt xp xt op ot side
  change Runs scaleStep _ mid n at hs
  have hfirst := lifted (next := toleranceStep) (scaleView d m p) (by
    intro u v h
    rcases u with ⟨uh,qc,mag,target,side⟩
    cases uh with
    | start => exact congrArg (Option.map (scaleView d m p)) h
    | unary ph => exact congrArg (Option.map (scaleView d m p)) h
    | pad ph =>
      cases ph with
      | halt => simp [scaleStep,Padding.step] at h
      | _ => exact congrArg (Option.map (scaleView d m p)) h) hs
  obtain ⟨j,hj,ht⟩ := preparedTolerance_runs C hC i q tx ys hv hy op
    (ot.drop (encodeWord (false,tx)).length) reserve yp yt mp mt pp pt hroom side
  change Runs controlStep ins _ j at ht
  have hlast := lifted (next := toleranceStep) (searchView c' x) (by
    intro s t h
    exact congrArg (Option.map (searchView c' x)) h) ht
  have hmid : Runs toleranceStep (scaleView d m p mid) (searchView c' x ins) 1 := rfl
  exact ⟨n+1+j,by dsimp only [tx,q] at hj ⊢; omega,joinRuns (joinRuns hfirst hmid) hlast⟩

end CoconutDecember.PEJ11PositionMachineTime.Precision

namespace CoconutDecember.PEJ11PositionMachineTime.Precision.Reserve

open PEJ3ScoreTape (Cell Cursor encodeWord)
open PEJ3FixedStack.Call (run run_add)
open PEJ3FixedTape.ThresholdSearch (frame)

inductive Phase where
  | entry | count | back | restore | halt | fail
  deriving DecidableEq

structure State where
  phase : Phase
  target : Cursor
  base : Cursor

/-- The base has a private blank half tape to its left, represented by
origin. The target itself determines how far to extend that tape. -/
def tick (s : State) : State :=
  match s.phase with
  | .entry =>
    match s.target.right with
    | .sign false :: r => ⟨.count,⟨.sign false :: s.target.left,r⟩,s.base⟩
    | _ => {s with phase := .fail}
  | .count =>
    match s.target.right, s.base.left with
    | .bit x :: r, [] => ⟨.count,⟨.bit x :: s.target.left,r⟩,⟨[],.origin :: s.base.right⟩⟩
    | .stop :: _, [] => {s with phase := .back}
    | _, _ => {s with phase := .fail}
  | .back =>
    match s.target.left with
    | .bit x :: p => ⟨.back,⟨p,.bit x :: s.target.right⟩,s.base⟩
    | .sign false :: p => ⟨.restore,⟨p,.sign false :: s.target.right⟩,s.base⟩
    | _ => {s with phase := .fail}
  | .restore =>
    match s.base.right with
    | .origin :: r => ⟨.restore,s.target,⟨.origin :: s.base.left,r⟩⟩
    | .sign false :: _ => {s with phase := .halt}
    | _ => {s with phase := .fail}
  | .halt | .fail => s

private def magnitude (xs : List Bool) (t : List Cell) := xs.map Cell.bit ++ .stop :: t

private theorem count (xs : List Bool) (p t r : List Cell) :
    run tick xs.length ⟨.count,⟨p,magnitude xs t⟩,⟨[],r⟩⟩ =
      ⟨.count,⟨(xs.map Cell.bit).reverse++p,.stop::t⟩,⟨[],List.replicate xs.length .origin ++ r⟩⟩ := by
  induction xs generalizing p r with
  | nil => rfl
  | cons x xs ih =>
    rw [List.length_cons,run]
    change run tick xs.length ⟨.count,⟨.bit x::p,magnitude xs t⟩,⟨[],.origin::r⟩⟩ = _
    rw [ih]
    simp [List.reverse_cons,List.append_assoc,List.replicate_succ']

private theorem rewind (xs : List Bool) (p t : List Cell) (base : Cursor) :
    run tick (xs.length+1) ⟨.back,⟨(xs.map Cell.bit).reverse ++ .sign false :: p,t⟩,base⟩ =
      ⟨.restore,⟨p,.sign false :: (xs.map Cell.bit ++ t)⟩,base⟩ := by
  induction xs using List.reverseRecOn generalizing t with
  | nil => rfl
  | append_singleton xs x ih =>
    rw [List.length_append,List.length_singleton,run]
    simp only [List.map_append,List.map_cons,List.map_nil,List.reverse_append,List.reverse_singleton,
      List.singleton_append]
    change run tick (xs.length+1)
      ⟨.back,⟨(xs.map Cell.bit).reverse ++ .sign false :: p,.bit x::t⟩,base⟩ = _
    rw [ih,List.append_assoc]
    rfl

private theorem restore (n : ℕ) (a : Cursor) (p r : List Cell) :
    run tick n ⟨.restore,a,⟨p,List.replicate n .origin ++ r⟩⟩ =
      ⟨.restore,a,⟨List.replicate n .origin ++ p,r⟩⟩ := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ,List.cons_append,run]
    change run tick n ⟨.restore,a,⟨.origin::p,List.replicate n .origin++r⟩⟩ = _
    rw [ih]
    have h : (List.replicate n Cell.origin ++ [Cell.origin]) ++ p =
        .origin :: (List.replicate n .origin ++ p) := by
      rw [← List.replicate_succ',List.replicate_succ]
      rfl
    simp only [List.cons_append]
    simpa only [List.append_assoc,List.singleton_append] using congrArg
      (fun u => State.mk .restore a ⟨u,r⟩) h

/-- Allocate one writable cell per actual target digit and rewind both
heads. The machine receives no numerical length. -/
theorem allocate (xs ys : List Bool) (xp xt yt : List Cell) :
    run tick (3*xs.length+4) ⟨.entry,frame xs xp xt,frame ys [] yt⟩ =
      ⟨.halt,frame xs xp xt,frame ys (List.replicate xs.length .origin) yt⟩ := by
  rw [show 3*xs.length+4 = ((((1+xs.length)+1)+(xs.length+1))+xs.length)+1 by omega,
    run_add _ ((((1+xs.length)+1)+(xs.length+1))+xs.length) 1,
    run_add _ (((1+xs.length)+1)+(xs.length+1)) xs.length,
    run_add _ ((1+xs.length)+1) (xs.length+1),run_add _ (1+xs.length) 1,run_add _ 1 xs.length]
  have he : run tick 1 ⟨.entry,frame xs xp xt,frame ys [] yt⟩ =
      ⟨.count,⟨.sign false::xp,magnitude xs xt⟩,frame ys [] yt⟩ := by
    simp [run,tick,frame,encodeWord,magnitude,List.append_assoc]
  rw [he]
  change run tick 1 (run tick xs.length (run tick (xs.length+1) (run tick 1
    (run tick xs.length ⟨.count,⟨.sign false::xp,magnitude xs xt⟩,frame ys [] yt⟩)))) = _
  have hc := count xs (.sign false::xp) xt (frame ys [] yt).right
  change run tick xs.length ⟨.count,⟨.sign false::xp,magnitude xs xt⟩,frame ys [] yt⟩ = _ at hc
  rw [hc]
  change run tick 1 (run tick xs.length (run tick (xs.length+1)
    ⟨.back,⟨(xs.map Cell.bit).reverse ++ .sign false::xp,.stop::xt⟩,
      ⟨[],List.replicate xs.length .origin ++ (frame ys [] yt).right⟩⟩)) = _
  rw [rewind,restore]
  simp [run,tick,frame,encodeWord,List.append_assoc]

end CoconutDecember.PEJ11PositionMachineTime.Precision.Reserve

namespace CoconutDecember.PEJ11PositionMachineTime.Precision

open PEJ3FixedTape.ThresholdSearch (tickBound)
open PEJ3FramedHeadBitTime.Precision (shift shift_length)
open PEJ3BitSubtract (value)
open PEJ3PhysicalHorner
open PEJ3BitAdd (add add_length_le)
open PEJ3BitMultiply (mul mul_length_le)
open PEJ3WeightEncode (encode)

/-- A fixed quadratic bound for the composed shift, comparison search,
and dyadic emission. Padded scheduler words are charged their actual
lengths and q is charged by value, as in the window's precision budget. -/
theorem tolerance_clock_quadratic (xs qBits ys : List Bool) :
    let q := value qBits
    let tx := shift q xs
    let M := xs.length + qBits.length + q + ys.length + 1
    (q+1)*(2*qBits.length+4) + 2*xs.length+q+7 +
      tickBound tx.length ys.length 1 tx.length + 2*tx.length+7 ≤ 40*M^2 := by
  let q := value qBits
  let x := xs.length
  let y := ys.length
  let k := qBits.length
  let M := x+k+q+y+1
  let z := (shift q xs).length
  have hz : z = x+q := shift_length q xs
  have hm : 1 ≤ M := by unfold M; omega
  have hq : q+1 ≤ M := by unfold M; omega
  have hk : 2*k+4 ≤ 6*M := by unfold M; omega
  have hzy : y+z ≤ M := by unfold M; omega
  have hzM : z+1 ≤ M := by unfold M; omega
  have hx : 2*x+q+7 ≤ 10*M := by unfold M; omega
  have hz' : 2*z+7 ≤ 9*M := by unfold M; omega
  have hscale : (q+1)*(2*k+4) ≤ 6*M^2 := by
    calc _ ≤ M*(6*M) := Nat.mul_le_mul hq hk
         _ = _ := by ring
  have hs : tickBound z y 1 z ≤ 12*M^2 := by
    unfold tickBound
    rw [one_mul,Nat.mul_one,max_eq_right (by omega : z ≤ y+z)]
    have hinner : y+z+z+(y+z)+3+6 ≤ 12*M := by omega
    calc _ ≤ M*(12*M) := Nat.mul_le_mul hzM hinner
         _ = _ := by ring
  have hM2 : M ≤ M^2 := by
    rw [pow_two]
    exact (Nat.mul_le_mul_left M hm).trans_eq' (Nat.mul_one M)
  change (q+1)*(2*k+4) + 2*x+q+7 + tickBound z y 1 z + 2*z+7 ≤ 40*M^2
  omega

private theorem product_quadratic (a b M : ℕ) (ha : a ≤ M) (hb : b ≤ M) (hM : 1 ≤ M) :
    Product.ticksBound a b ≤ 180*M^2 := by
  have h : b*(2*a+4*b+8) ≤ 14*M^2 := by
    have hm : 2*a+4*b+8 ≤ 14*M := by omega
    calc _ ≤ M*(14*M) := Nat.mul_le_mul hb hm
         _ = _ := by ring
  have hM2 : M ≤ M^2 := by
    rw [pow_two]
    exact (Nat.mul_le_mul_left M hM).trans_eq' (Nat.mul_one M)
  unfold Product.ticksBound
  omega

theorem cubic_clock_quadratic (C : ℚ) (bits : List Bool) :
    let M := (encode (2*C.num.toNat)).length + 5*(bits.length+3)
    Cubic.productClock C bits + 6*max bits.length 2 + 4*(add bits [false,true]).length + 28 ≤
      600*M^2 := by
  let m := (encode (2*C.num.toNat)).length
  let M := m + 5*(bits.length+3)
  let x := add bits [false,true]
  let z := mul x x
  let t := mul z x
  have hx : x.length ≤ bits.length+3 := by
    have e := add_length_le bits [false,true]
    change (add bits [false,true]).length ≤ _
    simp only [List.length_cons,List.length_nil] at e
    omega
  have hz : z.length ≤ 3*x.length := by have h : z.length ≤ x.length + 2*x.length := mul_length_le x x; omega
  have ht : t.length ≤ 5*x.length := by have h : t.length ≤ z.length + 2*x.length := mul_length_le z x; omega
  have hM : 1 ≤ M := by unfold M; omega
  have hxM : x.length ≤ M := by unfold M; omega
  have hzM : z.length ≤ M := by unfold M; omega
  have htM : t.length ≤ M := by unfold M; omega
  have hmM : m ≤ M := by unfold M; omega
  have c₁ := product_quadratic x.length x.length M hxM hxM hM
  have c₂ := product_quadratic z.length x.length M hzM hxM hM
  have c₃ := product_quadratic m t.length M hmM htM hM
  change Product.ticksBound x.length x.length + Product.ticksBound z.length x.length +
    Product.ticksBound m t.length+6*max bits.length 2+4*x.length+28 ≤ 600*M^2
  have hmax : max bits.length 2 ≤ M := by unfold M; omega
  have hM2 : M ≤ M^2 := by
    rw [pow_two]
    exact (Nat.mul_le_mul_left M hM).trans_eq' (Nat.mul_one M)
  omega

end CoconutDecember.PEJ11PositionMachineTime.Precision

namespace CoconutDecember.PEJ11PositionMachineTime.Precision

open J5
open PEJ3ScoreTape (Cell Cursor encodeWord)
open PEJ3BitSubtract (value)
open PEJ3BitAdd (add)
open PEJ3WeightEncode (encode)
open PEJ3FramedHeadBitTime.Precision (shift)
open PEJ3FixedTape.ThresholdSearch (frame tickBound)
open PEJ5WindowMachineTime.MachineCost (Runs)

/-- Use the cubic product controller's actual returned cursor as the
unscaled input of the fixed precision controller. The scheduler supplies
the row and current precision words, and the model constants occupy
fixed frames. The threshold reserve and remaining buffers are scratch. -/
theorem fromScheduler (C : ℚ) (hC : 0 < C) (row qBits den : List Bool)
    (hd : value den = C.den) (fuel : List Unit) (rowTape two coeff : Cursor) (w : Cubic.Work)
    (hrow : Cubic.At rowTape row) (htwo : Cubic.At two [false,true])
    (hcoeff : Cubic.At coeff (encode (2*C.num.toNat)))
    (hp : Cubic.Buffer w.plus) (hc : Cubic.Buffer w.second) (hs : Cubic.Buffer w.square)
    (hcu : Cubic.Buffer w.cube) (hn : Cubic.Buffer w.numerator)
    (hbank : Cubic.Clean w.bank) (hfuel : Cubic.productClock C row ≤ fuel.length)
    (qp qt op ot reserve yp yt mp mt pp pt : List Cell)
    (hreserve : (Cubic.operands C row).length + value qBits ≤ reserve.length)
    {k : ℕ} (side : Fin k → Cursor) :
    let b := peLogBits (value qBits) (value row+1) C
    ∃ (product : Cubic.Result) (magnitude : Cursor) (start finish : ToleranceState k) (ticks : ℕ),
      Cubic.observe fuel rowTape two coeff w = some product ∧
      product.row = rowTape ∧ product.coefficient = coeff ∧ Cubic.Clean product.bank ∧
      product.moves ≤ 600*((encode (2*C.num.toNat)).length+5*(row.length+3))^2 ∧
      PEJ3ScratchStage.advanceOrigin product.numerator = some magnitude ∧
      start.phase = .scale .start ∧ start.qCopy = Unary.frame qBits qp qt ∧
      start.magnitude = magnitude ∧ start.side = side ∧
      Runs toleranceStep start finish ticks ∧
      ticks ≤ 40*((Cubic.operands C row).length+qBits.length+value qBits+den.length+1)^2 ∧
      finish.phase = .search (.emit .halt) ∧ finish.side = side ∧
      finish.power = ⟨pp,encodeWord (false,Dyadic.powerBits b) ++ pt.drop (b+3)⟩ := by
  let xs := Cubic.operands C row
  let q := value qBits
  let b := peLogBits q (value row+1) C
  obtain ⟨prod,hr,hrow',hcoeff',hnum,hbank',ht⟩ :=
    Cubic.observe_framed C row fuel rowTape two coeff w hrow htwo hcoeff hp hc hs hcu hn hbank hfuel
  obtain ⟨xp,xt,hx⟩ := hnum
  have hpv : value xs = 2*C.num.toNat*(value row+2)^3 := by
    have h := Cubic.shifted_value C row []
    simpa [xs,shift,PEJ3BitSubtract.value,target] using h
  let x := Unary.frame xs (.origin::xp) xt
  have henter : PEJ3ScratchStage.advanceOrigin prod.numerator = some x := by
    rw [hx]
    rfl
  let m : Cursor := ⟨.origin::mp,mt⟩
  let p : Cursor := ⟨pp,pt⟩
  let d := frame den (reserve++yp) yt
  let start : ToleranceState k := ⟨.scale .start,Unary.frame qBits qp qt,x,⟨op,ot⟩,d,m,p,side⟩
  let tx := shift q xs
  let finish : ToleranceState k :=
    ⟨.search (.emit .halt), Unary.frame (List.replicate qBits.length false) qp qt, x,
      frame tx op (ot.drop (encodeWord (false,tx)).length),
      frame (shift b den) (reserve.drop b++yp) yt,
      ⟨.origin :: mp,List.replicate b (.bit true) ++ .stop :: mt.drop (b+1)⟩,
      ⟨pp,encodeWord (false,Dyadic.powerBits b) ++ pt.drop (b+3)⟩,side⟩
  obtain ⟨ticks,hclock,hrun⟩ :=
    tolerance_from_unscaled_runs C hC (value row) xs qBits den hpv hd qp qt (.origin::xp) xt
      op ot reserve yp yt mp mt pp pt hreserve side
  refine ⟨prod,x,start,finish,ticks,hr,hrow',hcoeff',hbank',
    ht.trans (cubic_clock_quadratic C row),henter,rfl,rfl,rfl,rfl,hrun,?_,rfl,rfl,rfl⟩
  exact hclock.trans (tolerance_clock_quadratic xs qBits den)

end CoconutDecember.PEJ11PositionMachineTime.Precision

namespace CoconutDecember.PEJ11PositionMachine.Series.Decision

open PEJ3ScoreTape (Cell Cursor encodeWord)
open PEJ3BitSubtract (value digit)
open PEJ3FramedHeadBitTime.Precision (fits fits_iff)
open PEJ3FixedTape
open PEJ3FixedTape.ThresholdSearch (Stride Config)

private def keepLe (le x y : Bool) := if x = y then le else y

/-- Stop the existing comparison controller as soon as both heads have
returned. A failed test goes back to the sum loop instead of shifting. -/
def tick (c : Config) : Config :=
  match c.phase with
  | .finish | .grow _ => c
  | _ => ThresholdSearch.tick c

def run : Nat → Config → Config := PEJ3FixedStack.Call.run tick

private theorem run_add (n m : Nat) (s : Config) : run (n+m) s = run m (run n s) :=
  PEJ3FixedStack.Call.run_add tick n m s

private theorem run_one (s : Config) : run 1 s = tick s := rfl

def frame (bits : List Bool) (past tail : List Cell) : Cursor :=
  ⟨past,encodeWord (false,bits)++tail⟩

private def data (bits : List Bool) (past tail : List Cell) : Cursor :=
  ⟨past,bits.map Cell.bit ++ .stop::tail⟩

private def afterData (bits : List Bool) (past tail : List Cell) : Cursor :=
  ⟨(bits.map Cell.bit).reverse++past,.stop::tail⟩

private def decision (before : Bool) (x y : Nat) : Bool :=
  decide (x < y ∨ (x = y ∧ before = true))

private theorem decision_step (before x y : Bool) (a b : Nat) :
    decision (keepLe before x y) a b = decision before (digit x+2*a) (digit y+2*b) := by
  cases x <;> cases y <;> apply Bool.eq_iff_iff.mpr <;>
    simp [decision,keepLe,digit] <;> omega

private theorem compare_exact (stride : Stride) (xs ys : List Bool)
    (xp xr yp yr : List Cell) (out : Cursor) (before : Bool) :
    run (max xs.length ys.length+1)
        ⟨stride,.compare before,data xs xp xr,data ys yp yr,out⟩ =
      ⟨stride,.rewindTarget (decision before (value xs) (value ys)),
        afterData xs xp xr,afterData ys yp yr,out⟩ := by
  induction xs generalizing ys xp yp before with
  | nil =>
    induction ys generalizing yp before with
    | nil => cases before <;> rfl
    | cons b bs ih =>
      have hTick : tick ⟨stride,.compare before,data [] xp xr,data (b::bs) yp yr,out⟩ =
          ⟨stride,.compare (keepLe before false b),data [] xp xr,data bs (.bit b::yp) yr,out⟩ := rfl
      rw [show max ([] : List Bool).length (b::bs).length+1 =
        1+(max ([] : List Bool).length bs.length+1) by simp; omega,
        run_add 1 _,run_one,hTick,ih]
      simp [afterData,List.reverse_cons,List.append_assoc,decision_step,value,digit]
  | cons a as ih =>
    cases ys with
    | nil =>
      have hTick : tick ⟨stride,.compare before,data (a::as) xp xr,data [] yp yr,out⟩ =
          ⟨stride,.compare (keepLe before a false),data as (.bit a::xp) xr,data [] yp yr,out⟩ := rfl
      rw [show max (a::as).length ([] : List Bool).length+1 =
        1+(max as.length ([] : List Bool).length+1) by simp; omega,
        run_add 1 _,run_one,hTick,ih]
      simp [afterData,List.reverse_cons,List.append_assoc,decision_step,value,digit]
    | cons b bs =>
      have hTick : tick ⟨stride,.compare before,data (a::as) xp xr,data (b::bs) yp yr,out⟩ =
          ⟨stride,.compare (keepLe before a b),data as (.bit a::xp) xr,data bs (.bit b::yp) yr,out⟩ := rfl
      rw [show max (a::as).length (b::bs).length+1 = 1+(max as.length bs.length+1) by
          simp; omega,run_add 1 _,run_one,hTick,ih]
      simp [afterData,List.reverse_cons,List.append_assoc,decision_step,value]

private theorem decision_true (x y : List Bool) :
    decision true (value x) (value y) = fits x y := by
  apply Bool.eq_iff_iff.mpr
  rw [fits_iff]
  simp [decision, Nat.le_iff_lt_or_eq]

private theorem rewindTarget_exact (stride : Stride) (seen : List Bool) (past suffix : List Cell)
    (base marker : Cursor) (hit : Bool) :
    run (seen.length+1) ⟨stride,.rewindTarget hit,
        ⟨seen.map Cell.bit ++ .sign false::past,suffix⟩,base,marker⟩ =
      ⟨stride,.rewindBase hit,⟨past,.sign false::((seen.reverse.map Cell.bit)++suffix)⟩,base,marker⟩ := by
  induction seen generalizing suffix with
  | nil => rfl
  | cons bit seen ih =>
    rw [show (bit::seen).length+1 = 1+(seen.length+1) by simp; omega,run_add 1 _,run_one]
    change run (seen.length+1) ⟨stride,.rewindTarget hit,
      ⟨seen.map Cell.bit ++ .sign false::past,.bit bit::suffix⟩,base,marker⟩ = _
    rw [ih]
    simp [List.reverse_cons,List.append_assoc]

private theorem rewindBase_exact (stride : Stride) (seen : List Bool) (past suffix : List Cell)
    (target marker : Cursor) (hit : Bool) :
    run (seen.length+1) ⟨stride,.rewindBase hit,target,
        ⟨seen.map Cell.bit ++ .sign false::past,suffix⟩,marker⟩ =
      ⟨stride,if hit then .finish else .grow stride,target,
        ⟨past,.sign false::((seen.reverse.map Cell.bit)++suffix)⟩,marker⟩ := by
  induction seen generalizing suffix with
  | nil => rfl
  | cons bit seen ih =>
    rw [show (bit::seen).length+1 = 1+(seen.length+1) by simp; omega,run_add 1 _,run_one]
    change run (seen.length+1) ⟨stride,.rewindBase hit,target,
      ⟨seen.map Cell.bit ++ .sign false::past,.bit bit::suffix⟩,marker⟩ = _
    rw [ih]
    simp [List.reverse_cons,List.append_assoc]

def round (xs ys : List Bool) : Nat :=
  max xs.length ys.length+xs.length+ys.length+4

/-- One comparison and both head returns are synchronous transitions of
the same three-tape controller. -/
theorem round_framed (stride : Stride) (xs ys : List Bool) (xp xr yp yr : List Cell)
    (output : Cursor) :
    run (round xs ys) ⟨stride,.start,frame xs xp xr,frame ys yp yr,output⟩ =
      ⟨stride,if fits xs ys then .finish else .grow stride,frame xs xp xr,frame ys yp yr,output⟩ := by
  rw [round,show max xs.length ys.length+xs.length+ys.length+4 =
    1+(max xs.length ys.length+1)+(xs.length+1)+(ys.length+1) by omega]
  rw [run_add _ (ys.length+1), run_add _ (xs.length+1),run_add 1 (max xs.length ys.length+1),run_one]
  have hs : tick ⟨stride,.start,frame xs xp xr,frame ys yp yr,output⟩ =
    ⟨stride,.compare true,data xs (.sign false::xp) xr,data ys (.sign false::yp) yr,output⟩ := by
    simp [tick,ThresholdSearch.tick,frame,data,encodeWord,List.append_assoc]; exact ⟨rfl,rfl⟩
  rw [hs,compare_exact,decision_true]
  have ht := rewindTarget_exact stride xs.reverse xp (.stop::xr)
    (afterData ys (.sign false::yp) yr) output (fits xs ys)
  have hb := rewindBase_exact stride ys.reverse yp (.stop::yr) (frame xs xp xr) output (fits xs ys)
  simp only [List.length_reverse,List.reverse_reverse] at ht hb
  rw [List.map_reverse] at ht hb
  have hTarget : run (xs.length+1) ⟨stride,.rewindTarget (fits xs ys),afterData xs (.sign false::xp) xr,
      afterData ys (.sign false::yp) yr,output⟩ =
      ⟨stride,.rewindBase (fits xs ys),frame xs xp xr,afterData ys (.sign false::yp) yr,output⟩ := by
    simpa [frame,afterData,encodeWord,List.append_assoc] using ht
  have hBase : run (ys.length+1) ⟨stride,.rewindBase (fits xs ys),frame xs xp xr,
      afterData ys (.sign false::yp) yr,output⟩ =
      ⟨stride,if fits xs ys then .finish else .grow stride,frame xs xp xr,frame ys yp yr,output⟩ := by
    simpa [frame,afterData,encodeWord,List.append_assoc] using hb
  rw [hTarget,hBase]

def choice (c : Config) : Option Bool :=
  match c.phase with | .finish => some true | .grow _ => some false | _ => none

structure Receipt where
  hit : Bool
  final : Config
  ticks : ℕ

def observe : List Unit → Config → Option Receipt
  | [], c => (choice c).map (fun b => ⟨b,c,0⟩)
  | _::fuel, c => match choice c with
    | some b => some ⟨b,c,0⟩
    | none => (observe fuel (tick c)).map (fun r => {r with ticks := r.ticks+1})

private theorem waiting {c : Config} {b : Bool} (h : choice c = some b) : tick c = c := by
  cases hp : c.phase <;> simp_all [choice,tick]

private theorem stable {c : Config} {b : Bool} (h : choice c = some b) (n : ℕ) :
    run n c = c := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show n+1=1+n by omega,run_add,run_one,waiting h,ih]

private theorem detect {c d : Config} {n : ℕ} {b : Bool} (h : run n c = d) (hd : choice d = some b)
    (fuel : List Unit) (hf : n ≤ fuel.length) :
    ∃ k ≤ n, observe fuel c = some ⟨b,d,k⟩ := by
  induction n generalizing c fuel with
  | zero =>
    change c = d at h
    subst c
    cases fuel <;> exact ⟨0,by omega,by simp [observe,hd]⟩
  | succ n ih =>
    cases fuel with
    | nil => simp at hf
    | cons u fuel =>
      cases hc : choice c with
      | some t =>
        rw [stable hc] at h
        subst c
        have he := Option.some.inj (hc.symm.trans hd)
        subst t
        exact ⟨0,by omega,by simp [observe,hd]⟩
      | none =>
        rw [show n+1=1+n by omega,run_add,run_one] at h
        obtain ⟨k,hk,ho⟩ := ih h fuel (by simpa using hf)
        exact ⟨k+1,by omega,by simp [observe,hc,ho]⟩

theorem observe_framed (xs ys : List Bool) (xp xr yp yr : List Cell) (out : Cursor)
    (fuel : List Unit) (hf : round xs ys ≤ fuel.length) :
    let c : Config := ⟨.one,.start,frame xs xp xr,frame ys yp yr,out⟩
    ∃ k ≤ round xs ys, observe fuel c = some ⟨fits xs ys,
      {c with phase := if fits xs ys then .finish else .grow .one},k⟩ := by
  dsimp only
  apply detect (round_framed .one xs ys xp xr yp yr out) _ fuel hf
  cases h : fits xs ys <;> rfl

end CoconutDecember.PEJ11PositionMachine.Series.Decision

namespace CoconutDecember.PEJ11PositionMachine.Series.RunningGate

open PhysicalGate PhysicalAdvance PEJ3PhysicalHorner PEJ3FixedTape
open PEJ3ScoreTape (Cursor Cell)
open PEJ3WeightEncode (encode encode_value)
open PEJ3BitSubtract (value)
open PEJ3FramedHeadBitTime.Precision (fits fits_iff)

def home (c : Cursor) : Option Cursor :=
  match c.left with | .origin :: rest => some ⟨rest,.origin::c.right⟩ | _ => none

structure Comparison where
  hit : Bool
  left : Cursor
  right : Cursor
  ticks : ℕ

def compareAt (fuel : List Unit) (x y marker : Cursor) : Option Comparison := do
  let cfg ← branchEntry x y marker
  let q ← Decision.observe fuel cfg
  let a ← home q.final.target
  let b ← home q.final.base
  return ⟨q.hit,a,b,q.ticks+4⟩

theorem compareAt_spec (fuel : List Unit) (x y marker : Cursor) (a b : Bits)
    (hx : At x a) (hy : At y b) (hf : Decision.round a b ≤ fuel.length) :
    ∃ k ≤ Decision.round a b, compareAt fuel x y marker = some ⟨fits a b,x,y,k+4⟩ := by
  obtain ⟨xp,xr,rfl⟩ := hx
  obtain ⟨yp,yr,rfl⟩ := hy
  obtain ⟨k,hk,hr⟩ := Decision.observe_framed a b (.origin::xp) xr (.origin::yp) yr marker fuel hf
  refine ⟨k,hk,?_⟩
  change (Decision.observe fuel ⟨.one,.start,Decision.frame a (.origin::xp) xr,
    Decision.frame b (.origin::yp) yr,marker⟩).bind _ = _
  rw [hr]
  rfl

structure Extra (α : Type) where
  twiceVSq : α
  tolerance : α
  gap : α

def Extra.place {α : Type} (e : Extra α) (w : Slot → α) : Slot → α
  | .nextOrder => e.twiceVSq
  | .nextOdd => e.tolerance
  | .nextNumPower => e.gap
  | j => w j

def vacant {α : Type} (w : Slot → α) : Extra α := ⟨w .nextOrder,w .nextOdd,w .nextNumPower⟩

def gatePlan : List Instr :=
  [⟨.mul,.scale,.numPower,.nextOrder⟩,⟨.mul,.leftTerm,.scale,.nextOdd⟩,
   ⟨.mul,.scaledWeight,.odd,.denPower⟩,⟨.mul,.rightTerm,.scaledWeight,.nextNumPower⟩]

theorem distinct : ∀ i ∈ gatePlan, i.left ≠ i.right ∧ i.dest ≠ i.left ∧ i.dest ≠ i.right := by decide

def constants (v u : ℕ) (tol : Bits) : Extra Bits := ⟨encode (2*v^2),tol,encode (v^2-u^2)⟩

def Extra.ready (e : Extra Cursor) (w : Extra Bits) : Prop :=
  At e.twiceVSq w.twiceVSq ∧ At e.tolerance w.tolerance ∧ At e.gap w.gap

def load (p : TapeState) (e : Extra Cursor) : TapeState := ⟨e.place p.files,p.banks⟩

def gateWords (e : Extra Bits) (w : Words) : Words := wordRun gatePlan (e.place w)

def costs (e : Extra Bits) (w : Words) :=
  max (allowance gatePlan (e.place w))
    (Decision.round (gateWords e w .leftTerm) (gateWords e w .rightTerm))

def replaceCompared (t : TapeState) (q : Comparison) : TapeState :=
  ⟨Function.update (Function.update t.files .leftTerm q.left) .rightTerm q.right,t.banks⟩

/-- The three external constant tapes temporarily take the vacant instruction
roles. The saved destination tapes are placed back before changing banks. -/
def run (fuel : List Unit) (p : TapeState) (e : Extra Cursor) (marker : Cursor) :
    Option (Bool × TapeState × ℕ) := do
  let t ← execute fuel gatePlan (load p e)
  let q ← compareAt fuel (t.files .leftTerm) (t.files .rightTerm) marker
  let t := replaceCompared t q
  return (q.hit,load t (vacant p.files),q.ticks)

private theorem place_spec (e : Extra Cursor) (w : Extra Bits) (s : TapeState) (data : Words)
    (ext : e.ready w) (hs : Represents s data) : Represents (load s e) (w.place data) := by
  refine ⟨fun i => ?_,hs.2⟩
  cases i <;> first | exact ext.1 | exact ext.2.1 | exact ext.2.2 | exact hs.1 _

private theorem raws (u v r : ℕ) (tol : Bits) (scratch : Words) :
    let w := inputs (baseWords u v) (expected u v r) scratch
    let g := gateWords (constants v u tol) w
    fits (g .leftTerm) (g .rightTerm) =
      PEJ11TailTest.accept (value tol) (u^2) (v^2) (PEJ11TailTest.cursor u v r) := by
  dsimp only
  apply Bool.eq_iff_iff.mpr
  rw [fits_iff]
  simp [gateWords,gatePlan,wordRun,wordStep,Op.word,inputs,constants,Extra.place,
    expected,Function.update,times_eq,encode_value,PEJ11TailTest.accept,Nat.mul_assoc,
    Nat.mul_left_comm,Nat.mul_comm]

private theorem restored (e : Extra Bits) (c : BaseWords) (s : Registers) (scratch : Words) :
    let w := inputs c s scratch
    let out := (vacant w).place (gateWords e w)
    out = inputs c s out := by
  funext j
  cases j <;> rfl

theorem run_spec (u v r : ℕ) (tol : Bits) (scratch : Words) (phys : TapeState)
    (e : Extra Cursor) (marker : Cursor) (fuel : List Unit)
    (he : e.ready (constants v u tol))
    (hw : Represents phys (inputs (baseWords u v) (expected u v r) scratch))
    (hf : costs (constants v u tol) (inputs (baseWords u v) (expected u v r) scratch) ≤ fuel.length) :
    let w := inputs (baseWords u v) (expected u v r) scratch
    let g := gateWords (constants v u tol) w
    ∃ t k, run fuel phys e marker =
      some (PEJ11TailTest.accept (value tol) (u^2) (v^2) (PEJ11TailTest.cursor u v r),t,k+4) ∧
      Represents t (inputs (baseWords u v) (expected u v r) ((vacant w).place g)) ∧
      k ≤ Decision.round (g .leftTerm) (g .rightTerm) := by
  dsimp only
  let w := inputs (baseWords u v) (expected u v r) scratch
  let g := gateWords (constants v u tol) w
  obtain ⟨t,ht,hr⟩ := execute_spec fuel gatePlan (load phys e) _ (place_spec _ _ _ _ he hw)
    ((le_max_left _ _).trans hf)
  obtain ⟨k,hk,hc⟩ := compareAt_spec fuel _ _ marker (g .leftTerm) (g .rightTerm)
    (hr.1 _) (hr.1 _) ((le_max_right _ _).trans hf)
  refine ⟨load t (vacant phys.files),k,?_,?_,hk⟩
  · rw [run,ht]
    simp [hc,replaceCompared,raws,w,g]
  · have hv : (vacant phys.files).ready (vacant w) := ⟨hw.1 _,hw.1 _,hw.1 _⟩
    exact congrArg (Represents (load t (vacant phys.files)))
      (restored (constants v u tol) (baseWords u v) (expected u v r) scratch) ▸
      place_spec _ _ _ _ hv hr

end CoconutDecember.PEJ11PositionMachine.Series.RunningGate

namespace CoconutDecember.PEJ11PositionMachine.Series.Loop

open PhysicalAdvance RunningGate
open PEJ3ScoreTape (Cursor)
open PEJ3BitSubtract (value)

structure Receipt where
  hit : Bool
  tapes : TapeState
  visits : ℕ
  comparisonTicks : ℕ

/-- The cap is inclusive. The Boolean is a finite-control seed flag.
Both the gate and the next round consume the previous physical tape state. -/
def run (fuel : List Unit) (ext : Extra Cursor) (marker : Cursor) :
    List Unit → Bool → TapeState → Option Receipt
  | [], _, tapes => do
    let (hit,next,ticks) ← RunningGate.run fuel tapes ext marker
    return ⟨hit,next,1,ticks⟩
  | _::remaining, seed, tapes => do
    let (hit,afterGate,ticks) ← RunningGate.run fuel tapes ext marker
    if hit then return ⟨true,afterGate,1,ticks⟩
    let grown ← execute fuel (bankPlan seed) afterGate
    let later ← run fuel ext marker remaining false (swapFiles grown)
    return {later with visits := later.visits+1, comparisonTicks := ticks+later.comparisonTicks}

def stored (u v r : ℕ) (scratch : Words) := inputs (baseWords u v) (expected u v r) scratch
def gateScratch (u v r : ℕ) (tol : Bits) (scratch : Words) : Words :=
  let w := stored u v r scratch
  (vacant w).place (gateWords (constants v u tol) w)
def bankScratch (u v r : ℕ) (tol : Bits) (scratch : Words) : Words :=
  wordRun (bankPlan (expected u v r).initial) (stored u v r (gateScratch u v r tol scratch)) ∘ swapBank

/-- Maximum per-call allowance along the cap. This quantity certifies the
external clock supply. The control in run reads only the physical test bit. -/
def budget (u v : ℕ) (tol : Bits) : ℕ → ℕ → Words → ℕ
  | 0,r,old => costs (constants v u tol) (stored u v r old)
  | cap+1,r,old =>
    max (costs (constants v u tol) (stored u v r old))
      (max (allowance (bankPlan (expected u v r).initial) (stored u v r (gateScratch u v r tol old)))
          (budget u v tol cap (r+1) (bankScratch u v r tol old)))

private theorem gate_le (u v : ℕ) (tol : Bits) (n r : ℕ) (old : Words) :
    costs (constants v u tol) (stored u v r old) ≤ budget u v tol n r old := by
  cases n with
  | zero => rfl
  | succ n => exact le_max_left _ _

def accept (u v : ℕ) (tol : Bits) (r : ℕ) :=
  PEJ11TailTest.accept (value tol) (u^2) (v^2) (PEJ11TailTest.cursor u v r)

theorem to_first (u v : ℕ) (tol : Bits) (R : ℕ)
    (hit : accept u v tol R = true) (miss : ∀ j < R, accept u v tol j = false)
    (ext : Extra Cursor) (marker : Cursor) (fuel cap : List Unit) (r : ℕ) (old : Words)
    (phys : TapeState) (hExt : ext.ready (constants v u tol))
    (hs : Represents phys (stored u v r old)) (hf : budget u v tol cap.length r old ≤ fuel.length)
    (lo : r ≤ R) (hi : R ≤ r+cap.length) :
    ∃ q fresh, run fuel ext marker cap (expected u v r).initial phys = some q ∧ q.hit = true ∧
      Represents q.tapes (stored u v R fresh) ∧ q.visits = R-r+1 := by
  induction cap generalizing r old phys with
  | nil =>
    have hr : r = R := by simp only [List.length_nil,Nat.add_zero] at hi; omega
    subst r
    obtain ⟨t,k,hr,ht,_⟩ := run_spec u v R tol old phys ext marker fuel hExt hs hf
    change RunningGate.run _ _ _ _ = some (accept u v tol R,_,_) at hr
    rw [hit] at hr
    exact ⟨⟨true,t,1,k+4⟩,gateScratch u v R tol old,by simp [run,hr],rfl,ht,by simp⟩
  | cons head cap ih =>
    have hgate := (gate_le u v tol (head::cap).length r old).trans hf
    obtain ⟨t,k,hr,ht,_⟩ := run_spec u v r tol old phys ext marker fuel hExt hs hgate
    change RunningGate.run _ _ _ _ = some (accept u v tol r,_,_) at hr
    by_cases eq : r = R
    · subst r
      rw [hit] at hr
      exact ⟨⟨true,t,1,k+4⟩,gateScratch u v R tol old,by simp [run,hr],rfl,ht,by simp⟩
    · rw [miss r (by omega)] at hr
      have hm := (le_max_right _ _).trans hf
      have ha := (le_max_left _ _).trans hm
      have hb := (le_max_right _ _).trans hm
      obtain ⟨grown,hgrown,hfiles⟩ := execute_spec fuel (bankPlan (expected u v r).initial)
        t (stored u v r (gateScratch u v r tol old)) ht ha
      have hswap : Represents (swapFiles grown) (stored u v (r+1) (bankScratch u v r tol old)) :=
        congrArg (Represents (swapFiles grown)) (bankPlan_word u v r (gateScratch u v r tol old)) ▸
        swapFiles_spec _ _ hfiles
      obtain ⟨later,fresh,hl,hHit,htapes,hn⟩ := ih (r+1) _ (swapFiles grown) hswap hb
        (by omega) (by simp only [List.length_cons] at hi; omega)
      have seed : (expected u v (r+1)).initial = false := by simp [expected]
      rw [seed] at hl
      refine ⟨{later with visits := later.visits+1, comparisonTicks := k+4+later.comparisonTicks},
        fresh,by simp [run,hr,hgrown,hl],hHit,htapes,?_⟩
      dsimp only
      omega

theorem manuscript_first (B : ℚ) (hB : 1<B) (b : ℕ) (tol : Bits) (htol : value tol = 2^b)
    (ext : Extra Cursor) (marker : Cursor) (fuel : List Unit) (old : Words) (phys : TapeState) :
    let z := PELogSeries.argument B
    let u := z.num.toNat
    let v := z.den
    let cap := PELogSeries.termCap B b
    let R := PELogSeries.terms B hB b
    ext.ready (constants v u tol) → Represents phys (stored u v 0 old) →
    budget u v tol cap 0 old ≤ fuel.length →
    ∃ q fresh, run fuel ext marker (List.replicate cap ()) true phys = some q ∧ q.hit = true ∧
      Represents q.tapes (stored u v R fresh) ∧ q.visits = R+1 := by
  dsimp only
  intro he hs hf
  let z := PELogSeries.argument B
  let R := PELogSeries.terms B hB b
  have spec := PELogSeries.terms_spec B hB b
  have hit : accept z.num.toNat z.den tol R = true := by
    unfold accept
    rw [htol]
    exact (PEJ11FirstStop.cursorAccept_iff B hB b R).2 spec.1
  have miss : ∀ j < R, accept z.num.toNat z.den tol j = false := by
    intro j hj
    unfold accept
    rw [htol]
    apply Bool.eq_false_iff.mpr
    intro h
    exact (not_le_of_gt (spec.2 j hj)) ((PEJ11FirstStop.cursorAccept_iff B hB b j).1 h)
  have out := to_first z.num.toNat z.den tol R hit miss ext marker fuel
    (List.replicate (PELogSeries.termCap B b) ()) 0 old phys he hs (by simpa using hf)
    (Nat.zero_le _) (by simpa using PELogSeries.terms_le_cap B hB b)
  have seed : (expected z.num.toNat z.den 0).initial = true := by simp [expected]
  simpa only [Nat.sub_zero,seed] using out

end CoconutDecember.PEJ11PositionMachine.Series.Loop

namespace CoconutDecember.PEJ11PositionMachine.Series.Loop

open PhysicalAdvance RunningGate
open PEJ3ScoreTape (Cursor)

def countOp (op : Op) (is : List Instr) := is.countP (fun i => i.op == op)

private theorem gateCalls : (countOp .mul gatePlan,countOp .add gatePlan) = (4,0) := by decide
private theorem seedCalls : (countOp .mul (bankPlan true),countOp .add (bankPlan true)) = (5,2) := by decide
private theorem stepCalls : (countOp .mul (bankPlan false),countOp .add (bankPlan false)) = (8,3) := by decide

def calls (remaining : ℕ) (seed : Bool) : ℕ × ℕ :=
  match remaining,seed with
  | 0,_ => (4,0)
  | r+1,true => (13+12*r,2+3*r)
  | r+1,false => (16+12*r,3+3*r)

def prependCalls (seed : Bool) (tail : ℕ × ℕ) : ℕ × ℕ :=
  (countOp .mul gatePlan + countOp .mul (bankPlan seed) + tail.1,
   countOp .add gatePlan + countOp .add (bankPlan seed) + tail.2)

private theorem prepend_eq (seed : Bool) (n : ℕ) :
    prependCalls seed (calls n false) = calls (n+1) seed := by
  have gm := congrArg Prod.fst gateCalls
  have ga := congrArg Prod.snd gateCalls
  have sm := congrArg Prod.fst seedCalls
  have sa := congrArg Prod.snd seedCalls
  have tm := congrArg Prod.fst stepCalls
  have ta := congrArg Prod.snd stepCalls
  dsimp only at gm ga sm sa tm ta
  cases seed <;> cases n <;> simp [prependCalls,calls,gm,ga,sm,sa,tm,ta] <;> omega

/-- Observe the operation counts of each issued control arm. A cap-exhausted
last test has exactly the same four multiplication calls as a successful one. -/
def countRun (fuel : List Unit) (ext : Extra Cursor) (marker : Cursor) :
    List Unit → Bool → TapeState → Option (ℕ × ℕ)
  | [],_,p => (RunningGate.run fuel p ext marker).map (fun _ => (countOp .mul gatePlan,countOp .add gatePlan))
  | _::cap,seed,p => do
    let (hit,q,_) ← RunningGate.run fuel p ext marker
    if hit then return (countOp .mul gatePlan,countOp .add gatePlan)
    let next ← execute fuel (bankPlan seed) q
    let later ← countRun fuel ext marker cap false (swapFiles next)
    return prependCalls seed later

theorem countRun_exact (fuel : List Unit) (ext : Extra Cursor) (marker : Cursor)
    (cap : List Unit) (seed : Bool) (phys : TapeState) (q : Receipt)
    (hr : run fuel ext marker cap seed phys = some q) :
    ∃ n, q.visits = n+1 ∧ countRun fuel ext marker cap seed phys = some (calls n seed) := by
  induction cap generalizing seed phys q with
  | nil =>
    cases hg : RunningGate.run fuel phys ext marker with
    | none => simp [run,hg] at hr
    | some res =>
      rcases res with ⟨b,t,k⟩
      simp [run,hg] at hr
      subst q
      exact ⟨0,rfl,by simp [countRun,hg,gateCalls,calls]⟩
  | cons h cap ih =>
    cases hg : RunningGate.run fuel phys ext marker with
    | none => simp [run,hg] at hr
    | some res =>
      rcases res with ⟨b,t,k⟩
      cases b with
      | true =>
        simp [run,hg] at hr
        subst q
        exact ⟨0,rfl,by simp [countRun,hg,gateCalls,calls]⟩
      | false =>
        cases he : execute fuel (bankPlan seed) t with
        | none => simp [run,hg,he] at hr
        | some next =>
          cases hl : run fuel ext marker cap false (swapFiles next) with
          | none => simp [run,hg,he,hl] at hr
          | some later =>
            simp [run,hg,he,hl] at hr
            subst q
            obtain ⟨n,hn,hc⟩ := ih false _ _ hl
            exact ⟨n+1,by simp [hn],by simp [countRun,hg,he,hc,prepend_eq]⟩

end CoconutDecember.PEJ11PositionMachine.Series.Loop

namespace CoconutDecember.PEJ11PhysicalReduction

open PEJ3ScoreTape (Cell Cursor encodeWord)
open PEJ3PhysicalPrimitive (Traffic)
open PEJ3BitSubtract (value)
open PEJ3PhysicalDivider
open PEJ3TapeWrite (writeRight)
open PEJ3WeightBitCost (trimBits)
open PEJ3WeightEncode (encode)
open PEJ3PhysicalTableBuild (trimBits_eq_encode)

def forwardCopy : (cells past : List Cell) → Cursor → Option (Cursor × Cursor × Nat)
  | .stop :: rest, past, dst =>
    some (⟨past,.stop::rest⟩,⟨dst.left,.stop::dst.right.tail⟩,2)
  | .bit b :: rest, past, dst =>
    (forwardCopy rest (.bit b::past) (writeRight (.bit b) dst)).map fun (s,d,t) =>
      (s,d,t+4)
  | _,_,_ => none

private theorem forwardCopy_framed (bits : List Bool) (past tail : List Cell) (dst : Cursor) :
    forwardCopy (bits.map Cell.bit ++ .stop::tail) past dst =
      some (⟨(bits.map Cell.bit).reverse ++ past,.stop::tail⟩,
        ⟨(bits.map Cell.bit).reverse ++ dst.left,.stop :: dst.right.drop (bits.length+1)⟩,
        4*bits.length+2) := by
  induction bits generalizing past dst with
  | nil => simp [forwardCopy]
  | cons b bits ih =>
    simp only [List.map_cons,List.cons_append,forwardCopy,ih]
    simp [writeRight,List.reverse_cons,List.append_assoc,List.drop_tail,Nat.mul_add]

def cloneFrame (src dst : Cursor) : Option (Cursor × Cursor × Nat) := do
  let (s,d,front) ← forwardCopy src.right src.left dst
  let (ss,_,backS) ← Loop.sweep false s s
  let (dd,_,backD) ← Loop.sweep false d d
  return (ss,dd,front + ops backS + ops backD)

theorem cloneFrame_framed (xs : List Bool) (sp st dp dt : List Cell) :
    cloneFrame (Prepare.ready sp xs st) (stack dp dt) =
      some (Prepare.ready sp xs st,Prepare.ready dp xs (dt.drop (xs.length+1)),8*xs.length+4) := by
  have hf := forwardCopy_framed xs (.origin::sp) st (stack dp dt)
  have hs := Loop.sweep_framed false xs.reverse sp (.stop::st)
    (⟨(xs.map Cell.bit).reverse ++ .origin::sp,.stop::st⟩ : Cursor)
  have hd := Loop.sweep_framed false xs.reverse dp (.stop::dt.drop (xs.length+1))
    (⟨(xs.map Cell.bit).reverse ++ .origin::dp,.stop::dt.drop (xs.length+1)⟩ : Cursor)
  simp only [List.map_reverse,List.reverse_reverse,List.length_reverse,Bool.false_eq_true,↓reduceIte] at hs hd
  unfold cloneFrame Prepare.ready
  rw [hf]
  dsimp only [bind,Option.bind,stack]
  rw [hs]
  dsimp only
  rw [hd]
  simp [ops]
  omega

/-- Two single-cell writes put the sign and the origin immediately before
the now-materialized magnitude. The target head moves left twice. -/
def tag (negative : Bool) (magnitude : Cursor) : Cursor :=
  ⟨magnitude.left.tail.tail,.origin::.sign negative::magnitude.right⟩

def quotientWord (negative : Bool) (a b : Cursor) (spares : Workspace) (out : Cursor) :
    Option (Cursor × Cursor × Nat) := do
  let d ← divide a spares.copy
    ⟨.copy,b,spares.denominator,spares.wide,spares.trial,spares.remainder⟩ spares.quotient
  let (ready,put) ← NextDenominator.drive
    (⟨.copy false,d.division.quotient,out,fun i : Fin 0 => i.elim0⟩ : NextDenominator.State 0)
  let .done nz := ready.phase | none
  let (trimmed,trim) ← PEJ3FixedTape.Trim.runAtOrigin (tag (negative && nz) ready.dst)
  return (trimmed,d.prepared.source,ops d.traffic+4*put+4+ops trim)

def divBudget (n w : Nat) :=
  (n+1+(2*w+2)+(n*(7*w+16)+1))+(n+(4*w+6)+n*(3*w+3))+(2*n+(9*w+14)+n*(10*w+10))

def quotientBudget (n w : Nat) :=
  divBudget n w + 4*(2*n+2) + 4 + ((2*n+7)+1+(2*n+6))

def signedQuotient (neg : Bool) (n d : Nat) : Bool × List Bool :=
  (neg && decide (0 < n/d), encode (n/d))

theorem quotientWord_framed (negative : Bool) (a b : List Bool) (hb : 0 < value b)
    (ap atail bp bt op ot : List Cell) (f : Frames) :
    ∃ tail, quotientWord negative (Prepare.ready ap a atail) (Prepare.ready bp b bt)
      (framed [] [] f) (stack op ot) =
      some (⟨op.tail,.origin :: encodeWord (signedQuotient negative (value a) (value b)) ++ tail⟩,
        Prepare.ready bp b bt,quotientBudget a.length b.length) := by
  obtain ⟨d,q,r,hDivide,_,hs,hq,_,hql,_,hv,_,_,_,hc⟩ :=
    divide_framed a b hb (.origin::ap) atail f.cp f.ct bp bt f.dp f.dt f.wp f.wt f.tp f.tt
      f.rp f.rt f.qp f.qt
  have hPut := NextDenominator.drive_framed q f.qp (f.qt.drop a.length) op ot
    (fun i : Fin 0 => i.elim0)
  rw [hql,hv] at hPut
  unfold quotientWord framed Prepare.ready stack stopped
  dsimp only
  dsimp only [Prepare.ready] at hDivide
  rw [hDivide]
  dsimp only [bind,Option.bind]
  rw [hq,hPut]
  dsimp only [bind,Option.bind,tag,Prepare.ready]
  let sign := negative && decide (0 < value a / value b)
  have ht := PEJ3FixedTape.Trim.runAtOrigin_framed sign q op.tail (ot.drop (a.length+1))
  simp only [PEJ3ScoreTape.encodeWord,List.cons_append,List.append_assoc,List.nil_append,List.tail_cons,sign] at ht ⊢
  rw [ht]
  dsimp only [bind,Option.bind,pure,Pure.pure]
  rw [hs,hc]
  simp only [signedQuotient,trimBits_eq_encode,hv,hql]
  exact ⟨_,rfl⟩

end CoconutDecember.PEJ11PhysicalReduction

namespace CoconutDecember.PEJ11PhysicalReduction

open PEJ3ScoreTape (Cell Cursor encodeWord)
open PEJ3BitSubtract (value)
open PEJ3PhysicalDivider
open PEJ3WeightEncode (encode)

structure NormalResult where
  numerator : Cursor
  denominator : Cursor
  cost : Nat
  deriving DecidableEq, Repr

/-- The three banks are a fixed number of physical tapes. Two initialized
words are copied and restored before Euclid mutates its eight live cursors.
The same materialized gcd cursor is handed from the first division to the
second. The two signed magnitude outputs are canonical when they halt. -/
def normalize (negative : Bool) (a b : Cursor) (gcdBank numeratorBank denominatorBank : Workspace)
    (nOut dOut : Cursor) : Option NormalResult := do
  let (keepA,workA,saveA) ← cloneFrame a gcdBank.a
  let (keepB,workB,saveB) ← cloneFrame b gcdBank.b
  let (gcdEnd,gcdWork) ← euclid {gcdBank with a := workA, b := workB}
  let (n,gcdCursor,divideA) ← quotientWord negative keepA gcdEnd.a numeratorBank nOut
  let (d,_,divideB) ← quotientWord false keepB gcdCursor denominatorBank dOut
  return ⟨n,d,saveA + saveB + gcdWork + divideA + divideB⟩

def encodedRat (neg : Bool) (n d : Nat) : ℚ :=
  mkRat (if neg then -(n : ℤ) else (n : ℤ)) d

private theorem reduced_pair (negative : Bool) (n d : Nat) (hd : 0 < d) :
    let r := encodedRat negative n d
    let g := Nat.gcd n d
    signedQuotient negative n g = (decide (r.num < 0),encode r.num.natAbs) ∧
      signedQuotient false d g = (false,encode r.den) := by
  dsimp only
  let g := Nat.gcd n d
  have hdiv : (↑g : ℤ) ∣ (n : ℤ) := by exact_mod_cast Nat.gcd_dvd_left n d
  cases negative with
  | false =>
    have hn : (encodedRat false n d).num = ((n/g : Nat) : ℤ) := by
      simp only [encodedRat,Bool.false_eq_true,↓reduceIte,Rat.num_mkRat,hd.ne',
        Int.natAbs_natCast,Nat.gcd_comm d n,Int.natCast_ediv,g]
    have hden : (encodedRat false n d).den = d/g := by
      simp [encodedRat,Rat.den_mkRat,hd.ne',Nat.gcd_comm d n,g]
    rw [hn,hden]
    have hp (x : Nat) : ((false,encode x) : Bool × List Bool) = (decide ((x : ℤ)<0),encode (x : ℤ).natAbs) := by simp
    exact ⟨hp _,rfl⟩
  | true =>
    have hn : (encodedRat true n d).num = -((n/g : Nat) : ℤ) := by
      simp only [encodedRat,↓reduceIte,Rat.num_mkRat,hd.ne',Int.natAbs_neg,Int.natAbs_natCast,
        Nat.gcd_comm d n]
      rw [Int.neg_ediv_of_dvd hdiv, Int.natCast_ediv]
    have hden : (encodedRat true n d).den = d/g := by
      simp [encodedRat,Rat.den_mkRat,hd.ne',Nat.gcd_comm d n,g]
    rw [hn,hden]
    have hp (x : Nat) : ((decide (0<x),encode x) : Bool × List Bool) = (decide (-(x : ℤ)<0),encode (-(x : ℤ)).natAbs) := by simp
    exact ⟨hp _,rfl⟩

def normalizeBudget (m : Nat) :=
  2*(8*m+4) + (2*m)*roundBudget m m + 2*quotientBudget m m

private theorem quotient_mono {n w m : Nat} (hn : n ≤ m) (hw : w ≤ m) :
    quotientBudget n w ≤ quotientBudget m m := by unfold quotientBudget divBudget; gcongr

theorem normalize_framed (negative : Bool) (a b : List Bool) (hb : 0 < value b)
    (ap atail bp bt np nt dp dt : List Cell) (gf nf df : Frames) :
    let m := max a.length b.length
    let r := encodedRat negative (value a) (value b)
    ∃ nTail dTail cost,
      normalize negative (Prepare.ready ap a atail) (Prepare.ready bp b bt)
        (framed [] [] gf) (framed [] [] nf) (framed [] [] df) (stack np nt) (stack dp dt) =
        some ⟨⟨np.tail,.origin :: encodeWord (decide (r.num < 0),encode r.num.natAbs) ++ nTail⟩,
          ⟨dp.tail,.origin :: encodeWord (false,encode r.den) ++ dTail⟩,cost⟩ ∧
      cost ≤ normalizeBudget m := by
  let m := max a.length b.length
  have ha : a.length ≤ m := Nat.le_max_left ..
  have hb' : b.length ≤ m := Nat.le_max_right ..
  let gframe : Frames := {gf with
    atail := (Cell.stop::gf.atail).drop (a.length+1)
    bt := (Cell.stop::gf.bt).drop (b.length+1)}
  obtain ⟨g,z,endF,ticks,hr,hg,_,hlen,_,hcost⟩ := euclid_framed a b gframe hb
  have hgp : 0 < value g := hg ▸ Nat.gcd_pos_of_pos_right _ hb
  obtain ⟨nTail,hn⟩ := quotientWord_framed negative a g hgp ap atail endF.ap endF.atail np nt nf
  obtain ⟨dTail,hd⟩ := quotientWord_framed false b g hgp bp bt endF.ap endF.atail dp dt df
  obtain ⟨hpair1,hpair2⟩ := reduced_pair negative (value a) (value b) hb
  rw [hg,hpair1] at hn
  rw [hg,hpair2] at hd
  refine ⟨nTail,dTail,(8*a.length+4)+(8*b.length+4)+ticks+quotientBudget a.length g.length+quotientBudget b.length g.length,?_,?_⟩
  · unfold normalize
    have h1 := cloneFrame_framed a ap atail gf.ap (.stop::gf.atail)
    have h2 := cloneFrame_framed b bp bt gf.bp (.stop::gf.bt)
    change cloneFrame _ (framed [] [] gf).a = _ at h1
    change cloneFrame _ (framed [] [] gf).b = _ at h2
    rw [h1]
    dsimp only [bind,Option.bind]
    rw [h2]
    dsimp only [bind,Option.bind]
    change (euclid (framed a b gframe)).bind _ = _
    rw [hr]
    dsimp only [bind,Option.bind,framed] at *
    rw [hn]
    dsimp only [bind,Option.bind]
    rw [hd]
    rfl
  · have hwork : ticks ≤ (2*m)*roundBudget m m := le_trans hcost (by gcongr)
    have hqn := quotient_mono ha hlen
    have hqd := quotient_mono hb' hlen
    change _ ≤ normalizeBudget m
    unfold normalizeBudget
    omega

theorem normalizeBudget_eq (m : Nat) :
    normalizeBudget m = 40*m^3+160*m^2+206*m+108 := by
  unfold normalizeBudget quotientBudget divBudget roundBudget
  ring

private def sampleNormal (sign : Bool) (a b : List Bool) : Option (List Cell × List Cell × Nat) := do
  let bank := framed [] [] default
  let out ← normalize sign (Prepare.ready [] a []) (Prepare.ready [] b [])
    bank bank bank (stack [] []) (stack [] [])
  let visible (c : Cursor) := c.right.takeWhile (fun e => e != .stop)
  return (visible out.numerator,visible out.denominator,out.cost)

#guard (sampleNormal true [false,false,true,false,true,false,true] [false,true,true,true,true]).any
  fun (n,d,c) => n == [.origin,.sign true,.bit false,.bit true,.bit true,.bit true] &&
    d == [.origin,.sign false,.bit true,.bit false,.bit true] && c ≤ normalizeBudget 7
#guard (sampleNormal true [] [false,true,true,false]).any fun (n,d,c) =>
  n == [.origin,.sign false] && d == [.origin,.sign false,.bit true] && c ≤ normalizeBudget 4
#guard (sampleNormal false [false,false,true,true] [false,true,true]).any fun (n,d,c) =>
  n == [.origin,.sign false,.bit false,.bit true] && d == [.origin,.sign false,.bit true] &&
    c ≤ normalizeBudget 4

end CoconutDecember.PEJ11PhysicalReduction

namespace CoconutDecember.PEJ11PositionMachineTime.Output

open PEJ3ScoreTape (Cell Cursor)
open PEJ3BitSubtract (value)
open PEJ3PhysicalDivider.Prepare (ready)
open PEJ3CacheRoundCodes (encodeRational)
open PEJ11PhysicalReduction (Frames NormalResult normalize normalize_framed
  normalizeBudget encodedRat stack)
open PEJ5WindowMachineTime.MachineCost (Runs)

def fromNormalization {k : ℕ} (normalized : NormalResult) (out : Cursor)
    (side : Fin k → Cursor) : Option (State k) := do
  let n ← PEJ3ScratchStage.advanceOrigin normalized.numerator
  let d ← PEJ3ScratchStage.advanceOrigin normalized.denominator
  return ⟨.sign false,n,d,out,side⟩

/-- Consume exactly the two tape heads returned by physical Euclidean
normalization, then write the joined frame and stop at the numerator sign. -/
theorem normalize_output (negative : Bool) (a b : List Bool) (hb : 0 < value b)
    (ap atail bp bt np nt dp dt op ot : List Cell) (gf nf df : Frames)
    {k : ℕ} (side : Fin k → Cursor) :
    let r := encodedRat negative (value a) (value b)
    let cells := encodeRational (PEJ5FramedRowAndCache.fractionOf r)
    ∃ normalized start finish,
      normalize negative (ready ap a atail) (ready bp b bt)
        (PEJ11PhysicalReduction.framed [] [] gf)
        (PEJ11PhysicalReduction.framed [] [] nf) (PEJ11PhysicalReduction.framed [] [] df) (stack np nt) (stack dp dt) = some normalized ∧
      normalized.cost ≤ normalizeBudget (max a.length b.length) ∧
      fromNormalization normalized ⟨op,ot⟩ side = some start ∧
      Runs step start finish (2*(r.num.natAbs.size+r.den.size+4)) ∧
      finish.phase = .halt ∧ finish.numerator = start.numerator ∧
      finish.denominator = start.denominator ∧ finish.side = side ∧
      finish.output = ⟨op,cells ++ ot.drop cells.length⟩ := by
  let r := encodedRat negative (value a) (value b)
  obtain ⟨nc,dc,cost,hn,hc⟩ :=
    normalize_framed negative a b hb ap atail bp bt np nt dp dt gf nf df
  let word := PEJ5FramedRowAndCache.fractionOf r
  let n := framed word.numerator.1 word.numerator.2 (.origin::np.tail) nc
  let d := framed false word.denominator (.origin::dp.tail) dc
  let cells := encodeRational word
  let start : State k := ⟨.sign false,n,d,⟨op,ot⟩,side⟩
  let finish : State k := ⟨.halt,n,d,⟨op,cells ++ ot.drop cells.length⟩,side⟩
  refine ⟨_,start,finish,hn,hc,rfl,?_,rfl,rfl,rfl,rfl,rfl⟩
  exact fractionOf_runs r (.origin::np.tail) nc (.origin::dp.tail) dc op ot side

end CoconutDecember.PEJ11PositionMachineTime.Output

namespace CoconutDecember.PEJ11PositionMachineTime.Output

open PEJ3ScoreTape (Cell Cursor encodeWord)
open PEJ3TapeWrite (writeRight)
open PEJ3BitSubtract (value)
open PEJ3BitMultiply (mul mul_value)
open PEJ3PhysicalDivider.Prepare (ready)
open PEJ3PhysicalHorner
open PEJ3FixedStack.Physical (Represents)
open PEJ3FixedTape.Threshold (unsigned buffer placed afterWrite multiply multiply_framed)
open PEJ11PhysicalReduction (Frames NormalResult normalize normalizeBudget encodedRat stack)
open PEJ3CacheRoundCodes (encodeRational)
open PEJ5WindowMachineTime.MachineCost (Runs)

namespace Magnitude

inductive Phase | origin | sign | halt

structure Config where
  phase : Phase
  num : Cursor
  den : Cursor

private def keepOrigin (t : Cursor) : Option Cursor :=
  match t.right with
  | .origin :: _ => some (writeRight .origin t)
  | _ => none

private def replaceSign (t : Cursor) : Option Cursor :=
  match t.right with
  | .sign false :: _ => some (writeRight .origin t)
  | _ => none

/-- Enter both magnitude words, retaining an explicit divider origin
immediately to the left of each first low bit. -/
def step (c : Config) : Option Config := do
  match c.phase with
  | .origin => return ⟨.sign, ← keepOrigin c.num, ← keepOrigin c.den⟩
  | .sign => return ⟨.halt, ← replaceSign c.num, ← replaceSign c.den⟩
  | .halt => none

def enter (num den : Cursor) : Option (Cursor × Cursor) := do
  let s ← step ⟨.origin,num,den⟩
  let t ← step s
  return (t.num,t.den)

theorem runs (num den : List Bool) (np nt dp dt : List Cell) :
    Runs step ⟨.origin,unsigned num np nt,unsigned den dp dt⟩
      ⟨.halt,ready (.origin::np) num nt,ready (.origin::dp) den dt⟩ 2 := by
  unfold Runs
  rw [show (2 : ℕ) = (0+1)+1 by decide, Function.iterate_succ_apply, Function.iterate_succ_apply]
  simp [step,keepOrigin,replaceSign,unsigned,buffer,encodeWord,ready,writeRight,List.append_assoc,bind,Option.bind]

theorem enter_framed (num den : List Bool) (np nt dp dt : List Cell) :
    enter (unsigned num np nt) (unsigned den dp dt) =
      some (ready (.origin::np) num nt,ready (.origin::dp) den dt) := by
  simp [enter,step,keepOrigin,replaceSign,unsigned,buffer,encodeWord,ready,writeRight,List.append_assoc,bind,Option.bind]

end Magnitude

/-- Compose the actual final product with magnitude entry and reduction.
The numerator sign is chosen by the J.11 offset rule, and the reduction
computes the sign of zero from the actual quotient. -/
def offsetStage (fuel : List Unit) (row num den product : Cursor) (bank : Product.Banks)
    (gcd numWork denWork : PEJ11PhysicalReduction.Workspace) (nout dout : Cursor) :
    Option (NormalResult × ℕ) := do
  let (out,clock) ← multiply fuel row num product bank
  let (a,d) ← Magnitude.enter out.target den
  let reduced ← normalize true a d gcd numWork denWork nout dout
  return (reduced,clock+2+reduced.cost)

theorem offsetStage_framed (fuel : List Unit) (idx num den : List Bool) (hd : 0 < value den)
    (ip it ap atail bp bt pp pt np nt dp dt op ot : List Cell) (bank : Product.Banks)
    (hbank : ∀ i, Represents (bank.read i) [])
    (hfuel : Product.ticksBound idx.length num.length ≤ fuel.length)
    (gf nf df : Frames) {k : ℕ} (side : Fin k → Cursor) :
    let a := mul idx num
    let r := mkRat (-(↑(value idx * value num) : ℤ)) (value den)
    let cells := encodeRational (PEJ5FramedRowAndCache.fractionOf r)
    ∃ reduced cost start finish,
      offsetStage fuel (unsigned idx ip it) (unsigned num ap atail) (unsigned den bp bt)
        (buffer pp pt) bank (PEJ11PhysicalReduction.framed [] [] gf)
        (PEJ11PhysicalReduction.framed [] [] nf) (PEJ11PhysicalReduction.framed [] [] df)
        (stack np nt) (stack dp dt) = some (reduced,cost) ∧
      cost ≤ Product.ticksBound idx.length num.length + 2 + normalizeBudget (max a.length den.length) ∧
      fromNormalization reduced ⟨op,ot⟩ side = some start ∧
      Runs step start finish (2*(r.num.natAbs.size+r.den.size+4)) ∧
      finish.phase = .halt ∧ finish.side = side ∧ finish.output = ⟨op,cells++ot.drop cells.length⟩ := by
  let a := mul idx num
  obtain ⟨product,t,hm,_,_,_,hp,_,ht⟩ :=
    multiply_framed fuel idx num ip it ap atail pp pt bank hbank hfuel
  obtain ⟨reduced,start,finish,hn,hc,he,hr,hfinish,_,_,hside,hout⟩ :=
    normalize_output true a den hd (.origin::pp) (pt.drop (a.length+2)) (.origin::bp) bt
      np nt dp dt op ot gf nf df side
  have hv : encodedRat true (value a) (value den) =
      mkRat (-(↑(value idx * value num) : ℤ)) (value den) := by
    simp [encodedRat,a,mul_value]
  rw [hv] at hr hout
  refine ⟨reduced,t+2+reduced.cost,start,finish,?_,?_,he,hr,hfinish,hside,hout⟩
  swap
  · change t+2+reduced.cost ≤ Product.ticksBound idx.length num.length + 2 + normalizeBudget (max a.length den.length)
    omega
  unfold offsetStage
  rw [hm]
  change (do
    let (x,d) ← Magnitude.enter product.target (unsigned den bp bt)
    let red ← normalize true x d _ _ _ (stack np nt) (stack dp dt)
    some (red,t+2+red.cost)) = _
  rw [hp]
  change (do
    let (x,d) ← Magnitude.enter (unsigned a pp (pt.drop (a.length+2))) (unsigned den bp bt)
    let red ← normalize true x d _ _ _ (stack np nt) (stack dp dt)
    some (red,t+2+red.cost)) = _
  rw [Magnitude.enter_framed]
  change (do
    let red ← normalize true (ready (.origin::pp) a (pt.drop (a.length+2))) (ready (.origin::bp) den bt)
      _ _ _ (stack np nt) (stack dp dt)
    some (red,t+2+red.cost)) = _
  rw [hn]
  rfl

end CoconutDecember.PEJ11PositionMachineTime.Output

namespace CoconutDecember.PEJ11PositionMachineTime.Output

open J5 PEJ11PositionMachine.Series
open PEJ11PositionMachine.Series.PhysicalAdvance (Words TapeState Represents)
open PEJ11PositionMachine.Series.RunningGate (Extra constants)
open PEJ3ScoreTape (Cell Cursor)
open PEJ3BitSubtract (value)
open PEJ3BitMultiply (mul)
open PEJ3WeightEncode (encode_value)
open PEJ3PhysicalHorner
open PEJ3FixedTape.Threshold (unsigned buffer)
open PEJ11PhysicalReduction (Frames normalizeBudget stack)
open PEJ3CacheRoundCodes (encodeRational)
open PEJ5FramedOnlineEvaluator (Position PositionResult)
open PEJ5WindowMachineTime.MachineCost (Runs)

/-- Reuse the actual accumulator tapes of the first physical gate hit
as the inputs of the offset multiplication and signed normalization.
The proof identifies the gate's return order with the manuscript order. -/
theorem firstHit_output (B C : ℚ) (hB : 1 < B) (a k0 len i : ℕ)
    (idx tol : List Bool) (hi : value idx = i)
    (htol : value tol = 2^(peLogBits (rowPrecision a k0 len (i+1)) (i+1) C))
    (ext : Extra Cursor) (marker : Cursor) (fuel : List Unit) (old : Words) (live : TapeState)
    (ip it pp pt np nt dp dt op ot : List Cell) (gf nf df : Frames)
    {k : ℕ} (side : Fin k → Cursor) :
    let b := peLogBits (rowPrecision a k0 len (i+1)) (i+1) C
    let z := PELogSeries.argument B
    let cap := PELogSeries.termCap B b
    let R := PELogSeries.terms B hB b
    let regs := expected z.num.toNat z.den R
    ext.ready (constants z.den z.num.toNat tol) →
    Represents live (Loop.stored z.num.toNat z.den 0 old) →
    Loop.budget z.num.toNat z.den tol cap 0 old ≤ fuel.length →
    Product.ticksBound idx.length regs.num.length ≤ fuel.length →
    ∃ receipt reduced cost start finish ref,
      Loop.run fuel ext marker (List.replicate cap ()) true live = some receipt ∧
      receipt.hit = true ∧ receipt.visits = R+1 ∧
      offsetStage fuel (unsigned idx ip it) (receipt.tapes.files .num) (receipt.tapes.files .den)
        (buffer pp pt) receipt.tapes.banks (PEJ11PhysicalReduction.framed [] [] gf)
        (PEJ11PhysicalReduction.framed [] [] nf) (PEJ11PhysicalReduction.framed [] [] df)
        (stack np nt) (stack dp dt) = some (reduced,cost) ∧
      cost ≤ Product.ticksBound idx.length regs.num.length + 2 +
        normalizeBudget (max (mul idx regs.num).length regs.den.length) ∧
      fromNormalization reduced ⟨op,ot⟩ side = some start ∧
      (Position.geometric B C).evaluate a k0 len i = some ref ∧
      Runs step start finish (2*(ref.offset.num.natAbs.size+ref.offset.den.size+4)) ∧
      finish.phase = .halt ∧ finish.side = side ∧
      let cells := encodeRational (PEJ5FramedRowAndCache.fractionOf ref.offset)
      finish.output = ⟨op,cells++ot.drop cells.length⟩ := by
  dsimp only
  intro he hs hf hm
  let b := peLogBits (rowPrecision a k0 len (i+1)) (i+1) C
  let z := PELogSeries.argument B
  let R := PELogSeries.terms B hB b
  let regs := expected z.num.toNat z.den R
  let p := PEJ11ProductSum.productSum z.num.toNat z.den R
  obtain ⟨r,fresh,hr,hhit,hreturned,hvisits⟩ :=
    Loop.manuscript_first B hB b tol htol ext marker fuel old live he hs hf
  have n := hreturned.1 .num
  have d := hreturned.1 .den
  change PhysicalGate.At (r.tapes.files .num) regs.num at n
  change PhysicalGate.At (r.tapes.files .den) regs.den at d
  obtain ⟨ap,ar,hn⟩ := n
  obtain ⟨bp,bt,hd⟩ := d
  have hnv : value regs.num = p.1 := by simp [regs,p,expected,encode_value]
  have hdv : value regs.den = p.2 := by simp [regs,p,expected,encode_value]
  have hp : 0 < p.2 := (PEJ11ProductSum.productSum_value _ _ _ z.den_pos).1
  obtain ⟨red,cost,start,finish,hresult,hcost,henter,hrun,hphase,hside,hout⟩ :=
    offsetStage_framed fuel idx regs.num regs.den (hdv ▸ hp)
      ip it ap ar bp bt pp pt np nt dp dt op ot r.tapes.banks hreturned.2 hm gf nf df side
  let offset := mkRat (-(↑(i*p.1) : ℤ)) p.2
  have hval : -(↑i * ((p.1 : ℚ) / (p.2 : ℚ))) = offset := by
    dsimp only [offset]
    rw [Rat.mkRat_eq_div]
    push_cast
    ring
  have hpos : (Position.geometric B C).evaluate a k0 len i = some ⟨offset,⟨R+1,R⟩⟩ := by
    simp only [Position.evaluate, PEJ11FirstStop.firstStop_eq_terms B hB, Option.map_some]
    change some (⟨-(↑(i+1-1) * ((p.1 : ℚ) / (p.2 : ℚ))),⟨R+1,R⟩⟩ : PositionResult) = _
    rw [Nat.add_sub_cancel,hval]
  rw [hi,hnv,hdv] at hrun hout
  refine ⟨r,red,cost,start,finish,_,hr,hhit,hvisits,?_,hcost,henter,hpos,hrun,hphase,hside,hout⟩
  rw [hn,hd]
  exact hresult

end CoconutDecember.PEJ11PositionMachineTime.Output

namespace CoconutDecember.PEJ11PositionMachineTime

open PEJ3ScoreTape (Cell Cursor encodeWord)
open PEJ3FixedTape.Threshold (unsigned)
open PEJ3WeightEncode (encode)
open PEJ11PositionMachine.Series.RunningGate (Extra constants)

/-- Park the exact dyadic output of the precision controller at its
preceding origin. The two other gate operands are constants of B. -/
def gateInput {k : ℕ} (fixedLeft fixedRight : Cursor) (s : Precision.ToleranceState k) :
    Option (Extra Cursor) :=
  match s.phase, s.power.left with
  | .search (.emit .halt), .origin :: p => some ⟨fixedLeft,⟨p,.origin :: s.power.right⟩,fixedRight⟩
  | _, _ => none

theorem gateInput_ready {k : ℕ} (s : Precision.ToleranceState k) (u v b : ℕ)
    (p stale : List Cell) (fixedLeft fixedRight : Cursor)
    (hl : PEJ11PositionMachine.Series.PhysicalGate.At fixedLeft (encode (2*v^2)))
    (hr : PEJ11PositionMachine.Series.PhysicalGate.At fixedRight (encode (v^2-u^2)))
    (hphase : s.phase = .search (.emit .halt))
    (hp : s.power = ⟨.origin :: p,encodeWord (false,Precision.Dyadic.powerBits b) ++ stale.drop (b+3)⟩) :
    ∃ e, gateInput fixedLeft fixedRight s = some e ∧
      e.ready (constants v u (Precision.Dyadic.powerBits b)) ∧
      PEJ3BitSubtract.value (Precision.Dyadic.powerBits b) = 2^b := by
  refine ⟨⟨fixedLeft,unsigned (Precision.Dyadic.powerBits b) p (stale.drop (b+3)),fixedRight⟩,
    ?_,⟨hl,⟨p,_,rfl⟩,hr⟩,Precision.Dyadic.powerBits_value b⟩
  simp [gateInput,hphase,hp,unsigned,PEJ3FixedTape.Threshold.buffer]

end CoconutDecember.PEJ11PositionMachineTime

namespace CoconutDecember.PEJ11PositionMachine.Series.LoopBoundary

open PhysicalAdvance RunningGate PEJ3PhysicalHorner PEJ3FixedTape
open PEJ3ScoreTape (Cursor Cell)
open PEJ3WeightEncode (encode)
open PEJ3BitSubtract (value)

private def bits : List Cell → Option Bits
  | .bit b::more => (bits more).map (b::·)
  | .stop::_ => some []
  | _ => none

private def read (c : Cursor) : Option ℕ := do
  let .origin::.sign false::xs := c.right | none
  return value (← bits xs)

private def frame (b : Bits) := Threshold.unsigned b [] []

private def trial (u v d cap : ℕ) : Option (Bool × ℕ × ℕ × ℕ × ℕ × ℕ) := do
  let tol := encode d
  let scratch : Words := fun _ => []
  let data := Loop.stored u v 0 scratch
  let phys : TapeState := ⟨frame ∘ data,Product.Banks.ofTapes (fun _ => PEJ3FixedStack.Physical.ofStack [])⟩
  let c := constants v u tol
  let ext : Extra Cursor := ⟨frame c.twiceVSq,frame c.tolerance,frame c.gap⟩
  let fuel := List.replicate (Loop.budget u v tol cap 0 scratch) ()
  let out ← Loop.run fuel ext (Threshold.buffer [] []) (List.replicate cap ()) true phys
  return (out.hit,out.visits,← read (out.tapes.files .order),← read (out.tapes.files .num),
    ← read (out.tapes.files .den),out.comparisonTicks)

#guard trial 1 5 1 0 == some (true,1,0,0,1,28)
#guard trial 1 2 9 1 == some (true,2,1,2,2,54)
#guard trial 1 2 10 1 == some (false,2,1,2,2,54)
#guard trial 1 2 50 2 == some (true,3,2,26,24,97)

end CoconutDecember.PEJ11PositionMachine.Series.LoopBoundary

namespace CoconutDecember.PEJ11PositionMachineTime.Boundary

open PEJ3WeightEncode (encode)
open PEJ3BitSubtract (value)

private def observe (B C : ℚ) (i q : ℕ) : Option (ℚ × ℕ) :=
  (positionWords B C (encode i) (encode q)).map fun r =>
    (r.offset.getValue,value r.series.order)

#guard (observe (3/2) 1 0 0).any (fun r => r.1 == 0)
#guard (observe (3/2) 1 1 4).any (fun r => r.1 == -(152/375) && 1 < r.2)
#guard (observe (3/2) (1/32) 0 0) == some (0,0)

private def normalized := Reduction.normalize (encode 18) (encode 30)
#guard normalized.numerator.1 && value normalized.numerator.2 == 3 &&
  value normalized.denominator == 5

open PEJ3ScoreTape (Cell Cursor)
open PEJ3FixedStack.Call (run)
open Precision.Unary (tick frame emitted)

private def expand (q : List Bool) : Cursor × Precision.Unary.State :=
  let out : Cursor := ⟨[.origin],[.endRows]⟩
  (out, run tick ((value q + 1) * (2*q.length+4)) ⟨.start,frame q [] [.endRows],out⟩)

#guard
  let (out,s) := expand [false,true,false]
  s.phase == .halt && s.counter == frame [false,false,false] [] [.endRows] && s.output == emitted 2 out
#guard
  let (out,s) := expand []
  s.phase == .halt && s.counter == frame [] [] [.endRows] && s.output == out

end CoconutDecember.PEJ11PositionMachineTime.Boundary

namespace CoconutDecember.PEJ11PositionMachine.Series.Boundary

open PhysicalGate PEJ3PhysicalHorner PEJ3FixedTape
open PEJ3ScoreTape (Cursor)
open PEJ3WeightEncode (encode)
open PEJ3BitSubtract (value)

private def words (d r : ℕ) : GateWords :=
  let s := expected 1 2 r
  ⟨s.numPower,encode 8,encode d,s.odd,s.denPower,encode 3⟩

private def frame (b : Bits) := Threshold.unsigned b [] []
private def buffer := Threshold.buffer [] []

private def trial (d r : ℕ) : Option (Bool × ℕ × ℕ) := do
  let w := words d r
  let inputs : Inputs := ⟨frame w.numPower,frame w.twiceVSq,frame w.tolerance,
    frame w.odd,frame w.denPower,frame w.gap⟩
  let data : Work := ⟨buffer,buffer,buffer,buffer,
    Product.Banks.ofTapes (fun _ => PEJ3FixedStack.Physical.ofStack [])⟩
  let product ← products (List.replicate (clock w) ()) inputs data
  let c ← branchEntry product.left product.right buffer
  let k := ThresholdSearch.round w.left w.right
  let out := ThresholdSearch.run k c
  return (out.phase == .finish, product.ticks, k)

#guard (trial 9 0).map Prod.fst == some false
#guard (trial 9 1).map Prod.fst == some true
#guard (trial 10 1).map Prod.fst == some false
#guard ((scan (baseWords 1 2) (encode 9) 1 (initial (baseWords 1 2))).map
  (fun s => (value s.order,value s.num,value s.den))) == some (1,2,2)
#guard (scan (baseWords 1 2) (encode 10) 1 (initial (baseWords 1 2))).isNone
#guard ((scan (baseWords 1 5) (encode 1) 0 (initial (baseWords 1 5))).map
  (fun s => (value s.order,value s.num,value s.den))) == some (0,0,1)

end CoconutDecember.PEJ11PositionMachine.Series.Boundary

namespace CoconutDecember.PEJ11PositionMachine.Series.AdvanceBoundary

open PhysicalAdvance PEJ3PhysicalHorner PEJ3FixedTape
open PEJ3ScoreTape (Cursor Cell)
open PEJ3BitSubtract (value)

private def bits : List Cell → Option Bits
  | .bit b :: xs => (bits xs).map (b :: ·)
  | .stop :: _ => some []
  | _ => none

private def readAtOrigin (c : Cursor) : Option ℕ :=
  match c.right with
  | .origin :: .sign false :: xs => (bits xs).map value
  | _ => none

private def trial (u v r : ℕ) : Option (List ℕ) := do
  let s := expected u v r
  let w := inputs (baseWords u v) s (fun _ => [])
  let commands := plan s.initial
  let current : TapeState := ⟨fun j => Threshold.unsigned (w j) [] [],
    Product.Banks.ofTapes (fun _ => PEJ3FixedStack.Physical.ofStack [])⟩
  let next ← execute (List.replicate (allowance commands w) ()) commands current
  let out : List Slot := [.nextOrder,.nextOdd,.nextNumPower,.nextDenPower,.nextNum,
    if s.initial then .v else .nextDen,if s.initial then .u else .nextWeight]
  out.mapM (fun j => readAtOrigin (next.files j))

#guard trial 1 2 0 == some [1,3,1,8,2,2,1]
#guard trial 1 2 1 == some [2,5,1,32,26,24,3]

end CoconutDecember.PEJ11PositionMachine.Series.AdvanceBoundary

namespace CoconutDecember.PEJ11PositionMachineTime.Precision.Padding

open PEJ3ScoreTape (Cell Cursor encodeWord)
open PEJ3TapeWrite (writeRight)
open PEJ3FramedHeadBitTime.Precision (shift)

private def exercise (q : ℕ) (xs : List Bool) (old : List Cell) (ticks : ℕ) : Bool := Id.run do
  let src := Unary.frame xs [.origin,.bit true] [.endRows]
  let start := Unary.emitted q (writeRight (.sign false) ⟨[.origin],old⟩)
  let extra := Cursor.mk [.sign true] [.endRows]
  let s : State 1 := ⟨.enter,src,start,fun _ => extra⟩
  let some t := (fun a : Option (State 1) => a.bind step)^[ticks] (some s) | return false
  let w := encodeWord (false,shift q xs)
  return t.phase == .halt && t.source == src && t.side 0 == extra &&
    t.output == ⟨[.origin],w++old.drop w.length⟩ && (step t).isNone

#guard exercise 0 [] [] 4
#guard exercise 3 [] (List.replicate 7 .origin) 7
#guard exercise 0 [false,true] [.stop] 8
#guard exercise 3 [true,false,true] (List.replicate 10 .endRows) 13
#guard !exercise 3 [true,false,true] [] 12
end CoconutDecember.PEJ11PositionMachineTime.Precision.Padding

namespace CoconutDecember.PEJ11PositionMachineTime.Output

open PEJ3ScoreTape (Cell Cursor)
open PEJ3CacheRoundCodes (encodeRational)
open PEJ5FramedRowAndCache (fractionOf)

private def exercise (x : ℚ) (old : List Cell) (ticks : ℕ) : Bool := Id.run do
  let w := fractionOf x
  let n := framed w.numerator.1 w.numerator.2 [.origin] [.endRows]
  let d := framed false w.denominator [.bit false] [.endRows,.origin]
  let output := Cursor.mk [.origin,.endRows] old
  let extra := Cursor.mk [.sign true] [.stop]
  let s : State 1 := ⟨.sign false,n,d,output,fun _ => extra⟩
  let some t := (fun a : Option (State 1) => a.bind step)^[ticks] (some s) | return false
  let cells := encodeRational w
  return t.phase == .halt && t.numerator == n && t.denominator == d &&
    t.output == ⟨output.left,cells++old.drop cells.length⟩ && t.side 0 == extra &&
    (step t).isNone

#guard exercise 0 [] 10
#guard !exercise 0 [] 9
#guard exercise (-5/2) (List.replicate 9 .origin ++ [.sign true,.stop,.endRows]) 18
#guard exercise 1 [.origin,.sign true,.stop] 12

end CoconutDecember.PEJ11PositionMachineTime.Output

namespace CoconutDecember.PEJ11PositionMachineTime.FixedClock

open PEJ5WindowMachineTime.MachineCost (Runs)
open PEJ3FixedStack.Call (run)

theorem run_to_runs {C : Type} (tick : C → C) (n : ℕ) (s : C) :
    Runs (fun c => some (tick c)) s (run tick n s) n := by
  unfold Runs
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply,run]
    exact ih _

theorem join {C : Type} {next : C → Option C} {a b c : C} {m n : ℕ}
    (h : Runs next a b m) (g : Runs next b c n) : Runs next a c (m+n) := by
  unfold Runs at *
  rw [Nat.add_comm,Function.iterate_add_apply,h,g]

theorem one {C : Type} {next : C → Option C} {a b : C} (h : next a = some b) :
    Runs next a b 1 := h

/-- Transfer a trace by transferring each successful local transition. -/
theorem lift {A B : Type} {f : A → Option A} {g : B → Option B} (view : A → B)
    (sim : ∀ {a b}, f a = some b → g (view a) = some (view b))
    {a b : A} {n : ℕ} (h : Runs f a b n) : Runs g (view a) (view b) n := by
  induction n generalizing a with
  | zero =>
    change some a = some b at h
    cases h
    rfl
  | succ n ih =>
    unfold Runs at h ⊢
    rw [Function.iterate_succ_apply] at h ⊢
    cases e : f a with
    | none =>
      have dead := Function.iterate_fixed
        (f := fun s : Option A => s.bind f) (show none.bind f = none from rfl) n
      simp only [Option.bind_some,e,dead,reduceCtorEq] at h
    | some c =>
      rw [Option.bind_some,e] at h
      rw [Option.bind_some,sim e]
      exact ih h

end CoconutDecember.PEJ11PositionMachineTime.FixedClock

namespace CoconutDecember.PEJ11PositionMachineTime.FixedClock

open PEJ5WindowMachineTime.MachineCost (Runs)

private theorem tick_iterate_of_fixed {A : Type} (f : A → Option A)
    (a : A) (e : f a = some a) (n : ℕ) :
    (fun x : Option A => x.bind f)^[n] (some a) = some a :=
  Function.iterate_fixed (f := fun x : Option A => x.bind f) (show (some a).bind f = some a from e) n

/-- Compose a successful trace into a caller. If a proof clock includes
absorbing terminal transitions, omit those before the caller's handoff. -/
theorem liftUntil {A B : Type} {f : A → Option A} {g : B → Option B}
    (view : A → B) (terminal : A → Prop) [DecidablePred terminal]
    (absorb : ∀ a, terminal a → f a = some a)
    (sim : ∀ {a b}, ¬ terminal a → f a = some b → g (view a) = some (view b)) :
    ∀ {a b} {n}, Runs f a b n → ∃ m ≤ n, Runs g (view a) (view b) m := by
  intro a b n h
  induction n generalizing a with
  | zero =>
    change some a = some b at h
    cases h
    exact ⟨0,le_rfl,rfl⟩
  | succ n ih =>
    by_cases ht : terminal a
    · unfold Runs at h
      rw [tick_iterate_of_fixed f a (absorb a ht)] at h
      cases h
      exact ⟨0,Nat.zero_le _,rfl⟩
    · unfold Runs at h
      rw [Function.iterate_succ_apply,Option.bind_some] at h
      cases e : f a with
      | none =>
        have hdead := Function.iterate_fixed
          (f := fun x : Option A => x.bind f) (show none.bind f = none from rfl) n
        rw [e,hdead] at h
        contradiction
      | some a' =>
        rw [e] at h
        obtain ⟨m,hm,hr⟩ := ih (a:=a') h
        exact ⟨1+m,by omega,join (one (sim ht e)) hr⟩

end CoconutDecember.PEJ11PositionMachineTime.FixedClock

namespace CoconutDecember.PEJ11PositionMachine.Series.Micro

open PhysicalGate PhysicalAdvance PEJ3FixedTape PEJ3PhysicalHorner
open PEJ3ScoreTape (Cursor Cell encodeWord)
open PEJ3FixedStack
open PEJ5WindowMachineTime.MachineCost (Runs)

theorem prepend {α : Type} {f : α → Option α} {s t u : α} {n : ℕ}
    (hs : f s = some t) (ht : Runs f t u n) : Runs f s u (n+1) := by
  unfold Runs at *
  rw [Function.iterate_succ_apply]
  simpa only [Option.bind_some,hs] using ht

theorem one {α : Type} {f : α → Option α} {s t : α} (h : f s = some t) : Runs f s t 1 := h

theorem join {α : Type} {f : α → Option α} {s t u : α} {m n : ℕ}
    (hs : Runs f s t m) (ht : Runs f t u n) : Runs f s u (m+n) := by
  unfold Runs at *
  rw [Nat.add_comm, Function.iterate_add_apply,hs,ht]

/-- A halted inner controller is dispatched immediately. Its published
clock may contain idle ticks. The embedding follows each live tick and
reaches the identical inner configuration at or before that clock. -/
theorem liftUntil {I O : Type} (tick : I → I) (step : O → Option O) (embed : I → O)
    (stop : I → Bool) (frozen : ∀ c, stop c = true → tick c = c)
    (live : ∀ c, stop c = false → step (embed c) = some (embed (tick c)))
    (n : ℕ) (c : I) :
    ∃ k ≤ n, Runs step (embed c) (embed (Call.run tick n c)) k := by
  induction n generalizing c with
  | zero => exact ⟨0,le_rfl,rfl⟩
  | succ n ih =>
    cases h : stop c with
    | false =>
      obtain ⟨k,hk,hr⟩ := ih (tick c)
      exact ⟨k+1,by omega,prepend (live c h) hr⟩
    | true =>
      have unchanged : ∀ t, Call.run tick t c = c := by
        intro t
        induction t with
        | zero => rfl
        | succ t it => simpa only [Call.run,frozen c h] using it
      exact ⟨0,by omega,by rw [unchanged]; rfl⟩

inductive Seat where | left | right | output deriving DecidableEq, Repr
inductive Core where
  | enter (x y z : Cursor) (bank : Product.Banks)
  | signs (x y z : Cursor) (bank : Product.Banks)
  | add (c : Add.Config) (bank : Product.Banks)
  | back (which : Seat) (active other last : Cursor) (bank : Product.Banks)
  | mul (c : Product.Config)
  | trim (x y : Cursor) (c : Trim.Config) (bank : Product.Banks)
  | done (x y z : Cursor) (bank : Product.Banks)

def afterBack (which : Seat) (t x y : Cursor) (bank : Product.Banks) : Core :=
  match which with
  | .left => .back .right x y t bank
  | .right => .back .output x y t bank
  | .output => .trim x y ⟨.origin,t⟩ bank

def start (op : Op) (x y z : Cursor) (bank : Product.Banks) : Core :=
  match op with | .add => .enter x y z bank | .mul => .mul (Product.atOrigins x y z bank)

def step : Core → Option Core
  | .enter x y z bank => do
    let a ← PEJ3ScratchStage.advanceOrigin x
    let b ← PEJ3ScratchStage.advanceOrigin y
    let c ← PEJ3ScratchStage.advanceOrigin z
    return .signs a b c bank
  | .signs x y z bank =>
    match x.right,y.right with
    | .sign false::xs,.sign false::ys => some (.add ⟨.carry false,
        ⟨.sign false::x.left,xs⟩,⟨.sign false::y.left,ys⟩,PEJ3TapeWrite.writeRight (.sign false) z⟩ bank)
    | _,_ => none
  | .add c bank =>
    if c.label = .halt then some (.back .left c.leftInput c.rightInput c.output bank)
    else some (.add (Add.tick c).1 bank)
  | .back seat t x y bank =>
    match t.left with
    | [] => none
    | a::p =>
      let t' : Cursor := ⟨p,a::t.right⟩
      if a = .origin then some (afterBack seat t' x y bank) else some (.back seat t' x y bank)
  | .mul c =>
    match c.phase with
    | .halt => some (.trim c.acc c.score ⟨.origin,c.target⟩ c.banks)
    | _ => some (.mul (Product.tick c))
  | .trim x y c bank =>
    if c.label = .halt then some (.done x y c.tape bank)
    else some (.trim x y (Trim.tick c).1 bank)
  | .done .. => none

private theorem trim_iter (n : ℕ) (c : Trim.Config) :
    Call.run (fun c => (Trim.tick c).1) n c = (Trim.execute n c).1 := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih => exact ih _

private theorem add_iter (n : ℕ) (c : Add.Config) :
    Call.run (fun c => (Add.tick c).1) n c = (Add.execute n c).1 := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih => exact ih _

def trimEnd (bits : Bits) (p r : List Cell) : Cursor :=
  let kept := PEJ3WeightBitCost.trimBits bits
  let old := List.replicate (bits.length-kept.length) (Cell.bit false) ++ Cell.stop :: r
  Threshold.unsigned kept p old.tail

theorem trim_run (x y : Cursor) (bank : Product.Banks) (bits : Bits) (p r : List Cell) :
    ∃ n ≤ 2*bits.length+8, Runs step
      (.trim x y ⟨.origin,Threshold.unsigned bits p r⟩ bank)
      (.done x y (trimEnd bits p r) bank) n := by
  let c : Trim.Config := ⟨.origin,Threshold.unsigned bits p r⟩
  let emb := fun a => Core.trim x y a bank
  obtain ⟨k,hk,hr⟩ := liftUntil (fun a => (Trim.tick a).1) step emb (fun a => decide (a.label=.halt))
    (by intro a h; cases a with | mk l t => change decide (l = .halt) = true at h; obtain rfl := of_decide_eq_true h; cases t.right <;> rfl)
    (by intro a h; simp_all [step,emb])
    (2*bits.length+7) c
  have ht := congrArg Prod.fst (Trim.execute_framed false bits p r)
  change (Trim.execute (2*bits.length+7) c).1 = ⟨.halt,trimEnd bits p r⟩ at ht
  rw [trim_iter,ht] at hr
  exact ⟨k+1,by omega,join hr (one (by rfl))⟩

theorem rewind_run (seat : Seat) (seen p tail : List Cell) (x y : Cursor)
    (bank : Product.Banks) (h : Cell.origin ∉ seen) :
    Runs step (.back seat ⟨seen ++ .origin::p,tail⟩ x y bank)
      (afterBack seat ⟨p,.origin::(seen.reverse++tail)⟩ x y bank) (seen.length+1) := by
  induction seen generalizing tail with
  | nil => exact one rfl
  | cons a as ih =>
    have ha : a ≠ .origin := by intro hh; subst a; simp at h
    have hs : Cell.origin ∉ as := fun hh => h (List.mem_cons_of_mem _ hh)
    have hstep : step (.back seat ⟨(a::as)++ .origin::p,tail⟩ x y bank) =
        some (.back seat ⟨as++ .origin::p,a::tail⟩ x y bank) := by simp [step,ha]
    simpa [List.reverse_cons,List.append_assoc] using prepend hstep (ih (a::tail) hs)

theorem mul_run (a b : Bits) (xp xr yp yr zp zr : List Cell) (bank : Product.Banks)
    (hc : Clean bank) :
    let x := Threshold.unsigned a xp xr
    let y := Threshold.unsigned b yp yr
    let z := Threshold.buffer zp zr
    ∃ n out banks, n ≤ Product.ticksBound a.length b.length + 2*(a.length+2*b.length)+9 ∧
      Runs step (start .mul x y z bank) (.done x y out banks) n ∧ At out (times a b) ∧ Clean banks := by
  dsimp only
  obtain ⟨t,ht,hh,hx,hy,hz,hb⟩ := Product.product_framed_using (false,a) (false,b) xp xr yp yr zp zr bank hc
  let c := Product.atOrigins (Threshold.unsigned a xp xr) (Threshold.unsigned b yp yr) (Threshold.buffer zp zr) bank
  let d := Product.run t c
  change d.phase = .halt at hh
  obtain ⟨k,hk,hr⟩ := liftUntil Product.tick step Core.mul Product.Config.halted
    (by intro q h; cases e : q.phase <;> simp_all [Product.Config.halted,Product.tick])
    (by intro q h; cases e : q.phase <;> simp_all [Product.Config.halted,step]) t c
  change Runs step (start .mul _ _ _ bank) (.mul d) k at hr
  let bits := PEJ3BitMultiply.mul a b
  let rest := zr.drop (bits.length+2)
  change t ≤ Product.ticksBound a.length b.length at ht
  change d.acc = Threshold.unsigned a xp xr at hx
  change d.score = Threshold.unsigned b yp yr at hy
  change d.target = Threshold.unsigned bits zp rest at hz
  have hs : step (.mul d) = some (.trim (Threshold.unsigned a xp xr) (Threshold.unsigned b yp yr)
      ⟨.origin,Threshold.unsigned bits zp rest⟩ d.banks) := by simp [step,hh,hx,hy,hz]
  obtain ⟨m,hm,htr⟩ := trim_run (Threshold.unsigned a xp xr) (Threshold.unsigned b yp yr) d.banks bits zp rest
  have hlen : bits.length ≤ a.length+2*b.length := PEJ3BitMultiply.mul_length_le a b
  exact ⟨k+1+m,_,d.banks,by omega,join (join hr (one hs)) htr,⟨zp,_,rfl⟩,hb⟩

end CoconutDecember.PEJ11PositionMachine.Series.Micro

namespace CoconutDecember.PEJ11PositionMachine.Series.Micro

open PhysicalGate PhysicalAdvance PEJ3FixedTape PEJ3PhysicalHorner PEJ3FixedStack
open PEJ3ScoreTape (Cursor Cell encodeWord)
open PEJ5WindowMachineTime.MachineCost (Runs)

private theorem fromStop (seat : Seat) (bits : Bits) (p r : List Cell) (x y : Cursor)
    (bank : Product.Banks) :
    Runs step (.back seat (Add.atStop bits (.sign false::.origin::p) r) x y bank)
      (afterBack seat (Threshold.unsigned bits p r) x y bank) (bits.length+2) := by
  let seen := (.sign false :: bits.map Cell.bit).reverse
  have h : Cell.origin ∉ seen := by simp [seen]
  simpa [seen,Add.atStop,Threshold.unsigned,Threshold.buffer,encodeWord,List.reverse_cons,List.append_assoc,
    Nat.add_assoc] using rewind_run seat seen p (.stop::r) x y bank h

private theorem fromWritten (bits : Bits) (p tail : List Cell) (x y : Cursor) (bank : Product.Banks) :
    let cells := bits.map Cell.bit ++ [.stop]
    Runs step (.back .output ⟨cells.reverse ++ .sign false::.origin::p,tail⟩ x y bank)
      (.trim x y ⟨.origin,Threshold.unsigned bits p tail⟩ bank) (bits.length+3) := by
  let seen := (encodeWord (false,bits)).reverse
  have h : Cell.origin ∉ seen := by simpa [seen] using PEJ3ScoreTape.origin_not_mem_encodeWord (false,bits)
  simpa [seen,afterBack,Threshold.unsigned,Threshold.buffer,encodeWord,List.reverse_cons,List.append_assoc,
    Nat.add_assoc] using rewind_run .output seen p tail x y bank h

/-- Both sources and the output are at origins. The three resets advance one
cell to the left per tick, including the old sign and the output terminator. -/
theorem add_raw_run (a b : Bits) (xp xr yp yr zp zr : List Cell) (bank : Product.Banks) :
    let x := Threshold.unsigned a xp xr
    let y := Threshold.unsigned b yp yr
    let raw := PEJ3BitAdd.add a b
    let out := Threshold.unsigned raw zp (zr.drop (raw.length+2))
    ∃ n ≤ 4*max a.length b.length+14, Runs step
      (start .add x y (Threshold.buffer zp zr) bank) (.trim x y ⟨.origin,out⟩ bank) n := by
  dsimp only
  let x := Threshold.unsigned a xp xr
  let y := Threshold.unsigned b yp yr
  let raw := PEJ3BitAdd.add a b
  let cells := raw.map Cell.bit ++ [Cell.stop]
  let xPast := [Cell.sign false,Cell.origin]++xp
  let yPast := [Cell.sign false,Cell.origin]++yp
  let zPast := [Cell.sign false,Cell.origin]++zp
  let c : Add.Config := ⟨.carry false,Add.front a xPast xr,Add.front b yPast yr,⟨zPast,zr.tail⟩⟩
  have setup : Runs step (start .add x y (Threshold.buffer zp zr) bank) (.add c bank) 2 := by
    simp [Runs,Function.iterate_succ_apply,step,start,x,y,c,xPast,yPast,zPast,
      Threshold.unsigned,Threshold.buffer,PEJ3ScratchStage.advanceOrigin,encodeWord,Add.front,
      PEJ3TapeWrite.writeRight,List.append_assoc]
  let sink : Cursor := ⟨cells.reverse++zPast,zr.tail.drop cells.length⟩
  let d : Add.Config := ⟨.halt,Add.atStop a xPast xr,Add.atStop b yPast yr,sink⟩
  have hr := congrArg Prod.fst (Add.execute_framed a b false xPast xr yPast yr zPast zr.tail)
  change (Add.execute cells.length c).1 = d at hr
  have iter (n : ℕ) (q : Add.Config) :
      Call.run (fun s => (Add.tick s).1) n q = (Add.execute n q).1 := by
    induction n generalizing q with | zero => rfl | succ n ih => exact ih _
  obtain ⟨k,hk,hs⟩ := liftUntil (fun s => (Add.tick s).1) step (fun s => .add s bank)
    (fun s => decide (s.label=.halt))
    (by intro s h; cases s with | mk l x y z => change decide (l = .halt) = true at h; obtain rfl := of_decide_eq_true h; rfl)
    (by intro s h; simp_all [step]) cells.length c
  rw [iter,hr] at hs
  have dispatch : step (.add d bank) = some (.back .left (Add.atStop a xPast xr) (Add.atStop b yPast yr) sink bank) := rfl
  have l := fromStop .left a xp xr (Add.atStop b yPast yr) sink bank
  have r := fromStop .right b yp yr sink x bank
  have w := fromWritten raw zp (zr.tail.drop cells.length) x y bank
  have all := join (join (join (join (join setup hs) (one dispatch)) l) r) w
  have hlen : cells.length = raw.length+1 := by simp [cells]
  have hraw : raw.length ≤ max a.length b.length + 1 := PEJ3BitAdd.add_length_le a b
  have htail : zr.tail.drop cells.length = zr.drop (raw.length+2) := by
    rw [← List.drop_one,List.drop_drop,hlen]; congr 1; omega
  refine ⟨2+k+1+(a.length+2)+(b.length+2)+(raw.length+3),by omega,?_⟩
  simpa only [htail] using all

theorem add_run (a b : Bits) (xp xr yp yr zp zr : List Cell) (bank : Product.Banks) :
    let x := Threshold.unsigned a xp xr
    let y := Threshold.unsigned b yp yr
    ∃ n out, n ≤ 6*max a.length b.length+24 ∧
      Runs step (start .add x y (Threshold.buffer zp zr) bank) (.done x y out bank) n ∧
      At out (plus a b) := by
  dsimp only
  obtain ⟨k,hk,hr⟩ := add_raw_run a b xp xr yp yr zp zr bank
  obtain ⟨m,hm,htr⟩ := trim_run (Threshold.unsigned a xp xr) (Threshold.unsigned b yp yr) bank
    (PEJ3BitAdd.add a b) zp (zr.drop ((PEJ3BitAdd.add a b).length+2))
  have hlen := PEJ3BitAdd.add_length_le a b
  exact ⟨k+m,_,by omega,join hr htr,⟨zp,_,rfl⟩⟩

end CoconutDecember.PEJ11PositionMachine.Series.Micro

namespace CoconutDecember.PEJ11PositionMachine.Series.Micro

open PhysicalGate PhysicalAdvance PEJ3FixedTape PEJ3PhysicalHorner
open PEJ3ScoreTape (Cursor)
open PEJ5WindowMachineTime.MachineCost (Runs)

private theorem none_trace {α : Type} (f : α → Option α) (n : ℕ) :
    (fun z : Option α => z.bind f)^[n] none = none := by
  induction n with | zero => rfl | succ n ih => simpa only [Function.iterate_succ_apply,Option.bind_none] using ih

theorem liftTrace {I O : Type} (f : I → Option I) (g : O → Option O) (emb : I → O)
    (live : ∀ x y, f x = some y → g (emb x) = some (emb y))
    {x y : I} {n : ℕ} (hr : Runs f x y n) : Runs g (emb x) (emb y) n := by
  induction n generalizing x with
  | zero =>
    change some x = some y at hr
    cases hr
    rfl
  | succ n ih =>
    unfold Runs at hr
    rw [Function.iterate_succ_apply] at hr
    change (fun z : Option I => z.bind f)^[n] (f x) = _ at hr
    cases hs : f x with
    | none => rw [hs,none_trace] at hr; contradiction
    | some t => rw [hs] at hr; exact prepend (live _ _ hs) (ih hr)

abbrev PC (program : List Instr) := { todo : List Instr // todo <:+ program }

instance (p : List Instr) : Finite (PC p) := by
  let index : PC p → Fin (p.length+1) := fun pc => ⟨pc.val.length,Nat.lt_succ_of_le pc.property.length_le⟩
  apply Finite.of_injective index
  intro a b he
  have h : a.val.length = b.val.length := congrArg Fin.val he
  apply Subtype.ext
  rw [List.suffix_iff_eq_drop.mp a.property, h, ← List.suffix_iff_eq_drop.mp b.property]

def firstPC (p : List Instr) : PC p := ⟨p,⟨[],rfl⟩⟩
def endPC (p : List Instr) : PC p := ⟨[],⟨p,List.append_nil _⟩⟩

private theorem progressPC {i : Instr} {is p : List Instr} (h : i::is <:+ p) : is <:+ p :=
  (show is <:+ i::is from ⟨[i],rfl⟩).trans h

inductive Machine (program : List Instr) where
  | ready (pc : PC program) (tapes : TapeState)
  | active (next : PC program) (issued : Instr) (parked : Files) (engine : Core)

private def assign3 (f : Files) (i : Instr) (x y z : Cursor) :=
  Function.update (Function.update (Function.update f i.left x) i.right y) i.dest z

/-- Selecting three distinct tapes is static wiring. The inactive entries
are emptied, so there is no saved copy of the three moving tapes. -/
def park (f : Files) (i : Instr) : Files := assign3 f i ⟨[],[]⟩ ⟨[],[]⟩ ⟨[],[]⟩

def stepTable {p : List Instr} : Machine p → Option (Machine p)
  | .ready ⟨[],_⟩ _ => none
  | .ready ⟨i::is,h⟩ t => some (.active ⟨is,progressPC h⟩ i (park t.files i)
      (start i.op (t.files i.left) (t.files i.right) (t.files i.dest) t.banks))
  | .active pc i f (.done x y z banks) => some (.ready pc ⟨assign3 f i x y z,banks⟩)
  | .active pc i f c => (step c).map (.active pc i f)

def opClock (i : Instr) (w : Words) : ℕ :=
  let a := (w i.left).length
  let b := (w i.right).length
  match i.op with
  | .add => 6*max a b+26
  | .mul => Product.ticksBound a b+2*(a+2*b)+11

def tableClock : List Instr → Words → ℕ
  | [],_ => 0
  | i::is,w => opClock i w + tableClock is (wordStep i w)

theorem command_run (i : Instr) (p is : List Instr) (hs : i::is <:+ p) (w : Words) (t : TapeState)
    (hw : Represents t w) :
    ∃ k next, k ≤ opClock i w ∧ Runs stepTable (.ready ⟨i::is,hs⟩ t : Machine p)
      (.ready ⟨is,progressPC hs⟩ next) k ∧ Represents next (wordStep i w) := by
  let x := t.files i.left
  let y := t.files i.right
  let z := t.files i.dest
  let a := w i.left
  let b := w i.right
  obtain ⟨xp,xr,hx⟩ := hw.1 i.left
  obtain ⟨yp,yr,hy⟩ := hw.1 i.right
  obtain ⟨zp,zr,hz⟩ := hw.1 i.dest
  let old := PEJ3ScoreTape.encodeWord (false,w i.dest) ++ zr
  change x = Threshold.unsigned a xp xr at hx
  change y = Threshold.unsigned b yp yr at hy
  change z = Threshold.buffer zp old at hz
  have engine : ∃ k out banks, k+2 ≤ opClock i w ∧
      Runs step (start i.op x y z t.banks) (.done x y out banks) k ∧
      At out (i.op.word a b) ∧ Clean banks := by
    rw [hx,hy,hz]
    cases e : i.op with
    | add =>
      obtain ⟨k,out,hk,hr,ho⟩ := add_run a b xp xr yp yr zp old t.banks
      exact ⟨k,out,t.banks,by simpa [opClock,e,a,b] using Nat.add_le_add_right hk 2,hr,ho,hw.2⟩
    | mul =>
      obtain ⟨k,out,banks,hk,hr,ho,hb⟩ := mul_run a b xp xr yp yr zp old t.banks hw.2
      exact ⟨k,out,banks,by simpa [opClock,e,a,b] using Nat.add_le_add_right hk 2,hr,ho,hb⟩
  obtain ⟨k,out,banks,hk,hr,ho,hb⟩ := engine
  let pc : PC p := ⟨is,progressPC hs⟩
  let emb := Machine.active pc i (park t.files i)
  have lift := liftTrace step stepTable emb (by
    intro s j e
    cases s <;> simp_all [stepTable,emb,step]) hr
  let doneTape : TapeState := ⟨assign3 (park t.files i) i x y out,banks⟩
  have he : stepTable (.ready ⟨i::is,hs⟩ t : Machine p) = some (emb (start i.op x y z t.banks)) := rfl
  have hf : stepTable (emb (.done x y out banks)) = some (.ready pc doneTape) := rfl
  refine ⟨1+k+1,doneTape,by omega,join (join (one he) lift) (one hf),?_,hb⟩
  intro j
  by_cases hd : j = i.dest
  · subst j
    simpa [doneTape,assign3,wordStep,a,b] using ho
  · by_cases hy' : j = i.right
    · subst j
      simpa [doneTape,assign3,wordStep,Function.update_of_ne hd,y] using hw.1 i.right
    · by_cases hx' : j = i.left
      · subst j
        simpa [doneTape,assign3,wordStep,Function.update_of_ne hd,Function.update_of_ne hy',x] using hw.1 i.left
      · simpa [doneTape,assign3,park,wordStep,Function.update_of_ne hd,Function.update_of_ne hy',
          Function.update_of_ne hx'] using hw.1 j

theorem table_run (p is : List Instr) (hs : is <:+ p) (w : Words) (t : TapeState) (hw : Represents t w) :
    ∃ n out, n ≤ tableClock is w ∧ Runs stepTable (.ready ⟨is,hs⟩ t : Machine p)
      (.ready (endPC p) out) n ∧ Represents out (wordRun is w) := by
  induction is generalizing w t with
  | nil => exact ⟨0,t,le_rfl,rfl,hw⟩
  | cons i is ih =>
    obtain ⟨k,m,hk,hr,hm⟩ := command_run i p is hs w t hw
    obtain ⟨n,out,hn,hl,ho⟩ := ih (progressPC hs) _ m hm
    exact ⟨k+n,out,Nat.add_le_add hk hn,join hr hl,ho⟩

end CoconutDecember.PEJ11PositionMachine.Series.Micro

namespace CoconutDecember.PEJ11PositionMachine.Series.Micro

open PhysicalAdvance PEJ3FixedTape PEJ3PhysicalHorner
open PEJ3ScoreTape (Cursor)
open PEJ5WindowMachineTime.MachineCost (Runs)

def rawAddStep (s : Core) : Option Core :=
  match s with | .trim .. => none | _ => step s

private def passed : Core → Prop
  | .done .. => True
  | .trim _ _ q _ => q.label ≠ .origin
  | _ => False

private theorem trim_ne (q : Trim.Config) : (Trim.tick q).1.label ≠ .origin := by
  rcases q with ⟨lab,⟨p,r⟩⟩
  cases lab <;> cases p <;> cases r with
  | nil => exact of_decide_eq_true rfl
  | cons a r =>
    cases a <;> first | exact of_decide_eq_true rfl | rename_i b; cases b <;> exact of_decide_eq_true rfl

private theorem past_trim (x y : Cursor) (q : Trim.Config) (b : Product.Banks) (j : Core)
    (h : step (.trim x y q b) = some j) : passed j := by
  by_cases hl : q.label = .halt
  · simp [step,hl] at h
    subst j
    trivial
  · simp [step,hl] at h
    subst j
    exact trim_ne q

private theorem stays (x y : Core) (h : passed x) (he : step x = some y) : passed y := by
  cases x <;> first | exact False.elim h | exact past_trim _ _ _ _ y he | cases he

private theorem peel {α : Type} {f : α → Option α} {x y : α} {n : ℕ}
    (h : Runs f x y (n+1)) : ∃ t, f x = some t ∧ Runs f t y n := by
  unfold Runs at h
  rw [Function.iterate_succ_apply] at h
  change (fun z : Option α => z.bind f)^[n] (f x) = _ at h
  cases he : f x with
  | none =>
    rw [he] at h
    have never : (fun z : Option α => z.bind f)^[n] none = none := by
      clear h
      induction n with | zero => rfl | succ n ih => simpa only [Function.iterate_succ_apply,Option.bind_none] using ih
    rw [never] at h
    contradiction
  | some t => rw [he] at h; exact ⟨t,rfl,h⟩

private theorem closed {s t : Core} {n : ℕ} (h : passed s) (r : Runs step s t n) : passed t := by
  induction n generalizing s with
  | zero => change some s = some t at r; cases r; exact h
  | succ n ih => obtain ⟨q,hs,hr⟩ := peel r; exact ih (stays _ _ h hs) hr

theorem to_raw {s : Core} {x y z : Cursor} {b : Product.Banks} {n : ℕ}
    (r : Runs step s (.trim x y ⟨.origin,z⟩ b) n) :
    Runs rawAddStep s (.trim x y ⟨.origin,z⟩ b) n := by
  induction n generalizing s with
  | zero => exact r
  | succ n ih =>
    obtain ⟨j,hs,hr⟩ := peel r
    have live : rawAddStep s = some j := by
      cases s <;> first | exact hs | exact (closed (past_trim _ _ _ _ j hs) hr rfl).elim
    exact prepend live (ih hr)

theorem add_raw_halt (a b : Bits) (xp xr yp yr zp zr : List PEJ3ScoreTape.Cell) (bank : Product.Banks) :
    let x := Threshold.unsigned a xp xr
    let y := Threshold.unsigned b yp yr
    let raw := PEJ3BitAdd.add a b
    let out := Threshold.unsigned raw zp (zr.drop (raw.length+2))
    ∃ n ≤ 4*max a.length b.length+14, Runs rawAddStep
      (start .add x y (Threshold.buffer zp zr) bank) (.trim x y ⟨.origin,out⟩ bank) n := by
  obtain ⟨n,hn,h⟩ := add_raw_run a b xp xr yp yr zp zr bank
  exact ⟨n,hn,to_raw h⟩

end CoconutDecember.PEJ11PositionMachine.Series.Micro

namespace CoconutDecember.PEJ11PositionMachine.Series.Micro

open PhysicalGate PhysicalAdvance RunningGate PEJ3FixedTape
open PEJ3ScoreTape (Cursor Cell)
open PEJ3FramedHeadBitTime.Precision (fits fits_iff)
open PEJ5WindowMachineTime.MachineCost (Runs)

inductive Controller where
  | beginRound (seed : Bool) (ext : Extra Cursor) (t : TapeState)
  | gate (seed : Bool) (saved : Extra Cursor) (m : Machine gatePlan)
  | compareStart (seed : Bool) (ext : Extra Cursor) (t : TapeState)
  | compare (seed : Bool) (ext : Extra Cursor) (parked : TapeState) (q : ThresholdSearch.Config)
  | advance (seed : Bool) (ext : Extra Cursor) (m : Machine (bankPlan seed))
  | done (ext : Extra Cursor) (t : TapeState)

def placePair (t : TapeState) (x y : Cursor) : TapeState :=
  ⟨Function.update (Function.update t.files .leftTerm x) .rightTerm y,t.banks⟩

def dispatch (hit seed : Bool) (ext : Extra Cursor) (t : TapeState) : Controller :=
  if hit then .done ext t else .advance seed ext (.ready (firstPC _) t)

/-- The comparator receives its two origin-framed tapes from the gate.
All four multiplication result registers remain available after the decision. -/
def cycle : Controller → Option Controller
  | .beginRound seed e t => some (.gate seed (vacant t.files) (.ready (firstPC _) (load t e)))
  | .gate seed saved (.ready ⟨[],_⟩ t) => some (.compareStart seed (vacant t.files) (load t saved))
  | .gate seed saved m => (stepTable m).map (.gate seed saved)
  | .compareStart seed ext t => do
    let c ← branchEntry (t.files .leftTerm) (t.files .rightTerm) ⟨[],[]⟩
    return .compare seed ext (placePair t ⟨[],[]⟩ ⟨[],[]⟩) c
  | .compare seed ext parked q =>
    match Decision.choice q with
    | none => some (.compare seed ext parked (Decision.tick q))
    | some b => do
      let x ← home q.target
      let y ← home q.base
      return dispatch b seed ext (placePair parked x y)
  | .advance _ ext (.ready ⟨[],_⟩ t) => some (.beginRound false ext (swapFiles t))
  | .advance seed ext m => (stepTable m).map (.advance seed ext)
  | .done .. => none

private theorem insideGate (seed : Bool) (s : Extra Cursor) (x y : Machine gatePlan)
    (h : stepTable x = some y) : cycle (.gate seed s x) = some (.gate seed s y) := by
  cases x with
  | ready pc t =>
    obtain ⟨todo,hp⟩ := pc
    cases todo <;> simp_all [cycle,stepTable]
  | active pc i f c => simpa [cycle] using congrArg (Option.map (Controller.gate seed s)) h

private theorem insideBank (seed : Bool) (e : Extra Cursor) (x y : Machine (bankPlan seed))
    (h : stepTable x = some y) : cycle (.advance seed e x) = some (.advance seed e y) := by
  cases x with
  | ready pc t =>
    obtain ⟨todo,hp⟩ := pc
    cases todo <;> simp_all [cycle,stepTable]
  | active pc i f c => simpa [cycle] using congrArg (Option.map (Controller.advance seed e)) h

private theorem placed (e : Extra Cursor) (w : Extra Bits) (s : TapeState) (data : Words)
    (ext : e.ready w) (hs : Represents s data) : Represents (load s e) (w.place data) := by
  refine ⟨fun i => ?_,hs.2⟩
  cases i <;> first | exact ext.1 | exact ext.2.1 | exact ext.2.2 | exact hs.1 _

private theorem homePair (t : TapeState) :
    placePair (placePair t ⟨[],[]⟩ ⟨[],[]⟩) (t.files .leftTerm) (t.files .rightTerm) = t := by
  cases t with
  | mk f banks =>
    unfold placePair
    congr 1
    funext j
    cases j <;> rfl

private theorem compare_run (seed : Bool) (e : Extra Cursor) (t : TapeState) (a b : Bits)
    (hx : At (t.files .leftTerm) a) (hy : At (t.files .rightTerm) b) :
    ∃ n ≤ Decision.round a b + 2, Runs cycle (.compareStart seed e t)
      (dispatch (fits a b) seed e t) n := by
  obtain ⟨xp,xr,hx⟩ := hx
  obtain ⟨yp,yr,hy⟩ := hy
  let p := placePair t ⟨[],[]⟩ ⟨[],[]⟩
  let cfg : ThresholdSearch.Config := ⟨.one,.start,Decision.frame a (.origin::xp) xr,
      Decision.frame b (.origin::yp) yr,⟨[],[]⟩⟩
  let stop := fun q : ThresholdSearch.Config => (Decision.choice q).isSome
  have he : cycle (.compareStart seed e t) = some (.compare seed e p cfg) := by
    simp only [cycle,hx,hy]; rfl
  obtain ⟨k,hk,hr⟩ := liftUntil Decision.tick cycle (Controller.compare seed e p) stop
    (by intro c h; cases hp : c.phase <;> simp_all [stop,Decision.choice,Decision.tick])
    (by intro c h; cases hp : Decision.choice c <;> simp_all [stop,cycle])
    (Decision.round a b) cfg
  let d := {cfg with phase := if fits a b then .finish else .grow .one}
  have hd : Decision.run (Decision.round a b) cfg = d := Decision.round_framed .. 
  change Runs cycle _ (.compare seed e p (Decision.run (Decision.round a b) cfg)) k at hr
  rw [hd] at hr
  have hf : cycle (.compare seed e p d) = some (dispatch (fits a b) seed e t) := by
    have homeX : home d.target = some (t.files .leftTerm) := by rw [hx]; rfl
    have homeY : home d.base = some (t.files .rightTerm) := by rw [hy]; rfl
    have choice : Decision.choice d = some (fits a b) := by cases h : fits a b <;> simp [d,h,Decision.choice]
    simp [cycle,choice,homeX,homeY,p,homePair]
  exact ⟨1+k+1,by omega,join (join (one he) hr) (one hf)⟩

def gateClock (u v r : ℕ) (tol : Bits) (scratch : Words) : ℕ :=
  let w := Loop.stored u v r scratch
  let e := constants v u tol
  let g := gateWords e w
  tableClock gatePlan (e.place w) + Decision.round (g .leftTerm) (g .rightTerm) + 4

theorem gate_run (u v r : ℕ) (tol : Bits) (old : Words) (phys : TapeState)
    (seed : Bool) (ext : Extra Cursor) (he : ext.ready (constants v u tol))
    (hw : Represents phys (Loop.stored u v r old)) :
    ∃ n out ext', n ≤ gateClock u v r tol old ∧ Runs cycle (.beginRound seed ext phys)
      (dispatch (Loop.accept u v tol r) seed ext' out) n ∧ ext'.ready (constants v u tol) ∧
      Represents out (Loop.stored u v r (Loop.gateScratch u v r tol old)) := by
  let w := Loop.stored u v r old
  let e := constants v u tol
  let g := gateWords e w
  obtain ⟨k,t,hk,hr,ht⟩ := table_run gatePlan gatePlan ⟨[],rfl⟩ _ (load phys ext) (placed _ _ _ _ he hw)
  let saved := vacant phys.files
  let arr := load t saved
  have hl := liftTrace stepTable cycle (.gate seed saved) (insideGate seed saved) hr
  have startStep : cycle (.beginRound seed ext phys) = some (.gate seed saved (.ready (firstPC _) (load phys ext))) := rfl
  have afterStep : cycle (.gate seed saved (.ready (endPC _) t)) = some (.compareStart seed (vacant t.files) arr) := rfl
  have hx : At (arr.files .leftTerm) (g .leftTerm) := ht.1 _
  have hy : At (arr.files .rightTerm) (g .rightTerm) := ht.1 _
  obtain ⟨m,hm,hcmp⟩ := compare_run seed (vacant t.files) arr _ _ hx hy
  have actual : fits (g .leftTerm) (g .rightTerm) = Loop.accept u v tol r := by
    apply Bool.eq_iff_iff.mpr
    rw [fits_iff]
    simp [g,e,w,Loop.stored,Loop.accept,gateWords,gatePlan,wordRun,wordStep,Op.word,inputs,constants,
      Extra.place,expected,Function.update,times_eq,PEJ3WeightEncode.encode_value,
      PEJ11TailTest.accept,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm]
  rw [actual] at hcmp
  have ew : (vacant t.files).ready e := ⟨ht.1 .nextOrder,ht.1 .nextOdd,ht.1 .nextNumPower⟩
  have hv : saved.ready (vacant w) := ⟨hw.1 _,hw.1 _,hw.1 _⟩
  have hnew : (vacant w).place g = Loop.stored u v r (Loop.gateScratch u v r tol old) := by
    funext j; cases j <;> rfl
  have arrOk : Represents arr ((vacant w).place g) := placed _ _ _ _ hv ht
  rw [hnew] at arrOk
  refine ⟨1+k+1+m,arr,_,?_,join (join (join (one startStep) hl) (one afterStep)) hcmp,ew,arrOk⟩
  change k ≤ tableClock gatePlan (e.place w) at hk
  change _ ≤ tableClock gatePlan (e.place w) + Decision.round (g .leftTerm) (g .rightTerm) + 4
  omega

def bankClock (u v r : ℕ) (tol : Bits) (old : Words) :=
  tableClock (bankPlan (expected u v r).initial) (Loop.stored u v r (Loop.gateScratch u v r tol old))+1

theorem bank_run (u v r : ℕ) (tol : Bits) (old : Words) (ext : Extra Cursor) (phys : TapeState)
    (hs : Represents phys (Loop.stored u v r (Loop.gateScratch u v r tol old))) :
    ∃ n out, n ≤ bankClock u v r tol old ∧
      Runs cycle (dispatch false (expected u v r).initial ext phys) (.beginRound false ext out) n ∧
      Represents out (Loop.stored u v (r+1) (Loop.bankScratch u v r tol old)) := by
  let seed := (expected u v r).initial
  obtain ⟨k,t,hk,hr,ht⟩ := table_run (bankPlan seed) _ ⟨[],rfl⟩ _ phys hs
  have hl := liftTrace stepTable cycle (.advance seed ext) (insideBank seed ext) hr
  have hnext : cycle (.advance seed ext (.ready (endPC _) t)) = some (.beginRound false ext (swapFiles t)) := rfl
  exact ⟨k+1,swapFiles t,Nat.add_le_add_right hk 1,join hl (one hnext),
    congrArg (Represents (swapFiles t)) (bankPlan_word u v r (Loop.gateScratch u v r tol old)) ▸
      swapFiles_spec _ _ ht⟩

end CoconutDecember.PEJ11PositionMachine.Series.Micro

namespace CoconutDecember.PEJ11PositionMachine.Series.Micro

open PhysicalAdvance RunningGate
open PEJ3ScoreTape (Cursor)
open PEJ5WindowMachineTime.MachineCost (Runs)

/-- This clock is a bound on actual transitions of cycle. Neither the
number of rounds nor the per-stage budgets are inputs to cycle. -/
def microClock (u v : ℕ) (tol : Bits) : ℕ → ℕ → Words → ℕ
  | 0,r,old => gateClock u v r tol old
  | n+1,r,old => gateClock u v r tol old + bankClock u v r tol old +
      microClock u v tol n (r+1) (Loop.bankScratch u v r tol old)

theorem first_run (u v : ℕ) (tol : Bits) (n r : ℕ) (old : Words) (ext : Extra Cursor) (phys : TapeState)
    (he : ext.ready (constants v u tol)) (hs : Represents phys (Loop.stored u v r old))
    (hit : Loop.accept u v tol (r+n) = true)
    (miss : ∀ j, r ≤ j → j < r+n → Loop.accept u v tol j = false) :
    ∃ k out final extra, k ≤ microClock u v tol n r old ∧
      Runs cycle (.beginRound (expected u v r).initial ext phys) (.done extra out) k ∧
      Represents out (Loop.stored u v (r+n) final) ∧ extra.ready (constants v u tol) := by
  induction n generalizing r old phys ext with
  | zero =>
    obtain ⟨k,out,extra,hk,hr,hx,hw⟩ := gate_run u v r tol old phys (expected u v r).initial ext he hs
    simp only [Nat.add_zero] at hit ⊢
    rw [hit] at hr
    exact ⟨k,out,_,extra,hk,hr,hw,hx⟩
  | succ n ih =>
    obtain ⟨k,t,extra,hk,hr,hx,hw⟩ := gate_run u v r tol old phys (expected u v r).initial ext he hs
    rw [miss r le_rfl (by omega)] at hr
    obtain ⟨l,q,hl,ha,hs'⟩ := bank_run u v r tol old extra t hw
    have order : r+1+n=r+(n+1) := by omega
    obtain ⟨m,out,final,ending,hm,hn,hw',he'⟩ := ih (r+1) (Loop.bankScratch u v r tol old) extra q hx hs'
      (by rw [order]; exact hit) (by intro j hj h; exact miss j (by omega) (by omega))
    have seed : (expected u v (r+1)).initial = false := by simp [expected]
    rw [seed] at hn
    refine ⟨k+l+m,out,final,ending,Nat.add_le_add (Nat.add_le_add hk hl) hm,
      join (join hr ha) hn,?_,he'⟩
    rwa [order] at hw'

theorem manuscript_run (B : ℚ) (hB : 1<B) (b : ℕ) (tol : Bits)
    (htol : PEJ3BitSubtract.value tol = 2^b) (old : Words) (ext : Extra Cursor) (phys : TapeState) :
    let z := PELogSeries.argument B
    let u := z.num.toNat
    let v := z.den
    let R := PELogSeries.terms B hB b
    ext.ready (constants v u tol) → Represents phys (Loop.stored u v 0 old) →
    ∃ k out final extra, k ≤ microClock u v tol R 0 old ∧
      Runs cycle (.beginRound true ext phys) (.done extra out) k ∧ cycle (.done extra out) = none ∧
      Represents out (Loop.stored u v R final) ∧ extra.ready (constants v u tol) := by
  dsimp only
  intro he hs
  let z := PELogSeries.argument B
  let R := PELogSeries.terms B hB b
  have sp := PELogSeries.terms_spec B hB b
  have hit : Loop.accept z.num.toNat z.den tol R = true := by
    unfold Loop.accept
    rw [htol]
    exact (PEJ11FirstStop.cursorAccept_iff B hB b R).2 sp.1
  have miss (j : ℕ) (hj : j<R) : Loop.accept z.num.toNat z.den tol j = false := by
    unfold Loop.accept
    rw [htol]
    apply Bool.eq_false_iff.mpr
    exact fun h => (not_le_of_gt (sp.2 j hj)) ((PEJ11FirstStop.cursorAccept_iff B hB b j).1 h)
  obtain ⟨k,out,final,extra,hk,hr,hw,hx⟩ := first_run z.num.toNat z.den tol R 0 old ext phys he hs
    (by simpa using hit) (by intro j _ hj; exact miss j (by simpa using hj))
  have seed : (expected z.num.toNat z.den 0).initial = true := by simp [expected]
  rw [seed] at hr
  exact ⟨k,out,final,extra,hk,hr,rfl,by simpa using hw,hx⟩

end CoconutDecember.PEJ11PositionMachine.Series.Micro

namespace CoconutDecember.PEJ11PositionMachine.Series.Micro

open PhysicalAdvance RunningGate PEJ3PhysicalHorner
open PEJ3WeightEncode (encode encode_scans encode_scans_le)

def empty : Words := fun _ => []
def wordLimit (M : ℕ) := 32*(M+1)^2
def opLimit (A : ℕ) := 200*(A+1)^2

private theorem op_le (i : Instr) (w : Words) (A : ℕ) (hw : Fits w A) :
    opClock i w ≤ opLimit A := by
  let a := (w i.left).length
  let b := (w i.right).length
  have ha : a ≤ A := Nat.le_of_succ_le (hw i.left)
  have hb : b ≤ A := Nat.le_of_succ_le (hw i.right)
  cases h : i.op with
  | add =>
    change (match i.op with | .add => 6*max a b+26 | .mul => _) ≤ _
    rw [h]
    have hmax := max_le ha hb
    unfold opLimit
    nlinarith
  | mul =>
    have hprod := productClock_mono ha hb
    have hbound : Product.ticksBound A A+2*(A+2*A)+11 ≤ opLimit A := by
      unfold Product.ticksBound opLimit
      nlinarith
    change (match i.op with | .add => _ | .mul => Product.ticksBound a b+2*(a+2*b)+11) ≤ _
    rw [h]
    change Product.ticksBound a b+2*(a+2*b)+11 ≤ opLimit A
    omega

private theorem opLimit_mono {a b : ℕ} (h : a ≤ b) : opLimit a ≤ opLimit b := by
  unfold opLimit; gcongr

theorem table_le (is : List Instr) (w : Words) (W : ℕ) (hw : Fits w W) :
    tableClock is w ≤ is.length*opLimit (3^is.length*W) := by
  induction is generalizing w W with
  | nil => simp [tableClock]
  | cons i is ih =>
    have hA : W ≤ 3^(i::is).length*W := Nat.le_mul_of_pos_left _ (by positivity)
    have first := (op_le i w W hw).trans (opLimit_mono hA)
    have later := ih (wordStep i w) (3*W) (wordStep_fits i w W hw)
    rw [tableClock]
    simp only [List.length_cons,pow_succ,Nat.mul_assoc,Nat.succ_mul] at first later ⊢
    omega

private theorem register_le (v M : ℕ) (hv : v ≤ M) : registerBound v M+1 ≤ wordLimit M := by
  have ha := Nat.log2_le_self (v+1)
  have hb := Nat.log2_le_self (M+3)
  have hc := Nat.log2_le_self v
  have hd : PEJ11ProductSum.stepBits v M ≤ 3*M+9 := by unfold PEJ11ProductSum.stepBits; omega
  have hf := Nat.mul_le_mul_right M hd
  have hp := Nat.mul_le_mul_right (2*M+1) (show v.log2+1 ≤ M+1 by omega)
  unfold registerBound wordLimit
  rcases le_total ((v.log2+1)*(2*M+1)) (PEJ11ProductSum.stepBits v M*M+1) with h|h <;>
    simp [max_def] <;> split_ifs <;> nlinarith

private theorem encoded (n : ℕ) : (encode n).length ≤ n+1 := by
  rw [← encode_scans]; exact encode_scans_le Nat.lt_two_pow_self.le

private theorem freshFits (u v M r : ℕ) (hu : u ≤ v) (hv : v ≤ M) (hr : r ≤ M) :
    Fits (Loop.stored u v r empty) (wordLimit M) := by
  obtain ⟨h1,h2,h3,h4,h5,h6,h7⟩ := register_width u v M r hu hr
  have h8 := register_le v M hv
  have h9 := encoded u
  have h10 := encoded v
  have h11 := encoded (u^2)
  have h12 := encoded (v^2)
  have H : u^2 ≤ M^2 := Nat.pow_le_pow_left (hu.trans hv) 2
  have H' : v^2 ≤ M^2 := Nat.pow_le_pow_left hv 2
  intro j
  cases j <;> simp only [Loop.stored,inputs,baseWords,empty,List.length_cons,List.length_nil] <;>
    first | omega | (unfold wordLimit; nlinarith)

private theorem gateFits (u v M r : ℕ) (tol : Bits) (hu : u ≤ v) (hv : v ≤ M) (hr : r ≤ M)
    (ht : tol.length ≤ M+1) :
    Fits ((constants v u tol).place (Loop.stored u v r empty)) (wordLimit M) := by
  have hw := freshFits u v M r hu hv hr
  have hx := encoded (2*v^2)
  have hy := encoded (v^2-u^2)
  have hz := Nat.pow_le_pow_left hv 2
  have hd := Nat.sub_le (v^2) (u^2)
  intro j
  cases j <;> first | exact hw _ | (simp only [Extra.place,constants]; unfold wordLimit; nlinarith)

/-- An instruction only reads installed inputs or a preceding destination.
The old contents of scratch frames do not affect this clock. -/
theorem gateClock_fresh (u v r : ℕ) (tol : Bits) (old : Words) :
    gateClock u v r tol old = gateClock u v r tol empty := by rfl

private theorem bank_fresh_aux (first : Bool) (c : BaseWords) (s : Registers) (old : Words) :
    tableClock (bankPlan first) (inputs c s old) = tableClock (bankPlan first) (inputs c s empty) := by
  cases first <;> simp [bankPlan,plan,common,tableClock,opClock,wordStep,Function.update,inputs]

theorem bankClock_fresh (u v r : ℕ) (tol : Bits) (old : Words) :
    bankClock u v r tol old =
      tableClock (bankPlan (expected u v r).initial) (Loop.stored u v r empty)+1 := by
  exact congrArg (·+1) (bank_fresh_aux _ _ _ _)

def stageLimit (M : ℕ) := 4000 * (3^11*32+1)^2 * (M+1)^4

theorem round_le (u v M r : ℕ) (tol : Bits) (old : Words)
    (hu : u ≤ v) (hv : v ≤ M) (hr : r ≤ M) (htol : tol.length ≤ M+1) :
    gateClock u v r tol old + bankClock u v r tol old ≤ stageLimit M := by
  let W := wordLimit M
  let A := 3^11*W
  let e := constants v u tol
  let w := Loop.stored u v r empty
  have wg : Fits (e.place w) W := gateFits u v M r tol hu hv hr htol
  have wb : Fits w W := freshFits u v M r hu hv hr
  let p := bankPlan (expected u v r).initial
  have hp : p.length ≤ 11 := by dsimp [p]; cases (expected u v r).initial <;> decide
  have hg : gatePlan.length = 4 := rfl
  have zm {l : ℕ} (hl : l ≤ 11) : 3^l*W ≤ A :=
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 3) hl)
  have hg' := table_le gatePlan _ W wg
  have hb' := table_le p _ W wb
  have Tg : tableClock gatePlan (e.place w) ≤ 4*opLimit A := hg'.trans (Nat.mul_le_mul hg.le
    (opLimit_mono (zm (by omega))))
  have Tb : tableClock p w ≤ 11*opLimit A := hb'.trans (Nat.mul_le_mul hp (opLimit_mono (zm hp)))
  have width := wordRun_fits gatePlan (e.place w) W wg
  have choice (j : Slot) : (gateWords e w j).length ≤ A :=
    (Nat.le_of_succ_le (width j)).trans (zm (by omega))
  have cmp : Decision.round (gateWords e w .leftTerm) (gateWords e w .rightTerm) ≤ 3*A+4 := by
    unfold Decision.round; have h₁ := choice .leftTerm; have h₂ := choice .rightTerm; omega
  have hc : 3*A+4+5 ≤ 10*(A+1)^2 := by nlinarith
  have ho : 15*opLimit A + 10*(A+1)^2 ≤ 4000*(A+1)^2 := by unfold opLimit; omega
  have hA : A+1 ≤ (3^11*32+1)*(M+1)^2 := by dsimp [A,W,wordLimit]; nlinarith
  have hz := Nat.mul_le_mul_left 4000 (Nat.pow_le_pow_left hA 2)
  rw [gateClock_fresh,bankClock_fresh]
  change tableClock gatePlan (e.place w) + Decision.round (gateWords e w .leftTerm) (gateWords e w .rightTerm) + 4 +
    (tableClock p w+1) ≤ stageLimit M
  calc _ ≤ 4000*(A+1)^2 := by omega
       _ ≤ _ := by convert hz using 1; unfold stageLimit; ring

theorem microClock_sum_le (u v M n r : ℕ) (tol : Bits) (old : Words)
    (hu : u ≤ v) (hv : v ≤ M) (hr : r+n ≤ M) (ht : tol.length ≤ M+1) :
    microClock u v tol n r old ≤ (n+1)*stageLimit M := by
  induction n generalizing r old with
  | zero =>
    have h := round_le u v M r tol old hu hv hr ht
    simp [microClock]; omega
  | succ n ih =>
    have h := round_le u v M r tol old hu hv (by omega) ht
    have tail := ih (r+1) (Loop.bankScratch u v r tol old) (by omega)
    rw [microClock,Nat.succ_mul]; omega

theorem microClock_polynomial (u v M R : ℕ) (tol : Bits) (old : Words)
    (hu : u ≤ v) (hv : v ≤ M) (hr : R ≤ M) (ht : tol.length ≤ M+1) :
    microClock u v tol R 0 old ≤ (4000*(3^11*32+1)^2)*(M+1)^5 := by
  have h := microClock_sum_le u v M R 0 tol old hu hv (by simpa using hr) ht
  exact h.trans (calc (R+1)*stageLimit M ≤ (M+1)*stageLimit M := Nat.mul_le_mul_right _ (by omega)
                  _ = _ := by unfold stageLimit; ring)

end CoconutDecember.PEJ11PositionMachine.Series.Micro

namespace CoconutDecember.PEJ11PositionMachine.Series.Micro

open PEJ11PositionBudget PhysicalAdvance RunningGate PEJ3ScoreTape
open PEJ5WindowMachineTime.MachineCost (Runs)

def rowCoefficient (B C : ℚ) : ℕ := 4000*(3^11*32+1)^2*(linearCoefficient B C+1)^5

theorem row_clock (B C : ℚ) (hB : 1<B) (hC : 0<C) (i q : ℕ) (tol : Bits) (old : Words)
    (ht : tol.length ≤ J5.peLogBits q (i+1) C + 1) :
    let z := PELogSeries.argument B
    let b := J5.peLogBits q (i+1) C
    microClock z.num.toNat z.den tol (PELogSeries.terms B hB b) 0 old ≤
      rowCoefficient B C * inputUnits i q ^ 5 := by
  dsimp only
  obtain ⟨hb,hR,_,_,hv⟩ := row_linear B C hB hC i q
  have bound := microClock_polynomial _ _ (units B C i q) _ tol old
    (argument_num_lt_den B hB).le hv hR (ht.trans (Nat.add_le_add_right hb 1))
  have hsize : 1 ≤ inputUnits i q := by unfold inputUnits; omega
  have hlin : units B C i q + 1 ≤ (linearCoefficient B C+1) * inputUnits i q := by
    unfold units; rw [Nat.add_mul,Nat.one_mul]; omega
  apply bound.trans
  calc _ ≤ 4000*(3^11*32+1)^2 * ((linearCoefficient B C+1)*inputUnits i q)^5 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hlin _)
       _ = _ := by unfold rowCoefficient; ring

theorem row_run (B C : ℚ) (hB : 1<B) (hC : 0<C) (i q : ℕ) (tol : Bits) (old : Words)
    (ext : Extra Cursor) (phys : TapeState) :
    let z := PELogSeries.argument B
    let b := J5.peLogBits q (i+1) C
    let R := PELogSeries.terms B hB b
    PEJ3BitSubtract.value tol = 2^b → tol.length ≤ b+1 →
    ext.ready (constants z.den z.num.toNat tol) → Represents phys (Loop.stored z.num.toNat z.den 0 old) →
    ∃ k out final extra, k ≤ rowCoefficient B C * inputUnits i q^5 ∧
      Runs cycle (.beginRound true ext phys) (.done extra out) k ∧ cycle (.done extra out) = none ∧
      Represents out (Loop.stored z.num.toNat z.den R final) ∧ extra.ready (constants z.den z.num.toNat tol) := by
  dsimp only
  intro ht hlen he hs
  obtain ⟨k,out,final,e,hk,hr,hd,hw,hx⟩ := manuscript_run B hB _ tol ht old ext phys he hs
  exact ⟨k,out,final,e,hk.trans (row_clock B C hB hC i q tol old hlen),hr,hd,hw,hx⟩

end CoconutDecember.PEJ11PositionMachine.Series.Micro

namespace CoconutDecember.PEJ11PositionMachine.Series.Micro.Hardware

open PhysicalAdvance RunningGate PEJ3FixedTape PEJ3PhysicalHorner
open PEJ3ScoreTape (Cursor)

private theorem finiteList {α : Type} (xs : List α) (h : ∀ x, x ∈ xs) : Finite α :=
  Finite.of_surjective xs.get (fun x => List.get_of_mem (h x))

local instance : Finite Slot := finiteList
  [.order,.odd,.numPower,.denPower,.num,.den,.weight,.u,.v,.uSq,.vSq,.one,.two,
   .scale,.scaledWeight,.leftTerm,.rightTerm,.nextOrder,.nextOdd,.nextNumPower,.nextDenPower,
   .nextNum,.nextDen,.nextWeight] (by intro x; cases x <;> decide)

local instance : Finite Op := finiteList [.add,.mul] (by intro x; cases x <;> decide)
local instance : Finite Seat := finiteList [.left,.right,.output] (by intro x; cases x <;> decide)
local instance : Finite Instr := Finite.of_injective
  (fun i : Instr => (i.op,i.dest,i.left,i.right)) (by intro a b; cases a; cases b; simp)
local instance : Finite Add.Label := finiteList Add.labels Add.label_mem
local instance : Finite Trim.Label := finiteList Trim.labels (by intro x; cases x <;> decide)
local instance : Finite ThresholdSearch.Stride := finiteList [.one,.two] (by intro x; cases x <;> decide)
local instance : Finite ThresholdSearch.Phase := finiteList
  [.start,.compare true,.compare false,.rewindTarget true,.rewindTarget false,
   .rewindBase true,.rewindBase false,.grow .one,.grow .two,.writeSign .one,.writeSign .two,
   .writeZero .one,.writeZero .two,.mark,.finish,.halt,.reject]
  (by intro x; cases x <;> first | decide | rename_i b; cases b <;> decide)

abbrev CoreKey := (Fin 3) ⊕ Add.Label ⊕ Seat ⊕ Product.Phase ⊕ Trim.Label
abbrev TableKey (p : List Instr) := PC p ⊕ (PC p × Instr × CoreKey)
abbrev Label := Bool ⊕ (Bool × TableKey gatePlan) ⊕ Bool ⊕
  (Bool × ThresholdSearch.Stride × ThresholdSearch.Phase) ⊕
  (Σ seed : Bool, TableKey (bankPlan seed)) ⊕ Unit

theorem finite_control : Finite Label := inferInstance

structure Active where
  x : Cursor
  y : Cursor
  z : Cursor
  banks : Product.Banks

/-- A fixed set of physical tapes, independent of the geometric base,
precision, current round, or any observer budget. -/
structure Tapes where
  files : Files
  extra : Extra Cursor
  active : Active

private def idle (banks : Product.Banks) : Active := ⟨⟨[],[]⟩,⟨[],[]⟩,⟨[],[]⟩,banks⟩

private def splitCore : Core → CoreKey × Active
  | .enter x y z b => (.inl 0,⟨x,y,z,b⟩)
  | .signs x y z b => (.inl 1,⟨x,y,z,b⟩)
  | .done x y z b => (.inl 2,⟨x,y,z,b⟩)
  | .add c b => (.inr (.inl c.label),⟨c.leftInput,c.rightInput,c.output,b⟩)
  | .back seat x y z b => (.inr (.inr (.inl seat)),⟨x,y,z,b⟩)
  | .mul c => (.inr (.inr (.inr (.inl c.phase))),⟨c.acc,c.score,c.target,c.banks⟩)
  | .trim x y c b => (.inr (.inr (.inr (.inr c.label))),⟨x,y,c.tape,b⟩)

private def joinCore (k : CoreKey) (s : Active) : Core :=
  match k with
  | .inl i => if i = 0 then .enter s.x s.y s.z s.banks else if i = 1 then .signs s.x s.y s.z s.banks
      else .done s.x s.y s.z s.banks
  | .inr (.inl a) => .add ⟨a,s.x,s.y,s.z⟩ s.banks
  | .inr (.inr (.inl a)) => .back a s.x s.y s.z s.banks
  | .inr (.inr (.inr (.inl a))) => .mul ⟨a,s.x,s.y,s.z,s.banks⟩
  | .inr (.inr (.inr (.inr a))) => .trim s.x s.y ⟨a,s.z⟩ s.banks

private theorem core_inverse (c : Core) : joinCore (splitCore c).1 (splitCore c).2 = c := by cases c <;> rfl

private def splitTable {p : List Instr} : Machine p → TableKey p × Files × Active
  | .ready pc t => (.inl pc,t.files,idle t.banks)
  | .active pc i parked c => (.inr (pc,i,(splitCore c).1),parked,(splitCore c).2)

private def joinTable {p : List Instr} (k : TableKey p) (f : Files) (s : Active) : Machine p :=
  match k with
  | .inl pc => .ready pc ⟨f,s.banks⟩
  | .inr (pc,i,ck) => .active pc i f (joinCore ck s)

private theorem table_inverse {p : List Instr} (m : Machine p) :
    joinTable (splitTable m).1 (splitTable m).2.1 (splitTable m).2.2 = m := by
  cases m with
  | ready => rfl
  | active => simp only [splitTable,joinTable,core_inverse]

def encode : Controller → Label × Tapes
  | .beginRound b e t => (.inl b,⟨t.files,e,idle t.banks⟩)
  | .gate b e m => (.inr (.inl (b,(splitTable m).1)),⟨(splitTable m).2.1,e,(splitTable m).2.2⟩)
  | .compareStart b e t => (.inr (.inr (.inl b)),⟨t.files,e,idle t.banks⟩)
  | .compare b e t q => (.inr (.inr (.inr (.inl (b,q.stride,q.phase)))),
      ⟨t.files,e,⟨q.target,q.base,q.markers,t.banks⟩⟩)
  | .advance b e m => (.inr (.inr (.inr (.inr (.inl ⟨b,(splitTable m).1⟩)))),
      ⟨(splitTable m).2.1,e,(splitTable m).2.2⟩)
  | .done e t => (.inr (.inr (.inr (.inr (.inr ())))),⟨t.files,e,idle t.banks⟩)

def decode (k : Label) (s : Tapes) : Controller :=
  match k with
  | .inl b => .beginRound b s.extra ⟨s.files,s.active.banks⟩
  | .inr (.inl (b,a)) => .gate b s.extra (joinTable a s.files s.active)
  | .inr (.inr (.inl b)) => .compareStart b s.extra ⟨s.files,s.active.banks⟩
  | .inr (.inr (.inr (.inl (b,stride,phase)))) => .compare b s.extra ⟨s.files,s.active.banks⟩
      ⟨stride,phase,s.active.x,s.active.y,s.active.z⟩
  | .inr (.inr (.inr (.inr (.inl ⟨b,a⟩)))) => .advance b s.extra (joinTable a s.files s.active)
  | .inr (.inr (.inr (.inr (.inr ())))) => .done s.extra ⟨s.files,s.active.banks⟩

theorem decode_encode (s : Controller) : decode (encode s).1 (encode s).2 = s := by
  cases s <;> first | rfl | simp only [encode,decode,table_inverse]

def tick (s : Label × Tapes) : Option (Label × Tapes) := (cycle (decode s.1 s.2)).map encode

theorem runs {s t : Controller} {k : ℕ} (h : PEJ5WindowMachineTime.MachineCost.Runs cycle s t k) :
    PEJ5WindowMachineTime.MachineCost.Runs tick (encode s) (encode t) k :=
  liftTrace cycle tick encode (by intro a b hz; simp [tick,decode_encode,hz]) h

end CoconutDecember.PEJ11PositionMachine.Series.Micro.Hardware

namespace CoconutDecember.PEJ11PositionMachineTime.Precision.Cubic.FixedProducts

open PEJ3ScoreTape (Cursor Cell)
open PEJ3FixedTape.Threshold (unsigned placed buffer afterWrite)
open PEJ3PhysicalHorner
open PEJ3BitMultiply (mul)
open PEJ3FixedStack.Call (run run_add lift_until)
open PEJ5WindowMachineTime.MachineCost (Runs)

inductive Factor where
  | square | cube | coefficient
  deriving DecidableEq

instance : Finite Factor := by
  let code : Factor → Fin 3 | .square => 0 | .cube => 1 | .coefficient => 2
  exact Finite.of_injective code (by intro a b h; cases a <;> cases b <;> simp_all [code])

inductive Phase where
  | active (which : Factor) (sub : Product.Phase)
  | halt

instance : Finite Phase :=
  Finite.of_injective (fun p => match p with
    | .active f k => (Sum.inl (f,k) : (Factor × Product.Phase) ⊕ Unit)
    | .halt => .inr ()) (by intro a b h; cases a <;> cases b <;> simp_all)

structure Tapes where
  x : Cursor
  copy : Cursor
  coeff : Cursor
  square : Cursor
  cube : Cursor
  output : Cursor
  banks : Product.Banks

structure State (k : ℕ) where
  phase : Phase
  tapes : Tapes
  side : Fin k → Cursor

def asProduct (f : Factor) (p : Product.Phase) (t : Tapes) : Product.Config :=
  match f with
  | .square => ⟨p,t.x,t.copy,t.square,t.banks⟩
  | .cube => ⟨p,t.square,t.x,t.cube,t.banks⟩
  | .coefficient => ⟨p,t.coeff,t.cube,t.output,t.banks⟩

def patch (f : Factor) (t : Tapes) (p : Product.Config) : Tapes :=
  match f with
  | .square => {t with x := p.acc, copy := p.score, square := p.target, banks := p.banks}
  | .cube => {t with square := p.acc, x := p.score, cube := p.target, banks := p.banks}
  | .coefficient => {t with coeff := p.acc, cube := p.score, output := p.target, banks := p.banks}

private theorem read_patch (f : Factor) (t : Tapes) (p : Product.Config) :
    asProduct f p.phase (patch f t p) = p := by cases f <;> cases p <;> rfl

private theorem patch_patch (f : Factor) (t : Tapes) (p q : Product.Config) :
    patch f (patch f t p) q = patch f t q := by cases f <;> rfl

private theorem patch_read (f : Factor) (p : Product.Phase) (t : Tapes) :
    patch f t (asProduct f p t) = t := by cases f <;> cases t <;> rfl

def start (f : Factor) : Phase := .active f (.loadAcc .origin)

private def nextPhase : Factor → Phase
  | .square => start .cube
  | .cube => start .coefficient
  | .coefficient => .halt

/-- The active lane assignment is selected by three finite labels.
Each call advances the same physical multiplication controller. -/
def tick {k : ℕ} (s : State k) : State k :=
  match s.phase with
  | .active f .halt => {s with phase := nextPhase f}
  | .active f p =>
    let out := Product.tick (asProduct f p s.tapes)
    ⟨.active f out.phase,patch f s.tapes out,s.side⟩
  | .halt => s

def step {k : ℕ} (s : State k) : Option (State k) := some (tick s)

private def view {k : ℕ} (f : Factor) (t : Tapes) (side : Fin k → Cursor) (p : Product.Config) :
    State k := ⟨.active f p.phase,patch f t p,side⟩

private theorem call {k : ℕ} (f : Factor) (tapes : Tapes) (side : Fin k → Cursor)
    (n : ℕ) (done : Product.Config)
    (hr : Product.run n (asProduct f (.loadAcc .origin) tapes) = done)
    (hd : done.phase = .halt) :
    ∃ m ≤ n+1, Runs step ⟨start f,tapes,side⟩
        ⟨nextPhase f,patch f tapes done,side⟩ m := by
  classical
  let a := asProduct f (.loadAcc .origin) tapes
  have hc : view f tapes side a = ⟨start f,tapes,side⟩ := by
    simp only [a,view,start,patch_read]
    cases f <;> rfl
  have hf (p : Product.Config) (h : p.phase = .halt) : Product.tick p = p := by
    simp [Product.tick,h]
  have ht (p : Product.Config) (h : p.phase ≠ .halt) :
      tick (view f tapes side p) = view f tapes side (Product.tick p) := by
    have hs : tick (view f tapes side p) =
        view f tapes side (Product.tick (asProduct f p.phase (patch f tapes p))) := by
      cases hp : p.phase <;>
        first | exact (h hp).elim |
          simp only [view,hp,tick,patch_patch]
    rw [hs,read_patch]
  obtain ⟨m,hm,h⟩ := lift_until Product.tick tick (fun p => p.phase = .halt)
    (view f tapes side) hf ht n a
  change run tick m (view f tapes side a) = view f tapes side (Product.run n a) at h
  rw [hc,hr] at h
  have r := FixedClock.run_to_runs tick m (⟨start f,tapes,side⟩ : State k)
  rw [h] at r
  have hnext : step (view f tapes side done) = some ⟨nextPhase f,patch f tapes done,side⟩ := by
    simp only [step,view,hd,tick]
  exact ⟨m+1,by omega,FixedClock.join r (FixedClock.one hnext)⟩

/-- The square, cube and coefficient multiplication share one transition
function and one bank. Both unmodified source tapes and all side tapes
return unchanged. No observer fuel is present in this controller. -/
theorem three_runs {k : ℕ} (xs factor : List Bool) (xp xt dp dt cp ct sp st up ut op ot : List Cell)
    (banks : Product.Banks) (ready : Clean banks) (side : Fin k → Cursor) :
    let a := unsigned xs xp xt
    let b := unsigned xs dp dt
    let c := unsigned factor cp ct
    let sq := mul xs xs
    let cu := mul sq xs
    let result := mul factor cu
    let s : State k :=
      ⟨start .square,⟨a,b,c,buffer sp st,buffer up ut,buffer op ot,banks⟩,side⟩
    ∃ ticks finalBank, Clean finalBank ∧
      ticks ≤ Product.ticksBound xs.length xs.length + Product.ticksBound sq.length xs.length +
        Product.ticksBound factor.length cu.length + 3 ∧
      Runs step s
        ⟨.halt,⟨a,b,c,placed sq sp st,placed cu up ut,placed result op ot,finalBank⟩,side⟩ ticks := by
  let a := unsigned xs xp xt
  let b := unsigned xs dp dt
  let c := unsigned factor cp ct
  let sq := mul xs xs
  let cu := mul sq xs
  let result := mul factor cu
  let initial : Tapes := ⟨a,b,c,buffer sp st,buffer up ut,buffer op ot,banks⟩
  obtain ⟨n,hn,hp,ha,hb,hd,hbank⟩ :=
    Product.product_framed_using (false,xs) (false,xs) xp xt dp dt sp st banks ready
  let p := Product.run n (asProduct .square (.loadAcc .origin) initial)
  have hp' : p.phase = .halt := hp
  have e₁ : patch .square initial p =
      ⟨a,b,c,placed sq sp st,buffer up ut,buffer op ot,p.banks⟩ := by
    have ea : p.acc = a := ha
    have eb : p.score = b := hb
    have ec : p.target = placed sq sp st := hd
    simp only [patch,initial,ea,eb,ec]
  obtain ⟨n',hn',h⟩ := call .square initial side n p rfl hp'
  rw [e₁] at h
  let t₁ : Tapes := ⟨a,b,c,placed sq sp st,buffer up ut,buffer op ot,p.banks⟩
  obtain ⟨m,hm,hq,hsa,hxa,hcu,hbank'⟩ :=
    Product.product_framed_using (false,sq) (false,xs) sp (st.drop (sq.length+2))
      xp xt up ut p.banks hbank
  have spEq : placed sq sp st = unsigned sq sp (st.drop (sq.length+2)) := rfl
  let q := Product.run m (asProduct .cube (.loadAcc .origin) t₁)
  have hq' : q.phase = .halt := by
    change (Product.run m (Product.atOrigins (placed sq sp st) a (buffer up ut) p.banks)).phase = _
    rw [spEq]
    exact hq
  have e₂ : patch .cube t₁ q =
      ⟨a,b,c,placed sq sp st,placed cu up ut,buffer op ot,q.banks⟩ := by
    have ea : q.acc = placed sq sp st := hsa
    have eb : q.score = a := hxa
    have ec : q.target = placed cu up ut := hcu
    simp only [patch,t₁,ea,eb,ec]
  have qc : Clean q.banks := hbank'
  obtain ⟨m',hm',g⟩ := call .cube t₁ side m q rfl hq'
  rw [e₂] at g
  let t₂ : Tapes := ⟨a,b,c,placed sq sp st,placed cu up ut,buffer op ot,q.banks⟩
  have cuEq : placed cu up ut = unsigned cu up (ut.drop (cu.length+2)) := rfl
  obtain ⟨j,hj,hf,hfa,hfb,hfc,hfinal⟩ :=
    Product.product_framed_using (false,factor) (false,cu) cp ct up (ut.drop (cu.length+2))
      op ot q.banks qc
  let out := Product.run j (asProduct .coefficient (.loadAcc .origin) t₂)
  have hout : out.phase = .halt := by
    change (Product.run j (Product.atOrigins c (placed cu up ut) (buffer op ot) q.banks)).phase = _
    rw [cuEq]
    exact hf
  have e₃ : patch .coefficient t₂ out =
      ⟨a,b,c,placed sq sp st,placed cu up ut,placed result op ot,out.banks⟩ := by
    have ea : out.acc = c := hfa
    have eb : out.score = placed cu up ut := hfb
    have ec : out.target = placed result op ot := hfc
    simp only [patch,t₂,ea,eb,ec]
  have hbout : Clean out.banks := hfinal
  obtain ⟨j',hj',f⟩ := call .coefficient t₂ side j out rfl hout
  rw [e₃] at f
  refine ⟨n'+m'+j',out.banks,hbout,?_,FixedClock.join (FixedClock.join h g) f⟩
  change n'+m'+j' ≤ Product.ticksBound xs.length xs.length + Product.ticksBound sq.length xs.length +
    Product.ticksBound factor.length cu.length + 3
  simp only at hn hm hj
  omega

end CoconutDecember.PEJ11PositionMachineTime.Precision.Cubic.FixedProducts

namespace CoconutDecember.PEJ11PositionMachineTime.Precision.Cubic.CopyOrigin

open PEJ3ScoreTape (Cell Cursor)
open PEJ3TapeWrite (writeRight)
open PEJ3FixedTape.Threshold (unsigned buffer placed)
open PEJ5WindowMachineTime.MachineCost (Runs)

inductive Phase
  | entry
  | copying (localPhase : Padding.Phase)
  | halt

instance : Finite Phase :=
  Finite.of_injective (fun p => match p with
    | .entry => (Sum.inl false : Bool ⊕ Padding.Phase)
    | .copying x => .inr x
    | .halt => .inl true) (by intro a b h; cases a <;> cases b <;> simp_all)

structure State (k : ℕ) where
  phase : Phase
  source : Cursor
  output : Cursor
  side : Fin k → Cursor

private def copyView {k : ℕ} (p : Padding.State k) : State k :=
  ⟨.copying p.phase,p.source,p.output,p.side⟩

private def backOrigin (c : Cursor) : Option Cursor :=
  match c.left with
  | .origin :: past => some ⟨past,.origin::c.right⟩
  | _ => none

/-- A new destination frame, with the source and destination heads
both restored to the origin cells. -/
def step {k : ℕ} (p : State k) : Option (State k) :=
  match p.phase with
  | .entry => do
    let src ← PEJ3ScratchStage.advanceOrigin p.source
    let dst ← PEJ3ScratchStage.advanceOrigin p.output
    return ⟨.copying .enter,src,writeRight (.sign false) dst,p.side⟩
  | .copying .halt => do
    let src ← backOrigin p.source
    let dst ← backOrigin p.output
    return ⟨.halt,src,dst,p.side⟩
  | .copying n => (Padding.step ⟨n,p.source,p.output,p.side⟩).map copyView
  | .halt => none

theorem runs {k : ℕ} (xs : List Bool) (sp st dp dt : List Cell) (side : Fin k → Cursor) :
    Runs step ⟨.entry,unsigned xs sp st,buffer dp dt,side⟩
      ⟨.halt,unsigned xs sp st,placed xs dp dt,side⟩ (2*xs.length+6) := by
  let source := unsigned xs sp st
  let dst := buffer dp dt
  let body := Unary.frame xs (.origin :: sp) st
  let target : Cursor := ⟨.origin :: dp, dt⟩
  let input : Padding.State k := ⟨.enter,body,writeRight (.sign false) target,side⟩
  let final : Padding.State k :=
    ⟨.halt,body,Unary.frame xs (.origin :: dp) (dt.drop (xs.length+2)),side⟩
  have h0 : step ⟨.entry,source,dst,side⟩ = some (copyView input) := rfl
  have h1 := Padding.emitted_shift_runs 0 xs (.origin::sp) st (.origin::dp) dt side
  have hi : Runs Padding.step input final (2*xs.length+4) := by
    simpa [input,final,body,target,Unary.emitted,PEJ3TapeWrite.writeCells,Unary.frame,
      PEJ3FramedHeadBitTime.Precision.shift] using h1
  have hj := FixedClock.lift (g := step) copyView (by
    intro u v h
    rcases u with ⟨p,x,z,side⟩
    cases p with
    | halt => simp [Padding.step] at h
    | _ => exact congrArg (Option.map copyView) h) hi
  have h2 : step (copyView final) = some ⟨.halt,source,placed xs dp dt,side⟩ := rfl
  have h := FixedClock.join (FixedClock.join (FixedClock.one h0) hj) (FixedClock.one h2)
  have heq : 1+(2*xs.length+4)+1 = 2*xs.length+6 := by omega
  rw [heq] at h
  exact h

end CoconutDecember.PEJ11PositionMachineTime.Precision.Cubic.CopyOrigin

namespace CoconutDecember.PEJ11PositionMachineTime.Precision.Cubic

open PEJ3ScoreTape (Cell Cursor)
open PEJ3FixedTape.Threshold (unsigned placed buffer)
open PEJ3PhysicalHorner
open PEJ3BitAdd (add)
open PEJ3BitMultiply (mul)
open PEJ3WeightEncode (encode)
open PEJ5WindowMachineTime.MachineCost (Runs)
open PEJ11PositionMachine.Series
open PEJ3FixedStack.Call (run)

structure WorkCursor where
  coefficient : Cursor
  copy : Cursor
  square : Cursor
  cube : Cursor
  output : Cursor

/-- The active phase owns the cursors it moves. The other cursors stay
in its continuation, as opposed to carrying duplicate scratch states. -/
inductive ClockState (k : ℕ)
  | add (addState : Micro.Core) (future : WorkCursor) (side : Fin k → Cursor)
  | copying (copyState : CopyOrigin.State k) (row two coefficient square cube output : Cursor)
      (bank : Product.Banks)
  | multiply (products : FixedProducts.State k) (row two : Cursor)

def clockStep {k : ℕ} : ClockState k → Option (ClockState k)
  | .add (.trim row two t bank) v side =>
    some (.copying ⟨.entry,t.tape,v.copy,side⟩ row two v.coefficient v.square v.cube v.output bank)
  | .add a v side => (Micro.rawAddStep a).map (fun x => .add x v side)
  | .copying ⟨.halt,x,copy,side⟩ row two coeff sq cu out bank =>
    some (.multiply ⟨FixedProducts.start .square,⟨x,copy,coeff,sq,cu,out,bank⟩,side⟩ row two)
  | .copying a row two coeff sq cu out bank =>
    (CopyOrigin.step a).map fun x => .copying x row two coeff sq cu out bank
  | .multiply ⟨.halt,_,_⟩ _ _ => none
  | .multiply a row two => (FixedProducts.step a).map fun x => .multiply x row two

/-- Compute the fixed model's unscaled tolerance numerator in a single
clock trace. The row frame survives through the entire preparation. -/
theorem clock_runs {k : ℕ} (C : ℚ) (bits : List Bool)
    (ip it hp ht cp ct xp xt dp dt sp st up ut op ot : List Cell)
    (bank : Product.Banks) (hb : Clean bank) (side : Fin k → Cursor) :
    let i := unsigned bits ip it
    let two := unsigned [false,true] hp ht
    let factor := encode (2*C.num.toNat)
    let coefficient := unsigned factor cp ct
    let x := add bits [false,true]
    let square := mul x x
    let cube := mul square x
    let output := operands C bits
    let work : WorkCursor := ⟨coefficient,buffer dp dt,buffer sp st,buffer up ut,buffer op ot⟩
    ∃ clock endBank, Clean endBank ∧
      clock ≤ productClock C bits + 4*max bits.length 2 + 2*x.length + 25 ∧
      Runs clockStep
        (.add (Micro.start .add i two (buffer xp xt) bank) work side)
        (.multiply ⟨.halt,⟨placed x xp xt,placed x dp dt,coefficient,placed square sp st,
          placed cube up ut,placed output op ot,endBank⟩,side⟩ i two) clock := by
  dsimp only
  let i := unsigned bits ip it
  let two := unsigned [false,true] hp ht
  let factor := encode (2*C.num.toNat)
  let coeff := unsigned factor cp ct
  let x := add bits [false,true]
  let sq := mul x x
  let cu := mul sq x
  let work : WorkCursor := ⟨coeff,buffer dp dt,buffer sp st,buffer up ut,buffer op ot⟩
  let copy (c : CopyOrigin.State k) : ClockState k :=
    .copying c i two coeff (buffer sp st) (buffer up ut) (buffer op ot) bank
  let prod (c : FixedProducts.State k) : ClockState k := .multiply c i two
  let addV (c : Micro.Core) : ClockState k := .add c work side
  obtain ⟨n,hn,h⟩ := Micro.add_raw_halt bits [false,true] ip it hp ht xp xt bank
  have ha := FixedClock.lift (g := clockStep) addV (by
    intro u v he
    cases u <;> first | contradiction | exact congrArg (Option.map addV) he) h
  let p : Cursor := placed x xp xt
  let du : Cursor := placed x dp dt
  have hswitch : Runs clockStep (addV (.trim i two ⟨.origin,p⟩ bank))
      (copy ⟨.entry,p,buffer dp dt,side⟩) 1 := rfl
  have hc := CopyOrigin.runs x xp (xt.drop (x.length+2)) dp dt side
  change Runs CopyOrigin.step ⟨.entry,p,buffer dp dt,side⟩ ⟨.halt,p,du,side⟩ _ at hc
  have hc' := FixedClock.lift (g := clockStep) copy (by
    intro u v he
    rcases u with ⟨ph,src,dst,side⟩
    cases ph with
    | halt => contradiction
    | _ => exact congrArg (Option.map copy) he) hc
  let init : FixedProducts.State k :=
    ⟨FixedProducts.start .square,⟨p,du,coeff,buffer sp st,buffer up ut,buffer op ot,bank⟩,side⟩
  have hswitch' : Runs clockStep (copy ⟨.halt,p,du,side⟩) (prod init) 1 := rfl
  obtain ⟨m,bank',hb',hm,hp⟩ := FixedProducts.three_runs x factor xp (xt.drop (x.length+2))
    dp (dt.drop (x.length+2)) cp ct sp st up ut op ot bank hb side
  change Runs FixedProducts.step init _ m at hp
  have sim (c : FixedProducts.State k) : c.phase ≠ .halt →
      clockStep (prod c) = some (prod (FixedProducts.tick c)) := by
    intro he
    rcases c with ⟨ph,t,side⟩
    cases ph <;> first | contradiction | rfl
  have stop : ∀ (c : FixedProducts.State k), c.phase = .halt → FixedProducts.tick c = c := by
    intro c hc
    simp [FixedProducts.tick,hc]
  let final : FixedProducts.State k :=
    ⟨.halt,⟨p,du,coeff,placed sq sp st,placed cu up ut,placed (operands C bits) op ot,bank'⟩,side⟩
  have hfull : run FixedProducts.tick m init = final := by
    have canon := FixedClock.run_to_runs FixedProducts.tick m init
    exact Option.some.inj (canon.symm.trans hp)
  have productReplay : ∀ n (s : FixedProducts.State k), ∃ j ≤ n,
      Runs clockStep (prod s) (prod (run FixedProducts.tick n s)) j := by
    intro n
    induction n with
    | zero => intro s; exact ⟨0,le_rfl,rfl⟩
    | succ n ih =>
      intro s
      by_cases ht : s.phase = .halt
      · rw [PEJ3FixedStack.Call.run_fixed _ _ (stop s ht)]
        exact ⟨0,Nat.zero_le _,rfl⟩
      · obtain ⟨j,hj,hr⟩ := ih (FixedProducts.tick s)
        exact ⟨1+j,by omega,FixedClock.join (FixedClock.one (sim s ht)) hr⟩
  obtain ⟨time,hle,hr⟩ := productReplay m init
  rw [hfull] at hr
  refine ⟨n+1+(2*x.length+6)+1+time,bank',hb',?_,?_⟩
  · change _ ≤ productClock C bits + 4*max bits.length 2 + 2*x.length + 25
    change m ≤ Product.ticksBound x.length x.length + Product.ticksBound sq.length x.length +
      Product.ticksBound factor.length cu.length+3 at hm
    unfold productClock
    dsimp only [x,sq,cu,factor] at *
    change n ≤ 4*max bits.length 2+14 at hn
    omega
  · exact FixedClock.join (FixedClock.join (FixedClock.join (FixedClock.join ha hswitch) hc') hswitch') hr

end CoconutDecember.PEJ11PositionMachineTime.Precision.Cubic

namespace CoconutDecember.PEJ11PositionMachineTime.Precision.Reserved

open J5
open PEJ3ScoreTape (Cell Cursor encodeWord encodeWord_length)
open PEJ3BitSubtract (value)
open PEJ3FixedTape.ThresholdSearch (frame tickBound)
open PEJ3FramedHeadBitTime.Precision (shift shift_value)
open PEJ5WindowMachineTime.MachineCost (Runs)
open PEJ3FixedStack.Call (run lift_until)

instance : Finite Reserve.Phase := by
  let code : Reserve.Phase → Fin 6
    | .entry => 0 | .count => 1 | .back => 2
    | .restore => 3 | .halt => 4 | .fail => 5
  exact Finite.of_injective code (by intro a b h; cases a <;> cases b <;> simp_all [code])

inductive Phase where
  | scale (p : ScalePhase)
  | reserve (p : Reserve.Phase)
  | search (p : Controller)

instance : Finite Phase :=
  Finite.of_injective (fun p => match p with
    | .scale q => (Sum.inl q : ScalePhase ⊕ Reserve.Phase ⊕ Controller)
    | .reserve q => .inr (.inl q)
    | .search q => .inr (.inr q)) (by intro a b h; cases a <;> cases b <;> simp_all)

structure State (k : ℕ) where
  phase : Phase
  qCopy : Cursor
  magnitude : Cursor
  target : Cursor
  base : Cursor
  marks : Cursor
  power : Cursor
  side : Fin k → Cursor

private def scaleView {k : ℕ} (base marks power : Cursor) (p : ScaleState k) : State k :=
  ⟨.scale p.phase,p.qCopy,p.magnitude,p.output,base,marks,power,p.other⟩

private def reserveView {k : ℕ} (q x marks power : Cursor) (side : Fin k → Cursor)
    (p : Reserve.State) : State k := ⟨.reserve p.phase,q,x,p.target,p.base,marks,power,side⟩

private def searchView {k : ℕ} (q x : Cursor) (p : Config k) : State k :=
  ⟨.search p.phase,q,x,p.target,p.base,p.marks,p.power,p.other⟩

def step {k : ℕ} (s : State k) : Option (State k) :=
  match s.phase with
  | .scale (.pad .halt) => some {s with phase := .reserve .entry}
  | .scale p => (scaleStep ⟨p,s.qCopy,s.magnitude,s.target,s.side⟩).map (scaleView s.base s.marks s.power)
  | .reserve .halt => some {s with phase := .search (.compare .start)}
  | .reserve p => some (reserveView s.qCopy s.magnitude s.marks s.power s.side
      (Reserve.tick ⟨p,s.target,s.base⟩))
  | .search p => (controlStep ⟨p,s.target,s.base,s.marks,s.power,s.side⟩).map (searchView s.qCopy s.magnitude)

private theorem reserve_replay {k : ℕ} (q x marks power : Cursor) (side : Fin k → Cursor)
    (n : ℕ) (u v : Reserve.State) (h : run Reserve.tick n u = v) :
    ∃ t ≤ n, Runs step (reserveView q x marks power side u) (reserveView q x marks power side v) t := by
  induction n generalizing u with
  | zero =>
    subst v
    exact ⟨0,le_rfl,rfl⟩
  | succ n ih =>
    by_cases hf : u.phase = .halt
    · have ht : Reserve.tick u = u := by simp [Reserve.tick,hf]
      rw [PEJ3FixedStack.Call.run_fixed _ _ ht] at h
      subst v
      exact ⟨0,Nat.zero_le _,rfl⟩
    · obtain ⟨t,ht,hr⟩ := ih (Reserve.tick u) h
      have hs : step (reserveView q x marks power side u) =
          some (reserveView q x marks power side (Reserve.tick u)) := by
        obtain ⟨p,tar,ba⟩ := u
        cases p <;> first | contradiction | rfl
      exact ⟨1+t,by omega,FixedClock.join (FixedClock.one hs) hr⟩

/-- Start from an untouched blank half tape for the denominator. Scale,
allocate the reserve, compare, and emit the actual dyadic word on one
finite-clock controller. The denominator need only be the fixed positive
denominator of the coefficient. -/
theorem runs {k : ℕ} (C : ℚ) (hC : 0 < C) (i : ℕ) (xs qs ys : List Bool)
    (hx : value xs = 2*C.num.toNat*(i+2)^3) (hy : value ys = C.den)
    (qp qt xp xt op ot yt mp mt pp pt : List Cell) (side : Fin k → Cursor) :
    let q := value qs
    let b := peLogBits q (i+1) C
    let sz := xs.length+qs.length+q+ys.length+1
    let c := Unary.frame qs qp qt
    let c' := Unary.frame (List.replicate qs.length false) qp qt
    let x := Unary.frame xs xp xt
    let m : Cursor := ⟨.origin::mp,mt⟩
    let p : Cursor := ⟨pp,pt⟩
    let tx := shift q xs
    let reserve := List.replicate tx.length Cell.origin
    let target := frame tx op (ot.drop (encodeWord (false,tx)).length)
    ∃ time ≤ 60*sz^2, Runs step
      ⟨.scale .start,c,x,⟨op,ot⟩,frame ys [] yt,m,p,side⟩
      ⟨.search (.emit .halt),c',x,target,frame (shift b ys) (reserve.drop b) yt,
        ⟨.origin::mp,List.replicate b (.bit true) ++ .stop :: mt.drop (b+1)⟩,
        ⟨pp,encodeWord (false,Dyadic.powerBits b) ++ pt.drop (b+3)⟩,side⟩ time := by
  dsimp only
  let q := value qs
  let b := peLogBits q (i+1) C
  let c := Unary.frame qs qp qt
  let c' := Unary.frame (List.replicate qs.length false) qp qt
  let x := Unary.frame xs xp xt
  let m : Cursor := ⟨.origin::mp,mt⟩
  let p : Cursor := ⟨pp,pt⟩
  let tx := shift q xs
  let r := List.replicate tx.length Cell.origin
  let target := frame tx op (ot.drop (encodeWord (false,tx)).length)
  let base := frame ys [] yt
  let nextBase := frame ys r yt
  let scaleEnd : ScaleState k := ⟨.pad .halt,c',x,target,side⟩
  obtain ⟨n,hn,hs⟩ := scale_runs qs xs qp qt xp xt op ot side
  change Runs scaleStep _ scaleEnd n at hs
  have hs' := FixedClock.lift (g := step) (scaleView base m p) (by
    intro u v h
    rcases u with ⟨phase,qa,xa,o,side⟩
    cases phase with
    | start => exact congrArg (Option.map (scaleView base m p)) h
    | unary t => exact congrArg (Option.map (scaleView base m p)) h
    | pad t =>
      cases t with
      | halt => simp [scaleStep,Padding.step] at h
      | _ => exact congrArg (Option.map (scaleView base m p)) h) hs
  let resStart : Reserve.State := ⟨.entry,target,base⟩
  let resEnd : Reserve.State := ⟨.halt,target,nextBase⟩
  have hr := Reserve.allocate tx ys op (ot.drop (encodeWord (false,tx)).length) yt
  obtain ⟨j,hj,hr'⟩ := reserve_replay c' x m p side (3*tx.length+4) resStart resEnd hr
  have hswitch : Runs step (scaleView base m p scaleEnd)
      (reserveView c' x m p side resStart) 1 := rfl
  let src : Config k := ⟨.compare .start,target,nextBase,m,p,side⟩
  have hswitch' : Runs step (reserveView c' x m p side resEnd) (searchView c' x src) 1 := rfl
  have hv : value tx = Precision.target C i q := by rw [shift_value,hx]; rfl
  obtain ⟨l,hl,hsearch⟩ :=
    preparedTolerance_runs C hC i q tx ys hv hy op (ot.drop (encodeWord (false,tx)).length) r [] yt
      mp mt pp pt (by simp [r]) side
  have hx' : r++[] = r := List.append_nil _
  rw [hx'] at hsearch
  change Runs controlStep src _ l at hsearch
  have he := FixedClock.lift (g := step) (searchView c' x) (by
    intro u v h
    exact congrArg (Option.map (searchView c' x)) h) hsearch
  have done := FixedClock.join (FixedClock.join (FixedClock.join (FixedClock.join hs' hswitch) hr') hswitch') he
  simp only [List.append_nil] at done
  refine ⟨n+1+j+1+l,?_,done⟩
  let M := xs.length+qs.length+q+ys.length+1
  have hsmall := tolerance_clock_quadratic xs qs ys
  dsimp only [q] at hl hj hsmall
  simp only [tx,q] at hl hj
  have hlen : (shift (value qs) xs).length + 1 ≤ M := by
    rw [PEJ3FramedHeadBitTime.Precision.shift_length]
    unfold M q
    omega
  have hm : 1 ≤ M := by unfold M; omega
  have hM2 : M ≤ M^2 := by
    rw [pow_two]
    exact (Nat.mul_le_mul_left M hm).trans_eq' (Nat.mul_one M)
  change n+1+j+1+l ≤ 60*M^2
  change (value qs+1)*(2*qs.length+4)+2*xs.length+value qs+7 +
    tickBound (shift (value qs) xs).length ys.length 1 (shift (value qs) xs).length +
      2*(shift (value qs) xs).length+7 ≤ 40*M^2 at hsmall
  omega

end CoconutDecember.PEJ11PositionMachineTime.Precision.Reserved

namespace CoconutDecember.PEJ11PositionMachineTime.Precision.Preparation

open J5
open PEJ3ScoreTape (Cell Cursor encodeWord)
open PEJ3FixedTape.Threshold (unsigned placed buffer)
open PEJ3FixedTape.ThresholdSearch (frame)
open PEJ3BitSubtract (value)
open PEJ3BitAdd (add)
open PEJ3BitMultiply (mul)
open PEJ3WeightEncode (encode)
open PEJ3PhysicalHorner
open PEJ3FramedHeadBitTime.Precision (shift)
open PEJ5WindowMachineTime.MachineCost (Runs)
open Cubic

structure Pending where
  q : Cursor
  target : Cursor
  base : Cursor
  marks : Cursor
  power : Cursor

structure Retained where
  row : Cursor
  two : Cursor
  x : Cursor
  copy : Cursor
  coefficient : Cursor
  square : Cursor
  cube : Cursor
  banks : Product.Banks

inductive State (k : ℕ)
  | cubic (code : Cubic.ClockState k) (pending : Pending)
  | tolerance (code : Reserved.State k) (retained : Retained)

def step {k : ℕ} : State k → Option (State k)
  | .cubic (.multiply ⟨.halt,t,side⟩ row two) r => do
    let magnitude ← PEJ3ScratchStage.advanceOrigin t.output
    return .tolerance ⟨.scale .start,r.q,magnitude,r.target,r.base,r.marks,r.power,side⟩
      ⟨row,two,t.x,t.copy,t.coeff,t.square,t.cube,t.banks⟩
  | .cubic c r => (Cubic.clockStep c).map (.cubic · r)
  | .tolerance c keep => (Reserved.step c).map (.tolerance · keep)

def start {k : ℕ} (i two qp : Cursor) (scratch : WorkCursor) (plus base target marks power : Cursor)
    (banks : Product.Banks) (side : Fin k → Cursor) : State k :=
  .cubic (.add (PEJ11PositionMachine.Series.Micro.start .add i two plus banks) scratch side)
    ⟨qp,target,base,marks,power⟩

set_option maxHeartbeats 2000000 in
/-- The full precision preparation begins with the scheduler's i and q
frames and leaves the actual dyadic word. Every step belongs to the same
controller, including allocation and the handoff after the product. -/
theorem runs {k : ℕ} (C : ℚ) (hC : 0 < C) (row qs : List Bool)
    (ip it hp ht cp ct xp xt dp dt sp st up ut op ot qp qt yt tp tt mp mt pp pt : List Cell)
    (bank : Product.Banks) (hb : Clean bank) (side : Fin k → Cursor) :
    let i := unsigned row ip it
    let two := unsigned [false,true] hp ht
    let coef := encode (2*C.num.toNat)
    let coefficient := unsigned coef cp ct
    let den := encode C.den
    let w : WorkCursor := ⟨coefficient,buffer dp dt,buffer sp st,buffer up ut,buffer op ot⟩
    let x := add row [false,true]
    let xs := operands C row
    let q := value qs
    let b := peLogBits q (value row+1) C
    let tx := shift q xs
    let c' := Unary.frame (List.replicate qs.length false) qp qt
    let R := List.replicate tx.length Cell.origin
    let target := frame tx tp (tt.drop (encodeWord (false,tx)).length)
    let power := frame (Dyadic.powerBits b) pp (pt.drop (b+3))
    let mag := frame xs (.origin::op) (ot.drop (xs.length+2))
    ∃ time finalBank, Clean finalBank ∧
      time ≤ 600*(coef.length+5*(row.length+3))^2 +
        60*(xs.length+qs.length+q+den.length+1)^2 + 1 ∧
      Runs step
        (start i two (Unary.frame qs qp qt) w (buffer xp xt) (frame den [] yt)
          ⟨tp,tt⟩ ⟨.origin::mp,mt⟩ ⟨pp,pt⟩ bank side)
        (.tolerance
          ⟨.search (.emit .halt),c',mag,target,frame (shift b den) (R.drop b) yt,
            ⟨.origin::mp,List.replicate b (.bit true) ++ .stop :: mt.drop (b+1)⟩,power,side⟩
          ⟨i,two,placed x xp xt,placed x dp dt,coefficient,placed (mul x x) sp st,
            placed (mul (mul x x) x) up ut,finalBank⟩) time := by
  dsimp only
  let i := unsigned row ip it
  let two := unsigned [false,true] hp ht
  let coef := encode (2*C.num.toNat)
  let coeff := unsigned coef cp ct
  let den := encode C.den
  let x := add row [false,true]
  let xs := operands C row
  let p := Unary.frame qs qp qt
  let pending : Pending := ⟨p,⟨tp,tt⟩,frame den [] yt,⟨.origin::mp,mt⟩,⟨pp,pt⟩⟩
  let q := value qs
  have hu : value xs = 2*C.num.toNat*(value row+2)^3 := by
    have h := shifted_value C row []
    simpa [xs,shift,PEJ3BitSubtract.value,target] using h
  have hv : value den = C.den := PEJ3WeightEncode.encode_value _
  obtain ⟨t,bank',hb',htime,hr⟩ := clock_runs C row ip it hp ht cp ct xp xt dp dt sp st up ut op ot bank hb side
  have hcast := FixedClock.lift (g := step) (fun s : ClockState k => State.cubic s pending) (by
    intro a' b' h
    cases a' with
    | multiply a row two =>
      rcases a with ⟨ph,tv,side⟩
      cases ph with
      | halt => simp [clockStep] at h
      | _ => exact congrArg (Option.map (fun s : ClockState k => State.cubic s pending)) h
    | _ => exact congrArg (Option.map (fun s : ClockState k => State.cubic s pending)) h) hr
  let keep : Retained :=
    ⟨i,two,placed x xp xt,placed x dp dt,coeff,placed (mul x x) sp st,
      placed (mul (mul x x) x) up ut,bank'⟩
  obtain ⟨j,hj,ht⟩ := Reserved.runs C hC (value row) xs qs den hu hv qp qt (.origin::op)
    (ot.drop (xs.length+2)) tp tt yt mp mt pp pt side
  have hlast := FixedClock.lift (g := step) (fun s : Reserved.State k => State.tolerance s keep)
    (by intro a' b' h; exact congrArg (Option.map (fun s : Reserved.State k => State.tolerance s keep)) h) ht
  have hs : Runs step
      (.cubic (.multiply ⟨.halt,⟨placed x xp xt,placed x dp dt,coeff,placed (mul x x) sp st,
        placed (mul (mul x x) x) up ut,placed xs op ot,bank'⟩,side⟩ i two) pending)
      (.tolerance ⟨.scale .start,p,Unary.frame xs (.origin::op) (ot.drop (xs.length+2)),
         ⟨tp,tt⟩,frame den [] yt,⟨.origin::mp,mt⟩,⟨pp,pt⟩,side⟩ keep) 1 := rfl
  refine ⟨t+1+j,bank',hb',?_,FixedClock.join (FixedClock.join hcast hs) hlast⟩
  have hquad := cubic_clock_quadratic C row
  have ht' : t ≤ 600*(coef.length+5*(row.length+3))^2 := by dsimp only [coef]; omega
  change t+1+j ≤ 600*(coef.length+5*(row.length+3))^2 +
    60*(xs.length+qs.length+q+den.length+1)^2 + 1
  change t ≤ 600*(coef.length+5*(row.length+3))^2 at ht'
  change j ≤ 60*(xs.length+qs.length+q+den.length+1)^2 at hj
  omega

end CoconutDecember.PEJ11PositionMachineTime.Precision.Preparation

namespace CoconutDecember.PEJ11PositionMachineTime.J5Adapter

open Turing PEJ5WindowMachineTime PEJ3ScoreTape
open PEJ5WindowMachineTime.EntryMachine (Ports Labels Symbol Config Stmt Register)
open PEJ5WindowMachineTime.MachineCost (Runs)
open PEJ5WindowMachineTime.RowPrecisionMachine (readyBank)
open Function (update)
variable {A L S : Type}

def codeBits : Cell → Bool × Bool × Bool
  | .origin => (false,false,false)
  | .stop => (false,false,true)
  | .endRows => (false,true,false)
  | .sign b => (true,false,b)
  | .bit b => (true,true,b)

def cellCode (c : Cell) : List Symbol :=
  let (a,b,d) := codeBits c
  [some a,some b,some d]

def cellsCode (cs : List Cell) : List Symbol := cs.flatMap cellCode

@[simp] theorem cellsCode_length (cs : List Cell) : (cellsCode cs).length = 3*cs.length := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp only [cellsCode,List.flatMap_cons,List.length_append,show (cellCode c).length = 3 by rfl]
    change 3 + (cellsCode cs).length = _
    rw [ih,List.length_cons]; omega

private def jump (label : Labels L) : Stmt A L S :=
  .load (fun r => (none,r.2)) (.goto (fun _ => label))

private def readCell (source : Ports A) (next : Stmt A L S) : Stmt A L S :=
  .pop source (fun r c => (c,r.2)) next

private def emit (scratch : Ports A) (cell : Register S → Cell) (next : Labels L) : Stmt A L S :=
  .push scratch (fun r => some (codeBits (cell r)).1)
    (.push scratch (fun r => some (codeBits (cell r)).2.1)
      (.push scratch (fun r => some (codeBits (cell r)).2.2) (jump next)))

/-- Consume exactly one tagged wire cell, then append the three bits of its
typed cell code in reverse order on the spill stack. -/
def header (source scratch : Ports A) (origin : Bool) (next bad : Labels L) : Stmt A L S :=
  readCell source (.branch (fun r => r.1 == some (if origin then none else some false))
    (emit scratch (fun _ => if origin then .origin else .sign false) next) (jump bad))

def body (source scratch : Ports A) (again replay bad : Labels L) : Stmt A L S :=
  readCell source (.branch (fun r => r.1.isSome)
    (.branch (fun r => r.1.join.isSome)
      (emit scratch (fun r => .bit (r.1.join.getD false)) again)
      (emit scratch (fun _ => .stop) replay))
    (jump bad))

structure Program (source scratch : Ports A) (origin sign bits replay done bad : Labels L)
    (table : Labels L → Stmt A L S) : Prop where
  originCode : table origin = header source scratch true sign bad
  signCode : table sign = header source scratch false bits bad
  bitCode : table bits = body source scratch bits replay bad
  replayCode : table replay = EntryMachine.reverseInstruction scratch source replay done

section
variable [DecidableEq A] (src tmp : Ports A) (host : S) (base : Ports A → List Symbol)

private def cfg (l : Labels L) (xs ys : List Symbol) : Config A L S :=
  EntryMachine.transferConfig src tmp l host base xs ys

variable (ne : src ≠ tmp)

include ne in
private theorem local_source (xs ys : List Symbol) :
    (EntryMachine.transferStacks src tmp base xs ys) src = xs := by
  simp [EntryMachine.transferStacks,ne]

include ne in
private theorem put_source (xs ys zs : List Symbol) :
    update (EntryMachine.transferStacks src tmp base xs ys) src zs =
    EntryMachine.transferStacks src tmp base zs ys := by
  funext j
  by_cases h : j = src <;> by_cases g : j = tmp <;> simp_all [EntryMachine.transferStacks]

private theorem put_temp (xs ys zs : List Symbol) :
    update (EntryMachine.transferStacks src tmp base xs ys) tmp zs =
    EntryMachine.transferStacks src tmp base xs zs := by simp [EntryMachine.transferStacks]

private theorem local_temp (xs ys : List Symbol) :
    (EntryMachine.transferStacks src tmp base xs ys) tmp = ys := by simp [EntryMachine.transferStacks]

variable (origin sign bits replay done bad : Labels L) (table : Labels L → Stmt A L S)
    (installed : Program src tmp origin sign bits replay done bad table)

include ne installed in
private theorem header_run (o : Bool) (xs ys : List Symbol) :
    let wire := if o then none else some false
    let c := if o then Cell.origin else .sign false
    let a := if o then origin else sign
    let b := if o then sign else bits
    Runs (TM2.step table) (cfg src tmp host base a (wire::xs) ys)
      (cfg src tmp host base b xs ((cellCode c).reverse++ys)) 1 := by
  cases o <;>
    simp [Runs,cfg,EntryMachine.transferConfig,TM2.step,TM2.stepAux,
      installed.originCode,installed.signCode,header,readCell,emit,jump,codeBits,cellCode,
      local_source src tmp base ne,local_temp src tmp base,put_source src tmp base ne,put_temp src tmp base]

include ne installed in
private theorem bits_run (ws : List Bool) (xs ys : List Symbol) :
    let cs := ws.map Cell.bit ++ [.stop]
    Runs (TM2.step table) (cfg src tmp host base bits (ws.map some ++ none::xs) ys)
      (cfg src tmp host base replay xs ((cellsCode cs).reverse++ys)) (ws.length+1) := by
  induction ws generalizing ys with
  | nil =>
    simp [Runs,cfg,EntryMachine.transferConfig,TM2.step,TM2.stepAux,
      installed.bitCode,body,readCell,emit,jump,codeBits,cellCode,cellsCode,
      local_source src tmp base ne,local_temp src tmp base,put_source src tmp base ne,put_temp src tmp base]
  | cons a ws ih =>
    let r := ws.map some ++ none :: xs
    have one : Runs (TM2.step table) (cfg src tmp host base bits (some a::r) ys)
        (cfg src tmp host base bits r ((cellCode (.bit a)).reverse++ys)) 1 := by
      simp [Runs,cfg,EntryMachine.transferConfig,TM2.step,TM2.stepAux,
        installed.bitCode,body,readCell,emit,jump,codeBits,cellCode,
        local_source src tmp base ne,local_temp src tmp base,put_source src tmp base ne,put_temp src tmp base]
    have h := RowPrecisionMachine.thenRun _ one (ih ((cellCode (.bit a)).reverse++ys))
    simpa [r,cellsCode,List.append_assoc,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using h

include ne in
private theorem swap_cfg (l : Labels L) (xs ys : List Symbol) :
    cfg src tmp host base l xs ys = EntryMachine.transferConfig tmp src l host base ys xs := by
  unfold cfg EntryMachine.transferConfig EntryMachine.transferStacks
  congr 1
  funext j
  by_cases h : j = src <;> by_cases g : j = tmp <;> simp_all

def sourceCells (o : Bool) (ws : List Bool) : List Cell :=
  if o then .origin :: encodeWord (false,ws) else encodeWord (false,ws)

def convertTicks (o : Bool) (ws : List Bool) : ℕ := 4*(sourceCells o ws).length+1

include ne installed in
theorem convert_runs (o : Bool) (ws : List Bool) (suffix : List Symbol) :
    let cs := sourceCells o ws
    Runs (TM2.step table)
      (cfg src tmp host base (if o then origin else sign) (SchedulerFrames.pack o ws suffix) [])
      (cfg src tmp host base done (cellsCode cs ++ suffix) []) (convertTicks o ws) := by
  let cs := sourceCells o ws
  have hsign := header_run src tmp host base ne origin sign bits replay done bad table installed false
    (ws.map some ++ none::suffix)
  have hbits := bits_run src tmp host base ne origin sign bits replay done bad table installed ws suffix
  have hscan : Runs (TM2.step table)
      (cfg src tmp host base (if o then origin else sign) (SchedulerFrames.pack o ws suffix) [])
      (cfg src tmp host base replay suffix (cellsCode cs).reverse) cs.length := by
    cases o with
    | false =>
      have h := RowPrecisionMachine.thenRun _ (hsign []) (hbits (cellCode (.sign false)).reverse)
      simpa [cs,sourceCells,SchedulerFrames.pack,encodeWord,cellsCode,List.append_assoc,
        Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using h
    | true =>
      have oh := header_run src tmp host base ne origin sign bits replay done bad table installed true
        (some false :: (ws.map some ++ none::suffix)) []
      have h := RowPrecisionMachine.thenRun _ (RowPrecisionMachine.thenRun _ oh
        (hsign (cellCode .origin).reverse)) (hbits ((cellCode (.sign false)).reverse++(cellCode .origin).reverse))
      simpa [cs,sourceCells,SchedulerFrames.pack,encodeWord,cellsCode,List.append_assoc,
        Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using h
  have restore := EntryMachine.reverseRuns table tmp src replay done ne.symm installed.replayCode
    host base (cellsCode cs).reverse suffix
  rw [← swap_cfg src tmp host base ne, ← swap_cfg src tmp host base ne] at restore
  simp only [List.reverse_reverse,List.length_reverse,cellsCode_length] at restore
  have h := RowPrecisionMachine.thenRun _ hscan restore
  convert h using 1
  dsimp [convertTicks,cs]
  omega

end

/-- Replace the packed prefix on a loaded stack without changing its suffix or
any other stack. The spill returns empty. -/
theorem convert_loaded [DecidableEq A] (src tmp : Ports A) (ne : src ≠ tmp)
    (origin sign bits replay done bad : Labels L) (table : Labels L → Stmt A L S)
    (installed : Program src tmp origin sign bits replay done bad table)
    (o : Bool) (ws : List Bool) (suffix : List Symbol) (host : S) (bank : Ports A → List Symbol)
    (hv : bank src = SchedulerFrames.pack o ws suffix) (ht : bank tmp = []) :
    Runs (TM2.step table) ⟨some (if o then origin else sign),(none,host),bank⟩
      ⟨some done,(none,host),update bank src (cellsCode (sourceCells o ws) ++ suffix)⟩
      (convertTicks o ws) := by
  have h := convert_runs src tmp host bank ne origin sign bits replay done bad table installed o ws suffix
  unfold cfg EntryMachine.transferConfig EntryMachine.transferStacks at h
  have hx (ys : List Symbol) : update (update bank src ys) tmp [] = update bank src ys := by
    have e : (update bank src ys) tmp = [] := by simp [ne.symm,ht]
    exact e ▸ Function.update_eq_self tmp (update bank src ys)
  have hx0 : update bank tmp [] = bank := ht ▸ Function.update_eq_self tmp bank
  simpa only [hx,← hv,Function.update_eq_self,hx0] using h

open PEJ3WeightEncode (encode)

def installedBank [DecidableEq A] (layout : Fin 5 ↪ Ports A) (bank : Ports A → List Symbol)
    (r q : List Bool) : Ports A → List Symbol :=
  update (update bank (layout 3) (cellsCode (sourceCells true r) ++ bank (layout 3)))
    (layout 4) (cellsCode (sourceCells false q) ++ bank (layout 4))

/-- Real readyBank input, one scheduler table and one continuous run. Slot 3
returns at the row origin and slot 4 at the precision sign. Their old tails, all
other ports including the raw scheduler words, and the host register survive. -/
theorem ready_runs [DecidableEq A] (ports : Fin 7 ↪ Ports A) (layout : Fin 5 ↪ Ports A)
    (atIndex : layout 0 = ports 6) (atPrecision : layout 1 = ports 5) (scratch : layout 2 = ports 2)
    (ie idr ir ih qe qdr qr qh unpack rs rb rr ps pb pr cold done bad : Labels L)
    (table : Labels L → Stmt A L S)
    (rowCode : SchedulerFrames.Installed (layout 0) (layout 2) (layout 3) ie idr ir ih qe true table)
    (precisionCode : SchedulerFrames.Installed (layout 1) (layout 2) (layout 4)
      qe qdr qr qh unpack false table)
    (rowUnpack : Program (layout 3) (layout 2) unpack rs rb rr ps bad table)
    (qUnpack : Program (layout 4) (layout 2) cold ps pb pr done bad table)
    (host : S) (ambient : Ports A → List Symbol) (base a i q : ℕ) :
    let src := readyBank ports ie host ambient base a i q
    Runs (TM2.step table) src
      ⟨some done,(none,host),installedBank layout src.stk (encode i) (encode q)⟩
      (6*((encode i).length+(encode q).length)+30) := by
  let src := readyBank ports ie host ambient base a i q
  let bank := src.stk
  let row := encode i
  let prec := encode q
  let packed := update (update bank (layout 3) (SchedulerFrames.pack true row (bank (layout 3))))
    (layout 4) (SchedulerFrames.pack false prec (bank (layout 4)))
  let first := update packed (layout 3) (cellsCode (sourceCells true row) ++ bank (layout 3))
  have ne (i j : Fin 5) (h : i ≠ j) : layout i ≠ layout j := fun e => h (layout.injective e)
  have tmp : bank (layout 2) = [] := by
    rw [scratch]
    simp [bank,src,readyBank,RowPrecisionMachine.atRow,UnaryProduct.config,StoredFrames.atField,
      StoredFrames.tapes,FeedbackSchedule.markers]
  have framed := RowPrecisionMachine.frameForPosition ports layout atIndex atPrecision scratch ie idr ir ih
    qe qdr qr qh unpack table rowCode precisionCode host ambient base a i q
  have rStep := convert_loaded (layout 3) (layout 2) (ne 3 2 (by decide)) unpack rs rb rr ps bad
    table rowUnpack true row (bank (layout 3)) host packed
    (by simp [packed,ne]) (by simp [packed,ne,tmp])
  have qStep := convert_loaded (layout 4) (layout 2) (ne 4 2 (by decide)) cold ps pb pr done bad
    table qUnpack false prec (bank (layout 4)) host first
    (by simp [first,packed,ne]) (by simp [first,packed,ne,tmp])
  have result := RowPrecisionMachine.thenRun _ (RowPrecisionMachine.thenRun _ framed rStep) qStep
  have final : update first (layout 4) (cellsCode (sourceCells false prec) ++ bank (layout 4))
      = installedBank layout bank row prec := by
    funext j
    by_cases h : j = layout 3 <;> by_cases g : j = layout 4 <;>
      simp_all [first,installedBank,packed]
  rw [final] at result
  convert result using 1
  simp [row,prec,convertTicks,sourceCells,PEJ3ScoreTape.encodeWord_length]
  omega

/-- A fixed block for insertion in the host table. Address 15 is a dead entry
for the unused origin variant of the precision converter. -/
def block (p : Fin 5 ↪ Ports A) (pc : Fin 16 → Labels L)
    (done bad : Labels L) : Fin 16 → Stmt A L S
  | 0 => SchedulerFrames.seed (p 3) (pc 1)
  | 1 => EntryMachine.reverseInstruction (p 0) (p 2) (pc 1) (pc 2)
  | 2 => FeedbackCopy.replay (p 0) (p 2) (p 3) (pc 2) (pc 3)
  | 3 => SchedulerFrames.pushHeader (p 3) true (pc 4)
  | 4 => SchedulerFrames.seed (p 4) (pc 5)
  | 5 => EntryMachine.reverseInstruction (p 1) (p 2) (pc 5) (pc 6)
  | 6 => FeedbackCopy.replay (p 1) (p 2) (p 4) (pc 6) (pc 7)
  | 7 => SchedulerFrames.pushHeader (p 4) false (pc 8)
  | 8 => header (p 3) (p 2) true (pc 9) bad
  | 9 => header (p 3) (p 2) false (pc 10) bad
  | 10 => body (p 3) (p 2) (pc 10) (pc 11) bad
  | 11 => EntryMachine.reverseInstruction (p 2) (p 3) (pc 11) (pc 12)
  | 12 => header (p 4) (p 2) false (pc 13) bad
  | 13 => body (p 4) (p 2) (pc 13) (pc 14) bad
  | 14 => EntryMachine.reverseInstruction (p 2) (p 4) (pc 14) done
  | _ => header (p 4) (p 2) true (pc 12) bad

theorem block_runs [DecidableEq A] (ports : Fin 7 ↪ Ports A) (layout : Fin 5 ↪ Ports A)
    (atIndex : layout 0 = ports 6) (atPrecision : layout 1 = ports 5) (scratch : layout 2 = ports 2)
    (pc : Fin 16 → Labels L) (done bad : Labels L) (table : Labels L → Stmt A L S)
    (code : ∀ j, table (pc j) = block layout pc done bad j)
    (host : S) (ambient : Ports A → List Symbol) (base a i q : ℕ) :
    let src := readyBank ports (pc 0) host ambient base a i q
    Runs (TM2.step table) src
      ⟨some done,(none,host),installedBank layout src.stk (encode i) (encode q)⟩
      (6*((encode i).length+(encode q).length)+30) :=
  ready_runs ports layout atIndex atPrecision scratch (pc 0) (pc 1) (pc 2) (pc 3)
    (pc 4) (pc 5) (pc 6) (pc 7) (pc 8) (pc 9) (pc 10) (pc 11) (pc 12) (pc 13)
    (pc 14) (pc 15) done bad table ⟨code 0,code 1,code 2,code 3⟩
    ⟨code 4,code 5,code 6,code 7⟩ ⟨code 8,code 9,code 10,code 11⟩
    ⟨code 15,code 12,code 13,code 14⟩ host ambient base a i q

theorem installedBank_preserves [DecidableEq A] (p : Fin 5 ↪ Ports A) (bank : Ports A → List Symbol)
    (row q : List Bool) (j : Ports A) (hr : j ≠ p 3) (hq : j ≠ p 4) :
    installedBank p bank row q j = bank j := by simp [installedBank,hr,hq]

theorem installedBank_heads [DecidableEq A] (p : Fin 5 ↪ Ports A) (bank : Ports A → List Symbol)
    (row q : List Bool) :
    installedBank p bank row q (p 3) =
        cellCode .origin ++ cellsCode (encodeWord (false,row)) ++ bank (p 3) ∧
    installedBank p bank row q (p 4) =
        cellCode (.sign false) ++ cellsCode (q.map Cell.bit ++ [.stop]) ++ bank (p 4) := by
  have ne : p 3 ≠ p 4 := fun h => (by decide : (3 : Fin 5) ≠ 4) (p.injective h)
  simp [installedBank,ne,sourceCells,cellsCode,encodeWord,List.append_assoc]

end CoconutDecember.PEJ11PositionMachineTime.J5Adapter

namespace CoconutDecember.PEJ11PositionMachineTime.J5Adapter.Return

open Turing PEJ5WindowMachineTime PEJ3ScoreTape
open PEJ5WindowMachineTime.EntryMachine (Ports Labels Symbol Config Stmt)
open PEJ5WindowMachineTime.MachineCost (Runs)
open PEJ3CacheRoundCodes (RationalWord encodeRational)
open Function (update)
variable {A L S : Type}

/-- One microinstruction consumes three consecutive code symbols. Dispatch on the
first bit distinguishes sign/magnitude from stop; the second distinguishes sign
from magnitude. The payload read from the third physical position is transported. -/
private def skip (src : Ports A) (next : Stmt A L S) : Stmt A L S :=
  .pop src (fun r _ => r) next

private def pop (src : Ports A) (next : Stmt A L S) : Stmt A L S :=
  .pop src (fun r c => (c,r.2)) next

private def jump (l : Labels L) : Stmt A L S :=
  .load (fun r => (none,r.2)) (.goto (fun _ => l))

private def expect (src : Ports A) (b : Bool) (next bad : Stmt A L S) : Stmt A L S :=
  pop src (.branch (fun r => r.1 == some (some b)) next bad)

def sign (src tmp : Ports A) (next bad : Labels L) : Stmt A L S :=
  let fail := jump bad
  expect src true (expect src false (pop src (.branch (fun r => r.1.join.isSome)
    (.push tmp (fun r => r.1.getD none) (jump next)) fail)) fail) fail

def bits (src tmp : Ports A) (again next bad : Labels L) : Stmt A L S :=
  let fail := jump bad
  let bitCode := expect src true (pop src (.branch (fun r => r.1.join.isSome)
    (.push tmp (fun r => r.1.getD none) (jump again)) fail)) fail
  let stopCode := expect src false (expect src true (.push tmp (fun _ => none) (jump next)) fail) fail
  pop src (.branch (fun r => r.1 == some (some true)) bitCode
    (.branch (fun r => r.1 == some (some false)) stopCode fail))

def block (src tmp : Ports A) (pc : Fin 5 → Labels L) (done bad : Labels L) : Fin 5 → Stmt A L S
  | 0 => sign src tmp (pc 1) bad
  | 1 => bits src tmp (pc 1) (pc 2) bad
  | 2 => sign src tmp (pc 3) bad
  | 3 => bits src tmp (pc 3) (pc 4) bad
  | _ => EntryMachine.reverseInstruction tmp src (pc 4) done

section
variable [DecidableEq A] (src tmp : Ports A) (ne : src ≠ tmp) (host : S) (bank : Ports A → List Symbol)

private abbrev cf (l : Labels L) (xs ys : List Symbol) : Config A L S :=
  EntryMachine.transferConfig src tmp l host bank xs ys

include ne in
private theorem get0 (xs ys : List Symbol) :
    EntryMachine.transferStacks src tmp bank xs ys src = xs := by simp [EntryMachine.transferStacks,ne]
private theorem get1 (xs ys : List Symbol) :
    EntryMachine.transferStacks src tmp bank xs ys tmp = ys := by simp [EntryMachine.transferStacks]
include ne in
private theorem put0 (xs ys zs : List Symbol) :
    update (EntryMachine.transferStacks src tmp bank xs ys) src zs =
      EntryMachine.transferStacks src tmp bank zs ys := by
  funext j
  by_cases h : j = src <;> by_cases g : j = tmp <;> simp_all [EntryMachine.transferStacks]
private theorem put1 (xs ys zs : List Symbol) :
    update (EntryMachine.transferStacks src tmp bank xs ys) tmp zs =
      EntryMachine.transferStacks src tmp bank xs zs := by simp [EntryMachine.transferStacks]

variable (sl bl next bad : Labels L) (table : Labels L → Stmt A L S)
  (hsg : table sl = sign src tmp bl bad) (hbt : table bl = bits src tmp bl next bad)

include ne hsg hbt in
private theorem scan (sg : Bool) (bs : List Bool) (xt spill : List Symbol) :
    let w := encodeWord (sg,bs)
    Runs (TM2.step table) (cf src tmp host bank sl (cellsCode w ++ xt) spill)
      (cf src tmp host bank next xt ((StoredFrames.wire w).reverse++spill)) w.length := by
  have first : ∀ (xs ys : List Symbol), Runs (TM2.step table)
      (cf src tmp host bank sl (cellCode (.sign sg) ++ xs) ys)
      (cf src tmp host bank bl xs (some sg :: ys)) 1 := by
    intro xs ys
    simp [Runs,cf,EntryMachine.transferConfig,TM2.step,TM2.stepAux,hsg,sign,expect,pop,jump,
      codeBits,cellCode,get0 src tmp ne bank,get1 src tmp bank,put0 src tmp ne bank,put1 src tmp bank]
  have body : ∀ (ds : List Bool) (ys : List Symbol),
      let cs := ds.map Cell.bit ++ [.stop]
      Runs (TM2.step table) (cf src tmp host bank bl (cellsCode cs ++ xt) ys)
        (cf src tmp host bank next xt ((StoredFrames.wire cs).reverse++ys)) cs.length := by
    intro ds
    induction ds with
    | nil =>
      intro ys
      simp [Runs,cf,EntryMachine.transferConfig,TM2.step,TM2.stepAux,hbt,bits,expect,pop,jump,
        codeBits,cellCode,cellsCode,StoredFrames.wire,get0 src tmp ne bank,get1 src tmp bank,
        put0 src tmp ne bank,put1 src tmp bank]
    | cons b ds ih =>
      intro ys
      let tail := cellsCode (ds.map Cell.bit ++ [.stop]) ++ xt
      have bit : Runs (TM2.step table) (cf src tmp host bank bl (cellCode (.bit b) ++ tail) ys)
        (cf src tmp host bank bl tail (some b::ys)) 1 := by
        simp [Runs,cf,EntryMachine.transferConfig,TM2.step,TM2.stepAux,hbt,bits,expect,pop,jump,
          codeBits,cellCode,get0 src tmp ne bank,get1 src tmp bank,put0 src tmp ne bank,put1 src tmp bank]
      have h := RowPrecisionMachine.thenRun _ bit (ih (some b :: ys))
      simpa [cellsCode,StoredFrames.wire,tail,List.reverse_cons,List.append_assoc,
        Nat.add_assoc,Nat.add_comm,Nat.add_left_comm,Function.comp_def] using h
  have h := RowPrecisionMachine.thenRun _ (first (cellsCode (bs.map Cell.bit ++ [.stop]) ++ xt) spill)
    (body bs (some sg::spill))
  simpa [encodeWord,cellsCode,StoredFrames.wire,List.reverse_cons,List.append_assoc,
    Nat.add_assoc,Nat.add_comm,Nat.add_left_comm,Function.comp_def] using h

include ne in
private theorem swap (l : Labels L) (xs ys : List Symbol) :
    cf src tmp host bank l xs ys = EntryMachine.transferConfig tmp src l host bank ys xs := by
  unfold cf EntryMachine.transferConfig EntryMachine.transferStacks
  congr 1
  funext j
  by_cases h : j = src <;> by_cases g : j = tmp <;> simp_all

end

/-- From the reduced rational at its actual encoded sign, return the two
adjacent J.5 signed wire frames at that same physical stack top. -/
theorem rational_runs [DecidableEq A] (src tmp : Ports A) (ne : src ≠ tmp)
    (pc : Fin 5 → Labels L) (done bad : Labels L) (table : Labels L → Stmt A L S)
    (code : ∀ j, table (pc j) = block src tmp pc done bad j)
    (w : RationalWord) (suffix : List Symbol) (host : S) (bank : Ports A → List Symbol)
    (loaded : bank src = cellsCode (encodeRational w) ++ suffix) (free : bank tmp = []) :
    Runs (TM2.step table) ⟨some (pc 0),(none,host),bank⟩
      ⟨some done,(none,host),update bank src (StoredFrames.wire (encodeRational w) ++ suffix)⟩
      (2*(encodeRational w).length+1) := by
  let n := encodeWord w.numerator
  let d := encodeWord (false,w.denominator)
  let cs := encodeRational w
  have hn := scan src tmp ne host bank (pc 0) (pc 1) (pc 2) bad table (code 0) (code 1)
    w.numerator.1 w.numerator.2 (cellsCode d ++ suffix) []
  have hd := scan src tmp ne host bank (pc 2) (pc 3) (pc 4) bad table (code 2) (code 3)
    false w.denominator suffix (StoredFrames.wire n).reverse
  simp only [List.append_nil] at hn
  have h := RowPrecisionMachine.thenRun _ hn hd
  have scanDone : Runs (TM2.step table) (cf src tmp host bank (pc 0) (cellsCode cs ++ suffix) [])
      (cf src tmp host bank (pc 4) suffix (StoredFrames.wire cs).reverse) cs.length := by
    simpa [cs,n,d,cellsCode,StoredFrames.wire,encodeRational,List.append_assoc] using h
  have hr := EntryMachine.reverseRuns table tmp src (pc 4) done ne.symm (code 4)
    host bank (StoredFrames.wire cs).reverse suffix
  rw [← swap src tmp ne host bank,← swap src tmp ne host bank] at hr
  simp only [List.reverse_reverse,List.length_reverse] at hr
  have joined := RowPrecisionMachine.thenRun _ scanDone hr
  unfold cf EntryMachine.transferConfig EntryMachine.transferStacks at joined
  have hx (ys : List Symbol) : update (update bank src ys) tmp [] = update bank src ys := by
    have e : (update bank src ys) tmp = [] := by simp [ne.symm,free]
    exact e ▸ Function.update_eq_self tmp (update bank src ys)
  have hx0 : update bank tmp [] = bank := free ▸ Function.update_eq_self tmp bank
  simpa [cs,hx,← loaded,hx0,StoredFrames.wire,two_mul,Nat.add_assoc] using joined

end CoconutDecember.PEJ11PositionMachineTime.J5Adapter.Return

namespace CoconutDecember.PEJ11PositionMachineTime.J5Adapter

open Turing PEJ3ScoreTape PEJ5WindowMachineTime
open PEJ5WindowMachineTime.EntryMachine (Ports Labels Symbol Config Stmt)
open PEJ5WindowMachineTime.MachineCost (Runs)
open PEJ5WindowMachineTime.RowPrecisionMachine (readyBank)
open PEJ3WeightEncode (encode)
open Function (update)
variable {A L S : Type}

/-- A single fence distinguishes the unencoded tail of a private stack from its
logical bottom. The next operation may freely inspect (or pop) an empty stack. -/
def seedFences (p r : Ports A) (entry : Labels L) : Stmt A L S :=
  .push p (fun _ => none) (.push r (fun _ => none) (.goto (fun _ => entry)))

def fenceBank [DecidableEq A] (p r : Ports A) (bank : Ports A → List Symbol) : Ports A → List Symbol :=
  update (update bank p (none::bank p)) r (none::bank r)

private theorem ready_on_other [DecidableEq A] (ports : Fin 7 ↪ Ports A) (l : Labels L) (host : S)
    (amb : Ports A → List Symbol) (b a i q : ℕ) (p : Ports A) (disjoint : ∀ j, p ≠ ports j) :
    (readyBank ports l host amb b a i q).stk p = amb p := by
  simp [readyBank,RowPrecisionMachine.atRow,UnaryProduct.config,StoredFrames.atField,StoredFrames.tapes,disjoint]

private theorem ready_set [DecidableEq A] (ports : Fin 7 ↪ Ports A) (l : Labels L) (host : S)
    (amb : Ports A → List Symbol) (b a i q : ℕ) (p : Ports A) (disjoint : ∀ j, p ≠ ports j)
    (xs : List Symbol) :
    (readyBank ports l host (update amb p xs) b a i q).stk =
    update (readyBank ports l host amb b a i q).stk p xs := by
  funext k
  by_cases h : k = p
  · subst k
    simp [ready_on_other ports l host _ b a i q p disjoint]
  · simp [readyBank,RowPrecisionMachine.atRow,UnaryProduct.config,StoredFrames.atField,StoredFrames.tapes,
      Function.update_apply,h]

/-- Install the fences on the actual bank before constructing the row and precision.
No constraints on the old tails are needed. Both destination ports are caller-owned
and disjoint from all seven preserved J.5 scheduler ports. -/
theorem fenced_ready_runs [DecidableEq A] (ports : Fin 7 ↪ Ports A) (layout : Fin 5 ↪ Ports A)
    (atIndex : layout 0 = ports 6) (atPrecision : layout 1 = ports 5) (scratch : layout 2 = ports 2)
    (rowFree : ∀ j, layout 3 ≠ ports j) (qFree : ∀ j, layout 4 ≠ ports j)
    (entry : Labels L) (pc : Fin 16 → Labels L) (done bad : Labels L) (table : Labels L → Stmt A L S)
    (seed : table entry = seedFences (layout 3) (layout 4) (pc 0))
    (code : ∀ j, table (pc j) = block layout pc done bad j)
    (host : S) (ambient : Ports A → List Symbol) (b a i q : ℕ) :
    let src := readyBank ports entry host ambient b a i q
    let tail := fenceBank (layout 3) (layout 4) src.stk
    Runs (TM2.step table) src
      ⟨some done,(none,host),installedBank layout tail (encode i) (encode q)⟩
      (6*((encode i).length+(encode q).length)+31) := by
  let p := layout 3
  let r := layout 4
  have ne : r ≠ p := fun e => (by decide : (4 : Fin 5) ≠ 3) (layout.injective e)
  let start := readyBank ports entry host ambient b a i q
  let am := fenceBank p r ambient
  let mid := readyBank ports (pc 0) host am b a i q
  have me : mid.stk = fenceBank p r start.stk := by
    dsimp only [mid,am,fenceBank]
    rw [ready_set ports _ _ _ _ _ _ _ r qFree,ready_set ports _ _ _ _ _ _ _ p rowFree]
    simp only [start,ready_on_other ports _ host ambient b a i q p rowFree,
      ready_on_other ports _ host ambient b a i q r qFree]
    rfl
  have one : Runs (TM2.step table) start mid 1 := by
    have stkl : TM2.step table start = some (⟨some (pc 0),(none,host),fenceBank p r start.stk⟩ : Config A L S) := by
      change some (TM2.stepAux (table entry) (none,host) start.stk) = _
      simp [seed,seedFences,TM2.stepAux,p,r,ne,fenceBank]
    change TM2.step table start = some mid
    rw [stkl,← me]
    rfl
  have after := block_runs ports layout atIndex atPrecision scratch pc done bad table code host am b a i q
  change Runs _ mid _ _ at after
  have h := RowPrecisionMachine.thenRun _ one after
  change Runs _ start ⟨some done,(none,host),installedBank layout mid.stk (encode i) (encode q)⟩ _ at h
  rw [me] at h
  convert h using 1
  omega

end CoconutDecember.PEJ11PositionMachineTime.J5Adapter

namespace CoconutDecember.PEJ11PositionMachineTime.J5Adapter.CursorCode

open Turing PEJ3ScoreTape PEJ5WindowMachineTime
open PEJ5WindowMachineTime.EntryMachine (Ports Labels Symbol Config Stmt)
open PEJ5WindowMachineTime.MachineCost (Runs)
open Function (update)
variable {A L S K : Type}

inductive Instr (K L : Type) where
  | goto (l : L)
  | push (k : K) (c : Cell) (rest : Instr K L)
  | read (consume : Bool) (k : K) (next : Option Cell → Instr K L)

def Fence (suffix : List Symbol) : Prop := suffix = [] ∨ ∃ tail, suffix = none :: tail

def memory (data : Ports A → List Cell) (suffix : Ports A → List Symbol) : Ports A → List Symbol :=
  fun p => cellsCode (data p) ++ suffix p

def eval [DecidableEq A] (ports : K → Ports A) :
    Instr K (Labels L) → (Ports A → List Cell) → Labels L × (Ports A → List Cell)
  | .goto l, data => (l,data)
  | .push j c f, data => eval ports f (update data (ports j) (c :: data (ports j)))
  | .read del j f, data =>
    let xs := data (ports j)
    eval ports (f xs.head?) (if del then update data (ports j) xs.tail else data)

private def pushCode (p : Ports A) (c : Cell) (next : Stmt A L S) : Stmt A L S :=
  let (a,b,d) := codeBits c
  .push p (fun _ => some d) (.push p (fun _ => some b) (.push p (fun _ => some a) next))

private def popBranch (p : Ports A) (yes no : Stmt A L S) : Stmt A L S :=
  .pop p (fun r s => (s,r.2)) (.branch (fun r => r.1 == some (some true)) yes no)

private def clear (next : Stmt A L S) : Stmt A L S := .load (fun r => (none,r.2)) next

/-- Fixed three-bit dispatch. A raw none fence or the physical bottom is left in place. -/
private def readCode (p : Ports A) (del : Bool) (f : Option Cell → Stmt A L S) : Stmt A L S :=
  let yield := fun (c : Cell) => clear (if del then f (some c) else pushCode p c (f (some c)))
  .peek p (fun r s => (s,r.2)) <| .branch (fun r => r.1.join.isSome)
    (popBranch p
      (popBranch p (popBranch p (yield (.bit true)) (yield (.bit false)))
        (popBranch p (yield (.sign true)) (yield (.sign false))))
      (popBranch p (popBranch p .halt (yield .endRows))
        (popBranch p (yield .stop) (yield .origin))))
    (clear (f none))

def compile (ports : K → Ports A) : Instr K (Labels L) → Stmt A L S
  | .goto l => .goto (fun _ => l)
  | .push j c f => pushCode (ports j) c (compile ports f)
  | .read del j f => readCode (ports j) del (fun c => compile ports (f c))

section
variable [DecidableEq A] (p : Ports A) (host : S) (bank : Ports A → List Symbol)
private theorem write_spec (c : Cell) (f : Stmt A L S) :
    TM2.stepAux (pushCode p c f) (none,host) bank =
      TM2.stepAux f (none,host) (update bank p (cellCode c ++ bank p)) := by
  simp [pushCode,cellCode,TM2.stepAux]

private theorem read_some (del : Bool) (c : Cell) (zs : List Symbol)
    (f : Option Cell → Stmt A L S) :
    TM2.stepAux (readCode p del f) (none,host) (update bank p (cellCode c ++ zs)) =
      TM2.stepAux (f (some c)) (none,host) (update bank p (if del then zs else cellCode c ++ zs)) := by
  cases del <;> cases c with
  | sign b | bit b =>
    cases b <;> simp [readCode,popBranch,clear,pushCode,cellCode,codeBits,TM2.stepAux]
  | _ => simp [readCode,popBranch,clear,pushCode,cellCode,codeBits,TM2.stepAux]

private theorem read_none (del : Bool) (zs : List Symbol) (h : Fence zs)
    (f : Option Cell → Stmt A L S) :
    TM2.stepAux (readCode p del f) (none,host) (update bank p zs) =
      TM2.stepAux (f none) (none,host) (update bank p zs) := by
  rcases h with rfl | ⟨tail,rfl⟩ <;> simp [readCode,clear,TM2.stepAux]

end

private theorem memory_update [DecidableEq A] (data : Ports A → List Cell) (tail : Ports A → List Symbol)
    (p : Ports A) (xs : List Cell) :
    memory (update data p xs) tail = update (memory data tail) p (cellsCode xs ++ tail p) := by
  funext q
  by_cases h : q = p <;> simp [memory,h]

private theorem auxiliary [DecidableEq A] (ports : K → Ports A)
    (tail : Ports A → List Symbol) (safe : ∀ j, Fence (tail (ports j))) (host : S)
    (op : Instr K (Labels L)) (data : Ports A → List Cell) :
    let (label,after) := eval ports op data
    TM2.stepAux (compile ports op) (none,host) (memory data tail) =
      (⟨some label,(none,host),memory after tail⟩ : Config A L S) := by
  induction op generalizing data with
  | goto l => rfl
  | push j c f ih =>
    simp only [compile,eval,write_spec]
    rw [← ih (update data (ports j) (c :: data (ports j))),memory_update]
    simp [memory,cellsCode,List.append_assoc]
  | read del j f ih =>
    let p := ports j
    let bs := memory data tail
    have hb : update bs p (cellsCode (data p) ++ tail p) = bs := Function.update_eq_self p bs
    change TM2.stepAux (readCode p del (fun c => compile ports (f c))) (none,host) bs = _
    conv_lhs => rw [← hb]
    change _ = (let st : Labels L × (Ports A → List Cell) := eval ports (f (data p).head?) (if del then update data p (data p).tail else data); (⟨some st.1,(none,host),memory st.2 tail⟩ : Config A L S))
    cases hx : data p with
    | nil =>
      rw [show cellsCode [] ++ tail p = tail p by rfl,read_none p host bs del _ (safe j)]
      have hm : update bs p (tail p) = bs := by simpa [hx,cellsCode] using hb
      have hd : update data p [] = data := hx ▸ Function.update_eq_self p data
      rw [show update bs p (tail (ports j)) = bs from hm]
      simp only [List.head?_nil,List.tail_nil,hd,ite_self]
      exact ih none data
    | cons c xs =>
      rw [show cellsCode (c::xs) ++ tail p = cellCode c ++ (cellsCode xs ++ tail p) by
        simp [cellsCode,List.append_assoc],read_some]
      cases del with
      | true =>
        simpa only [if_true,List.head?_cons,List.tail_cons,memory_update] using ih (some c) (update data p xs)
      | false =>
        simp only [Bool.false_eq_true,if_false,List.head?_cons,List.tail_cons]
        have hm : update bs p (cellCode c ++ (cellsCode xs ++ tail p)) = bs := by
          simpa [hx,cellsCode,List.append_assoc] using hb
        rw [hm]
        exact ih (some c) data

/-- Each fixed finite instruction tree elaborates to one genuine TM2 instruction.
All branching is on either an empty top or one of seven concrete Cell symbols. -/
theorem step_runs [DecidableEq A] (ports : K → Ports A) (table : Labels L → Stmt A L S)
    (entry : Labels L) (op : Instr K (Labels L)) (code : table entry = compile ports op)
    (data : Ports A → List Cell) (tail : Ports A → List Symbol)
    (safe : ∀ j, Fence (tail (ports j))) (host : S) :
    let (label,after) := eval ports op data
    Runs (TM2.step table) ⟨some entry,(none,host),memory data tail⟩
      ⟨some label,(none,host),memory after tail⟩ 1 := by
  simpa [Runs,TM2.step,code] using auxiliary ports tail safe host op data

end CoconutDecember.PEJ11PositionMachineTime.J5Adapter.CursorCode

namespace CoconutDecember.PEJ11PositionMachineTime.J5Adapter.CursorCode

open Turing PEJ3ScoreTape PEJ5WindowMachineTime
open PEJ5WindowMachineTime.EntryMachine (Ports Labels Symbol Config Stmt)
open PEJ5WindowMachineTime.MachineCost (Runs)
open Function (update)
variable {A L S K : Type}

def peek (k : K) (f : Option Cell → Instr K L) : Instr K L := .read false k f
def transfer (source target : K) (next bad : Instr K L) : Instr K L :=
  .read true source fun
    | none => bad
    | some c => .push target c next

def writeRight (left right : K) (c : Cell) (next : Instr K L) : Instr K L :=
  .read true right fun _ => .push left c next

def writeStay (right : K) (c : Cell) (next : Instr K L) : Instr K L :=
  .read true right fun _ => .push right c next

def physicalView (data : Ports A → List Cell) (left right : Ports A) : Cursor :=
  ⟨data left,data right⟩

theorem eval_peek [DecidableEq A] (ports : K → Ports A) (k : K) (f : Option Cell → Instr K (Labels L))
    (data : Ports A → List Cell) :
    eval ports (peek k f) data = eval ports (f (data (ports k)).head?) data := rfl

theorem eval_transfer [DecidableEq A] (ports : K → Ports A) (from_ to_ : K)
    (apart : ports to_ ≠ ports from_) (next bad : Instr K (Labels L))
    (data : Ports A → List Cell) (c : Cell) (tail : List Cell) (h : data (ports from_) = c::tail) :
    eval ports (transfer from_ to_ next bad) data =
      eval ports next (update (update data (ports from_) tail) (ports to_) (c::data (ports to_))) := by
  simp [transfer,eval,h,apart]

theorem eval_transfer_empty [DecidableEq A] (ports : K → Ports A) (from_ to_ : K)
    (next bad : Instr K (Labels L)) (data : Ports A → List Cell) (h : data (ports from_) = []) :
    eval ports (transfer from_ to_ next bad) data = eval ports bad data := by
  have eq : update data (ports from_) [] = data := h ▸ Function.update_eq_self (ports from_) data
  simp [transfer,eval,h,eq]

theorem eval_writeRight [DecidableEq A] (ports : K → Ports A) (left right : K)
    (apart : ports left ≠ ports right) (c : Cell) (next : Instr K (Labels L))
    (data : Ports A → List Cell) :
    let t := PEJ3TapeWrite.writeRight c (physicalView data (ports left) (ports right))
    eval ports (writeRight left right c next) data =
      eval ports next (update (update data (ports right) t.right) (ports left) t.left) := by
  simp [writeRight,eval,physicalView,PEJ3TapeWrite.writeRight,apart]

theorem eval_writeStay [DecidableEq A] (ports : K → Ports A) (right : K)
    (c : Cell) (next : Instr K (Labels L)) (data : Ports A → List Cell) :
    eval ports (writeStay right c next) data =
      eval ports next (update data (ports right) (c::(data (ports right)).tail)) := by
  simp [writeStay,eval]

abbrev Logical (A L : Type) := Labels L × (Ports A → List Cell)

def logicalStep [DecidableEq A] (ports : K → Ports A) (program : Labels L → Instr K (Labels L))
    (x : Logical A L) : Logical A L := eval ports (program x.1) x.2

def topConfig (host : S) (tail : Ports A → List Symbol) (x : Logical A L) : Config A L S :=
  ⟨some x.1,(none,host),memory x.2 tail⟩

/-- An externally specified abstract controller may use only its own installed
labels. Each verified local action costs exactly one genuine step on the same table. -/
theorem simulate_runs {X : Type} [DecidableEq A] (ports : K → Ports A)
    (table : Labels L → Stmt A L S) (tick : X → X) (view : X → Logical A L)
    (program : Labels L → Instr K (Labels L))
    (installed : ∀ x, table (view x).1 = compile ports (program (view x).1))
    (refines : ∀ x, logicalStep ports program (view x) = view (tick x))
    (tail : Ports A → List Symbol) (safe : ∀ j, Fence (tail (ports j))) (host : S) (n : ℕ) (x : X) :
    Runs (TM2.step table) (topConfig host tail (view x))
      (topConfig host tail (view (tick^[n] x))) n := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    have first := step_runs ports table (view x).1 (program (view x).1) (installed x)
      (view x).2 tail safe host
    change Runs _ (topConfig host tail (view x)) (topConfig host tail (logicalStep ports program (view x))) 1 at first
    rw [refines] at first
    simpa only [Function.iterate_succ_apply,Nat.add_comm 1] using
      RowPrecisionMachine.thenRun _ first (ih (tick x))

end CoconutDecember.PEJ11PositionMachineTime.J5Adapter.CursorCode

namespace CoconutDecember.PEJ11PositionMachineTime.J5Adapter.NativeTape

open PEJ3ScoreTape (Cell)
open PEJ3FixedStack.Physical (Tape)
open PEJ5WindowMachineTime.EntryMachine (Ports Labels)
open CursorCode (Instr eval)
open Function (update)
variable {K A L : Type}

def physCell : PEJ3FixedStack.Physical.Cell → Cell
  | .blank => .stop
  | .origin => .origin
  | .bit b => .bit b

def pairBank [DecidableEq A] (l r : Ports A) (base : Ports A → List Cell) (xs ys : List Cell) :=
  update (update base l xs) r ys

def install [DecidableEq A] (l r : Ports A) (base : Ports A → List Cell) (t : Tape) :=
  pairBank l r base (t.left.map physCell) (physCell t.current::t.right.map physCell)

def left (l r : K) (next : Instr K L) : Instr K L :=
  .read true l fun token => .push r (token.getD .stop) next

def right (l r : K) (next : Instr K L) : Instr K L :=
  .read true r fun here =>
    .push l (here.getD .stop) <| CursorCode.peek r fun
      | none => .push r .stop next
      | some _ => next

def write (r : K) (c : PEJ3FixedStack.Physical.Cell) (next : Instr K L) : Instr K L :=
  CursorCode.writeStay r (physCell c) next

def read (r : K) (f : PEJ3FixedStack.Physical.Cell → Instr K L) : Instr K L :=
  CursorCode.peek r fun
    | some (.bit b) => f (.bit b)
    | some .origin => f .origin
    | _ => f .blank

section
variable [DecidableEq A] (l r : Ports A) (ne : l ≠ r) (base : Ports A → List Cell)

include ne in
@[simp] theorem pair_left (x y : List Cell) : pairBank l r base x y l = x := by simp [pairBank,ne]
@[simp] theorem pair_right (x y : List Cell) : pairBank l r base x y r = y := by simp [pairBank]
include ne in
@[simp] theorem set_left (x y z : List Cell) :
    update (pairBank l r base x y) l z = pairBank l r base z y := by
  funext j
  by_cases h : j = l <;> by_cases g : j = r <;> simp_all [pairBank]
@[simp] theorem set_right (x y z : List Cell) :
    update (pairBank l r base x y) r z = pairBank l r base x z := by simp [pairBank]
@[simp] theorem install_right (t : Tape) : install l r base t r = physCell t.current::t.right.map physCell := by
  simp [install]
include ne in
@[simp] theorem install_left (t : Tape) : install l r base t l = t.left.map physCell := by simp [install,ne]

end

section
variable [DecidableEq A] (ports : K → Ports A) (l r : K) (ne : ports l ≠ ports r)
    (base : Ports A → List Cell) (t : Tape)
include ne in
theorem left_eval (next : Instr K (Labels L)) :
    eval ports (left l r next) (install (ports l) (ports r) base t) =
      eval ports next (install (ports l) (ports r) base t.moveLeft) := by
  obtain ⟨tl,cur,tr⟩ := t
  cases tl <;> simp [left,eval,install,Tape.moveLeft,physCell,ne]

include ne in
theorem right_eval (next : Instr K (Labels L)) :
    eval ports (right l r next) (install (ports l) (ports r) base t) =
      eval ports next (install (ports l) (ports r) base t.moveRight) := by
  obtain ⟨tl,cur,tr⟩ := t
  cases tr <;> simp [right,CursorCode.peek,eval,install,Tape.moveRight,physCell,ne]

theorem write_eval (c : PEJ3FixedStack.Physical.Cell) (next : Instr K (Labels L)) :
    eval ports (write r c next) (install (ports l) (ports r) base t) =
      eval ports next (install (ports l) (ports r) base (t.write c)) := by
  simp [write,CursorCode.writeStay,eval,install,Tape.write]

theorem read_eval (f : PEJ3FixedStack.Physical.Cell → Instr K (Labels L)) :
    eval ports (read r f) (install (ports l) (ports r) base t) =
      eval ports (f t.current) (install (ports l) (ports r) base t) := by
  obtain ⟨tl,cur,tr⟩ := t
  cases cur <;> simp [read,CursorCode.peek,eval,physCell]

end
end CoconutDecember.PEJ11PositionMachineTime.J5Adapter.NativeTape

namespace CoconutDecember.PEJ11PositionMachineTime.J5Adapter.ReserveMachine

open Turing PEJ3ScoreTape PEJ5WindowMachineTime
open PEJ5WindowMachineTime.EntryMachine (Ports Labels Symbol Config Stmt)
open PEJ5WindowMachineTime.MachineCost (Runs)
open PEJ3FixedStack.Call (run)
open PEJ3FixedTape.ThresholdSearch (frame)
open CursorCode (Instr eval compile)
open Precision.Reserve (Phase State tick)
open Function (update)
variable {A L S : Type}

/-- Stack pairs 0/1 and 2/3 carry target and denominator, respectively. -/
def code (pc : Phase → Labels L) : Phase → Instr (Fin 4) (Labels L)
  | .entry => CursorCode.peek 1 fun
    | some (.sign false) => CursorCode.transfer 1 0 (.goto (pc .count)) (.goto (pc .fail))
    | _ => .goto (pc .fail)
  | .count => CursorCode.peek 2 fun
    | none => CursorCode.peek 1 fun
      | some (.bit _) => CursorCode.transfer 1 0 (.push 3 .origin (.goto (pc .count))) (.goto (pc .fail))
      | some .stop => .goto (pc .back)
      | _ => .goto (pc .fail)
    | _ => .goto (pc .fail)
  | .back => CursorCode.peek 0 fun
    | some (.bit _) => CursorCode.transfer 0 1 (.goto (pc .back)) (.goto (pc .fail))
    | some (.sign false) => CursorCode.transfer 0 1 (.goto (pc .restore)) (.goto (pc .fail))
    | _ => .goto (pc .fail)
  | .restore => CursorCode.peek 3 fun
    | some .origin => CursorCode.transfer 3 2 (.goto (pc .restore)) (.goto (pc .fail))
    | some (.sign false) => .goto (pc .halt)
    | _ => .goto (pc .fail)
  | .halt => .goto (pc .halt)
  | .fail => .goto (pc .fail)

def bankOf [DecidableEq A] (p : Fin 4 ↪ Ports A) (base : Ports A → List Cell)
    (tl tr bl br : List Cell) (j : Ports A) : List Cell :=
  if j = p 0 then tl else if j = p 1 then tr else if j = p 2 then bl else if j = p 3 then br else base j

def data [DecidableEq A] (p : Fin 4 ↪ Ports A) (base : Ports A → List Cell)
    (s : State) : Ports A → List Cell := bankOf p base s.target.left s.target.right s.base.left s.base.right

section
variable [DecidableEq A] (p : Fin 4 ↪ Ports A) (base : Ports A → List Cell)

omit [DecidableEq A] in
private theorem apart {j k : Fin 4} (hn : j ≠ k) : p j ≠ p k := fun e => hn (p.injective e)

private theorem gets (tl tr bl br : List Cell) :
    let s := bankOf p base tl tr bl br
    s (p 0) = tl ∧ s (p 1) = tr ∧ s (p 2) = bl ∧ s (p 3) = br := by
  simp [bankOf,apart p]

private theorem sets (tl tr bl br x : List Cell) :
    let s := bankOf p base tl tr bl br
    update s (p 0) x = bankOf p base x tr bl br ∧
    update s (p 1) x = bankOf p base tl x bl br ∧
    update s (p 2) x = bankOf p base tl tr x br ∧
    update s (p 3) x = bankOf p base tl tr bl x := by
  dsimp only
  refine ⟨?_,?_,?_,?_⟩ <;> funext j <;>
    by_cases h0 : j = p 0 <;> by_cases h1 : j = p 1 <;>
    by_cases h2 : j = p 2 <;> by_cases h3 : j = p 3 <;> simp_all [bankOf]

@[local simp] private theorem get0 (tl tr bl br : List Cell) : bankOf p base tl tr bl br (p 0) = tl := (gets p base tl tr bl br).1
@[local simp] private theorem get1 (tl tr bl br : List Cell) : bankOf p base tl tr bl br (p 1) = tr := (gets p base tl tr bl br).2.1
@[local simp] private theorem get2 (tl tr bl br : List Cell) : bankOf p base tl tr bl br (p 2) = bl := (gets p base tl tr bl br).2.2.1
@[local simp] private theorem get3 (tl tr bl br : List Cell) : bankOf p base tl tr bl br (p 3) = br := (gets p base tl tr bl br).2.2.2
@[local simp] private theorem set0 (tl tr bl br x : List Cell) : update (bankOf p base tl tr bl br) (p 0) x = bankOf p base x tr bl br := (sets p base tl tr bl br x).1
@[local simp] private theorem set1 (tl tr bl br x : List Cell) : update (bankOf p base tl tr bl br) (p 1) x = bankOf p base tl x bl br := (sets p base tl tr bl br x).2.1
@[local simp] private theorem set2 (tl tr bl br x : List Cell) : update (bankOf p base tl tr bl br) (p 2) x = bankOf p base tl tr x br := (sets p base tl tr bl br x).2.2.1
@[local simp] private theorem set3 (tl tr bl br x : List Cell) : update (bankOf p base tl tr bl br) (p 3) x = bankOf p base tl tr bl x := (sets p base tl tr bl br x).2.2.2

theorem phase_spec (pc : Phase → Labels L) (s : State) :
    eval p (code pc s.phase) (data p base s) = (pc (tick s).phase,data p base (tick s)) := by
  obtain ⟨ph,⟨tl,tr⟩,⟨bl,br⟩⟩ := s
  cases ph <;> try rfl
  case entry =>
    cases tr with
    | nil => simp [code,tick,data,CursorCode.peek,eval]
    | cons c r =>
      cases c <;> (try rename_i b; cases b) <;>
        simp [code,tick,data,CursorCode.peek,CursorCode.transfer,eval]
  case count =>
    cases tr with
    | nil =>
      cases bl <;> simp [code,tick,data,CursorCode.peek,eval]
    | cons c r =>
      cases bl <;> cases c <;> (try rename_i b; cases b) <;>
        simp [code,tick,data,CursorCode.peek,CursorCode.transfer,eval]
  case back =>
    cases tl with
    | nil => simp [code,tick,data,CursorCode.peek,eval]
    | cons c r =>
      cases c <;> (try rename_i b; cases b) <;>
        simp [code,tick,data,CursorCode.peek,CursorCode.transfer,eval]
  case restore =>
    cases br with
    | nil => simp [code,tick,data,CursorCode.peek,eval]
    | cons c r =>
      cases c <;> (try rename_i b; cases b) <;>
        simp [code,tick,data,CursorCode.peek,CursorCode.transfer,eval]
end

def config [DecidableEq A] (p : Fin 4 ↪ Ports A) (base : Ports A → List Cell)
    (tail : Ports A → List Symbol) (host : S) (pc : Phase → Labels L) (s : State) : Config A L S :=
  ⟨some (pc s.phase),(none,host),CursorCode.memory (data p base s) tail⟩

theorem all_phases [DecidableEq A] (p : Fin 4 ↪ Ports A) (base : Ports A → List Cell)
    (tail : Ports A → List Symbol) (safe : ∀ j, CursorCode.Fence (tail (p j)))
    (host : S) (pc : Phase → Labels L) (table : Labels L → Stmt A L S)
    (installed : ∀ ph, table (pc ph) = compile p (code pc ph)) (n : ℕ) (s : State) :
    Runs (TM2.step table) (config p base tail host pc s) (config p base tail host pc (run tick n s)) n := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    have h := CursorCode.step_runs p table (pc s.phase) (code pc s.phase) (installed s.phase)
      (data p base s) tail safe host
    rw [phase_spec] at h
    simpa only [config,Nat.add_comm 1,run] using RowPrecisionMachine.thenRun _ h (ih (tick s))

theorem allocate_runs [DecidableEq A] (p : Fin 4 ↪ Ports A) (base : Ports A → List Cell)
    (tail : Ports A → List Symbol) (safe : ∀ j, CursorCode.Fence (tail (p j)))
    (host : S) (pc : Phase → Labels L) (table : Labels L → Stmt A L S)
    (installed : ∀ ph, table (pc ph) = compile p (code pc ph))
    (xs ys : List Bool) (xp xt yt : List Cell) :
    Runs (TM2.step table)
      (config p base tail host pc ⟨.entry,frame xs xp xt,frame ys [] yt⟩)
      (config p base tail host pc ⟨.halt,frame xs xp xt,frame ys (List.replicate xs.length .origin) yt⟩)
      (3*xs.length+4) := by
  simpa only [Precision.Reserve.allocate] using all_phases p base tail safe host pc table installed
    (3*xs.length+4) ⟨.entry,frame xs xp xt,frame ys [] yt⟩

end CoconutDecember.PEJ11PositionMachineTime.J5Adapter.ReserveMachine

namespace CoconutDecember.PEJ11PositionMachineTime.J5Adapter.Checks

open Turing PEJ5WindowMachineTime PEJ3ScoreTape
open PEJ5WindowMachineTime.EntryMachine (Ports Labels Symbol Config Stmt)
open PEJ3CacheRoundCodes (RationalWord encodeRational)

private def slots : Fin 7 ↪ Ports (Fin 9) :=
  ⟨fun j => .inr ⟨j.val,by omega⟩, by intro a b h; simpa only [Sum.inr.injEq, Fin.mk.injEq,Fin.val_inj] using h⟩

private def layout : Fin 5 ↪ Ports (Fin 9) :=
  ⟨fun j => .inr (![6,5,2,7,8] j),by decide⟩

private def pc (j : Fin 16) : Labels (Fin 18) := .inr ⟨j.val,by omega⟩
private def table : Labels (Fin 18) → Stmt (Fin 9) (Fin 18) Bool
  | .inr n => if h : n.val < 16 then block layout pc (.inr 16) (.inr 17) ⟨n.val,h⟩ else .halt
  | .inl _ => .halt

private def bank (_ : Ports (Fin 9)) : List Symbol := [none,some true,some false]

private def entryTest (i q : ℕ) : Bool := Id.run do
  let s := RowPrecisionMachine.readyBank slots (pc 0) true bank 5 2 i q
  let next := fun x : Option (Config (Fin 9) (Fin 18) Bool) => x.bind (TM2.step table)
  let ticks := 6*((PEJ3WeightEncode.encode i).length+(PEJ3WeightEncode.encode q).length)+30
  let some pre := next^[ticks-1] (some s) | return false
  let some fin := next (some pre) | return false
  let dst := installedBank layout s.stk (PEJ3WeightEncode.encode i) (PEJ3WeightEncode.encode q)
  return pre.l != some (.inr 16) && fin.l == some (.inr 16) && fin.var == s.var &&
    decide (∀ j, fin.stk j = dst j) && decide (∀ j, fin.stk (slots j) = s.stk (slots j))

private def rpc (j : Fin 5) : Labels (Fin 7) := .inr ⟨j.val,by omega⟩
private def retTable : Labels (Fin 7) → Stmt (Fin 9) (Fin 7) Bool
  | .inr n => if h : n.val < 5 then Return.block (layout 3) (layout 2) rpc (.inr 5) (.inr 6) ⟨n.val,h⟩ else .halt
  | .inl _ => .halt

private def exitTest (w : RationalWord) : Bool := Id.run do
  let suffix : List Symbol := [none,some true]
  let cs := encodeRational w
  let stk := Function.update (Function.update bank (layout 3) (cellsCode cs ++ suffix)) (layout 2) []
  let s : Config (Fin 9) (Fin 7) Bool := ⟨some (rpc 0),(none,true),stk⟩
  let next := fun x : Option (Config (Fin 9) (Fin 7) Bool) => x.bind (TM2.step retTable)
  let some pre := next^[2*cs.length] (some s) | return false
  let some fin := next (some pre) | return false
  let dst := Function.update stk (layout 3) (StoredFrames.wire cs ++ suffix)
  return pre.l != some (.inr 5) && fin.l == some (.inr 5) && fin.var == s.var &&
    decide (∀ j, fin.stk j = dst j)

#guard entryTest 0 0
#guard entryTest 5 0
#guard entryTest 0 16
#guard entryTest 7 13
#guard exitTest ⟨(false,[]),[true]⟩
#guard exitTest ⟨(true,[true,false,true]),[false,true]⟩

end CoconutDecember.PEJ11PositionMachineTime.J5Adapter.Checks

namespace CoconutDecember.PEJ11PositionMachineTime.J5Adapter.CursorCode.Checks

open Turing PEJ3ScoreTape PEJ5WindowMachineTime
open PEJ5WindowMachineTime.EntryMachine (Ports Labels Symbol Config Stmt)

private def address (b : Bool) : Ports (Fin 2) := .inr (if b then 1 else 0)
private def pc (b : Bool) : Labels Bool := .inr b

private def micro : Instr Bool (Labels Bool) :=
  peek true (fun seen => match seen with
    | some c => transfer true false
      (writeStay true (.sign false) (.push true c (.goto (pc true)))) (.goto (pc false))
    | none => writeRight false true .stop (.goto (pc true)))

private def runTest (xs tailRight : List Cell) (suffix : List Symbol) : Bool := Id.run do
  let data (k : Ports (Fin 2)) : List Cell := if k = address true then xs else tailRight
  let tail (k : Ports (Fin 2)) : List Symbol := if k = address true then suffix else [none,some false]
  let table : Labels Bool → Stmt (Fin 2) Bool Bool := fun l =>
    if l = pc false then compile address micro else .halt
  let start : Config (Fin 2) Bool Bool := ⟨some (pc false),(none,true),memory data tail⟩
  let some endCfg := TM2.step table start | return false
  let (label,expected) := eval address micro data
  return endCfg.l == some label && label == pc true && endCfg.var == start.var &&
    decide (∀ j, endCfg.stk j = memory expected tail j)

#guard runTest [] [.endRows] []
#guard runTest [] [] [none,some true]
#guard runTest [.origin,.stop] [.endRows] [none,some true]
#guard runTest [.sign true,.sign false] [.stop] []
#guard runTest [.bit true] [] [none]
#guard runTest [.bit false] [] []
#guard runTest [.sign false] [] []
#guard runTest [.stop] [] []
#guard runTest [.endRows] [] []
end CoconutDecember.PEJ11PositionMachineTime.J5Adapter.CursorCode.Checks

namespace CoconutDecember.PEJ11PositionMachineTime.J5Adapter.ReserveMachine.Checks

open Turing PEJ3ScoreTape PEJ5WindowMachineTime
open PEJ5WindowMachineTime.EntryMachine (Ports Labels Symbol Config Stmt)
open PEJ3FixedTape.ThresholdSearch (frame)
open Precision.Reserve (State Phase)

private def p : Fin 4 ↪ Ports (Fin 4) := ⟨Sum.inr,Sum.inr_injective⟩
private def labels (ph : Phase) : Labels Phase := .inr ph
private def table : Labels Phase → Stmt (Fin 4) Phase Bool
  | .inr ph => CursorCode.compile p (code labels ph)
  | .inl _ => .halt

private def probe (s out : State) (n : ℕ) : Bool := Id.run do
  let base := fun _ : Ports (Fin 4) => [.bit true, .stop]
  let tail : Ports (Fin 4) → List Symbol := fun _ => [none,some false]
  let x := config p base tail true labels s
  let y := config p base tail true labels out
  let next := fun st : Option (Config (Fin 4) Phase Bool) => st.bind (TM2.step table)
  let some fin := next^[n] (some x) | return false
  return decide (fin.l = y.l ∧ fin.var = y.var ∧ ∀ j,fin.stk j = y.stk j)

private def test (xs ys : List Bool) : Bool :=
  let target := frame xs [.origin] [.endRows]
  let base := frame ys [] [.endRows]
  let dst := frame ys (List.replicate xs.length .origin) [.endRows]
  probe ⟨.entry,target,base⟩ ⟨.halt,target,dst⟩ (3*xs.length+4)

#guard test [] []
#guard test [true,false,false] [true]
#guard test [false,true] [false,false,true]
#guard probe ⟨.entry,⟨[],[.sign true]⟩,⟨[],[]⟩⟩ ⟨.fail,⟨[],[.sign true]⟩,⟨[],[]⟩⟩ 1
#guard probe ⟨.count,⟨[],[.bit false]⟩,⟨[.stop],[]⟩⟩ ⟨.fail,⟨[],[.bit false]⟩,⟨[.stop],[]⟩⟩ 1
end CoconutDecember.PEJ11PositionMachineTime.J5Adapter.ReserveMachine.Checks

namespace CoconutDecember.PEJ11PositionMachine.Series.MicroBoundary

open PhysicalAdvance RunningGate PEJ3FixedTape PEJ3PhysicalHorner Micro
open PEJ3ScoreTape (Cursor Cell)
open PEJ3WeightEncode (encode)
open PEJ3BitSubtract (value)

private def bits : List Cell → Option Bits
  | .bit b::more => (bits more).map (b::·)
  | .stop::_ => some []
  | _ => none

private def read (c : Cursor) : Option ℕ := do
  let .origin::.sign false::xs := c.right | none
  return value (← bits xs)

private def frame (w : Bits) := Threshold.unsigned w [] []

private def observe : ℕ → Controller → ℕ → Option (ℕ × ℕ × ℕ × ℕ)
  | _,.done _ out,ticks => do
    return (← read (out.files .order),← read (out.files .num),← read (out.files .den),ticks)
  | 0,_,_ => none
  | lim+1,c,ticks => do
    let next ← cycle c
    observe lim next (ticks+1)

private def trial (u v d lim : ℕ) :=
  let w := Loop.stored u v 0 (fun _ => [])
  let phys : TapeState := ⟨frame ∘ w,Product.Banks.ofTapes (fun _ => PEJ3FixedStack.Physical.ofStack [])⟩
  let c := constants v u (encode d)
  let e : Extra Cursor := ⟨frame c.twiceVSq,frame c.tolerance,frame c.gap⟩
  observe lim (.beginRound true e phys) 0

#guard trial 1 5 1 1015 == none
#guard trial 1 5 1 1016 == some (0,0,1,1016)
#guard trial 1 2 9 2503 == some (1,2,2,2503)
#guard trial 1 2 10 5123 == some (2,26,24,5123)
#guard trial 1 2 50 5505 == some (2,26,24,5505)

end CoconutDecember.PEJ11PositionMachine.Series.MicroBoundary

namespace CoconutDecember.PEJ11PositionMachineTime.Prefix

open J5
open PEJ3ScoreTape (Cell Cursor encodeWord)
open PEJ3FixedTape.Threshold (unsigned)
open PEJ3BitSubtract (value)
open PEJ5WindowMachineTime.MachineCost (Runs)
open PEJ11PositionMachine.Series
open PhysicalAdvance (Files Words TapeState)
open RunningGate (Extra constants)
open Precision

structure SeriesEntry where
  twiceVSq : Cursor
  gap : Cursor
  files : Files

/-- Active multiplier banks and the dyadic cursor are removed from the
paused preparation state when the series controller takes ownership. -/
structure Saved (k : ℕ) where
  row : Cursor
  two : Cursor
  x : Cursor
  copy : Cursor
  coefficient : Cursor
  square : Cursor
  cube : Cursor
  q : Cursor
  magnitude : Cursor
  target : Cursor
  base : Cursor
  marks : Cursor
  side : Fin k → Cursor

inductive State (k : ℕ)
  | prepare (s : Preparation.State k) (r : SeriesEntry)
  | sum (s : Micro.Controller) (r : Saved k)

private def home (cur : Cursor) : Option Cursor :=
  match cur.left with
  | .origin :: p => some ⟨p,.origin :: cur.right⟩
  | _ => none

private def finished {k : ℕ} : Preparation.State k → Bool
  | .tolerance ⟨.search (.emit .halt),_,_,_,_,_,_,_⟩ _ => true
  | _ => false

def step {k : ℕ} : State k → Option (State k)
  | .prepare (.tolerance ⟨.search (.emit .halt),q,m,x,d,mk,p,side⟩ keep) e => do
    let tol ← home p
    return .sum (.beginRound true ⟨e.twiceVSq,tol,e.gap⟩ ⟨e.files,keep.banks⟩)
      ⟨keep.row,keep.two,keep.x,keep.copy,keep.coefficient,keep.square,keep.cube,q,m,x,d,mk,side⟩
  | .prepare s e => (Preparation.step s).map (.prepare · e)
  | .sum s r => (Micro.cycle s).map (.sum · r)

/-- The produced dyadic power and recycled banks are the very tapes
consumed by the unrestricted first-stop loop. No count cap is part of
this transition function. -/
theorem throughSeries {k : ℕ} (B C : ℚ) (hB : 1 < B) (hC : 0 < C) (i q : ℕ)
    (entry : SeriesEntry) (old : Words)
    (c : Preparation.State k) (endState : Reserved.State k) (keep : Preparation.Retained)
    (initTime : ℕ) (hprep : Runs Preparation.step c (.tolerance endState keep) initTime)
    (hend : endState.phase = .search (.emit .halt)) (pp pt : List Cell)
    (hp : endState.power = ⟨.origin :: pp, encodeWord (false,Dyadic.powerBits (peLogBits q (i+1) C)) ++ pt⟩) :
    let z := PELogSeries.argument B
    let tol := Dyadic.powerBits (peLogBits q (i+1) C)
    let R := PELogSeries.terms B hB (peLogBits q (i+1) C)
    PhysicalGate.At entry.twiceVSq (constants z.den z.num.toNat tol).twiceVSq →
    PhysicalGate.At entry.gap (constants z.den z.num.toNat tol).gap →
    PhysicalAdvance.Represents ⟨entry.files,keep.banks⟩ (Loop.stored z.num.toNat z.den 0 old) →
    ∃ time out fresh extra saved,
      time ≤ initTime + 1 + Micro.rowCoefficient B C * PEJ11PositionBudget.inputUnits i q ^ 5 ∧
      Runs step (.prepare c entry) (.sum (.done extra out) saved) time ∧
      PhysicalAdvance.Represents out (Loop.stored z.num.toNat z.den R fresh) ∧
      saved.row = keep.row ∧ saved.side = endState.side := by
  dsimp only
  intro hleft hright hstores
  let b := peLogBits q (i+1) C
  let z := PELogSeries.argument B
  let tol := Dyadic.powerBits b
  let ext : Extra Cursor := ⟨entry.twiceVSq,unsigned tol pp pt,entry.gap⟩
  let phys : TapeState := ⟨entry.files,keep.banks⟩
  let saved : Saved k :=
    ⟨keep.row,keep.two,keep.x,keep.copy,keep.coefficient,keep.square,keep.cube,
      endState.qCopy,endState.magnitude,endState.target,endState.base,endState.marks,endState.side⟩
  have hready : ext.ready (constants z.den z.num.toNat tol) := ⟨hleft,⟨pp,pt,rfl⟩,hright⟩
  have hlen : tol.length ≤ b+1 := by simp [tol,Dyadic.powerBits]
  obtain ⟨m,out,fresh,e,hm,hs,_,hout,_⟩ :=
    Micro.row_run B C hB hC i q tol old ext phys (Dyadic.powerBits_value b) hlen hready hstores
  have habsorb (s : Preparation.State k) (h : finished s = true) : Preparation.step s = some s := by
    cases s with
    | cubic c d => contradiction
    | tolerance p keep =>
      rcases p with ⟨phase,q,m,x,d,mark,power,side⟩
      cases phase with
      | scale a => contradiction
      | reserve a => contradiction
      | search a =>
        cases a with
        | compare a => contradiction
        | emit a => cases a <;> first | contradiction | rfl
  have lift (a b : Preparation.State k) (hn : ¬ finished a = true)
      (h : Preparation.step a = some b) :
      step (.prepare a entry) = some (.prepare b entry) := by
    cases a with
    | cubic c p => exact congrArg (Option.map (fun c : Preparation.State k => State.prepare c entry)) h
    | tolerance p keep =>
      rcases p with ⟨phase,q,m,x,d,mk,p,side⟩
      cases phase with
      | scale a => exact congrArg (Option.map (fun c : Preparation.State k => State.prepare c entry)) h
      | reserve a => exact congrArg (Option.map (fun c : Preparation.State k => State.prepare c entry)) h
      | search a =>
        cases a with
        | compare a => exact congrArg (Option.map (fun c : Preparation.State k => State.prepare c entry)) h
        | emit a => cases a <;> first | exact (hn rfl).elim | exact congrArg (Option.map (fun c : Preparation.State k => State.prepare c entry)) h
  obtain ⟨n,hn,hrp⟩ := FixedClock.liftUntil (g := step) (fun c : Preparation.State k => State.prepare c entry)
    (fun s => finished s = true) habsorb (by intro a b ha he; exact lift a b ha he) hprep
  have hswitch : step (.prepare (.tolerance endState keep) entry) =
      some (.sum (.beginRound true ext phys) saved) := by
    cases endState
    simp_all [step,home,ext,phys,saved,tol,b,unsigned,PEJ3FixedTape.Threshold.buffer]
  have hr := FixedClock.lift (g := step) (fun c : Micro.Controller => State.sum c saved)
    (by intro a b h; exact congrArg (Option.map (fun c : Micro.Controller => State.sum c saved)) h) hs
  refine ⟨n+1+m,out,fresh,e,saved,?_,FixedClock.join (FixedClock.join hrp (FixedClock.one hswitch)) hr,hout,rfl,rfl⟩
  omega

end CoconutDecember.PEJ11PositionMachineTime.Prefix

namespace CoconutDecember.PEJ11PositionMachineTime.J5Adapter.NativePhysical

open PEJ3ScoreTape (Cell)
open PEJ3FixedStack (Instruction Action)
open PEJ3FixedStack.Physical (Tape Phase Config)
open PEJ5WindowMachineTime.EntryMachine (Ports Labels)
open CursorCode (Instr eval)
open NativeTape (install physCell)

abbrev Address (σ : Type) := σ × Bool
abbrev Bank (A : Type) := Ports A → List Cell

variable {A L σ ρ : Type} [DecidableEq A] [DecidableEq σ]

structure Carries (ports : Address σ ↪ Ports A) (data : Bank A) (t : σ → Tape) : Prop where
  left : ∀ i, data (ports (i,false)) = (t i).left.map physCell
  right : ∀ i, data (ports (i,true)) = physCell (t i).current :: (t i).right.map physCell

omit [DecidableEq A] [DecidableEq σ] in
private theorem apart (ports : Address σ ↪ Ports A) (i : σ) :
    ports (i,false) ≠ ports (i,true) := fun e => by
  have := congrArg Prod.snd (ports.injective e)
  exact Bool.noConfusion this

omit [DecidableEq σ] in
private theorem same {ports : Address σ ↪ Ports A} {data : Bank A} {t : σ → Tape}
    (r : Carries ports data t) (i : σ) :
    install (ports (i,false)) (ports (i,true)) data (t i) = data := by
  unfold install NativeTape.pairBank
  rw [← r.left i, Function.update_eq_self, ← r.right i, Function.update_eq_self]

private theorem installed {ports : Address σ ↪ Ports A} {data : Bank A} {t : σ → Tape}
    (h : Carries ports data t) (i : σ) (z : Tape) :
    Carries ports (install (ports (i,false)) (ports (i,true)) data z) (Function.update t i z) := by
  constructor <;> intro j <;> by_cases e : j = i
  · subst j
    simp [install,NativeTape.pairBank,apart ports i]
  · have h₁ : ports (j,false) ≠ ports (i,true) := fun q => e (congrArg Prod.fst (ports.injective q))
    have h₂ : ports (j,false) ≠ ports (i,false) := fun q => e (congrArg Prod.fst (ports.injective q))
    simpa [install,NativeTape.pairBank,h₁,h₂,e] using h.left j
  · subst j
    simp [install,NativeTape.pairBank]
  · have h₁ : ports (j,true) ≠ ports (i,true) := fun q => e (congrArg Prod.fst (ports.injective q))
    have h₂ : ports (j,true) ≠ ports (i,false) := fun q => e (congrArg Prod.fst (ports.injective q))
    simpa [install,NativeTape.pairBank,h₁,h₂,e] using h.right j

omit [DecidableEq σ] in
private theorem outside (ports : Address σ ↪ Ports A) (data : Bank A) (i : σ) (t : Tape) (p : Ports A)
    (hp : ∀ a, p ≠ ports a) :
    install (ports (i,false)) (ports (i,true)) data t p = data p := by
  simp [install,NativeTape.pairBank,hp]

inductive Act where
  | left | right | write (c : PEJ3FixedStack.Physical.Cell) | hold

def Act.on : Act → Tape → Tape
  | .left => Tape.moveLeft
  | .right => Tape.moveRight
  | .write c => (·.write c)
  | .hold => id

def Act.code (i : σ) : Act → Instr (Address σ) (Labels L) → Instr (Address σ) (Labels L)
  | .left => NativeTape.left (i,false) (i,true)
  | .right => NativeTape.right (i,false) (i,true)
  | .write c => NativeTape.write (i,true) c
  | .hold => id

omit [DecidableEq σ] in
private theorem act_eval {ports : Address σ ↪ Ports A} {data : Bank A} {t : σ → Tape}
    (h : Carries ports data t) (i : σ) (p : Act) (next : Instr (Address σ) (Labels L)) :
    eval ports (p.code i next) data =
      eval ports next (install (ports (i,false)) (ports (i,true)) data (p.on (t i))) := by
  have h0 := same h i
  cases p with
  | left =>
    simpa [Act.code,Act.on,h0] using
      NativeTape.left_eval ports (i,false) (i,true) (apart ports i) data (t i) next
  | right =>
    simpa [Act.code,Act.on,h0] using
      NativeTape.right_eval ports (i,false) (i,true) (apart ports i) data (t i) next
  | write c =>
    simpa [Act.code,Act.on,h0] using
      NativeTape.write_eval ports (i,false) (i,true) data (t i) c next
  | hold => simp [Act.code,Act.on,h0]

def batch (f : σ → Act) : List σ → Instr (Address σ) (Labels L) → Instr (Address σ) (Labels L)
  | [], endCode => endCode
  | i::is, endCode => (f i).code i (batch f is endCode)

private theorem batch_eval {ports : Address σ ↪ Ports A} {data : Bank A} {t : σ → Tape}
    (h : Carries ports data t) (f : σ → Act) (is : List σ) (hn : is.Nodup) (endCode : Instr (Address σ) (Labels L)) :
    ∃ d, eval ports (batch f is endCode) data = eval ports endCode d ∧
      Carries ports d (fun i => if i ∈ is then (f i).on (t i) else t i) ∧
      ∀ p, (∀ a, p ≠ ports a) → d p = data p := by
  induction is generalizing data t with
  | nil =>
    exact ⟨data,rfl,by simpa using h,fun _ _ => rfl⟩
  | cons i is ih =>
    have hn' := List.nodup_cons.mp hn
    let data' := install (ports (i,false)) (ports (i,true)) data ((f i).on (t i))
    let t' := Function.update t i ((f i).on (t i))
    obtain ⟨d,hd,hr,ho⟩ := ih (installed h i _) hn'.2
    refine ⟨d,?_,?_,?_⟩
    · exact (act_eval h i (f i) (batch f is endCode)).trans hd
    · have eq : (fun j => if j ∈ is then (f j).on (t' j) else t' j) =
          (fun j => if j ∈ i::is then (f j).on (t j) else t j) := by
        funext j
        by_cases e : j=i
        · subst j
          simp [t',hn'.1]
        · simp [t',e]
      rw [← eq]
      exact hr
    · intro p hp
      exact (ho p hp).trans (outside ports data i _ p hp)

private def observations (list : List σ) (tops : σ → Option Bool)
    (k : (σ → Option Bool) → Instr (Address σ) (Labels L)) : Instr (Address σ) (Labels L) :=
  match list with
  | [] => k tops
  | i::rest => NativeTape.read (i,true) (fun c =>
    observations rest (Function.update tops i (PEJ3FixedStack.Physical.peekBit c)) k)

private theorem observations_eval {ports : Address σ ↪ Ports A} {data : Bank A} {t : σ → Tape}
    (h : Carries ports data t) (is : List σ) (tops : σ → Option Bool)
    (k : (σ → Option Bool) → Instr (Address σ) (Labels L)) :
    eval ports (observations is tops k) data =
      eval ports (k (fun i => if i ∈ is then PEJ3FixedStack.Physical.peekBit (t i).current else tops i)) data := by
  induction is generalizing tops with
  | nil => simp [observations]
  | cons i is ih =>
    rw [observations]
    have h0 := same h i
    have hs := NativeTape.read_eval ports (i,false) (i,true) data (t i)
      (fun c => observations is (Function.update tops i (PEJ3FixedStack.Physical.peekBit c)) k)
    rw [h0] at hs
    rw [hs,ih]
    congr 2
    funext j
    by_cases e : j = i <;> simp [e]

private def begin : Action → Act
  | .stay => .hold
  | .push bit => .write (.bit bit)
  | .pop => .left

private def finish : Action → Act
  | .stay => .hold
  | .push _ => .right
  | .pop => .write .blank

/-- Compile one synchronous physical tape tick into a finite TM2
statement. Each stock operation is expanded at a statically named bank. -/
def code (slots : List σ) (prog : Instruction σ ρ)
    (label : Phase σ ρ → Labels L) : Phase σ ρ → Instr (Address σ) (Labels L)
  | .ready c => batch (fun _ => .left) slots (.goto (label (.observe c)))
  | .observe c => observations slots (fun _ => none) (fun tops =>
      .goto (label (.restore ((prog c tops).map fun (r,acts) =>
        (r,fun i => PEJ3FixedStack.Physical.effective (acts i) (tops i))))))
  | .restore p => batch (fun _ => .right) slots (.goto (label (match p with
      | none => .reject
      | some (r,acts) => .begin r acts)))
  | .begin r acts => batch (begin ∘ acts) slots (.goto (label (.finish r acts)))
  | .finish r acts => batch (finish ∘ acts) slots (.goto (label (.ready r)))
  | .reject => .goto (label .reject)

theorem code_spec (ports : Address σ ↪ Ports A) (data : Bank A) (s : Config σ ρ)
    (h : Carries ports data s.tapes) (slots : List σ) (hn : slots.Nodup) (ha : ∀ i, i ∈ slots)
    (prog : Instruction σ ρ) (label : Phase σ ρ → Labels L) :
    let s' := PEJ3FixedStack.Physical.tick prog s
    ∃ out, eval ports (code slots prog label s.phase) data = (label s'.phase,out) ∧
      Carries ports out s'.tapes ∧ ∀ p, (∀ j, p ≠ ports j) → out p = data p := by
  rcases s with ⟨phase,tapes⟩
  cases phase with
  | ready r =>
    obtain ⟨d,he,hr,ho⟩ := batch_eval h (fun _ => .left) slots hn (.goto (label (.observe r)))
    exact ⟨d,he,by simpa [ha,Act.on,PEJ3FixedStack.Physical.tick] using hr,ho⟩
  | observe r =>
    have he := observations_eval h slots (fun _ => none) (fun tops =>
      .goto (label (.restore ((prog r tops).map fun (c,acts) =>
        (c,fun i => PEJ3FixedStack.Physical.effective (acts i) (tops i))))))
    simp only [ha,if_true] at he
    exact ⟨data,he,h,fun _ _ => rfl⟩
  | restore plan =>
    rcases plan with _ | ⟨r,acts⟩
    · obtain ⟨d,he,hr,ho⟩ := batch_eval h (fun _ => .right) slots hn (.goto (label .reject))
      exact ⟨d,he,by simpa [ha,Act.on,PEJ3FixedStack.Physical.tick] using hr,ho⟩
    · obtain ⟨d,he,hr,ho⟩ := batch_eval h (fun _ => .right) slots hn (.goto (label (.begin r acts)))
      exact ⟨d,he,by simpa [ha,Act.on,PEJ3FixedStack.Physical.tick] using hr,ho⟩
  | begin r acts =>
    obtain ⟨d,he,hr,ho⟩ := batch_eval h (begin ∘ acts) slots hn (.goto (label (.finish r acts)))
    have same (a : Action) (t : Tape) :
        (begin a).on t = PEJ3FixedStack.Physical.beginAction a t := by cases a <;> rfl
    exact ⟨d,he,by simpa [ha,same,PEJ3FixedStack.Physical.tick] using hr,ho⟩
  | finish r acts =>
    obtain ⟨d,he,hr,ho⟩ := batch_eval h (finish ∘ acts) slots hn (.goto (label (.ready r)))
    have same (a : Action) (t : Tape) :
        (finish a).on t = PEJ3FixedStack.Physical.finishAction a t := by cases a <;> rfl
    exact ⟨d,he,by simpa [ha,same,PEJ3FixedStack.Physical.tick] using hr,ho⟩
  | reject => exact ⟨data,rfl,h,fun _ _ => rfl⟩

open Turing TM2
open PEJ5WindowMachineTime.EntryMachine (Stmt Symbol)
open PEJ5WindowMachineTime.MachineCost (Runs)

/-- The six microphases of the physical stack program run through the
same installed host table. Each step reads only its own bank ports. -/
theorem native_runs {S : Type} (ports : Address σ ↪ Ports A) (slots : List σ)
    (hn : slots.Nodup) (ha : ∀ i, i ∈ slots) (prog : Instruction σ ρ)
    (label : Phase σ ρ → Labels L) (table : Labels L → Stmt A L S)
    (installed : ∀ p, table (label p) = CursorCode.compile ports (code slots prog label p))
    (suffix : Ports A → List Symbol) (safe : ∀ i, CursorCode.Fence (suffix (ports i))) (host : S)
    (clock : ℕ) (initial : PEJ3FixedStack.Physical.Config σ ρ) (data : Bank A)
    (h : Carries ports data initial.tapes) :
    let next := PEJ3FixedStack.Physical.execute prog clock initial
    ∃ out, Runs (TM2.step table)
      ⟨some (label initial.phase),(none,host),CursorCode.memory data suffix⟩
      ⟨some (label next.phase),(none,host),CursorCode.memory out suffix⟩ clock ∧
      Carries ports out next.tapes ∧ ∀ p, (∀ a, p ≠ ports a) → out p = data p := by
  induction clock generalizing initial data with
  | zero => exact ⟨data,rfl,h,fun _ _ => rfl⟩
  | succ n ih =>
    let mid := PEJ3FixedStack.Physical.tick prog initial
    obtain ⟨next,he,hr,hu⟩ := code_spec ports data initial h slots hn ha prog label
    have first := CursorCode.step_runs ports table (label initial.phase)
      (code slots prog label initial.phase) (installed _) data suffix safe host
    rw [he] at first
    obtain ⟨tail,ht,hrep,hkeep⟩ := ih mid next hr
    refine ⟨tail,?_,hrep,?_⟩
    · unfold Runs at *
      rw [Function.iterate_succ_apply,Option.bind_some]
      dsimp only at first
      rw [Function.iterate_one, Option.bind_some] at first
      rw [first]
      exact ht
    · intro p hp
      exact (hkeep p hp).trans (hu p hp)


end CoconutDecember.PEJ11PositionMachineTime.J5Adapter.NativePhysical

namespace CoconutDecember.PEJ11PositionMachineTime.J5Adapter.NativeSerial

open Turing
open PEJ3ScoreTape (Cell Cursor)
open PEJ5WindowMachineTime.EntryMachine (Ports Labels Symbol Config Stmt)
open PEJ5WindowMachineTime.MachineCost (Runs)
open PEJ3FixedStack.Physical (Tape)
open PEJ3FixedStack.Serialization
open PEJ3FixedStack.Call
open CursorCode (Instr eval compile)
open Function (update)
variable {K A L S : Type}

def loadCode (pc : Load.Phase → Labels L) : Load.Phase → Instr (Fin 4) (Labels L)
  | .origin => CursorCode.peek 1 fun
    | some .origin => CursorCode.transfer 1 0 (.goto (pc .sign)) (.goto (pc .fail))
    | _ => .goto (pc .fail)
  | .sign => CursorCode.peek 1 fun
    | some (.sign b) => CursorCode.transfer 1 0 (.goto (pc (.scan b))) (.goto (pc .fail))
    | _ => .goto (pc .fail)
  | .scan b => CursorCode.peek 1 fun
    | some (.bit _) => CursorCode.transfer 1 0 (.goto (pc (.scan b))) (.goto (pc .fail))
    | some .stop => .goto (pc (.back b))
    | _ => .goto (pc .fail)
  | .back b => CursorCode.transfer 0 1 (.goto (pc (.inspect b))) (.goto (pc .fail))
  | .inspect sign => CursorCode.peek 1 fun
    | some (.bit b) => NativeTape.write 3 (.bit b) (.goto (pc (.advance sign)))
    | some (.sign _) => CursorCode.transfer 0 1 (.goto (pc (.halt sign))) (.goto (pc .fail))
    | _ => .goto (pc .fail)
  | .advance sign => NativeTape.right 2 3 (.goto (pc (.back sign)))
  | .halt sign => .goto (pc (.halt sign))
  | .fail => .goto (pc .fail)

def emitCode (pc : Emit.Phase → Labels L) : Emit.Phase → Instr (Fin 4) (Labels L)
  | .origin sign => CursorCode.peek 1 fun
    | some .origin => CursorCode.transfer 1 0 (.goto (pc (.sign sign))) (.goto (pc .fail))
    | _ => .goto (pc .fail)
  | .sign sign => CursorCode.writeRight 0 1 (.sign sign) (.goto (pc .peek))
  | .peek => NativeTape.left 2 3 (.goto (pc .inspect))
  | .inspect => NativeTape.read 3 fun
    | .bit b => NativeTape.write 3 .blank (CursorCode.writeRight 0 1 (.bit b) (.goto (pc .peek)))
    | .origin => NativeTape.right 2 3 (.goto (pc .stop))
    | .blank => .goto (pc .fail)
  | .stop => CursorCode.writeRight 0 1 .stop (.goto (pc .rewindMove))
  | .rewindMove => CursorCode.transfer 0 1 (.goto (pc .rewindInspect)) (.goto (pc .fail))
  | .rewindInspect => CursorCode.peek 1 fun
    | some .origin => .goto (pc .halt)
    | some _ => .goto (pc .rewindMove)
    | none => .goto (pc .fail)
  | .halt => .goto (pc .halt)
  | .fail => .goto (pc .fail)

def clearCode (l r : K) (pc : Clear.Phase → Labels L) : Clear.Phase → Instr K (Labels L)
  | .left => NativeTape.left l r (.goto (pc .inspect))
  | .inspect => NativeTape.read r fun
    | .origin => NativeTape.right l r (.goto (pc .halt))
    | .bit _ => NativeTape.write r .blank (.goto (pc .left))
    | .blank => .goto (pc .fail)
  | .halt => .goto (pc .halt)
  | .fail => .goto (pc .fail)

def storage [DecidableEq A] (p : Fin 4 ↪ Ports A) (base : Ports A → List Cell)
    (tl tr : List Cell) (t : Tape) :=
  NativeTape.install (p 2) (p 3) (NativeTape.pairBank (p 0) (p 1) base tl tr) t

section
variable [DecidableEq A] (p : Fin 4 ↪ Ports A) (base : Ports A → List Cell)
omit [DecidableEq A] in
private theorem ne (a b : Fin 4) (h : a ≠ b) : p a ≠ p b := fun e => h (p.injective e)

@[local simp] private theorem left0 (x y : List Cell) (t : Tape) :
    storage p base x y t (p 0) = x := by simp [storage,NativeTape.install,NativeTape.pairBank]
@[local simp] private theorem right1 (x y : List Cell) (t : Tape) :
    storage p base x y t (p 1) = y := by simp [storage,NativeTape.install,NativeTape.pairBank]
@[local simp] private theorem set0 (x y z : List Cell) (t : Tape) :
    update (storage p base x y t) (p 0) z = storage p base z y t := by
  funext j
  by_cases h : j = p 0 <;> by_cases g : j = p 1 <;> by_cases a : j = p 2 <;> by_cases b : j = p 3 <;>
    simp_all [storage,NativeTape.install,NativeTape.pairBank]
@[local simp] private theorem set1 (x y z : List Cell) (t : Tape) :
    update (storage p base x y t) (p 1) z = storage p base x z t := by
  funext j
  by_cases h : j = p 0 <;> by_cases g : j = p 1 <;> by_cases a : j = p 2 <;> by_cases b : j = p 3 <;>
    simp_all [storage,NativeTape.install,NativeTape.pairBank]

@[local simp] private theorem moveL (x y : List Cell) (t : Tape) (f : Instr (Fin 4) (Labels L)) :
    eval p (NativeTape.left 2 3 f) (storage p base x y t) = eval p f (storage p base x y t.moveLeft) :=
  NativeTape.left_eval p 2 3 (ne p _ _ (by decide)) _ t f
@[local simp] private theorem moveR (x y : List Cell) (t : Tape) (f : Instr (Fin 4) (Labels L)) :
    eval p (NativeTape.right 2 3 f) (storage p base x y t) = eval p f (storage p base x y t.moveRight) :=
  NativeTape.right_eval p 2 3 (ne p _ _ (by decide)) _ t f
@[local simp] private theorem putB (x y : List Cell) (t : Tape) (c : PEJ3FixedStack.Physical.Cell) (f : Instr (Fin 4) (Labels L)) :
    eval p (NativeTape.write 3 c f) (storage p base x y t) = eval p f (storage p base x y (t.write c)) :=
  NativeTape.write_eval p 2 3 _ t c f
@[local simp] private theorem seeB (x y : List Cell) (t : Tape) (f : PEJ3FixedStack.Physical.Cell → Instr (Fin 4) (Labels L)) :
    eval p (NativeTape.read 3 f) (storage p base x y t) = eval p (f t.current) (storage p base x y t) :=
  NativeTape.read_eval p 2 3 _ t f

open private CoconutDecember.PEJ3FixedStack.Serialization.moveLeft CoconutDecember.PEJ3FixedStack.Serialization.Load.fail CoconutDecember.PEJ3FixedStack.Serialization.Emit.fail from PEJ3FramedHeadBitTime
attribute [local simp] CoconutDecember.PEJ3FixedStack.Serialization.moveLeft CoconutDecember.PEJ3FixedStack.Serialization.Load.fail CoconutDecember.PEJ3FixedStack.Serialization.Emit.fail

def loadView (pc : Load.Phase → Labels L) (c : Load.Config) : CursorCode.Logical A L :=
  (pc c.phase,storage p base c.cursor.left c.cursor.right c.bank)

local macro "load_simp" : tactic =>
  `(tactic| simp [loadView,loadCode,Load.tick,CursorCode.peek,CursorCode.transfer,eval])

theorem load_phase (pc : Load.Phase → Labels L) (c : Load.Config) :
    eval p (loadCode pc c.phase) (loadView p base pc c).2 = loadView p base pc (Load.tick c).1 := by
  obtain ⟨phase,⟨l,r⟩,t⟩ := c
  cases phase
  case origin | sign | scan => cases r <;> (try rename_i cell rest; cases cell) <;> load_simp
  case back => cases l <;> load_simp
  case inspect => cases r <;> (try rename_i cell rest; cases cell) <;> cases l <;> load_simp
  case advance | halt | fail => load_simp

def emitView (pc : Emit.Phase → Labels L) (c : Emit.Config) : CursorCode.Logical A L :=
  (pc c.phase,storage p base c.cursor.left c.cursor.right c.bank)

local macro "emit_simp" : tactic =>
  `(tactic| simp [emitView,emitCode,Emit.tick,CursorCode.peek,CursorCode.transfer,CursorCode.writeRight,
    PEJ3TapeWrite.writeRight,eval])

theorem emit_phase (pc : Emit.Phase → Labels L) (c : Emit.Config) :
    eval p (emitCode pc c.phase) (emitView p base pc c).2 = emitView p base pc (Emit.tick c).1 := by
  obtain ⟨phase,⟨l,r⟩,t⟩ := c
  cases phase
  case origin | rewindInspect => cases r <;> (try rename_i cell rest; cases cell) <;> emit_simp
  case sign | stop | halt | fail | peek => emit_simp
  case inspect =>
    obtain ⟨x,c,y⟩ := t
    cases c <;> emit_simp
  case rewindMove => cases l <;> emit_simp

end

def clearView [DecidableEq A] (l r : Ports A) (base : Ports A → List Cell) (pc : Clear.Phase → Labels L)
    (s : Clear.Config) : CursorCode.Logical A L := (pc s.phase,NativeTape.install l r base s.tape)

theorem clear_phase [DecidableEq A] (ports : K → Ports A) (l r : K) (ne : ports l ≠ ports r)
    (base : Ports A → List Cell) (pc : Clear.Phase → Labels L) (s : Clear.Config) :
    eval ports (clearCode l r pc s.phase) (clearView (ports l) (ports r) base pc s).2 =
      clearView (ports l) (ports r) base pc (Clear.tick s) := by
  obtain ⟨phase,⟨tl,c,tr⟩⟩ := s
  cases phase <;> cases c <;> simp [clearView,clearCode,Clear.tick,NativeTape.left_eval _ _ _ ne,
    NativeTape.right_eval _ _ _ ne,NativeTape.write_eval,NativeTape.read_eval,eval]

private theorem lift_runs {X P : Type} [DecidableEq A] (ports : K → Ports A)
    (ph : X → P) (tick : X → X) (view : X → CursorCode.Logical A L)
    (label : P → Labels L) (hlabel : ∀ x, (view x).1 = label (ph x))
    (program : P → Instr K (Labels L)) (table : Labels L → Stmt A L S)
    (installed : ∀ b, table (label b) = compile ports (program b))
    (spec : ∀ x, eval ports (program (ph x)) (view x).2 = view (tick x))
    (tail : Ports A → List Symbol) (safe : ∀ j, CursorCode.Fence (tail (ports j)))
    (host : S) (n : ℕ) (x : X) :
    Runs (TM2.step table) (CursorCode.topConfig host tail (view x))
      (CursorCode.topConfig host tail (view (run tick n x))) n := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    have one := CursorCode.step_runs ports table (view x).1 (program (ph x))
      ((hlabel x) ▸ installed (ph x)) (view x).2 tail safe host
    rw [spec] at one
    simpa only [CursorCode.topConfig,Nat.add_comm 1,run] using
      PEJ5WindowMachineTime.RowPrecisionMachine.thenRun _ one (ih (tick x))

theorem load_runs [DecidableEq A] (p : Fin 4 ↪ Ports A) (base : Ports A → List Cell)
    (pc : Load.Phase → Labels L) (table : Labels L → Stmt A L S)
    (installed : ∀ b, table (pc b) = compile p (loadCode pc b))
    (tail : Ports A → List Symbol) (safe : ∀ j, CursorCode.Fence (tail (p j)))
    (host : S) (n : ℕ) (x : Load.Config) :
    Runs (TM2.step table) (CursorCode.topConfig host tail (loadView p base pc x))
      (CursorCode.topConfig host tail (loadView p base pc (run (fun c => (Load.tick c).1) n x))) n :=
  lift_runs p Load.Config.phase _ _ pc (fun _ => rfl) _ table installed (load_phase p base pc) tail safe host n x

theorem emit_runs [DecidableEq A] (p : Fin 4 ↪ Ports A) (base : Ports A → List Cell)
    (pc : Emit.Phase → Labels L) (table : Labels L → Stmt A L S)
    (installed : ∀ b, table (pc b) = compile p (emitCode pc b))
    (tail : Ports A → List Symbol) (safe : ∀ j, CursorCode.Fence (tail (p j)))
    (host : S) (n : ℕ) (x : Emit.Config) :
    Runs (TM2.step table) (CursorCode.topConfig host tail (emitView p base pc x))
      (CursorCode.topConfig host tail (emitView p base pc (run (fun c => (Emit.tick c).1) n x))) n :=
  lift_runs p Emit.Config.phase _ _ pc (fun _ => rfl) _ table installed (emit_phase p base pc) tail safe host n x

theorem clear_runs [DecidableEq A] (p : K → Ports A) (l r : K) (ne : p l ≠ p r)
    (base : Ports A → List Cell) (pc : Clear.Phase → Labels L) (table : Labels L → Stmt A L S)
    (installed : ∀ b, table (pc b) = compile p (clearCode l r pc b))
    (tail : Ports A → List Symbol) (safe : ∀ j, CursorCode.Fence (tail (p j)))
    (host : S) (n : ℕ) (x : Clear.Config) :
    Runs (TM2.step table) (CursorCode.topConfig host tail (clearView (p l) (p r) base pc x))
      (CursorCode.topConfig host tail (clearView (p l) (p r) base pc (run Clear.tick n x))) n :=
  lift_runs p Clear.Config.phase _ _ pc (fun _ => rfl) _ table installed (clear_phase p l r ne base pc)
    tail safe host n x

end CoconutDecember.PEJ11PositionMachineTime.J5Adapter.NativeSerial

namespace CoconutDecember.PEJ11PositionMachineTime.J5Adapter.Native

open PEJ3ScoreTape (Cell Cursor)
open PEJ5WindowMachineTime.EntryMachine (Ports Labels Symbol Config Stmt)
open PEJ5WindowMachineTime.MachineCost (Runs)
open CursorCode (Instr Fence memory compile)
open Function (update)
variable {A L S K : Type}

/-- A local stack action has no access to the surrounding memory. -/
def eval [DecidableEq K] {T : Type} : Instr K T → (K → List Cell) → T × (K → List Cell)
  | .goto l, data => (l,data)
  | .push j c f, data => eval f (update data j (c::data j))
  | .read del j f, data =>
    eval (f (data j).head?) (if del then update data j (data j).tail else data)

noncomputable def image (p : K ↪ Ports A) (base : Ports A → List Cell) (localBank : K → List Cell)
    (j : Ports A) : List Cell := by
  classical
  exact if h : ∃ k, p k = j then localBank h.choose else base j

@[simp] theorem image_at (p : K ↪ Ports A) (base : Ports A → List Cell) (localBank : K → List Cell)
    (k : K) : image p base localBank (p k) = localBank k := by
  classical
  unfold image
  split
  next h => rw [p.injective h.choose_spec]
  next h => exact (h ⟨k,rfl⟩).elim

@[simp] theorem image_set [DecidableEq A] [DecidableEq K] (p : K ↪ Ports A)
    (base : Ports A → List Cell) (w : K → List Cell) (k : K) (s : List Cell) :
    update (image p base w) (p k) s = image p base (update w k s) := by
  classical
  funext j
  by_cases h : ∃ t, p t = j
  · obtain ⟨t,rfl⟩ := h
    by_cases ht : t=k
    · subst t; simp
    · simp [ht]
  · have hn : j ≠ p k := fun hz => h ⟨k,hz.symm⟩
    simp [Function.update_of_ne hn,image,h]

theorem eval_image [DecidableEq A] [DecidableEq K] (p : K ↪ Ports A) (base : Ports A → List Cell)
    (op : Instr K (Labels L)) (w : K → List Cell) :
    CursorCode.eval p op (image p base w) = ((eval op w).1, image p base (eval op w).2) := by
  induction op generalizing w with
  | goto l => rfl
  | push k c next ih => simp only [CursorCode.eval,image_at,image_set,eval,ih]
  | read del k f ih => cases del <;> simp only [CursorCode.eval,image_at,image_set,eval,ih,
      Bool.false_eq_true,if_false,if_true]

/-- Lift a checked finite tree to a genuine TM2 instruction at any disjoint
port assignment, preserving the remaining ports and the fenced raw suffixes. -/
theorem step_of_eval [DecidableEq A] [DecidableEq K] (p : K ↪ Ports A)
    (base : Ports A → List Cell) (table : Labels L → Stmt A L S) (entry exit : Labels L)
    (op : Instr K (Labels L)) (installed : table entry = compile p op)
    (before after : K → List Cell) (correct : eval op before = (exit,after))
    (tail : Ports A → List Symbol) (safe : ∀ j, Fence (tail (p j))) (host : S) :
    Runs (Turing.TM2.step table) (⟨some entry,(none,host),memory (image p base before) tail⟩ : Config A L S)
      ⟨some exit,(none,host),memory (image p base after) tail⟩ 1 := by
  have h := CursorCode.step_runs p table entry op installed (image p base before) tail safe host
  simpa only [eval_image,correct] using h

end CoconutDecember.PEJ11PositionMachineTime.J5Adapter.Native

namespace CoconutDecember.PEJ11PositionMachineTime.J5Adapter.Native

open PEJ3ScoreTape (Cell Cursor)
open CursorCode (Instr)
open Function (update)
variable {I T : Type}

abbrev Side (I : Type) := I × Bool

def halves (f : I → Cursor) (key : Side I) := if key.2 then (f key.1).right else (f key.1).left

@[simp] theorem halves_left (f : I → Cursor) (i : I) : halves f (i,false) = (f i).left := rfl
@[simp] theorem halves_right (f : I → Cursor) (i : I) : halves f (i,true) = (f i).right := rfl

variable [DecidableEq I]

@[simp] theorem changeLeft (f : I → Cursor) (i : I) (l : List Cell) :
    update (halves f) (i,false) l = halves (update f i ⟨l,(f i).right⟩) := by
  funext j
  rcases j with ⟨k,b⟩
  by_cases h : k=i
  · subst k; cases b <;> simp
  · cases b <;> simp [h]

@[simp] theorem changeRight (f : I → Cursor) (i : I) (r : List Cell) :
    update (halves f) (i,true) r = halves (update f i ⟨(f i).left,r⟩) := by
  funext j
  rcases j with ⟨k,b⟩
  by_cases h : k=i
  · subst k; cases b <;> simp
  · cases b <;> simp [h]

inductive Motion where
  | stay | right | left | writeRight (c : Cell) | writeBack (c : Cell)

def move : Motion → Cursor → Cursor
  | .stay,t => t
  | .right,t => match t.right with | x::xs => ⟨x::t.left,xs⟩ | [] => t
  | .left,t => match t.left with | x::xs => ⟨xs,x::t.right⟩ | [] => t
  | .writeRight c,t => PEJ3TapeWrite.writeRight c t
  | .writeBack c,t => match t.left with | x::xs => ⟨xs,x::c::t.right.tail⟩ | [] => t

def motion (m : Motion) (i : I) (next : Instr (Side I) T) : Instr (Side I) T :=
  match m with
  | .stay => next
  | .right => CursorCode.transfer (i,true) (i,false) next next
  | .left => CursorCode.transfer (i,false) (i,true) next next
  | .writeRight c => CursorCode.writeRight (i,false) (i,true) c next
  | .writeBack c => .read true (i,false) (fun
      | none => next
      | some x => CursorCode.writeStay (i,true) c (.push (i,true) x next))

theorem motion_eval (m : Motion) (i : I) (next : Instr (Side I) T) (f : I → Cursor) :
    eval (motion m i next) (halves f) = eval next (halves (update f i (move m (f i)))) := by
  cases h : f i with
  | mk l r =>
    have hf : update f i ⟨l,r⟩ = f := h ▸ Function.update_eq_self i f
    cases m with
    | stay => simp [motion,move,hf]
    | right => cases r <;> simp_all [motion,CursorCode.transfer,eval,move]
    | left => cases l <;> simp_all [motion,CursorCode.transfer,eval,move]
    | writeRight c => simp [motion,CursorCode.writeRight,eval,move,PEJ3TapeWrite.writeRight,h]
    | writeBack c => cases l <;> simp_all [motion,CursorCode.writeStay,eval,move]

/-- Finite observations use only the two top cells. -/
def peek (i : I) (right : Bool) (k : Option Cell → Instr (Side I) T) :=
  CursorCode.peek (i,right) k

@[simp] theorem peek_left (i : I) (k : Option Cell → Instr (Side I) T) (f : I → Cursor) :
    eval (peek i false k) (halves f) = eval (k (f i).left.head?) (halves f) := rfl
@[simp] theorem peek_right (i : I) (k : Option Cell → Instr (Side I) T) (f : I → Cursor) :
    eval (peek i true k) (halves f) = eval (k (f i).right.head?) (halves f) := rfl

end CoconutDecember.PEJ11PositionMachineTime.J5Adapter.Native

namespace CoconutDecember.PEJ11PositionMachineTime.J5Adapter.Native

open PEJ3ScoreTape (Cell Cursor)
open PEJ3FixedTape
open PEJ5WindowMachineTime.EntryMachine (Ports Labels Symbol Config Stmt)
open PEJ5WindowMachineTime.MachineCost (Runs)
open CursorCode (Instr)
open Function (update)
variable {A I T L S : Type}

namespace TrimCode

private def back (l : Option Cell) (good : Trim.Label) (m : Motion) :=
  if l.isSome then (good,m) else (.reject,.stay)

def select (lab : Trim.Label) (l r : Option Cell) : Trim.Label × Motion :=
  match lab,r with
  | .origin,some .origin => (.sign,.right)
  | .sign,some (.sign _) => (.right,.right)
  | .right,some (.bit _) => (.right,.right)
  | .right,some .stop => back l .zeros .left
  | .zeros,some (.bit false) => back l .zeros .left
  | .zeros,some (.bit true) | .zeros,some (.sign _) => (.mark,.right)
  | .mark,some (.bit false) | .mark,some .stop => back l .home (.writeBack .stop)
  | .home,some .origin => (.halt,.stay)
  | .home,some _ => back l .home .left
  | .halt,_ | .reject,_ => (lab,.stay)
  | _,_ => (.reject,.stay)

theorem tick (q : Trim.Config) :
    let cmd := select q.label q.tape.left.head? q.tape.right.head?
    (Trim.tick q).1 = ⟨cmd.1,move cmd.2 q.tape⟩ := by
  rcases q with ⟨lab,⟨l,r⟩⟩
  cases lab <;> cases l <;> cases r with
  | nil => rfl
  | cons c s => cases c <;> first | rfl | rename_i b; cases b <;> rfl

def code (i : I) (pc : Trim.Label → T) (lab : Trim.Label) : Instr (Side I) T :=
  peek i false fun l => peek i true fun r =>
    let cmd := select lab l r
    motion cmd.2 i (.goto (pc cmd.1))

theorem correct [DecidableEq I] (i : I) (pc : Trim.Label → T) (lab : Trim.Label) (f : I → Cursor) :
    let q := (Trim.tick ⟨lab,f i⟩).1
    eval (code i pc lab) (halves f) = (pc q.label, halves (update f i q.tape)) := by
  dsimp only
  rw [tick]
  simp only [code,peek_left,peek_right,motion_eval,eval]

theorem one [DecidableEq A] [DecidableEq I] (p : Side I ↪ Ports A) (base : Ports A → List Cell)
    (table : Labels L → Stmt A L S) (i : I) (pc : Trim.Label → Labels L) (lab : Trim.Label)
    (install : table (pc lab) = CursorCode.compile p (code i pc lab)) (f : I → Cursor)
    (tail : Ports A → List Symbol) (safe : ∀ j, CursorCode.Fence (tail (p j))) (host : S) :
    let q := (Trim.tick ⟨lab,f i⟩).1
    Runs (Turing.TM2.step table) (⟨some (pc lab),(none,host),CursorCode.memory (image p base (halves f)) tail⟩ : Config A L S)
      ⟨some (pc q.label),(none,host),CursorCode.memory (image p base (halves (update f i q.tape))) tail⟩ 1 :=
  step_of_eval p base table _ _ _ install _ _ (correct i pc lab f) tail safe host

end TrimCode

structure Triple (T : Type) where
  label : T
  x : Motion
  y : Motion
  z : Motion

def issue (i j k : I) (target : T → L) (cmd : Triple T) : Instr (Side I) L :=
  motion cmd.x i (motion cmd.y j (motion cmd.z k (.goto (target cmd.label))))

theorem issue_eval [DecidableEq I] (i j k : I) (hj : j ≠ i) (hk : k ≠ i) (hkj : k ≠ j)
    (target : T → L) (cmd : Triple T) (f : I → Cursor) :
    eval (issue i j k target cmd) (halves f) = (target cmd.label,
      halves (update (update (update f i (move cmd.x (f i))) j (move cmd.y (f j))) k (move cmd.z (f k)))) := by
  simp only [issue,motion_eval,eval,Function.update_of_ne hj,Function.update_of_ne hk,Function.update_of_ne hkj]

namespace AddCode

private def pulse (cx cy carry : Bool) (x y : Motion) : Triple Add.Label :=
  ⟨.carry ((cx && cy) || ((cx || cy) && carry)),x,y,.writeRight (.bit (Bool.xor (Bool.xor cx cy) carry))⟩

def select (lab : Add.Label) (a b : Option Cell) : Triple Add.Label :=
  match lab with
  | .carry bit => match a,b with
    | some (.bit x),some (.bit y) => pulse x y bit .right .right
    | some (.bit x),some .stop => pulse x false bit .right .stay
    | some .stop,some (.bit y) => pulse false y bit .stay .right
    | some .stop,some .stop => if bit then ⟨.writeStop,.stay,.stay,.writeRight (.bit true)⟩
        else ⟨.halt,.stay,.stay,.writeRight .stop⟩
    | _,_ => ⟨.reject,.stay,.stay,.stay⟩
  | .writeStop => ⟨.halt,.stay,.stay,.writeRight .stop⟩
  | .halt | .reject => ⟨lab,.stay,.stay,.stay⟩

theorem tick (q : Add.Config) :
    let cmd := select q.label q.leftInput.right.head? q.rightInput.right.head?
    (Add.tick q).1 = ⟨cmd.label,move cmd.x q.leftInput,move cmd.y q.rightInput,move cmd.z q.output⟩ := by
  rcases q with ⟨lab,⟨lp,lr⟩,⟨rp,rr⟩,z⟩
  cases lab with
  | carry b =>
    cases lr with
    | nil => rfl
    | cons x xs =>
      cases x <;> cases rr with
      | nil => rfl
      | cons y ys => cases y <;> first | rfl | cases b <;> rfl
  | writeStop | halt | reject => rfl

def code (x y z : I) (pc : Add.Label → T) (lab : Add.Label) : Instr (Side I) T :=
  peek x true fun a => peek y true fun b => issue x y z pc (select lab a b)

theorem correct [DecidableEq I] (x y z : I) (hy : y ≠ x) (hz : z ≠ x) (hzy : z ≠ y)
    (pc : Add.Label → T) (lab : Add.Label) (f : I → Cursor) :
    let q := (Add.tick ⟨lab,f x,f y,f z⟩).1
    eval (code x y z pc lab) (halves f) = (pc q.label,
      halves (update (update (update f x q.leftInput) y q.rightInput) z q.output)) := by
  dsimp only
  rw [tick]
  simp only [code,peek_right,issue_eval x y z hy hz hzy]

theorem one [DecidableEq A] [DecidableEq I] (p : Side I ↪ Ports A) (base : Ports A → List Cell)
    (table : Labels L → Stmt A L S) (x y z : I) (hy : y ≠ x) (hz : z ≠ x) (hzy : z ≠ y)
    (pc : Add.Label → Labels L) (lab : Add.Label)
    (install : table (pc lab) = CursorCode.compile p (code x y z pc lab)) (f : I → Cursor)
    (tail : Ports A → List Symbol) (safe : ∀ j, CursorCode.Fence (tail (p j))) (host : S) :
    let q := (Add.tick ⟨lab,f x,f y,f z⟩).1
    Runs (Turing.TM2.step table) (⟨some (pc lab),(none,host),CursorCode.memory (image p base (halves f)) tail⟩ : Config A L S)
      ⟨some (pc q.label),(none,host),CursorCode.memory (image p base
        (halves (update (update (update f x q.leftInput) y q.rightInput) z q.output))) tail⟩ 1 :=
  step_of_eval p base table _ _ _ install _ _ (correct x y z hy hz hzy pc lab f) tail safe host

end AddCode
end CoconutDecember.PEJ11PositionMachineTime.J5Adapter.Native

namespace CoconutDecember.PEJ11PhysicalReduction.Clocked

open PEJ3ScoreTape (Cell Cursor)
open PEJ3PhysicalPrimitive (Traffic)
open PEJ3TapeWrite (writeRight)
open PEJ3PhysicalDivider
open PEJ5WindowMachineTime.MachineCost (Runs)

theorem join {C : Type} {step : C → Option C} {a b c : C} {m n : Nat}
    (h : Runs step a b m) (k : Runs step b c n) : Runs step a c (m+n) := by
  unfold Runs at *
  rw [Nat.add_comm, Function.iterate_add_apply,h,k]

theorem precede {C : Type} {step : C → Option C} {a b c : C} {n : Nat}
    (h : step a = some b) (k : Runs step b c n) : Runs step a c (1+n) := by
  exact join (show Runs step a b 1 from h) k

/-- A marker sweep executes one caller tick per bit and one on the
terminal origin. The destination may occupy the same passive register
in the copy-disabled case; its value is unchanged. -/
theorem sweep_runs {C : Type} (next : C → Option C) (copy : Bool)
    (live done : Cursor → Cursor → C)
    (bit : ∀ b p r d, next (live ⟨.bit b :: p,r⟩ d) =
      some (live ⟨p,.bit b :: r⟩ (if copy then writeRight (.bit b) d else d)))
    (origin : ∀ p r d, next (live ⟨.origin::p,r⟩ d) = some (done ⟨.origin::p,r⟩ d))
    (s d s' d' : Cursor) (t : Traffic) (h : Loop.sweep copy s d = some (s',d',t)) :
    Runs next (live s d) (done s' d') t.reads := by
  rcases s with ⟨cells,right⟩
  induction cells generalizing right d s' d' t with
  | nil => simp [Loop.sweep,Loop.sweepFrom] at h
  | cons x xs ih =>
    cases x with
    | sign | stop | endRows => simp [Loop.sweep,Loop.sweepFrom] at h
    | origin =>
      change some (⟨.origin::xs,right⟩,d,⟨1,0,0⟩) = some (s',d',t) at h
      cases Option.some.inj h
      exact origin xs right d
    | bit b =>
      let s1 : Cursor := ⟨xs,.bit b::right⟩
      let d1 := if copy then writeRight (.bit b) d else d
      let act : Traffic := if copy then ⟨1,1,2⟩ else ⟨1,0,1⟩
      change (Loop.sweep copy s1 d1).map (fun (a,c,v) => (a,c,act.add v)) = _ at h
      obtain ⟨⟨a,c,v⟩,ht,eq⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨rfl,rfl,rfl⟩ := Prod.mk.inj eq |>.imp_right Prod.mk.inj
      have hr := ih (right := .bit b::right) d1 a c v ht
      have ha : act.reads = 1 := by cases copy <;> rfl
      change Runs next _ _ (act.reads+v.reads)
      rw [ha]
      exact precede (bit b xs right d) hr

inductive Phase
  | read | feed | rewind | column (label : Label) (borrow : Bool)
  | delay (label : Label) (borrow : Bool)
  | resetWide (borrow : Bool) | resetDen (borrow : Bool) | resetTrial (borrow : Bool)
  | done
  deriving DecidableEq, Repr

structure State where
  phase : Phase
  tape : Loop.Stream
  deriving DecidableEq, Repr

def col (p : Label) (b : Bool) (s : Loop.Stream) : Config :=
  ⟨p,s.wide,s.denominator,s.trial,s.remainder,b⟩
def withCol (n q : Cursor) (c : Config) : Loop.Stream :=
  ⟨n,c.wide,c.denominator,c.trial,c.remainder,q⟩
def atCol (n q : Cursor) (c : Config) : State :=
  ⟨.column c.label c.borrow,withCol n q c⟩

private def sweepOne (copy : Bool) (src dst : Cursor) (live : Cursor → Cursor → State)
    (done : Cursor → Cursor → State) : Option State :=
  match src.left with
  | .bit b :: past => some (live ⟨past,.bit b::src.right⟩
      (if copy then writeRight (.bit b) dst else dst))
  | .origin :: _ => some (done src dst)
  | _ => none

def tick (st : State) : Option State :=
  let s := st.tape
  match st.phase with
  | .read =>
    match s.numerator.right with
    | .stop :: _ => some ⟨.done,s⟩
    | .bit b :: rest => some ⟨.feed,{s with
        numerator := ⟨.bit b :: s.numerator.left,rest⟩, wide := writeRight (.bit b) s.wide}⟩
    | _ => none
  | .feed =>
    sweepOne true s.remainder s.wide
      (fun r w => ⟨.feed,{s with remainder := r,wide := w}⟩)
      (fun r w => ⟨.rewind,{s with remainder := r,wide := w}⟩)
  | .rewind =>
    sweepOne false s.wide s.remainder
      (fun w r => ⟨.rewind,{s with remainder := r,wide := w}⟩)
      (fun w r => ⟨.column .subtract false,{s with remainder := r,wide := w}⟩)
  | .delay l b => some ⟨.column l b,s⟩
  | .column .halt b => some ⟨.resetWide b,s⟩
  | .column .reject _ => none
  | .column l b =>
    let c := (PEJ3PhysicalDivider.tick (col l b s)).1
    let t := withCol s.numerator s.quotient c
    some ⟨if l = .subtract then .delay c.label c.borrow else .column c.label c.borrow,t⟩
  | .resetWide b =>
    sweepOne false s.wide s.remainder
      (fun w r => ⟨.resetWide b,{s with wide := w,remainder := r}⟩)
      (fun w r => ⟨.resetDen b,{s with wide := w,remainder := r}⟩)
  | .resetDen b =>
    sweepOne false s.denominator s.remainder
      (fun d r => ⟨.resetDen b,{s with denominator := d,remainder := r}⟩)
      (fun d r => ⟨.resetTrial b,{s with denominator := d,remainder := r}⟩)
  | .resetTrial b =>
    sweepOne false s.trial s.remainder
      (fun t r => ⟨.resetTrial b,{s with trial := t,remainder := r}⟩)
      (fun t r => ⟨.read,{s with
        trial := t
        remainder := r
        quotient := writeRight (.bit (!b)) s.quotient}⟩)
  | .done => none

theorem finitePhase : Finite Phase := by
  let slots : List Label := [.subtract,.dropGuard,.copy,.halt,.reject]
  let phases : List Phase := [.read,.feed,.rewind,.done] ++
    [false,true].flatMap fun b =>
      [.resetWide b,.resetDen b,.resetTrial b] ++
      slots.flatMap fun l => [.column l b,.delay l b]
  have mem (p : Phase) : p ∈ phases := by
    cases p with
    | column l b | delay l b => cases l <;> cases b <;> decide
    | resetWide b | resetDen b | resetTrial b => cases b <;> decide
    | _ => decide
  exact (Fintype.ofList phases mem).finite

end CoconutDecember.PEJ11PhysicalReduction.Clocked

namespace CoconutDecember.PEJ11PhysicalReduction.Clocked

open PEJ3ScoreTape (Cell Cursor)
open PEJ3PhysicalPrimitive (Traffic)
open PEJ3TapeWrite (writeRight)
open PEJ3PhysicalDivider
open PEJ5WindowMachineTime.MachineCost (Runs)

private theorem reads_sub (c : Config) (hl : c.label = .subtract) :
    (PEJ3PhysicalDivider.tick c).2.reads = 2 := by
  simp only [PEJ3PhysicalDivider.tick,hl]
  split <;> rfl

private theorem reads_other (c : Config) (hl : c.label = .dropGuard ∨ c.label = .copy) :
    (PEJ3PhysicalDivider.tick c).2.reads = 1 := by
  rcases hl with hl | hl <;> simp only [PEJ3PhysicalDivider.tick,hl] <;> split <;> rfl

private theorem pulse (n q : Cursor) (c : Config)
    (h : c.label ≠ .halt ∧ c.label ≠ .reject) :
    Runs tick (atCol n q c) (atCol n q (PEJ3PhysicalDivider.tick c).1)
       (PEJ3PhysicalDivider.tick c).2.reads := by
  cases hl : c.label with
  | halt | reject => simp [hl] at h
  | subtract =>
    rw [reads_sub c hl]
    rcases c with ⟨l,w,d,t,r,b⟩
    change l = _ at hl
    subst l
    rfl
  | copy | dropGuard =>
    rw [reads_other c (by simp [hl])]
    rcases c with ⟨l,w,d,t,r,b⟩
    change l = _ at hl
    subst l
    rfl

private theorem stopped_execution (n : Nat) (c : Config) (hc : c.label = .halt ∨ c.label = .reject) :
    execute n c = (c,⟨0,0,0⟩) := by
  have hTick : PEJ3PhysicalDivider.tick c = (c,⟨0,0,0⟩) := by
    rcases hc with hc|hc <;> simp [PEJ3PhysicalDivider.tick,hc]
  induction n with
  | zero => rfl
  | succ n ih => simp [execute,hTick,ih,Traffic.add]

theorem column_runs (n q : Cursor) (fuel : Nat) {c e : Config} {cost : Traffic}
    (h : execute fuel c = (e,cost)) (halt : e.label = .halt) :
    Runs tick (atCol n q c) (atCol n q e) cost.reads := by
  induction fuel generalizing c e cost with
  | zero =>
    change (c,⟨0,0,0⟩) = (e,cost) at h
    cases h
    rfl
  | succ f ih =>
    by_cases hs : c.label = .halt ∨ c.label = .reject
    · rw [stopped_execution _ _ hs] at h
      cases h
      rfl
    · rcases h1 : PEJ3PhysicalDivider.tick c with ⟨c1,v⟩
      rcases h2 : execute f c1 with ⟨c2,w⟩
      simp only [execute,h1,h2,Prod.mk.injEq] at h
      obtain ⟨rfl,rfl⟩ := h
      have hp := pulse n q c (by simpa [not_or] using hs)
      rw [h1] at hp
      exact join hp (ih h2 halt)

theorem feed_runs (s : Loop.Stream) {p : Loop.FeedResult}
    (h : Loop.feed s.numerator s.remainder s.wide = some p) :
    Runs tick ⟨.read,s⟩ (atCol p.numerator s.quotient
      ⟨.subtract,p.wide,s.denominator,s.trial,p.destination,false⟩) p.traffic.reads := by
  rcases s with ⟨⟨np,nr⟩,w,d,t,r,q⟩
  cases nr with
  | nil => simp [Loop.feed] at h
  | cons x xs =>
    cases x with
    | origin | sign | stop | endRows => simp [Loop.feed] at h
    | bit b =>
      let num : Cursor := ⟨.bit b::np,xs⟩
      let wide := writeRight (.bit b) w
      rcases h1 : Loop.sweep true r wide with _ | ⟨ro,ws,v⟩
      · simp [Loop.feed,wide,h1] at h
      rcases h2 : Loop.sweep false ws ro with _ | ⟨wr,rr,u⟩
      · simp [Loop.feed,wide,h1,h2] at h
      simp only [Loop.feed,← show wide = writeRight (.bit b) w from rfl,h1,h2,
        bind,Option.bind,pure,Pure.pure,Option.some.injEq] at h
      subst p
      have left := sweep_runs tick true
        (fun r w => (⟨.feed,⟨num,w,d,t,r,q⟩⟩ : State))
        (fun r w => (⟨.rewind,⟨num,w,d,t,r,q⟩⟩ : State))
        (by intros; rfl) (by intros; rfl) _ _ _ _ _ h1
      have right := sweep_runs tick false
        (fun w r => (⟨.rewind,⟨num,w,d,t,r,q⟩⟩ : State))
        (fun w r => (⟨.column .subtract false,⟨num,w,d,t,r,q⟩⟩ : State))
        (by intros; rfl) (by intros; rfl) _ _ _ _ _ h2
      exact precede (by rfl) (join left right)

end CoconutDecember.PEJ11PhysicalReduction.Clocked

namespace CoconutDecember.PEJ11PhysicalReduction.Clocked
open PEJ3ScoreTape (Cell Cursor)
open PEJ3PhysicalPrimitive (Traffic)
open PEJ3TapeWrite (writeRight)
open PEJ3PhysicalDivider
open PEJ5WindowMachineTime.MachineCost (Runs)

theorem reset_runs (n q : Cursor) (c : Config) {e : Config} {cost : Traffic}
    (h : Loop.reset c = some (e,cost)) (halt : e.label = .halt) :
    c.label = .halt ∧ Runs tick (atCol n q c)
      ⟨.read,withCol n (writeRight (.bit (!e.borrow)) q) e⟩ (1+cost.reads) := by
  rcases c with ⟨l,w,d,t,r,b⟩
  rcases hw : Loop.sweep false w r with _ | ⟨w',_,v⟩
  · simp [Loop.reset,hw] at h
  rcases hd : Loop.sweep false d r with _ | ⟨d',_,u⟩
  · simp [Loop.reset,hw,hd] at h
  rcases ht : Loop.sweep false t r with _ | ⟨t',_,z⟩
  · simp [Loop.reset,hw,hd,ht] at h
  simp only [Loop.reset,hw,hd,ht,bind,Option.bind,pure,Pure.pure,Option.some.injEq,Prod.mk.injEq] at h
  obtain ⟨rfl,rfl⟩ := h
  change l = .halt at halt
  subst l
  have rw1 := sweep_runs tick false
    (fun w _ => (⟨.resetWide b,⟨n,w,d,t,r,q⟩⟩ : State))
    (fun w _ => (⟨.resetDen b,⟨n,w,d,t,r,q⟩⟩ : State))
    (by intros; rfl) (by intros; rfl) _ _ _ _ _ hw
  have rw2 := sweep_runs tick false
    (fun d _ => (⟨.resetDen b,⟨n,w',d,t,r,q⟩⟩ : State))
    (fun d _ => (⟨.resetTrial b,⟨n,w',d,t,r,q⟩⟩ : State))
    (by intros; rfl) (by intros; rfl) _ _ _ _ _ hd
  have rw3 := sweep_runs tick false
    (fun t _ => (⟨.resetTrial b,⟨n,w',d',t,r,q⟩⟩ : State))
    (fun t _ => (⟨.read,⟨n,w',d',t,r,writeRight (.bit (!b)) q⟩⟩ : State))
    (by intros; rfl) (by intros; rfl) _ _ _ _ _ ht
  exact ⟨rfl,precede (by rfl) (join rw1 (join rw2 rw3))⟩

theorem advance_runs (width : Nat) (s : Loop.Stream) {e : Loop.Stream} {cost : Traffic}
    (h : Loop.advance width s = some (e,cost)) :
    Runs tick ⟨.read,s⟩ ⟨.read,e⟩ (cost.reads+1) := by
  rcases hf : Loop.feed s.numerator s.remainder s.wide with _ | p
  · simp [Loop.advance,hf] at h
  let c : Config := ⟨.subtract,p.wide,s.denominator,s.trial,p.destination,false⟩
  rcases hc : execute (2*width+4) c with ⟨done,u⟩
  dsimp only [c] at hc
  rcases hr : Loop.reset done with _ | ⟨ret,z⟩
  · simp [Loop.advance,hf,hc,hr] at h
  have hh : ret.label = .halt := by
    by_contra hn
    simp [Loop.advance,hf,hc,hr,hn] at h
  simp only [Loop.advance,hf,bind,Option.bind,hc,hr,hh,
    ↓reduceIte,pure,Pure.pure,Option.some.injEq,Prod.mk.injEq] at h
  obtain ⟨rfl,rfl⟩ := h
  obtain ⟨hhalt,hreset⟩ := reset_runs p.numerator s.quotient done hr hh
  have hcol := column_runs p.numerator s.quotient _ hc hhalt
  have hfull := join (feed_runs s hf) (join hcol hreset)
  convert hfull using 1 <;> first | rfl | (dsimp [Traffic.add]; omega)

theorem observed_runs (width n : Nat) {s e : Loop.Stream} {cost : Traffic}
    (h : Loop.run width n s = some (e,cost)) :
    Runs tick ⟨.read,s⟩ ⟨.done,e⟩ (cost.reads+n) := by
  induction n generalizing s e cost with
  | zero =>
    rcases hs : s.numerator.right with _ | ⟨x,xs⟩
    · simp [Loop.run,hs] at h
    cases x with
    | origin | bit | sign | endRows => simp [Loop.run,hs] at h
    | stop =>
      simp only [Loop.run,hs,Option.some.injEq,Prod.mk.injEq] at h
      obtain ⟨rfl,rfl⟩ := h
      change tick ⟨.read,s⟩ = some ⟨.done,s⟩
      simp [tick,hs]
  | succ n ih =>
    rcases ha : Loop.advance width s with _ | ⟨a,u⟩
    · simp [Loop.run,ha] at h
    rcases hb : Loop.run width n a with _ | ⟨b,v⟩
    · simp [Loop.run,ha,hb] at h
    simp only [Loop.run,ha,hb,bind,Option.bind,pure,Pure.pure,Option.some.injEq,Prod.mk.injEq] at h
    obtain ⟨rfl,rfl⟩ := h
    have hfull := join (advance_runs _ _ ha) (ih hb)
    convert hfull using 1
    dsimp [Traffic.add]
    omega

end CoconutDecember.PEJ11PhysicalReduction.Clocked

namespace CoconutDecember.PEJ11PhysicalReduction.Clocked
open PEJ3ScoreTape (Cell Cursor)
open PEJ3PhysicalPrimitive (Traffic)
open PEJ3TapeWrite (writeRight)
open PEJ3PhysicalDivider
open PEJ5WindowMachineTime.MachineCost (Runs)

private theorem observes_label (c : Config) : ∃ fuel, execute fuel c = runUntilLabel c := by
  induction c using runUntilLabel.induct with
  | case1 c h => exact ⟨0,by rw [runUntilLabel,dif_pos h]; rfl⟩
  | case2 c h p ih =>
    obtain ⟨f,hf⟩ := ih
    refine ⟨f+1,?_⟩
    rw [runUntilLabel,dif_neg h,execute,hf]

theorem label_advance_runs (s : Loop.Stream) {result : Loop.ColumnResult s}
    (h : Loop.advanceToLabel s = some result) :
    Runs tick ⟨.read,s⟩ ⟨.read,result.next⟩ (result.traffic.reads+1) := by
  unfold Loop.advanceToLabel at h
  split at h
  · contradiction
  · rename_i p hf
    let c : Config := ⟨.subtract,p.wide,s.denominator,s.trial,p.destination,false⟩
    rcases hc : runUntilLabel c with ⟨done,u⟩
    obtain ⟨f,hfuel⟩ := observes_label c
    rw [hc] at hfuel
    change (do
      let (ret,back) ← Loop.reset (runUntilLabel c).1
      if ret.label = .halt then
        return ⟨_,p.traffic.add ((runUntilLabel c).2.add (back.add ⟨0,1,1⟩)),_⟩
      else none) = some result at h
    rw [hc] at h
    rcases hr : Loop.reset done with _ | ⟨ret,z⟩
    · simp [hr] at h
    have hh : ret.label = .halt := by
      by_contra hn
      simp [hr,hn] at h
    simp only [hr,bind,Option.bind,hh,↓reduceIte,pure,Pure.pure,Option.some.injEq] at h
    subst result
    obtain ⟨hl,hres⟩ := reset_runs p.numerator s.quotient done hr hh
    have hp := join (feed_runs s hf) (join (column_runs p.numerator s.quotient f hfuel hl) hres)
    convert hp using 1 <;> first | rfl | (dsimp [Traffic.add]; omega)

theorem stopped_runs (s : Loop.Stream) {e : Loop.Stream} {cost : Traffic}
    (h : Loop.runStopped s = some (e,cost)) : Runs tick ⟨.read,s⟩ ⟨.done,e⟩ cost.reads := by
  induction s using Loop.runStopped.induct generalizing e cost with
  | case1 s xs hs =>
    rw [Loop.runStopped,hs] at h
    cases Option.some.inj h
    change tick ⟨.read,s⟩ = _
    simp [tick,hs]
  | case2 s b xs hs ha => simp [Loop.runStopped,hs,ha] at h
  | case3 s b xs hs a ha ih =>
    rw [Loop.runStopped,hs,ha] at h
    obtain ⟨⟨b,v⟩,hb,eq⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    have both := join (label_advance_runs s ha) (ih hb)
    convert both using 1
    change a.traffic.reads+v.reads+1 = a.traffic.reads+1+v.reads
    omega
  | case4 s hstop hbit =>
    rw [Loop.runStopped] at h
    split at h
    · rename_i hbad
      exact False.elim (hstop _ hbad)
    · rename_i hbad
      exact False.elim (hbit _ _ hbad)
    · contradiction

end CoconutDecember.PEJ11PhysicalReduction.Clocked

namespace CoconutDecember.PEJ11PhysicalReduction.Clocked

open PEJ3ScoreTape (Cell Cursor)
open PEJ3PhysicalPrimitive (Traffic)
open PEJ3PhysicalDivider
open PEJ5WindowMachineTime.MachineCost (Runs)

theorem lift {A B : Type} {src : A → Option A} {dst : B → Option B} (f : A → B)
    (one : ∀ a a', src a = some a' → dst (f a) = some (f a')) {a b : A} {n : Nat}
    (h : Runs src a b n) : Runs dst (f a) (f b) n := by
  induction n generalizing a with
  | zero => change some a = some b at h; cases Option.some.inj h; rfl
  | succ n ih =>
    unfold Runs at h
    rw [Function.iterate_succ_apply] at h
    change (fun z : Option A => z.bind src)^[n] (src a) = some b at h
    cases hs : src a with
    | none =>
      rw [hs,Function.iterate_fixed (f := fun z : Option A => z.bind src) rfl] at h
      contradiction
    | some a' =>
      rw [hs] at h
      simpa only [Nat.one_add] using precede (one a a' hs) (ih h)

inductive RoundPhase
  | reverse | prepare (p : Prepare.Phase) | pad (p : Prepare.Phase) (rest : Fin 16)
  | divide (p : Phase) | resetInput | resetQuotient | route (p : NextDenominator.Phase)
  | done (positive : Bool)
  deriving DecidableEq, Repr

structure RState where
  phase : RoundPhase
  w : Workspace
  deriving DecidableEq, Repr

def delay (p : Prepare.Phase) (n : Nat) : RoundPhase :=
  if n = 0 then .prepare p else .pad p ⟨min (n-1) 15,by omega⟩

def setup (p : Prepare.Phase) (s : Workspace) : Prepare.Config :=
  ⟨p,s.b,s.denominator,s.wide,s.trial,s.remainder⟩
def fromPrep (s : Workspace) (p : Prepare.Config) : Workspace :=
  {s with
    b := p.source
    denominator := p.denominator
    wide := p.wide
    trial := p.trial
    remainder := p.remainder}
def body (s : Workspace) : Loop.Stream :=
  ⟨s.copy,s.wide,s.denominator,s.trial,s.remainder,s.quotient⟩
def fromBody (s : Workspace) (d : Loop.Stream) : Workspace :=
  {s with
    copy := d.numerator
    wide := d.wide
    denominator := d.denominator
    trial := d.trial
    remainder := d.remainder
    quotient := d.quotient}
def route (p : NextDenominator.Phase) (s : Workspace) : NextDenominator.State 0 :=
  ⟨p,s.remainder,s.a,fun i => i.elim0⟩
def routed (s : Workspace) (d : NextDenominator.State 0) : RState :=
  ⟨.route d.phase,{s with remainder := d.src,a := d.dst}⟩

def roundTick (st : RState) : Option RState :=
  let s := st.w
  match st.phase with
  | .reverse =>
    match s.a.right with
    | .bit b :: rest => some ⟨.reverse,{s with
        a := ⟨.bit b::s.a.left,rest⟩, copy := ⟨s.copy.left.tail,.bit b::s.copy.right⟩}⟩
    | .stop :: _ => some ⟨.prepare .copy,s⟩
    | _ => none
  | .prepare .halt => some ⟨.divide .read,s⟩
  | .prepare .reject => none
  | .prepare p =>
    let (n,cost) := Prepare.tick (setup p s)
    some ⟨delay n.phase (ops cost-1),fromPrep s n⟩
  | .pad p n => some ⟨delay p n.val,s⟩
  | .divide .done => some ⟨.resetInput,s⟩
  | .divide p => (tick ⟨p,body s⟩).map fun d => ⟨.divide d.phase,fromBody s d.tape⟩
  | .resetInput =>
    match s.a.left with
    | .bit b::xs => some ⟨.resetInput,{s with a := ⟨xs,.bit b::s.a.right⟩}⟩
    | .origin::_ => some ⟨.resetQuotient,s⟩
    | _ => none
  | .resetQuotient =>
    match s.quotient.left with
    | .bit b::xs => some ⟨.resetQuotient,{s with quotient := ⟨xs,.bit b::s.quotient.right⟩}⟩
    | .origin::_ => some ⟨.route (.copy false),s⟩
    | _ => none
  | .route (.done positive) => some ⟨.done positive,{s with a := s.b,b := s.a}⟩
  | .route p => (NextDenominator.tick (route p s)).map (routed s)
  | .done _ => none

theorem delay_runs (p : Prepare.Phase) (s : Workspace) (n : Nat) (h : n ≤ 16) :
    Runs roundTick ⟨delay p n,s⟩ ⟨.prepare p,s⟩ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hlt : n ≤ 15 := by omega
    have hp : delay p (n+1) = .pad p ⟨n,by omega⟩ := by simp [delay, hlt]
    rw [hp]
    simpa only [Nat.one_add] using precede
      (show roundTick ⟨.pad p ⟨n,by omega⟩,s⟩ = some ⟨delay p n,s⟩ from rfl)
      (ih (by omega))

private theorem prep_cost (c : Prepare.Config) (ha : c.phase ≠ .halt) (hb : c.phase ≠ .reject)
    (hc : (Prepare.tick c).1.phase ≠ .reject) :
    1 ≤ ops (Prepare.tick c).2 ∧ ops (Prepare.tick c).2 ≤ 16 := by
  rcases c with ⟨p,⟨sl,sr⟩,⟨dl,dr⟩,⟨wl,wr⟩,⟨tl,tr⟩,r⟩
  cases p with
  | copy =>
    cases sr with
    | nil => exact of_decide_eq_true rfl
    | cons x xs => cases x <;> exact of_decide_eq_true rfl
  | putStops => exact of_decide_eq_true rfl
  | backStop | backGuard =>
    cases dl <;> cases wl <;> cases tl <;> first | exact of_decide_eq_true rfl | exact False.elim (hc rfl)
  | back =>
    cases sl <;> first | exact of_decide_eq_true rfl | exact False.elim (hc rfl)
  | inspect =>
    cases sr with
    | nil => exact of_decide_eq_true rfl
    | cons x xs =>
      cases x <;> first | exact of_decide_eq_true rfl | (cases dl <;> cases wl <;> cases tl <;> exact of_decide_eq_true rfl)
  | halt => exact False.elim (ha rfl)
  | reject => exact False.elim (hb rfl)

def embedPrep (s : Workspace) (c : Prepare.Config) : RState := ⟨.prepare c.phase,fromPrep s c⟩

private theorem prep_pulse (s : Workspace) (c : Prepare.Config)
    (ha : c.phase ≠ .halt) (hb : c.phase ≠ .reject) (hc : (Prepare.tick c).1.phase ≠ .reject) :
    Runs roundTick (embedPrep s c) (embedPrep s (Prepare.tick c).1) (ops (Prepare.tick c).2) := by
  have hbnd := prep_cost c ha hb hc
  let e := (Prepare.tick c).1
  let w := ops (Prepare.tick c).2
  have h : roundTick (embedPrep s c) = some ⟨delay e.phase (w-1),fromPrep s e⟩ := by
    rcases c with ⟨p,d,x,y,z,r⟩
    cases p <;> first | rfl | exact False.elim (ha rfl) | exact False.elim (hb rfl)
  have hr := precede h (delay_runs e.phase (fromPrep s e) (w-1) (by dsimp [w]; omega))
  change Runs _ _ _ w
  rw [show w = 1+(w-1) by dsimp [w]; omega]
  exact hr

theorem prepare_runs (s : Workspace) (c : Prepare.Config) {e : Prepare.Config} {cost : Traffic}
    (h : Prepare.run c = some (e,cost)) :
    e.phase = .halt ∧ Runs roundTick (embedPrep s c) (embedPrep s e) (ops cost) := by
  induction c using Prepare.run.induct generalizing e cost with
  | case1 c hc =>
    rw [Prepare.run,dif_pos hc] at h
    cases Option.some.inj h
    exact ⟨hc,rfl⟩
  | case2 c ha hb => simp [Prepare.run,hb] at h
  | case3 c ha hb ih =>
    let now := Prepare.tick c
    rw [Prepare.run,dif_neg ha,dif_neg hb] at h
    obtain ⟨⟨e',w⟩,he,eq⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    have good : now.1.phase ≠ .reject := by
      intro bad
      have non : now.1.phase ≠ .halt := by rw [bad]; decide
      rw [Prepare.run,dif_neg non,dif_pos bad] at he
      contradiction
    have hind : e'.phase = .halt ∧ Runs roundTick (embedPrep s now.1) (embedPrep s e') (ops w) := by
      apply_assumption
      exact he
    obtain ⟨hh,hr⟩ := hind
    refine ⟨hh,?_⟩
    have joined := join (prep_pulse s c ha hb good) hr
    convert joined using 1
    simp [ops,Traffic.add]
    omega

end CoconutDecember.PEJ11PhysicalReduction.Clocked

namespace CoconutDecember.PEJ11PhysicalReduction.Clocked
open PEJ3ScoreTape (Cell Cursor)
open PEJ3PhysicalPrimitive (Traffic)
open PEJ3PhysicalDivider
open PEJ5WindowMachineTime.MachineCost (Runs)

private theorem reverse_runs (s : Workspace) (a dst fin dst' : Cursor) (work : Traffic)
    (h : reverseFrom a.right a.left dst = some (fin,dst',work)) :
    Runs roundTick ⟨.reverse,{s with a := a,copy := dst}⟩
      ⟨.prepare .copy,{s with a := fin,copy := dst'}⟩ work.reads := by
  rcases a with ⟨past,cells⟩
  induction cells generalizing past dst fin dst' work with
  | nil => simp [reverseFrom] at h
  | cons x xs ih =>
    cases x with
    | sign | origin | endRows => simp [reverseFrom] at h
    | stop =>
      simp only [reverseFrom,Option.some.injEq,Prod.mk.injEq] at h
      obtain ⟨rfl,rfl,rfl⟩ := h
      rfl
    | bit b =>
      simp only [reverseFrom] at h
      obtain ⟨⟨v,d,w⟩,hv,he⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨rfl,rfl,rfl⟩ := Prod.mk.inj he |>.imp_right Prod.mk.inj
      have hh := ih (past := .bit b::past) ⟨dst.left.tail,.bit b::dst.right⟩ v d w hv
      simpa only [Nat.one_add,Nat.add_one] using precede
        (show roundTick ⟨.reverse,{s with a := ⟨past,.bit b::xs⟩,copy := dst}⟩ = _ from rfl) hh

def embedBody (s : Workspace) (a : State) : RState := ⟨.divide a.phase,fromBody s a.tape⟩

private theorem body_lift (s : Workspace) (e : Loop.Stream) (w : Traffic)
    (h : Loop.runStopped (body s) = some (e,w)) :
    Runs roundTick ⟨.divide .read,s⟩ (embedBody s ⟨.done,e⟩) w.reads := by
  apply lift (embedBody s) _ (stopped_runs (body s) h)
  intro a a' ha
  rcases a with ⟨p,z⟩
  cases p with
  | done => simp [tick] at ha
  | _ =>
    exact congrArg (Option.map (embedBody s)) ha

def afterDivide (d : Result) : Workspace :=
  ⟨d.input,d.prepared.source,d.division.numerator,d.division.denominator,
   d.division.wide,d.division.trial,d.division.remainder,d.division.quotient⟩

/-- The MSB conversion, scratch preparation, and restoring loop all run
under one finite controller on the same eight tapes. -/
theorem divide_runs (s : Workspace) {d : Result} (h : startRound s = some d) :
    ∃ clock, Runs roundTick ⟨.reverse,s⟩ ⟨.divide .done,afterDivide d⟩ clock ∧
      clock ≤ ops d.traffic+1 := by
  unfold startRound divide at h
  rcases hx : reverseFrom s.a.right s.a.left s.copy with _ | ⟨a,k,x⟩
  · simp [hx] at h
  rcases hs : Prepare.run (setup .copy s) with _ | ⟨p,y⟩
  · dsimp only [setup] at hs
    simp [hx,hs] at h
  let ready := fromPrep {s with a := a,copy := k} p
  let z := body ready
  have hs' : Prepare.run ⟨.copy,s.b,s.denominator,s.wide,s.trial,s.remainder⟩ = some (p,y) := hs
  simp only [hx,hs',bind,Option.bind] at h
  rcases hz : Loop.runStopped z with _ | ⟨out,w⟩
  · change (Loop.runStopped z).bind _ = _ at h
    rw [hz] at h
    cases h
  change (Loop.runStopped z).bind _ = _ at h
  rw [hz] at h
  cases Option.some.inj h
  have first := reverse_runs s s.a s.copy a k x hx
  obtain ⟨hp,second⟩ := prepare_runs {s with a := a, copy := k} (setup .copy s) hs
  have third := body_lift ready out w hz
  have sw : roundTick (embedPrep {s with a := a,copy := k} p) = some ⟨.divide .read,ready⟩ := by
    simp [roundTick,embedPrep,hp,ready]
  have total := join first (join second (precede sw third))
  refine ⟨_,total,?_⟩
  simp only [ops,Traffic.add]
  omega

end CoconutDecember.PEJ11PhysicalReduction.Clocked

namespace CoconutDecember.PEJ11PhysicalReduction.Clocked
open PEJ3ScoreTape (Cell Cursor)
open PEJ3PhysicalPrimitive (Traffic)
open PEJ3PhysicalDivider
open PEJ5WindowMachineTime.MachineCost (Runs)

theorem drive_inverse {k : Nat} {s e : NextDenominator.State k} {n : Nat}
    (h : NextDenominator.drive s = some (e,n)) :
    (∃ b, e.phase = .done b) ∧ Runs NextDenominator.tick s e n := by
  induction n generalizing s e with
  | zero =>
    rw [NextDenominator.drive] at h
    cases hp : s.phase <;> rw [hp] at h
    case done b =>
      change some (s,0) = _ at h
      cases Option.some.inj h
      exact ⟨⟨_,hp⟩,rfl⟩
    all_goals
      rcases hx : NextDenominator.tick s with _ | a
      · simp [hx] at h
      rcases hr : NextDenominator.drive a with _ | ⟨g,t⟩ <;> simp [hx,hr] at h
  | succ n ih =>
    rw [NextDenominator.drive] at h
    cases hp : s.phase <;> rw [hp] at h
    case done b => simp at h
    all_goals
      rcases hx : NextDenominator.tick s with _ | a
      · simp [hx] at h
      rcases hr : NextDenominator.drive a with _ | ⟨g,t⟩
      · simp [hx,hr] at h
      simp [hx,hr] at h
      obtain ⟨rfl,rfl⟩ := h
      obtain ⟨he,hs⟩ := ih hr
      exact ⟨he,by simpa only [Nat.one_add] using precede hx hs⟩

private theorem route_lift (s : Workspace) {d : NextDenominator.State 0} {n : Nat}
    (h : NextDenominator.drive (route (.copy false) s) = some (d,n)) :
    ∃ b, d.phase = .done b ∧ 0 < n ∧
      Runs roundTick ⟨.route (.copy false),s⟩ (routed s d) n := by
  obtain ⟨⟨b,hb⟩,hr⟩ := drive_inverse h
  refine ⟨b,hb,?_,?_⟩
  · cases n with
    | zero => change some (route (.copy false) s) = some d at hr; cases Option.some.inj hr; contradiction
    | succ => omega
  · apply lift (routed s) _ hr
    intro a z ha
    rcases a with ⟨ph,src,dst,other⟩
    cases ph with
    | done b => simp [NextDenominator.tick] at ha
    | _ =>
      have he : other = fun i => i.elim0 := funext fun i => i.elim0
      subst other
      exact congrArg (Option.map (routed s)) ha

theorem round_runs_of_result (s : Workspace) {e : Workspace} {again : Bool} {cost : Nat}
    (h : round s = some (e,again,cost)) :
    ∃ clock, Runs roundTick ⟨.reverse,s⟩ ⟨.done again,e⟩ clock ∧ clock+1 ≤ cost := by
  unfold round at h
  rcases hd : startRound s with _ | d
  · simp [hd] at h
  rcases ha : Loop.sweep false d.input d.input with _ | ⟨a,ap,aw⟩
  · simp [hd,ha] at h
  rcases hq : Loop.sweep false d.division.quotient d.division.quotient with _ | ⟨q,qp,qw⟩
  · simp [hd,ha,hq] at h
  let base := afterDivide d
  let pending : Workspace := {base with a := a,quotient := q}
  rcases ht : NextDenominator.drive (route (.copy false) pending) with _ | ⟨r,n⟩
  · dsimp only [route,pending,base,afterDivide] at ht
    simp [hd,ha,hq,ht] at h
  obtain ⟨b,hb,hpos,Hroute⟩ := route_lift pending ht
  dsimp only [route,pending,base,afterDivide] at ht
  simp only [hd,ha,hq,ht,bind,Option.bind,hb,pure,Pure.pure,Option.some.injEq,Prod.mk.injEq] at h
  obtain ⟨rfl,rfl,rfl⟩ := h
  obtain ⟨t,hdiv,hbound⟩ := divide_runs s hd
  have first := sweep_runs roundTick false
    (fun c _ => (⟨.resetInput,{base with a := c}⟩ : RState))
    (fun c _ => (⟨.resetQuotient,{base with a := c}⟩ : RState))
    (by intros; rfl) (by intros; rfl) _ _ _ _ _ ha
  have second := sweep_runs roundTick false
    (fun c _ => (⟨.resetQuotient,{base with a := a,quotient := c}⟩ : RState))
    (fun c _ => (⟨.route (.copy false),{base with a := a,quotient := c}⟩ : RState))
    (by intros; rfl) (by intros; rfl) _ _ _ _ _ hq
  have last : Runs roundTick (routed pending r)
      ⟨.done b,{pending with a := pending.b,b := r.dst,remainder := r.src}⟩ 1 := by
    change roundTick _ = _
    simp [roundTick,routed,hb]
  have full := join hdiv (precede (by rfl) (join first (join second (join Hroute last))))
  refine ⟨_,full,?_⟩
  unfold ops at *
  omega

end CoconutDecember.PEJ11PhysicalReduction.Clocked

namespace CoconutDecember.PEJ11PhysicalReduction.Clocked
open PEJ3ScoreTape (Cell Cursor)
open PEJ3BitSubtract (value)
open PEJ5WindowMachineTime.MachineCost (Runs)

/-- The same A/B tape identities persist for the entire Euclidean run.
A single Boolean stores which head is currently the dividend. -/
def orient (flipped : Bool) (w : Workspace) : Workspace :=
  if flipped then {w with a := w.b,b := w.a} else w

theorem orient_twice (f : Bool) (w : Workspace) : orient f (orient f w) = w := by
  cases f <;> rfl

structure EState where
  phase : RoundPhase
  flipped : Bool
  tapes : Workspace
  deriving DecidableEq, Repr

def physical (f : Bool) (s : RState) : EState :=
  let f' := match s.phase with | .done _ => !f | _ => f
  ⟨s.phase,f',orient f' s.w⟩

def euclidTick (s : EState) : Option EState :=
  match s.phase with
  | .done true => some {s with phase := .reverse}
  | .done false => none
  | _ => (roundTick ⟨s.phase,orient s.flipped s.tapes⟩).map (physical s.flipped)

/-- Rotation of the Euclidean operands writes no data and changes no
physical head position. Only the control's interpretation of A/B changes. -/
theorem feedback_switch (f b : Bool) (w : Workspace) :
    euclidTick ⟨.route (.done b),f,w⟩ = some ⟨.done b,!f,w⟩ := by
  cases f <;> rfl

theorem round_lift (f : Bool) (s e : Workspace) (b : Bool) (n : Nat)
    (hr : Runs roundTick ⟨.reverse,s⟩ ⟨.done b,e⟩ n) :
    Runs euclidTick ⟨.reverse,f,orient f s⟩ ⟨.done b,!f,orient (!f) e⟩ n := by
  apply lift (physical f) _ hr
  intro a z h
  rcases a with ⟨phase,w⟩
  cases phase with
  | done b => simp [roundTick] at h
  | _ =>
    unfold euclidTick physical
    dsimp only
    rw [orient_twice,h]
    rfl

/-- The first terminating zero remainder returns the final framed bank,
including its physical head positions. Every completed nonterminal round
has one explicit iteration-control tick. -/
theorem euclid_runs_of_result (s e : Workspace) (cost : Nat) (f : Bool)
    (h : euclid s = some (e,cost)) :
    ∃ finalFlip ticks, Runs euclidTick ⟨.reverse,f,orient f s⟩
      ⟨.done false,finalFlip,orient finalFlip e⟩ ticks ∧ ticks ≤ cost := by
  rw [euclid] at h
  rcases hr : round s with _ | ⟨r,b,now⟩
  · simp [hr] at h
  obtain ⟨clock,hruns,hcost⟩ := round_runs_of_result s hr
  have hfirst := round_lift f s r b clock hruns
  cases b with
  | false =>
    simp only [hr,bind,Option.bind,Bool.false_eq_true,↓reduceIte,pure,Pure.pure,
      Option.some.injEq,Prod.mk.injEq] at h
    obtain ⟨rfl,rfl⟩ := h
    exact ⟨_,_,hfirst,by omega⟩
  | true =>
    rcases he : euclid r with _ | ⟨z,later⟩
    · simp [hr,he] at h
    simp only [hr,he,bind,Option.bind,↓reduceIte,pure,Pure.pure,Option.some.injEq,Prod.mk.injEq] at h
    obtain ⟨rfl,rfl⟩ := h
    obtain ⟨last,t,hrest,hbound⟩ := euclid_runs_of_result r z later (!f) he
    have next : euclidTick ⟨.done true,!f,orient (!f) r⟩ =
        some ⟨.reverse,!f,orient (!f) r⟩ := rfl
    exact ⟨last,_,join hfirst (precede next hrest),by omega⟩
termination_by cost
decreasing_by omega

theorem euclid_fixed (a b : List Bool) (frame : Frames) (hb : 0 < value b) :
    let m := max a.length b.length
    ∃ g z outFrame orientation ticks,
      Runs euclidTick ⟨.reverse,false,framed a b frame⟩
        ⟨.done false,orientation,orient orientation (framed g z outFrame)⟩ ticks ∧
      value g = Nat.gcd (value a) (value b) ∧ value z = 0 ∧
      g.length ≤ m ∧ z.length ≤ m ∧ ticks ≤ (2*b.length)*roundBudget m m := by
  obtain ⟨g,z,out,w,he,hg,hz,hlen,hzlen,hbound⟩ := euclid_framed a b frame hb
  obtain ⟨f,t,hr,ht⟩ := euclid_runs_of_result _ _ _ false he
  exact ⟨g,z,out,f,t,hr,hg,hz,hlen,hzlen,ht.trans hbound⟩

end CoconutDecember.PEJ11PhysicalReduction.Clocked

namespace CoconutDecember.PEJ11PhysicalReduction.Clocked
open PEJ3ScoreTape (Cursor Cell)
open PEJ5WindowMachineTime.MachineCost (Runs)

def afterDivision : RoundPhase → Bool
  | .resetInput | .resetQuotient | .route _ | .done _ => true
  | _ => false

private theorem after_step {s z : RState} (h : roundTick s = some z)
    (hl : afterDivision s.phase) : afterDivision z.phase := by
  rcases s with ⟨p,w⟩
  cases p with
  | reverse | prepare | pad | divide => contradiction
  | resetInput | resetQuotient =>
    unfold roundTick at h
    dsimp only at h
    split at h <;> first | contradiction | (cases Option.some.inj h; rfl)
  | route ph =>
    cases ph with
    | done b =>
      cases Option.some.inj h
      rfl
    | _ =>
      change (NextDenominator.tick _).map _ = some z at h
      obtain ⟨ret,_,rfl⟩ := Option.map_eq_some_iff.mp h
      rfl
  | done => contradiction

theorem path_cut {A : Type} {next : A → Option A} (accept : A → Bool) (after : A → Bool)
    (closed : ∀ x y, next x = some y → after x → after y)
    (exit : ∀ x y, next x = some y → accept x → after y)
    {a e : A} {n : Nat} (hr : Runs next a e n) (he : after e = false) :
    Runs (fun x => if accept x then none else next x) a e n := by
  have both : after a = false ∧ Runs (fun x => if accept x then none else next x) a e n := by
    induction n generalizing a with
    | zero => change some a = some e at hr; cases Option.some.inj hr; exact ⟨he,rfl⟩
    | succ n ih =>
      unfold Runs at hr
      rw [Function.iterate_succ_apply] at hr
      change (fun o : Option A => o.bind next)^[n] (next a) = some e at hr
      rcases ha : next a with _ | y
      · rw [ha,Function.iterate_fixed (f := fun o : Option A => o.bind next) rfl] at hr
        contradiction
      rw [ha] at hr
      obtain ⟨hafter,hcut⟩ := ih hr
      have before : after a = false := Bool.eq_false_iff.mpr fun h => by
        have positive := closed a y ha h
        simp [hafter] at positive
      have active : accept a = false := Bool.eq_false_iff.mpr fun h => by
        have positive := exit a y ha h
        simp [hafter] at positive
      have first : (if accept a then none else next a) = some y := by simp [active,ha]
      refine ⟨before,?_⟩
      simpa only [Nat.one_add] using precede first hcut
  exact both.2

def divEnded (x : RState) := decide (x.phase = .divide .done)
def divTick (x : RState) : Option RState :=
  if divEnded x then none else roundTick x

theorem div_only_runs (s : Workspace) {d : Result} (h : startRound s = some d) :
    ∃ clock, Runs divTick ⟨.reverse,s⟩ ⟨.divide .done,afterDivide d⟩ clock ∧
      clock ≤ ops d.traffic+1 := by
  obtain ⟨n,hr,hb⟩ := divide_runs s h
  refine ⟨n,?_,hb⟩
  apply path_cut divEnded (fun x => afterDivision x.phase) (fun _ _ => after_step) _ hr rfl
  intro x y ht he
  have hp : x.phase = .divide .done := of_decide_eq_true he
  cases x with
  | mk ph w =>
    change ph = _ at hp
    subst ph
    cases Option.some.inj ht
    rfl

end CoconutDecember.PEJ11PhysicalReduction.Clocked

namespace CoconutDecember.PEJ11PhysicalReduction.Clocked
open PEJ3ScoreTape (Cell Cursor)
open PEJ3PhysicalPrimitive (Traffic)
open PEJ3TapeWrite (writeRight)
open PEJ3PhysicalDivider
open PEJ5WindowMachineTime.MachineCost (Runs)

inductive ClonePhase | copy | source | destination | done deriving DecidableEq, Repr
structure CloneState where
  phase : ClonePhase
  src : Cursor
  dst : Cursor
  deriving DecidableEq, Repr

def cloneTick (c : CloneState) : Option CloneState :=
  match c.phase with
  | .copy =>
    match c.src.right with
    | .bit b :: t => some ⟨.copy,⟨.bit b::c.src.left,t⟩,writeRight (.bit b) c.dst⟩
    | .stop :: _ => some ⟨.source,c.src,⟨c.dst.left,.stop::c.dst.right.tail⟩⟩
    | _ => none
  | .source =>
    match c.src.left with
    | .bit b :: t => some ⟨.source,⟨t,.bit b::c.src.right⟩,c.dst⟩
    | .origin :: _ => some ⟨.destination,c.src,c.dst⟩
    | _ => none
  | .destination =>
    match c.dst.left with
    | .bit b :: t => some ⟨.destination,c.src,⟨t,.bit b::c.dst.right⟩⟩
    | .origin :: _ => some ⟨.done,c.src,c.dst⟩
    | _ => none
  | .done => none

private theorem forward_runs (src dst ret target : Cursor) (work : Nat)
    (h : forwardCopy src.right src.left dst = some (ret,target,work)) :
    ∃ n, Runs cloneTick ⟨.copy,src,dst⟩ ⟨.source,ret,target⟩ n ∧ n+1 ≤ work := by
  rcases src with ⟨past,cells⟩
  induction cells generalizing past dst ret target work with
  | nil => simp [forwardCopy] at h
  | cons x xs ih =>
    cases x with
    | sign | origin | endRows => simp [forwardCopy] at h
    | stop =>
      simp only [forwardCopy,Option.some.injEq,Prod.mk.injEq] at h
      obtain ⟨rfl,rfl,rfl⟩ := h
      exact ⟨1,rfl,by decide⟩
    | bit b =>
      simp only [forwardCopy] at h
      obtain ⟨⟨v,d,w⟩,hv,he⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨rfl,rfl,rfl⟩ := Prod.mk.inj he |>.imp_right Prod.mk.inj
      obtain ⟨t,hh,hbound⟩ := ih (past := .bit b::past) _ _ _ _ hv
      exact ⟨_,precede (by rfl) hh,by change (1+t)+1 ≤ w+4; omega⟩

theorem clone_runs (s d a b : Cursor) (work : Nat) (h : cloneFrame s d = some (a,b,work)) :
    ∃ n, Runs cloneTick ⟨.copy,s,d⟩ ⟨.done,a,b⟩ n ∧ n+1 ≤ work := by
  rcases hf : forwardCopy s.right s.left d with _ | ⟨src,dst,v⟩
  · simp [cloneFrame,hf] at h
  rcases hs : Loop.sweep false src src with _ | ⟨ss,st,u⟩
  · simp [cloneFrame,hf,hs] at h
  rcases hd : Loop.sweep false dst dst with _ | ⟨dd,dt,z⟩
  · simp [cloneFrame,hf,hs,hd] at h
  simp only [cloneFrame,hf,hs,hd,bind,Option.bind,pure,Pure.pure,Option.some.injEq,Prod.mk.injEq] at h
  obtain ⟨rfl,rfl,rfl⟩ := h
  obtain ⟨n,hcopy,hbound⟩ := forward_runs _ _ _ _ _ hf
  have hsrc := sweep_runs cloneTick false
    (fun s _ => (⟨.source,s,dst⟩ : CloneState))
    (fun s _ => (⟨.destination,s,dst⟩ : CloneState))
    (by intros; rfl) (by intros; rfl) _ _ _ _ _ hs
  have hdst := sweep_runs cloneTick false
    (fun d _ => (⟨.destination,ss,d⟩ : CloneState))
    (fun d _ => (⟨.done,ss,d⟩ : CloneState))
    (by intros; rfl) (by intros; rfl) _ _ _ _ _ hd
  exact ⟨_,join hcopy (join hsrc hdst),by unfold ops; omega⟩

end CoconutDecember.PEJ11PhysicalReduction.Clocked

namespace CoconutDecember.PEJ11PhysicalReduction.Clocked
open PEJ3ScoreTape (Cell Cursor)
open PEJ3PhysicalPrimitive (Traffic)
open PEJ3PhysicalDivider
open PEJ5WindowMachineTime.MachineCost (Runs)


inductive QPhase
  | division (phase : RoundPhase) | collect (phase : NextDenominator.Phase)
  | origin | trim (phase : PEJ3FixedTape.Trim.Label)
  deriving DecidableEq, Repr

structure QState where
  phase : QPhase
  w : Workspace
  out : Cursor
  deriving DecidableEq, Repr

private def inDivision (out : Cursor) (p : RState) : QState := ⟨.division p.phase,p.w,out⟩
private def inCollector (w : Workspace) (c : NextDenominator.State 0) : QState :=
  ⟨.collect c.phase,{w with quotient := c.src},c.dst⟩
private def inTrim (w : Workspace) (c : PEJ3FixedTape.Trim.Config) : QState :=
  ⟨.trim c.label,w,c.tape⟩

def quotientTick (neg : Bool) (s : QState) : Option QState :=
  match s.phase with
  | .division p =>
    if p = .divide .done then some {s with phase := .collect (.copy false)}
    else (divTick ⟨p,s.w⟩).map (inDivision s.out)
  | .collect (.done nz) =>
    some {s with phase := .origin, out := ⟨s.out.left.tail,.sign (neg && nz)::s.out.right⟩}
  | .collect p =>
    (NextDenominator.tick ⟨p,s.w.quotient,s.out,fun i : Fin 0 => i.elim0⟩).map (inCollector s.w)
  | .origin => some {s with phase := .trim .origin,out := ⟨s.out.left.tail,.origin::s.out.right⟩}
  | .trim .halt | .trim .reject => none
  | .trim p => some (inTrim s.w (PEJ3FixedTape.Trim.tick ⟨p,s.out⟩).1)

private theorem div_lift (neg : Bool) (out : Cursor) {a z : RState} {n : Nat}
    (h : Runs divTick a z n) : Runs (quotientTick neg) (inDivision out a) (inDivision out z) n := by
  apply lift (inDivision out) _ h
  intro s t ht
  by_cases hs : s.phase = .divide .done
  · simp [divTick,divEnded,hs] at ht
  · simp [quotientTick,inDivision,hs,ht]

private theorem collect_lift (neg : Bool) (w : Workspace) {a z : NextDenominator.State 0} {n : Nat}
    (h : Runs NextDenominator.tick a z n) :
    Runs (quotientTick neg) (inCollector w a) (inCollector w z) n := by
  apply lift (inCollector w) _ h
  intro s t ht
  rcases s with ⟨p,src,dst,other⟩
  have he : other = fun i => i.elim0 := funext fun i => i.elim0
  subst other
  cases p with
  | done => simp [NextDenominator.tick] at ht
  | _ => exact congrArg (Option.map (inCollector w)) ht

private theorem trim_tick_reads (c : PEJ3FixedTape.Trim.Config)
    (h : ¬(c.label = .halt ∨ c.label = .reject)) : (PEJ3FixedTape.Trim.tick c).2.reads = 1 := by
  rcases c with ⟨p,⟨left,right⟩⟩
  cases p <;> first | exact False.elim (h (Or.inl rfl)) | exact False.elim (h (Or.inr rfl)) | skip
  all_goals cases right with
    | nil => rfl
    | cons x xs =>
      cases x <;> first | rfl | (cases left <;> rfl) |
        (rename_i b; cases b <;> cases left <;> rfl)

private theorem trim_runs (neg : Bool) (w : Workspace) (s : PEJ3FixedTape.Trim.Config) :
    Runs (quotientTick neg) (inTrim w s) (inTrim w (PEJ3FixedTape.Trim.run s).1)
        (PEJ3FixedTape.Trim.run s).2.reads := by
  induction s using PEJ3FixedTape.Trim.run.induct with
  | case1 s h => rw [PEJ3FixedTape.Trim.run,dif_pos h]; rfl
  | case2 s h p ih =>
    have h' : ¬(s.label = .halt ∨ s.label = .reject) := h
    have step : quotientTick neg (inTrim w s) = some (inTrim w p.1) := by
      rcases s with ⟨l,cur⟩
      cases l <;> first | rfl | exact False.elim (h' (Or.inl rfl)) | exact False.elim (h' (Or.inr rfl))
    rw [PEJ3FixedTape.Trim.run,dif_neg h]
    change Runs _ _ _ ((PEJ3FixedTape.Trim.tick s).2.reads + _)
    rw [trim_tick_reads s h']
    exact precede step ih

theorem quotient_runs_of_result (neg : Bool) (a b : Cursor) (bank : Workspace) (out endOut g : Cursor)
    (work : Nat) (h : quotientWord neg a b bank out = some (endOut,g,work)) :
    ∃ last clock, Runs (quotientTick neg)
          ⟨.division .reverse,{bank with a := a,b := b},out⟩ ⟨.trim .halt,last,endOut⟩ clock ∧
      last.b = g ∧ clock+1 ≤ work := by
  let start : Workspace := {bank with a := a,b := b}
  rcases hd : startRound start with _ | d
  · dsimp only [start,startRound] at hd
    simp [quotientWord,hd] at h
  have hd' := hd
  dsimp only [start,startRound] at hd'
  let copyIn : NextDenominator.State 0 := ⟨.copy false,d.division.quotient,out,fun i => i.elim0⟩
  rcases hc : NextDenominator.drive copyIn with _ | ⟨ready,n⟩
  · dsimp only [copyIn] at hc
    simp [quotientWord,hd',hc] at h
  obtain ⟨⟨nz,hnz⟩,hcopy⟩ := drive_inverse hc
  have hn : 0 < n := by
    cases n with
    | zero => change some copyIn = some ready at hcopy; cases Option.some.inj hcopy; contradiction
    | succ => omega
  let tagged := tag (neg && nz) ready.dst
  rcases ht : PEJ3FixedTape.Trim.run ⟨.origin,tagged⟩ with ⟨ret,v⟩
  dsimp only [copyIn] at hc
  unfold quotientWord at h
  simp only [hd',hc,bind,Option.bind,hnz] at h
  change (PEJ3FixedTape.Trim.runAtOrigin tagged).bind _ = _ at h
  unfold PEJ3FixedTape.Trim.runAtOrigin at h
  rw [ht] at h
  by_cases hh : ret.label = .halt
  · simp only [hh,↓reduceIte,Option.bind,pure,Pure.pure,Option.some.injEq,Prod.mk.injEq] at h
    obtain ⟨rfl,rfl,rfl⟩ := h
    obtain ⟨n0,hdv,hmax⟩ := div_only_runs start hd
    let last := {(afterDivide d) with quotient := ready.src}
    have ha := div_lift neg out hdv
    have hb := collect_lift neg (afterDivide d) hcopy
    have bridge : quotientTick neg (inDivision out ⟨.divide .done,afterDivide d⟩) =
        some (inCollector (afterDivide d) copyIn) := rfl
    have signStep : quotientTick neg (inCollector (afterDivide d) ready) =
        some ⟨.origin,last,⟨ready.dst.left.tail,.sign (neg && nz)::ready.dst.right⟩⟩ := by
      simp [quotientTick,inCollector,hnz,last]
    have originStep : quotientTick neg ⟨.origin,last,⟨ready.dst.left.tail,.sign (neg && nz)::ready.dst.right⟩⟩ =
        some (inTrim last ⟨.origin,tagged⟩) := rfl
    have tail := trim_runs neg last ⟨.origin,tagged⟩
    rw [ht] at tail
    have total := join ha (precede bridge (join hb (precede signStep (precede originStep tail))))
    refine ⟨last,n0+(1+(n+(1+(1+v.reads)))),?_,rfl,?_⟩
    · simpa only [inDivision,start,inTrim,hh] using total
    · unfold ops at *
      omega
  · simp [hh] at h

end CoconutDecember.PEJ11PhysicalReduction.Clocked

namespace CoconutDecember.PEJ11PhysicalReduction.Clocked
open PEJ3ScoreTape (Cursor Cell)
open PEJ5WindowMachineTime.MachineCost (Runs)

structure Store where
  a : Cursor
  b : Cursor
  gcdBank : Workspace
  numeratorBank : Workspace
  denominatorBank : Workspace
  numeratorOut : Cursor
  denominatorOut : Cursor
  deriving DecidableEq, Repr

inductive Controller
  | clone (numerator : Bool) (p : ClonePhase)
  | gcd (p : RoundPhase) (orientation : Bool)
  | quotient (numerator orientation : Bool) (p : QPhase)
  deriving DecidableEq, Repr

structure FixedState where
  ctrl : Controller
  tapes : Store
  deriving DecidableEq, Repr

def saveView (num : Bool) (p : ClonePhase) (s : Store) : CloneState :=
  if num then ⟨p,s.a,s.gcdBank.a⟩ else ⟨p,s.b,s.gcdBank.b⟩

def inSave (num : Bool) (s : Store) (c : CloneState) : FixedState :=
  ⟨.clone num c.phase,
    if num then {s with a := c.src,gcdBank := {s.gcdBank with a := c.dst}}
    else {s with b := c.src,gcdBank := {s.gcdBank with b := c.dst}}⟩

def inEuclid (s : Store) (c : EState) : FixedState :=
  ⟨.gcd c.phase c.flipped,{s with gcdBank := c.tapes}⟩

def outputView (num f : Bool) (p : QPhase) (s : Store) : QState :=
  let g := (orient f s.gcdBank).a
  if num then ⟨p,{s.numeratorBank with a := s.a,b := g},s.numeratorOut⟩
  else ⟨p,{s.denominatorBank with a := s.b,b := g},s.denominatorOut⟩

/-- The static bank's two unused operand slots remain untouched. The
original operand tape and the selected physical gcd tape are the two
active input heads. No transfer of whole words occurs at a call. -/
def inOutput (num f : Bool) (s : Store) (c : QState) : FixedState :=
  let g := if f then {s.gcdBank with b := c.w.b} else {s.gcdBank with a := c.w.b}
  ⟨.quotient num f c.phase,
   if num then {s with
      a := c.w.a
      gcdBank := g
      numeratorBank := {c.w with a := s.numeratorBank.a,b := s.numeratorBank.b}
      numeratorOut := c.out}
    else {s with
      b := c.w.a
      gcdBank := g
      denominatorBank := {c.w with a := s.denominatorBank.a,b := s.denominatorBank.b}
      denominatorOut := c.out}⟩

def fixedTick (negative : Bool) (s : FixedState) : Option FixedState :=
  let w := s.tapes
  match s.ctrl with
  | .clone true .done => some ⟨.clone false .copy,w⟩
  | .clone false .done => some ⟨.gcd .reverse false,w⟩
  | .clone num p => (cloneTick (saveView num p w)).map (inSave num w)
  | .gcd (.done false) f => some ⟨.quotient true f (.division .reverse),w⟩
  | .gcd p f => (euclidTick ⟨p,f,w.gcdBank⟩).map (inEuclid w)
  | .quotient true f (.trim .halt) => some ⟨.quotient false f (.division .reverse),w⟩
  | .quotient num f p =>
    (quotientTick (num && negative) (outputView num f p w)).map (inOutput num f w)

private theorem save_runs (neg num : Bool) (s : Store) {a z : CloneState} {n : Nat}
    (h : Runs cloneTick a z n) :
    Runs (fixedTick neg) (inSave num s a) (inSave num s z) n := by
  apply lift (inSave num s) _ h
  intro a z ha
  rcases a with ⟨p,x,y⟩
  cases p with
  | done => contradiction
  | _ => cases num <;> exact congrArg (Option.map (inSave _ s)) ha

private theorem gcd_runs (neg : Bool) (s : Store) {a z : EState} {n : Nat}
    (h : Runs euclidTick a z n) : Runs (fixedTick neg) (inEuclid s a) (inEuclid s z) n := by
  apply lift (inEuclid s) _ h
  intro a z ha
  rcases a with ⟨p,f,w⟩
  cases p with
  | done b => cases b with
    | false => contradiction
    | true => exact congrArg (Option.map (inEuclid s)) ha
  | _ => exact congrArg (Option.map (inEuclid s)) ha

private theorem output_runs (neg num f : Bool) (s : Store) {a z : QState} {n : Nat}
    (h : Runs (quotientTick (num && neg)) a z n) :
    Runs (fixedTick neg) (inOutput num f s a) (inOutput num f s z) n := by
  apply lift (inOutput num f s) _ h
  intro a z ha
  rcases a with ⟨p,w,out⟩
  cases p with
  | trim l =>
    cases l <;> first | contradiction |
      (cases num <;> cases f <;> exact congrArg (Option.map (inOutput _ _ s)) ha)
  | _ => cases num <;> cases f <;> exact congrArg (Option.map (inOutput _ _ s)) ha

theorem normalize_runs_of_result (neg : Bool) (s : Store) {r : NormalResult}
    (h : normalize neg s.a s.b s.gcdBank s.numeratorBank s.denominatorBank
      s.numeratorOut s.denominatorOut = some r) :
    ∃ f final ticks, Runs (fixedTick neg) ⟨.clone true .copy,s⟩
        ⟨.quotient false f (.trim .halt),final⟩ ticks ∧
      final.numeratorOut = r.numerator ∧ final.denominatorOut = r.denominator ∧ ticks ≤ r.cost := by
  unfold normalize at h
  rcases ha : cloneFrame s.a s.gcdBank.a with _ | ⟨a,gA,ca⟩
  · simp [ha] at h
  rcases hb : cloneFrame s.b s.gcdBank.b with _ | ⟨b,gB,cb⟩
  · simp [ha,hb] at h
  let gx := {s.gcdBank with a := gA,b := gB}
  rcases hg : euclid gx with _ | ⟨g,cg⟩
  · dsimp only [gx] at hg
    simp [ha,hb,hg] at h
  rcases hn : quotientWord neg a g.a s.numeratorBank s.numeratorOut with _ | ⟨nOut,held,cn⟩
  · dsimp only [gx] at hg
    simp [ha,hb,hg,hn] at h
  rcases hd : quotientWord false b held s.denominatorBank s.denominatorOut with _ | ⟨dOut,_,cd⟩
  · dsimp only [gx] at hg
    simp [ha,hb,hg,hn,hd] at h
  dsimp only [gx] at hg
  simp only [ha,hb,hg,hn,hd,bind,Option.bind,pure,Pure.pure,Option.some.injEq] at h
  subst r
  obtain ⟨ta,asave,hca⟩ := clone_runs _ _ _ _ _ ha
  obtain ⟨tb,bsave,hcb⟩ := clone_runs _ _ _ _ _ hb
  obtain ⟨f,tg,gRun,hcg⟩ := euclid_runs_of_result _ _ _ false hg
  obtain ⟨nBank,tn,nRun,ng,hcn⟩ := quotient_runs_of_result _ _ _ _ _ _ _ _ hn
  obtain ⟨dBank,td,dRun,_,hcd⟩ := quotient_runs_of_result _ _ _ _ _ _ _ _ hd
  let sa := (inSave true s ⟨.done,a,gA⟩).tapes
  let sb := (inSave false sa ⟨.done,b,gB⟩).tapes
  let sg := (inEuclid sb ⟨.done false,f,orient f g⟩).tapes
  let sn := (inOutput true f sg ⟨.trim .halt,nBank,nOut⟩).tapes
  let sd := (inOutput false f sn ⟨.trim .halt,dBank,dOut⟩).tapes
  let qnIn : QState := ⟨.division .reverse,{s.numeratorBank with a := a,b := g.a},s.numeratorOut⟩
  let qdIn : QState := ⟨.division .reverse,{s.denominatorBank with a := b,b := held},s.denominatorOut⟩
  have t1 := save_runs neg true s asave
  have t2 := save_runs neg false sa bsave
  have t3 := gcd_runs neg sb gRun
  have t4 := output_runs neg true f sg nRun
  have t5 := output_runs neg false f sn dRun
  have sw3 : fixedTick neg (inEuclid sb ⟨.done false,f,orient f g⟩) =
      some (inOutput true f sg qnIn) := by cases f <;> rfl
  have sw4 : fixedTick neg (inOutput true f sg ⟨.trim .halt,nBank,nOut⟩) =
      some (inOutput false f sn qdIn) := by
    cases f <;> simp [fixedTick,inOutput,qdIn,sn,sg,sb,sa,inEuclid,inSave,ng]
  have total := join t1 (precede (by rfl) (join t2
    (precede (by rfl) (join t3 (precede sw3 (join t4 (precede sw4 t5)))))))
  refine ⟨f,sd,_,total,?_,?_,?_⟩
  · rfl
  · rfl
  · dsimp only
    omega

end CoconutDecember.PEJ11PhysicalReduction.Clocked

namespace CoconutDecember.PEJ11PhysicalReduction.Clocked

section
set_option backward.isDefEq.respectTransparency false
deriving instance Fintype for PEJ3PhysicalDivider.Label
deriving instance Fintype for PEJ3PhysicalDivider.Prepare.Phase
deriving instance Fintype for PEJ3FixedTape.Trim.Label
deriving instance Fintype for NextDenominator.Phase
deriving instance Fintype for Phase
deriving instance Fintype for RoundPhase
deriving instance Fintype for QPhase
deriving instance Fintype for ClonePhase
deriving instance Fintype for Controller

theorem controller_finite : Finite Controller := inferInstance
end
end CoconutDecember.PEJ11PhysicalReduction.Clocked

namespace CoconutDecember.PEJ11PhysicalReduction.Clocked

open PEJ3ScoreTape (Cursor Cell encodeWord)
open PEJ3BitSubtract (value)
open PEJ3WeightEncode (encode)
open PEJ3PhysicalDivider
open PEJ5WindowMachineTime.MachineCost (Runs)

def terminal (s : FixedState) : Bool :=
  match s.ctrl with | .quotient false _ (.trim .halt) => true | _ => false

/-- The first stopping time is counted by iterating the very same
single-step transition used in Runs. Its result is computed without fuel. -/
def executeFixed (neg : Bool) (s : FixedState) : Option (FixedState × Nat) := do
  if terminal s then return (s,0)
  else
    let t ← fixedTick neg s
    let (e,n) ← executeFixed neg t
    return (e,n+1)
partial_fixpoint

private theorem stop_has_no_step (neg : Bool) (e : FixedState) (he : terminal e) :
    fixedTick neg e = none := by
  rcases e with ⟨ph,s⟩
  cases ph with
  | clone | gcd => contradiction
  | quotient b f q =>
    cases b with
    | true => contradiction
    | false =>
      cases q with
      | division | collect | origin => contradiction
      | trim l => cases l <;> first | contradiction | rfl

theorem exact_clock {neg : Bool} {a e : FixedState} {n : Nat}
    (h : Runs (fixedTick neg) a e n) (he : terminal e) :
    executeFixed neg a = some (e,n) := by
  induction n generalizing a with
  | zero =>
    change some a = some e at h
    cases Option.some.inj h
    rw [executeFixed,if_pos he]
    rfl
  | succ n ih =>
    unfold Runs at h
    rw [Function.iterate_succ_apply] at h
    change (fun o : Option FixedState => o.bind (fixedTick neg))^[n] (fixedTick neg a) = some e at h
    rcases ha : fixedTick neg a with _ | z
    · rw [ha,Function.iterate_fixed (f := fun o : Option FixedState => o.bind (fixedTick neg)) rfl] at h
      contradiction
    rw [ha] at h
    have live : ¬ terminal a := by
      intro hs
      rw [stop_has_no_step neg a hs] at ha
      contradiction
    rw [executeFixed,if_neg live,ha]
    dsimp only [bind,Option.bind]
    rw [ih h]
    rfl

structure WithTapes (k : Nat) where
  fixed : FixedState
  other : Fin k → Cursor

def step {k : Nat} (neg : Bool) (s : WithTapes k) : Option (WithTapes k) :=
  (fixedTick neg s.fixed).map fun t => ⟨t,s.other⟩

def initial (a b : List Bool) (ap atail bp bt np nt dp dt : List Cell)
    (gf nf df : Frames) : FixedState :=
  ⟨.clone true .copy,⟨Prepare.ready ap a atail,Prepare.ready bp b bt,framed [] [] gf,
    framed [] [] nf,framed [] [] df,stack np nt,stack dp dt⟩⟩

/-- Both signs use the same finite control. The input consists of actual
LSB words with any leading high zeros. The result is two marked canonical
signed words. Arbitrarily many fixed caller tapes retain their exact data
and head positions during this single clocked execution. -/
theorem normalize_fixed {k : Nat} (neg : Bool) (a b : List Bool) (hb : 0 < value b)
    (ap atail bp bt np nt dp dt : List Cell) (gf nf df : Frames) (other : Fin k → Cursor) :
    let m := max a.length b.length
    let r := encodedRat neg (value a) (value b)
    let src := initial a b ap atail bp bt np nt dp dt gf nf df
    ∃ f final nTail dTail ticks,
      let dst : FixedState := ⟨.quotient false f (.trim .halt),final⟩
      Runs (step neg) (⟨src,other⟩ : WithTapes k) ⟨dst,other⟩ ticks ∧
      executeFixed neg src = some (dst,ticks) ∧
      final.numeratorOut = ⟨np.tail,.origin :: encodeWord (decide (r.num < 0),encode r.num.natAbs) ++ nTail⟩ ∧
      final.denominatorOut = ⟨dp.tail,.origin :: encodeWord (false,encode r.den) ++ dTail⟩ ∧
      ticks ≤ 40*m^3+160*m^2+206*m+108 := by
  let src := initial a b ap atail bp bt np nt dp dt gf nf df
  obtain ⟨nTail,dTail,c,hr,hbnd⟩ := normalize_framed neg a b hb ap atail bp bt np nt dp dt gf nf df
  obtain ⟨f,final,ticks,hm,hn,hd,ht⟩ := normalize_runs_of_result neg src.tapes hr
  have saved := lift (dst := step neg) (fun z => (⟨z,other⟩ : WithTapes k))
    (by intro a b h; exact congrArg (Option.map fun z => (⟨z,other⟩ : WithTapes k)) h) hm
  refine ⟨f,final,nTail,dTail,ticks,saved,exact_clock hm rfl,hn,hd,?_⟩
  rw [←normalizeBudget_eq]
  exact ht.trans hbnd

private def readWord (c : Cursor) := c.right.takeWhile (fun e => e != .stop)

def boundaryClock (neg : Bool) (a b : List Bool) : Option (List Cell × List Cell × Nat) := do
  let s := initial a b [] [] [] [] [] [] [] [] default default default
  let (ret,clock) ← executeFixed neg s
  return (readWord ret.tapes.numeratorOut,readWord ret.tapes.denominatorOut,clock)


end CoconutDecember.PEJ11PhysicalReduction.Clocked

namespace CoconutDecember.PEJ11PositionMachineTime.J5Adapter.Native.ProductCode

open PEJ3ScoreTape (Cell Cursor)
open PEJ3FixedStack PEJ3FixedStack.Serialization PEJ3FixedStack.Call
open PEJ3FixedStack.Multiply (Slot)
open PEJ3FixedStack.Physical (Tape)
open PEJ3PhysicalHorner
open PEJ5WindowMachineTime.EntryMachine (Ports Labels Symbol Config Stmt)
open PEJ5WindowMachineTime.MachineCost (Runs)
open CursorCode (Instr)
open NativeTape (physCell)
open Function (update)

variable {I J K T A L S : Type}

/-- A physical tape holds an explicit current symbol, even on blanks. -/
def asCursor (t : Tape) : Cursor :=
  ⟨t.left.map physCell,physCell t.current :: t.right.map physCell⟩

def view (f : I → Cursor) (b : Product.Banks) : I ⊕ Slot → Cursor
  | .inl i => f i
  | .inr j => asCursor (b.read j)

abbrev Key (I : Type) := Side (I ⊕ Slot)

end CoconutDecember.PEJ11PositionMachineTime.J5Adapter.Native.ProductCode

namespace CoconutDecember.PEJ11PositionMachineTime.J5Adapter.Native

open PEJ3ScoreTape (Cell Cursor)
open PEJ3FixedTape.ThresholdSearch (Phase Stride)
open PEJ5WindowMachineTime.EntryMachine (Ports Labels Symbol Config Stmt)
open PEJ5WindowMachineTime.MachineCost (Runs)
open PEJ11PositionMachine.Series
open CursorCode (Instr)
open Function (update)
variable {A I T L S : Type}

namespace ThresholdCode

private def keep (le a b : Bool) : Bool := if a = b then le else b

/-- Fixed control for the low-order-first comparison used both by the
precision search and by the exact rational test in (J.11). Equal bits keep
the preceding decision, initially true, even at both stop cells. -/
def select (s : Stride) (lab : Phase) (a b : Option Cell) : Triple Phase :=
  match lab with
  | .start =>
    match a,b with
    | some (.sign false),some (.sign false) => ⟨.compare true,.right,.right,.stay⟩
    | _,_ => ⟨.reject,.stay,.stay,.stay⟩
  | .compare le =>
    match a,b with
    | some (.bit x),some (.bit y) => ⟨.compare (keep le x y),.right,.right,.stay⟩
    | some (.bit x),some .stop => ⟨.compare (keep le x false),.right,.stay,.stay⟩
    | some .stop,some (.bit y) => ⟨.compare (keep le false y),.stay,.right,.stay⟩
    | some .stop,some .stop => ⟨.rewindTarget le,.stay,.stay,.stay⟩
    | _,_ => ⟨.reject,.stay,.stay,.stay⟩
  | .rewindTarget hit =>
    match a with
    | some (.bit _) => ⟨.rewindTarget hit,.left,.stay,.stay⟩
    | some (.sign false) => ⟨.rewindBase hit,.left,.stay,.stay⟩
    | _ => ⟨.reject,.stay,.stay,.stay⟩
  | .rewindBase hit =>
    match a with
    | some (.bit _) => ⟨.rewindBase hit,.stay,.left,.stay⟩
    | some (.sign false) => ⟨if hit then .finish else .grow s,.stay,.left,.stay⟩
    | _ => ⟨.reject,.stay,.stay,.stay⟩
  | .grow n =>
    match a with
    | some _ => ⟨.writeSign n,.stay,.left,.stay⟩
    | _ => ⟨.reject,.stay,.stay,.stay⟩
  | .writeSign n => ⟨.writeZero n,.stay,.writeRight (.sign false),.stay⟩
  | .writeZero n =>
    match a,b with
    | some (.sign false),some (.sign false) =>
      ⟨(match n with | .one => .mark | .two => .grow .one),.stay,.writeBack (.bit false),.stay⟩
    | _,_ => ⟨.reject,.stay,.stay,.stay⟩
  | .mark => ⟨.start,.stay,.stay,.writeRight (.bit true)⟩
  | .finish => ⟨.halt,.stay,.stay,.writeRight .stop⟩
  | .halt | .reject => ⟨lab,.stay,.stay,.stay⟩

def action (s : Stride) (lab : Phase) (x y : Cursor) : Triple Phase :=
  match lab with
  | .start | .compare _ => select s lab x.right.head? y.right.head?
  | .rewindTarget _ => select s lab x.left.head? none
  | .rewindBase _ | .grow _ => select s lab y.left.head? none
  | .writeZero _ => select s lab y.left.head? y.right.head?
  | _ => select s lab none none

theorem tick (q : PEJ3FixedTape.ThresholdSearch.Config) :
    let cmd := action q.stride q.phase q.target q.base
    PEJ3FixedTape.ThresholdSearch.tick q =
      ⟨q.stride,cmd.label,move cmd.x q.target,move cmd.y q.base,move cmd.z q.markers⟩ := by
  rcases q with ⟨s,lab,⟨lx,rx⟩,⟨ly,ry⟩,m⟩
  cases lab with
  | start | compare =>
    cases rx with
    | nil => rfl
    | cons c cs =>
      cases c <;> first | rfl | skip
      all_goals try rename_i b; cases b
      all_goals
        cases ry with
        | nil => rfl
        | cons d ds => cases d <;> first | rfl | rename_i b; cases b <;> rfl
  | rewindTarget =>
    cases lx with
    | nil => rfl
    | cons c cs => cases c <;> first | rfl | rename_i b; cases b <;> rfl
  | rewindBase =>
    cases ly with
    | nil => rfl
    | cons c cs => cases c <;> first | rfl | rename_i b; cases b <;> rfl
  | grow => cases ly <;> rfl
  | writeZero =>
    cases ly with
    | nil => rfl
    | cons c cs =>
      cases c <;> first | rfl | skip
      rename_i b
      cases b <;> first | rfl | skip
      cases ry with
      | nil => rfl
      | cons d ds => cases d <;> first | rfl | rename_i b; cases b <;> rfl
  | writeSign | mark | finish | halt | reject => rfl

/-- At most two peeks are needed in any phase. -/
def inspect (x y : I) (s : Stride) (lab : Phase) (k : Triple Phase → Instr (Side I) T) :
    Instr (Side I) T :=
  match lab with
  | .start | .compare _ => peek x true fun a => peek y true fun b => k (select s lab a b)
  | .rewindTarget _ => peek x false fun a => k (select s lab a none)
  | .rewindBase _ | .grow _ => peek y false fun a => k (select s lab a none)
  | .writeZero _ => peek y false fun a => peek y true fun b => k (select s lab a b)
  | _ => k (select s lab none none)

theorem inspect_eval [DecidableEq I] (x y : I) (s : Stride) (lab : Phase)
    (k : Triple Phase → Instr (Side I) T) (f : I → Cursor) :
    eval (inspect x y s lab k) (halves f) = eval (k (action s lab (f x) (f y))) (halves f) := by
  cases lab <;> rfl

def code (x y z : I) (pc : Phase → T) (s : Stride) (lab : Phase) : Instr (Side I) T :=
  inspect x y s lab (issue x y z pc)

theorem correct [DecidableEq I] (x y z : I) (hy : y ≠ x) (hz : z ≠ x) (hzy : z ≠ y)
    (pc : Phase → T) (s : Stride) (lab : Phase) (f : I → Cursor) :
    let q := PEJ3FixedTape.ThresholdSearch.tick ⟨s,lab,f x,f y,f z⟩
    eval (code x y z pc s lab) (halves f) = (pc q.phase,
      halves (update (update (update f x q.target) y q.base) z q.markers)) := by
  dsimp only
  rw [tick]
  simp only [code,inspect_eval,issue_eval x y z hy hz hzy]

theorem one [DecidableEq A] [DecidableEq I] (p : Side I ↪ Ports A) (base : Ports A → List Cell)
    (table : Labels L → Stmt A L S) (x y z : I) (hy : y ≠ x) (hz : z ≠ x) (hzy : z ≠ y)
    (pc : Phase → Labels L) (s : Stride) (lab : Phase)
    (install : table (pc lab) = CursorCode.compile p (code x y z pc s lab)) (f : I → Cursor)
    (tail : Ports A → List Symbol) (safe : ∀ j, CursorCode.Fence (tail (p j))) (host : S) :
    let q := PEJ3FixedTape.ThresholdSearch.tick ⟨s,lab,f x,f y,f z⟩
    Runs (Turing.TM2.step table) (⟨some (pc lab),(none,host),CursorCode.memory (image p base (halves f)) tail⟩ : Config A L S)
      ⟨some (pc q.phase),(none,host),CursorCode.memory (image p base
        (halves (update (update (update f x q.target) y q.base) z q.markers))) tail⟩ 1 :=
  step_of_eval p base table _ _ _ install _ _ (correct x y z hy hz hzy pc s lab f) tail safe host

end ThresholdCode

namespace DecisionCode

private def issuePair (x y : I) (pc : Phase → T) (cmd : Triple Phase) : Instr (Side I) T :=
  motion cmd.x x (motion cmd.y y (.goto (pc cmd.label)))

private theorem issuePair_eval [DecidableEq I] (x y : I) (hy : y ≠ x)
    (pc : Phase → T) (cmd : Triple Phase) (f : I → Cursor) :
    eval (issuePair x y pc cmd) (halves f) = (pc cmd.label,
      halves (update (update f x (move cmd.x (f x))) y (move cmd.y (f y)))) := by
  simp only [issuePair,motion_eval,eval,Function.update_of_ne hy]

/-- The series observer sees exactly two tapes. A decision returns to the
series controller before the search would write any marker or grow the base. -/
def code (x y : I) (pc : Phase → T) (s : Stride) (lab : Phase) : Instr (Side I) T :=
  match lab with
  | .finish | .grow _ => .goto (pc lab)
  | _ => ThresholdCode.inspect x y s lab (issuePair x y pc)

theorem stride (q : PEJ3FixedTape.ThresholdSearch.Config) : (Decision.tick q).stride = q.stride := by
  cases h : q.phase <;> simp only [Decision.tick,h,ThresholdCode.tick]

theorem correct [DecidableEq I] (x y : I) (hy : y ≠ x) (pc : Phase → T)
    (s : Stride) (lab : Phase) (f : I → Cursor) (marker : Cursor) :
    let q := Decision.tick ⟨s,lab,f x,f y,marker⟩
    eval (code x y pc s lab) (halves f) = (pc q.phase,halves (update (update f x q.target) y q.base)) := by
  cases lab <;> simp only [code,Decision.tick,ThresholdCode.tick,ThresholdCode.inspect_eval,
      issuePair_eval x y hy,eval,Function.update_eq_self]

theorem one [DecidableEq A] [DecidableEq I] (p : Side I ↪ Ports A) (base : Ports A → List Cell)
    (table : Labels L → Stmt A L S) (x y : I) (hy : y ≠ x)
    (pc : Phase → Labels L) (s : Stride) (lab : Phase)
    (install : table (pc lab) = CursorCode.compile p (code x y pc s lab)) (f : I → Cursor)
    (marker : Cursor) (tail : Ports A → List Symbol)
    (safe : ∀ j, CursorCode.Fence (tail (p j))) (host : S) :
    let q := Decision.tick ⟨s,lab,f x,f y,marker⟩
    Runs (Turing.TM2.step table) (⟨some (pc lab),(none,host),CursorCode.memory (image p base (halves f)) tail⟩ : Config A L S)
      ⟨some (pc q.phase),(none,host),CursorCode.memory (image p base
        (halves (update (update f x q.target) y q.base))) tail⟩ 1 :=
  step_of_eval p base table _ _ _ install _ _ (correct x y hy pc s lab f marker) tail safe host

def enter (x y : I) (next : T) : Instr (Side I) T :=
  motion .right x (motion .right y (.goto next))

def exit (x y : I) (next : T) : Instr (Side I) T :=
  motion .left x (motion .left y (.goto next))

theorem advance_eq (c d : Cursor) (h : PEJ3ScratchStage.advanceOrigin c = some d) :
    move .right c = d := by
  cases c with
  | mk l r => cases r with
    | nil => contradiction
    | cons a s => cases a <;> first | contradiction | exact Option.some.inj h

theorem home_eq (c d : Cursor) (h : RunningGate.home c = some d) :
    move .left c = d := by
  cases c with
  | mk l r => cases l with
    | nil => contradiction
    | cons a s => cases a <;> first | contradiction | exact Option.some.inj h

theorem enter_eval [DecidableEq I] (x y : I) (hy : y ≠ x) (next : T) (f : I → Cursor)
    (marker : Cursor) (q : PEJ3FixedTape.ThresholdSearch.Config)
    (h : PhysicalGate.branchEntry (f x) (f y) marker = some q) :
    eval (enter x y next) (halves f) = (next,halves (update (update f x q.target) y q.base)) := by
  simp only [PhysicalGate.branchEntry,bind,Option.bind] at h
  cases hx : PEJ3ScratchStage.advanceOrigin (f x) with
  | none => rw [hx] at h; contradiction
  | some a =>
    cases hy' : PEJ3ScratchStage.advanceOrigin (f y) with
    | none => rw [hx,hy'] at h; contradiction
    | some b =>
      rw [hx,hy'] at h
      obtain rfl := Option.some.inj h
      simp only [enter,motion_eval,eval,Function.update_of_ne hy,advance_eq _ _ hx,advance_eq _ _ hy']

theorem exit_eval [DecidableEq I] (x y : I) (hy : y ≠ x) (next : T) (f : I → Cursor)
    (a b : Cursor) (ha : RunningGate.home (f x) = some a) (hb : RunningGate.home (f y) = some b) :
    eval (exit x y next) (halves f) = (next,halves (update (update f x a) y b)) := by
  simp only [exit,motion_eval,eval,Function.update_of_ne hy,home_eq _ _ ha,home_eq _ _ hb]

end DecisionCode

end CoconutDecember.PEJ11PositionMachineTime.J5Adapter.Native

namespace CoconutDecember.PEJ11PositionMachineTime.J5Adapter.Native

open PEJ11PositionMachine.Series
open PEJ3ScoreTape (Cell Cursor)
open PEJ3FixedTape PEJ3PhysicalHorner
open PEJ3FixedStack
open PEJ5WindowMachineTime.EntryMachine (Ports Labels Symbol Config Stmt)
open PEJ5WindowMachineTime.MachineCost (Runs)
open Function (update)
open CursorCode (Instr)
variable {A I J K T L S : Type}

/-- Static renaming does not add an execution step. -/
def route (wire : I → J) (jump : K → T) : Instr I K → Instr J T
  | .goto l => .goto (jump l)
  | .push i c s => .push (wire i) c (route wire jump s)
  | .read d i f => .read d (wire i) (fun a => route wire jump (f a))

theorem route_eval [DecidableEq I] [DecidableEq J] (wire : I → J) (jump : K → T)
    (install : (I → List Cell) → J → List Cell)
    (atWire : ∀ d i, install d (wire i) = d i)
    (setWire : ∀ d i a, update (install d) (wire i) a = install (update d i a))
    (op : Instr I K) (d : I → List Cell) :
    eval (route wire jump op) (install d) = (jump (eval op d).1,install (eval op d).2) := by
  induction op generalizing d with
  | goto => rfl
  | push i c s ih => simp only [route,eval,atWire,setWire,ih]
  | read b i f ih => cases b <;> simp only [route,eval,atWire,setWire,ih,if_true,if_false,Bool.false_eq_true]

theorem jump_eval [DecidableEq I] (jump : K → T) (op : Instr I K) (d : I → List Cell) :
    eval (route id jump op) d = (jump (eval op d).1,(eval op d).2) :=
  route_eval id jump id (fun _ _ => rfl) (fun _ _ _ => rfl) op d

/-- Projecting the before and after images suffices when every other stack
is unchanged. There are no physical moves for switching banks. -/
theorem route_exact [DecidableEq I] [DecidableEq J] (wire : I → J) (hw : Function.Injective wire)
    (jump : K → T) (op : Instr I K) (d e : I → List Cell) (v w : J → List Cell)
    (before : ∀ i, v (wire i) = d i) (after : ∀ i, w (wire i) = e i)
    (rest : ∀ j, (∀ i, wire i ≠ j) → v j = w j)
    (k : K) (h : eval op d = (k,e)) : eval (route wire jump op) v = (jump k,w) := by
  classical
  let pack (u : I → List Cell) (j : J) := if hj : ∃ i, wire i = j then u hj.choose else v j
  have get (u : I → List Cell) (i : I) : pack u (wire i) = u i := by
    unfold pack; split
    next h => rw [hw h.choose_spec]
    next h => exact (h ⟨i,rfl⟩).elim
  have put (u : I → List Cell) (i : I) (a : List Cell) :
      update (pack u) (wire i) a = pack (update u i a) := by
    funext j
    by_cases h : ∃ t, wire t = j
    · obtain ⟨t,rfl⟩ := h
      by_cases ht : t=i
      · subst t; simp [get]
      · simp [get,ht,show wire t ≠ wire i from fun q => ht (hw q)]
    · simp [pack,h,show j ≠ wire i from fun he => h ⟨i,he.symm⟩]
  have init : pack d = v := by
    funext j; unfold pack; split
    next he => exact (before he.choose).symm.trans (congrArg v he.choose_spec)
    next => rfl
  have last : pack e = w := by
    funext j; unfold pack; split
    next he => exact (after he.choose).symm.trans (congrArg w he.choose_spec)
    next he => exact rest j (fun i h => he ⟨i,h⟩)
  simpa only [init,last,h] using route_eval wire jump pack get put op d

def sides (wire : I → J) : Side I → Side J := fun p => (wire p.1,p.2)

theorem route_cursors [DecidableEq I] [DecidableEq J] (wire : I → J) (hw : Function.Injective wire)
    (jump : K → T) (op : Instr (Side I) K) (d e : I → Cursor) (v w : J → Cursor)
    (before : ∀ i, v (wire i) = d i) (after : ∀ i, w (wire i) = e i)
    (rest : ∀ j, (∀ i, wire i ≠ j) → v j = w j) (k : K)
    (h : eval op (halves d) = (k,halves e)) :
    eval (route (sides wire) jump op) (halves v) = (jump k,halves w) := by
  apply route_exact (sides wire) _ jump op (halves d) (halves e) _ _ _ _ _ k h
  · exact fun a b e => Prod.ext (hw (congrArg Prod.fst e)) (congrArg (@Prod.snd J Bool) e)
  · rintro ⟨i,b⟩; simp [halves,sides,before]
  · rintro ⟨i,b⟩; simp [halves,sides,after]
  · rintro ⟨j,b⟩ hj
    have hh := rest j (fun i hi => hj (i,b) (by simp [sides,hi]))
    simp [halves,hh]

end CoconutDecember.PEJ11PositionMachineTime.J5Adapter.Native

namespace CoconutDecember.PEJ11PositionMachineTime.J5Adapter.Native.ProductCode

open PEJ3ScoreTape (Cell Cursor)
open PEJ3FixedStack PEJ3FixedStack.Serialization PEJ3FixedStack.Call
open PEJ3FixedStack.Multiply (Slot)
open PEJ3FixedStack.Physical (Tape)
open PEJ3PhysicalHorner
open PEJ5WindowMachineTime.EntryMachine (Ports Labels Symbol Config Stmt)
open PEJ5WindowMachineTime.MachineCost (Runs)
open CursorCode (Instr)
open NativeTape (physCell)
open Function (update)

variable {I J K T A L S : Type}

private def retag (bad : T) : Labels T → T
  | .inl _ => bad
  | .inr t => t

private def wire (r : K → J) (bad : T) : Instr K (Labels T) → Instr J T
  | .goto l => .goto (retag bad l)
  | .push i c f => .push (r i) c (wire r bad f)
  | .read del i f => .read del (r i) (fun c => wire r bad (f c))

private def extend (w : J → List Cell) : Ports J → List Cell
  | .inl _ => []
  | .inr k => w k

private theorem extended [DecidableEq J] (w : J → List Cell) (j : J) (l : List Cell) :
    update (extend w) (.inr j) l = extend (update w j l) := by
  funext a
  cases a with
  | inl => simp [extend]
  | inr k => by_cases h : k=j <;> simp [extend,h]

private theorem wire_eval [DecidableEq J] (r : K → J) (bad : T) (op : Instr K (Labels T))
    (w : J → List Cell) :
    let z := CursorCode.eval (fun k => Sum.inr (r k)) op (extend w)
    eval (wire r bad op) w = (retag bad z.1,fun i => z.2 (.inr i)) := by
  induction op generalizing w with
  | goto l => rfl
  | push i c f ih =>
    simp only [wire,eval,CursorCode.eval,extended,ih]
    rfl
  | read del i f ih =>
    cases del <;> simp only [wire,eval,CursorCode.eval,extended,ih, Bool.false_eq_true,if_false,if_true]
      <;> rfl

private theorem wire_spec [DecidableEq J] (r : K → J) (bad : T) (op : Instr K (Labels T))
    (w w' : J → List Cell) (t : T)
    (h : CursorCode.eval (fun k => Sum.inr (r k)) op (extend w) = (.inr t,extend w')) :
    eval (wire r bad op) w = (t,w') := by
  rw [wire_eval,h]
  rfl

private def serial (x : I) (s : Slot) : Fin 4 → Key I
  | 0 => (.inl x,false)
  | 1 => (.inl x,true)
  | 2 => (.inr s,false)
  | 3 => (.inr s,true)

private def serialPorts (x : I) (s : Slot) : Fin 4 ↪ Ports (Key I) :=
  ⟨fun i => .inr (serial x s i), by intro a b h; fin_cases a <;> fin_cases b <;> simp_all [serial]⟩

private def bank (a : Side Slot) : Key I := (.inr a.1,a.2)

private def bankPorts : Side Slot ↪ Ports (Key I) :=
  ⟨fun a => .inr (bank a), by rintro ⟨j,d⟩ ⟨j',d'⟩ h; simpa [bank] using h⟩

private def slots : List Slot := [.operand,.multiplier,.pending,.saved,.reverseSum,.result]

private theorem slots_all (s : Slot) : s ∈ slots := by cases s <;> simp [slots]

private def putBank (b : Product.Banks) (s : Slot) (t : Tape) : Product.Banks :=
  Product.Banks.ofTapes (update b.read s t)

private def data (f : I → Cursor) (b : Product.Banks) := extend (halves (view f b))

variable [DecidableEq I]

private theorem installed (f : I → Cursor) (b : Product.Banks) (s : Slot) (t : Tape) :
    NativeTape.install (bankPorts (I := I) (s,false)) (bankPorts (s,true)) (data f b) t =
      data f (putBank b s t) := by
  change NativeTape.install (A := Key I) (.inr (.inr s,false)) (.inr (.inr s,true)) _ _ = _
  funext a
  cases a with
  | inl => simp [NativeTape.install,NativeTape.pairBank,data,extend]
  | inr a =>
    rcases a with ⟨i,d⟩
    cases i with
    | inl => cases d <;> simp [NativeTape.install,NativeTape.pairBank,data,extend,view]
    | inr i =>
      by_cases e : i = s <;> cases d <;>
        simp [NativeTape.install,NativeTape.pairBank,Function.update_apply,data,extend,view,putBank,asCursor,e]

private theorem stored (f : I → Cursor) (b : Product.Banks) (x : I) (s : Slot)
    (c : Cursor) (t : Tape) :
    NativeSerial.storage (serialPorts x s) (data f b) c.left c.right t =
      data (update f x c) (putBank b s t) := by
  rw [← installed]
  unfold NativeSerial.storage
  suffices h : NativeTape.pairBank (serialPorts x s 0) (serialPorts x s 1) (data f b) c.left c.right =
      data (update f x c) b by rw [h]; rfl
  change NativeTape.pairBank (A := Key I) (.inr (.inl x,false)) (.inr (.inl x,true)) _ _ _ = _
  funext a
  cases a with
  | inl => simp [NativeTape.pairBank,data,extend]
  | inr a =>
    rcases a with ⟨i,d⟩
    cases i with
    | inl i =>
      by_cases e : i=x <;> cases d <;> simp [NativeTape.pairBank,Function.update_apply,data,extend,view,e]
    | inr => cases d <;> simp [NativeTape.pairBank,data,extend,view]

@[simp] private theorem put_same (b : Product.Banks) (s : Slot) :
    putBank b s (b.read s) = b := by simp [putBank]

private theorem load_eval (x : I) (s : Slot) (pc : Load.Phase → T) (bad : T)
    (lab : Load.Phase) (f : I → Cursor) (b : Product.Banks) :
    let q := (Load.tick ⟨lab,f x,b.read s⟩).1
    eval (wire (serial x s) bad (NativeSerial.loadCode (fun p => .inr (pc p)) lab))
      (halves (view f b)) =
        (pc q.phase, halves (view (update f x q.cursor) (putBank b s q.bank))) := by
  dsimp only
  apply wire_spec
  have h := NativeSerial.load_phase (serialPorts x s) (data f b) (fun p => .inr (pc p))
    ⟨lab,f x,b.read s⟩
  simp only [NativeSerial.loadView,stored,Function.update_eq_self,put_same] at h
  exact h

private theorem emit_eval (x : I) (s : Slot) (pc : Emit.Phase → T) (bad : T)
    (lab : Emit.Phase) (f : I → Cursor) (b : Product.Banks) :
    let q := (Emit.tick ⟨lab,f x,b.read s⟩).1
    eval (wire (serial x s) bad (NativeSerial.emitCode (fun p => .inr (pc p)) lab))
      (halves (view f b)) =
        (pc q.phase, halves (view (update f x q.cursor) (putBank b s q.bank))) := by
  dsimp only
  apply wire_spec
  have h := NativeSerial.emit_phase (serialPorts x s) (data f b) (fun p => .inr (pc p))
    ⟨lab,f x,b.read s⟩
  simp only [NativeSerial.emitView,stored,Function.update_eq_self,put_same] at h
  exact h

private theorem clear_eval (s : Slot) (pc : Clear.Phase → T) (bad : T)
    (lab : Clear.Phase) (f : I → Cursor) (b : Product.Banks) :
    let q := Clear.tick ⟨lab,b.read s⟩
    eval (wire bank bad (NativeSerial.clearCode (s,false) (s,true) (fun p => .inr (pc p)) lab))
      (halves (view f b)) = (pc q.phase, halves (view f (putBank b s q.tape))) := by
  dsimp only
  apply wire_spec
  have h := NativeSerial.clear_phase (bankPorts (I := I)) (s,false) (s,true)
    (by simp) (data f b) (fun p => .inr (pc p)) ⟨lab,b.read s⟩
  simp only [NativeSerial.clearView,installed,put_same] at h
  exact h

private theorem physical_eval (pc : Physical.Phase Slot Multiply.Control → T) (bad : T)
    (lab : Physical.Phase Slot Multiply.Control) (f : I → Cursor) (b : Product.Banks) :
    let q := Physical.tick Multiply.program ⟨lab,b.read⟩
    eval (wire bank bad (NativePhysical.code slots Multiply.program (fun p => .inr (pc p)) lab))
      (halves (view f b)) = (pc q.phase, halves (view f (Product.Banks.ofTapes q.tapes))) := by
  dsimp only
  apply wire_spec
  let q := Physical.tick Multiply.program ⟨lab,b.read⟩
  obtain ⟨out,he,hr,ho⟩ := NativePhysical.code_spec bankPorts (data f b)
    ⟨lab,b.read⟩ ⟨fun _ => rfl,fun _ => rfl⟩ slots (by decide) slots_all Multiply.program
    (fun p => .inr (pc p))
  have eq : out = data f (Product.Banks.ofTapes q.tapes) := by
    funext a
    cases a with
    | inl i =>
      exact ho _ (by intro j; simp [bankPorts])
    | inr a =>
      rcases a with ⟨i,d⟩
      cases i with
      | inl i => exact ho _ (by intro j; simp [bankPorts,bank])
      | inr j =>
        cases d
        · simp only [data,extend,halves_left,view,Product.Banks.read_ofTapes]
          exact hr.left j
        · simp only [data,extend,halves_right,view,Product.Banks.read_ofTapes]
          exact hr.right j
  rw [eq] at he
  exact he

/-- The subroutine labels switch on the same clock as the physical product.
No test in this dispatch depends on the input size. -/
def code (x y z : I) (pc : Product.Phase → T) : Product.Phase → Instr (Key I) T
  | .loadAcc (.halt sign) => .goto (pc (.loadScore sign .origin))
  | .loadAcc .fail => .goto (pc .fail)
  | .loadAcc p => wire (serial x .operand) (pc .fail)
      (NativeSerial.loadCode (fun q => .inr (pc (.loadAcc q))) p)
  | .loadScore sign (.halt other) => .goto (pc (.multiply (Bool.xor sign other) (.ready .reverse)))
  | .loadScore _ .fail => .goto (pc .fail)
  | .loadScore sign p => wire (serial y .multiplier) (pc .fail)
      (NativeSerial.loadCode (fun q => .inr (pc (.loadScore sign q))) p)
  | .multiply sign .reject => .goto (pc (.emit (.origin sign)))
  | .multiply sign p => wire bank (pc .fail)
      (NativePhysical.code slots Multiply.program (fun q => .inr (pc (.multiply sign q))) p)
  | .emit .halt => .goto (pc (.clearAcc .left))
  | .emit .fail => .goto (pc .fail)
  | .emit p => wire (serial z .result) (pc .fail)
      (NativeSerial.emitCode (fun q => .inr (pc (.emit q))) p)
  | .clearAcc .halt => .goto (pc (.clearScore .left))
  | .clearAcc .fail => .goto (pc .fail)
  | .clearAcc p => wire bank (pc .fail)
      (NativeSerial.clearCode (.operand,false) (.operand,true) (fun q => .inr (pc (.clearAcc q))) p)
  | .clearScore .halt => .goto (pc .halt)
  | .clearScore .fail => .goto (pc .fail)
  | .clearScore p => wire bank (pc .fail)
      (NativeSerial.clearCode (.multiplier,false) (.multiplier,true) (fun q => .inr (pc (.clearScore q))) p)
  | .halt => .goto (pc .halt)
  | .fail => .goto (pc .fail)

private theorem kept (f : I → Cursor) (x y : I) (a : Cursor) (h : y ≠ x) :
    update (update f x a) y (f y) = update f x a := by
  simpa only [Function.update_of_ne h] using Function.update_eq_self y (update f x a)

set_option maxHeartbeats 1300000 in
theorem correct (x y z : I) (hy : y ≠ x) (hz : z ≠ x) (hzy : z ≠ y)
    (pc : Product.Phase → T) (lab : Product.Phase) (f : I → Cursor) (b : Product.Banks) :
    let q := Product.tick ⟨lab,f x,f y,f z,b⟩
    eval (code x y z pc lab) (halves (view f b)) =
      (pc q.phase, halves (view (update (update (update f x q.acc) y q.score) z q.target) q.banks)) := by
  dsimp only
  cases lab with
  | loadAcc p =>
    have he := load_eval x .operand (fun q => pc (.loadAcc q)) (pc .fail) p f b
    cases p <;> simp only [Product.tick,code,Function.update_eq_self,kept f x y _ hy,kept f x z _ hz]
      <;> first | rfl | exact he
  | loadScore sign p =>
    have he := load_eval y .multiplier (fun q => pc (.loadScore sign q)) (pc .fail) p f b
    cases p <;> simp only [Product.tick,code,Function.update_eq_self,kept f y z _ hzy]
      <;> first | rfl | exact he
  | multiply sign p =>
    have he := physical_eval (fun q => pc (.multiply sign q)) (pc .fail) p f b
    cases p <;> simp only [Product.tick,code,Function.update_eq_self]
      <;> first | rfl | exact he
  | emit p =>
    have he := emit_eval z .result (fun q => pc (.emit q)) (pc .fail) p f b
    cases p <;> simp only [Product.tick,code,Function.update_eq_self]
      <;> first | rfl | exact he
  | clearAcc p =>
    have he := clear_eval .operand (fun q => pc (.clearAcc q)) (pc .fail) p f b
    cases p <;> simp only [Product.tick,code,Function.update_eq_self]
      <;> first | rfl | exact he
  | clearScore p =>
    have he := clear_eval .multiplier (fun q => pc (.clearScore q)) (pc .fail) p f b
    cases p <;> simp only [Product.tick,code,Function.update_eq_self]
      <;> first | rfl | exact he
  | halt | fail => simp only [Product.tick,code,Function.update_eq_self,eval]

/-- One physical product tick is one J.5 host transition. All unassigned
ports and the fenced suffixes are carried through the same installed table. -/
theorem one [DecidableEq A] (p : Key I ↪ Ports A) (base : Ports A → List Cell)
    (table : Labels L → Stmt A L S) (x y z : I) (hy : y ≠ x) (hz : z ≠ x) (hzy : z ≠ y)
    (pc : Product.Phase → Labels L) (lab : Product.Phase)
    (install : table (pc lab) = CursorCode.compile p (code x y z pc lab)) (f : I → Cursor)
    (b : Product.Banks) (tail : Ports A → List Symbol) (safe : ∀ j, CursorCode.Fence (tail (p j))) (host : S) :
    let q := Product.tick ⟨lab,f x,f y,f z,b⟩
    Runs (Turing.TM2.step table)
      (⟨some (pc lab),(none,host),CursorCode.memory (image p base (halves (view f b))) tail⟩ : Config A L S)
      ⟨some (pc q.phase),(none,host),CursorCode.memory (image p base
        (halves (view (update (update (update f x q.acc) y q.score) z q.target) q.banks))) tail⟩ 1 :=
  step_of_eval p base table _ _ _ install _ _ (correct x y z hy hz hzy pc lab f b) tail safe host

end CoconutDecember.PEJ11PositionMachineTime.J5Adapter.Native.ProductCode

namespace CoconutDecember.PEJ11PositionMachineTime.J5Adapter.Native

open PEJ11PositionMachine.Series
open PEJ3ScoreTape (Cell Cursor)
open PEJ3FixedTape PEJ3PhysicalHorner
open PEJ3FixedStack
open PEJ5WindowMachineTime.EntryMachine (Ports Labels Symbol Config Stmt)
open PEJ5WindowMachineTime.MachineCost (Runs)
open Function (update)
open CursorCode (Instr)
variable {A I J K T L S : Type}

namespace Engine
open Micro (Core Seat)
open ProductCode (view Key)

abbrev Lane := Seat ⊕ Multiply.Slot
abbrev X : Lane := .inl .left
abbrev Y : Lane := .inl .right
abbrev Z : Lane := .inl .output

inductive Label
  | enter | signs | add (l : Add.Label) | back (s : Seat)
  | mul (l : Product.Phase) | trim (l : Trim.Label) | done

instance : Finite Label := by
  let : Finite Micro.Hardware.Label := Micro.Hardware.finite_control
  have : Finite Micro.Hardware.CoreKey :=
    Finite.of_injective (fun a => (Sum.inr (.inl (false,.inr
      (Micro.endPC _,⟨.add,.odd,.num,.den⟩,a))) : Micro.Hardware.Label)) (by simp [Function.Injective])
  let f : Label → Micro.Hardware.CoreKey
    | .enter => .inl 0
    | .signs => .inl 1
    | .done => .inl 2
    | .add a => .inr (.inl a)
    | .back s => .inr (.inr (.inl s))
    | .mul a => .inr (.inr (.inr (.inl a)))
    | .trim a => .inr (.inr (.inr (.inr a)))
  exact Finite.of_injective f (by intro a b h; cases a <;> cases b <;> simp_all [f])

def label : Core → Label
  | .enter .. => .enter
  | .signs .. => .signs
  | .add a _ => .add a.label
  | .back s .. => .back s
  | .mul a => .mul a.phase
  | .trim _ _ a _ => .trim a.label
  | .done .. => .done

def triple (x y z : Cursor) : Seat → Cursor
  | .left => x | .right => y | .output => z

def files : Core → Seat → Cursor
  | .enter x y z _ | .signs x y z _ | .done x y z _ => triple x y z
  | .back .left x y z _ => triple x y z
  | .back .right y z x _ => triple x y z
  | .back .output z x y _ => triple x y z
  | .add a _ => triple a.leftInput a.rightInput a.output
  | .mul a => triple a.acc a.score a.target
  | .trim x y a _ => triple x y a.tape

def bank : Core → Product.Banks
  | .enter _ _ _ b | .signs _ _ _ b | .done _ _ _ b | .back _ _ _ _ b | .add _ b
  | .trim _ _ _ b => b
  | .mul a => a.banks

def data (c : Core) := view (files c) (bank c)

def rotate : Seat → Label
  | .left => .back .right | .right => .back .output | .output => .trim .origin

def back (s : Seat) : Instr (Key Seat) Label :=
  peek (.inl s) false fun a =>
    motion .left (.inl s) (.goto (if a = some .origin then rotate s else .back s))

abbrev MulOp := Product.Phase → Instr (Key Seat) Label

def code (prod : MulOp) : Label → Instr (Key Seat) Label
  | .enter => issue X Y Z id ⟨.signs,.right,.right,.right⟩
  | .signs => issue X Y Z id ⟨.add (.carry false),.right,.right,.writeRight (.sign false)⟩
  | .add a => if a = .halt then .goto (.back .left) else AddCode.code X Y Z .add a
  | .back s => back s
  | .mul .halt => .goto (.trim .origin)
  | .mul a => prod a
  | .trim a => if a = .halt then .goto .done else TrimCode.code Z .trim a
  | .done => .goto .done

def Computes (prod : MulOp) : Prop := ∀ q : Product.Config,
  eval (prod q.phase) (halves (data (.mul q))) =
    (Label.mul (Product.tick q).phase, halves (data (.mul (Product.tick q))))

theorem put3 (f : Lane → Cursor) (x y z : Cursor) (b : Product.Banks)
    (h : ∀ i, f (.inr i) = ProductCode.asCursor (b.read i)) :
    update (update (update f X x) Y y) Z z = view (triple x y z) b := by
  funext i
  cases i with
  | inl s => cases s <;> rfl
  | inr j => exact h j

theorem putSeat (s : Seat) (t x y r : Cursor) (b : Product.Banks) :
    update (data (.back s t x y b)) (.inl s) r = data (.back s r x y b) := by
  funext i
  cases i with
  | inl a => cases s <;> cases a <;> rfl
  | inr j => cases s <;> rfl

theorem correct (prod : MulOp) (hp : Computes prod) (c d : Core) (h : Micro.step c = some d) :
    eval (code prod (label c)) (halves (data c)) = (label d,halves (data d)) := by
  cases c with
  | done => contradiction
  | enter x y z b =>
    simp only [Micro.step] at h
    cases hx : PEJ3ScratchStage.advanceOrigin x with
    | none => rw [hx] at h; contradiction
    | some a =>
      cases hy : PEJ3ScratchStage.advanceOrigin y with
      | none => rw [hx,hy] at h; contradiction
      | some u =>
        cases hz : PEJ3ScratchStage.advanceOrigin z with
        | none => rw [hx,hy,hz] at h; contradiction
        | some v =>
          rw [hx,hy,hz] at h; cases h
          rw [label,code,issue_eval X Y Z (by decide) (by decide) (by decide),put3 _ _ _ _ b (fun _ => rfl)]
          have go (t r : Cursor) (g : PEJ3ScratchStage.advanceOrigin t = some r) : move .right t = r := by
            rcases t with ⟨l,_|⟨a,as⟩⟩
            · contradiction
            · cases a <;> cases g; rfl
          rw [← go _ _ hx,← go _ _ hy,← go _ _ hz]; rfl
  | signs x y z b =>
    rcases x with ⟨l,_|⟨a,as⟩⟩
    · contradiction
    cases a with
    | sign s =>
      cases s
      · rcases y with ⟨r,_|⟨a,bs⟩⟩
        · contradiction
        cases a with
        | sign t =>
          cases t
          · cases h
            rw [label,code,issue_eval X Y Z (by decide) (by decide) (by decide),put3 _ _ _ _ b (fun _ => rfl)]
            rfl
          · contradiction
        | _ => contradiction
      · contradiction
    | _ => contradiction
  | add q b =>
    by_cases halt : q.label = .halt
    · simp only [Micro.step,halt,if_true,Option.some.injEq] at h
      subst d; simp only [label,code,halt,if_true]; rfl
    · simp only [Micro.step,halt,if_false,Option.some.injEq] at h
      subst d
      rw [label,code,if_neg halt,AddCode.correct X Y Z (by decide) (by decide) (by decide)]
      rw [put3 _ _ _ _ b (fun _ => rfl)]; rfl
  | back s t x y b =>
    rcases t with ⟨_|⟨a,as⟩,r⟩
    · contradiction
    rw [label,code,back,peek_left,motion_eval,eval]
    have he : data (.back s ⟨a::as,r⟩ x y b) (.inl s) = ⟨a::as,r⟩ := by cases s <;> rfl
    rw [he,putSeat]
    by_cases ha : a = .origin
    · subst a; cases h; cases s <;> rfl
    · simp [Micro.step,ha] at h
      subst d; simp only [List.head?_cons,Option.some.injEq,ha,if_false]; rfl
  | mul q =>
    rcases q with ⟨ph,x,y,z,b⟩
    cases ph <;> cases h <;> first | rfl | exact hp _
  | trim x y q b =>
    by_cases halt : q.label = .halt
    · simp only [Micro.step,halt,if_true,Option.some.injEq] at h
      subst d; simp only [label,code,halt,if_true]; rfl
    · simp only [Micro.step,halt,if_false,Option.some.injEq] at h
      subst d
      rw [label,code,if_neg halt,TrimCode.correct]
      congr 2
      funext i
      cases i with
      | inl a => cases a <;> rfl
      | inr j => rfl

def product : MulOp := ProductCode.code .left .right .output .mul

theorem product_correct : Computes product := by
  rintro ⟨l,x,y,z,b⟩
  have h := ProductCode.correct Seat.left .right .output (by decide) (by decide) (by decide)
    Label.mul l (triple x y z) b
  let q := Product.tick ⟨l,x,y,z,b⟩
  have e : update (update (update (triple x y z) .left q.acc) .right q.score) .output q.target =
      triple q.acc q.score q.target := by funext i; cases i <;> rfl
  change _ = (Label.mul q.phase,halves (view
    (update (update (update (triple x y z) .left q.acc) .right q.score) .output q.target) q.banks)) at h
  rw [e] at h
  exact h

end Engine
end CoconutDecember.PEJ11PositionMachineTime.J5Adapter.Native

namespace CoconutDecember.PEJ11PositionMachineTime.J5Adapter.Native

open PEJ11PositionMachine.Series
open PEJ3ScoreTape (Cell Cursor)
open PEJ3FixedTape PEJ3PhysicalHorner
open PEJ3FixedStack
open PEJ5WindowMachineTime.EntryMachine (Ports Labels Symbol Config Stmt)
open PEJ5WindowMachineTime.MachineCost (Runs)
open Function (update)
open CursorCode (Instr)
variable {A I J K T L S : Type}

namespace Plan

open Micro (PC Machine Seat)
open PhysicalAdvance (Slot Files TapeState)
abbrev Cmd := PhysicalAdvance.Instr
abbrev Lane := Slot ⊕ Multiply.Slot
abbrev Label (p : List Cmd) := PC p ⊕ (PC p × Cmd × Engine.Label)
variable {p : List Cmd}

instance (p : List Cmd) : Finite (Label p) := by
  have : Finite Micro.Hardware.Label := Micro.Hardware.finite_control
  have : Finite Cmd := Finite.of_injective (fun i => (Sum.inr (.inl (false,.inr
    (Micro.endPC _,i,.inl 0))) : Micro.Hardware.Label)) (by simp [Function.Injective])
  infer_instance

def label : Machine p → Label p
  | .ready pc _ => .inl pc
  | .active pc i _ c => .inr (pc,i,Engine.label c)

def write (f : Files) (i : Cmd) (c : Micro.Core) : Files :=
  update (update (update f i.left (Engine.files c .left)) i.right (Engine.files c .right))
    i.dest (Engine.files c .output)

def data : Machine p → Lane → Cursor
  | .ready _ t => ProductCode.view t.files t.banks
  | .active _ i f c => ProductCode.view (write f i c) (Engine.bank c)

def distinct (i : Cmd) : Prop := i.left ≠ i.right ∧ i.dest ≠ i.left ∧ i.dest ≠ i.right

def valid : Machine p → Prop
  | .ready .. => True
  | .active _ i .. => distinct i

def port (i : Cmd) : Engine.Lane → Lane
  | .inl .left => .inl i.left
  | .inl .right => .inl i.right
  | .inl .output => .inl i.dest
  | .inr j => .inr j

theorem inject (i : Cmd) (h : distinct i) : Function.Injective (port i) := by
  obtain ⟨h₁,h₂,h₃⟩ := h
  rintro (a|x) (b|y)
  · cases a <;> cases b <;> simp [port,h₁,h₂,h₃,Ne.symm h₁,Ne.symm h₂,Ne.symm h₃]
  · cases a <;> simp [port]
  · cases b <;> simp [port]
  · simp [port]

theorem project (pc : PC p) (i : Cmd) (f : Files) (c : Micro.Core) (h : distinct i) :
    ∀ j, data (.active pc i f c) (port i j) = Engine.data c j := by
  obtain ⟨h₁,h₂,h₃⟩ := h
  rintro (a|x)
  · cases a <;> simp [port,data,Engine.data,write,ProductCode.view,h₁,Ne.symm h₂,Ne.symm h₃]
  · rfl

def entry (i : Cmd) : Engine.Label := match i.op with
  | .add => .enter
  | .mul => .mul (.loadAcc .origin)

def code (exit : T) (pc : Label p → T) : Label p → Instr (Side Lane) T
  | .inl ⟨[],_⟩ => .goto exit
  | .inl ⟨i::is,h⟩ => .goto (pc (.inr (⟨is,(show is <:+ i::is from ⟨[i],rfl⟩).trans h⟩,i,entry i)))
  | .inr (k,_,.done) => .goto (pc (.inl k))
  | .inr (k,i,a) => route (sides (port i)) (fun l => pc (.inr (k,i,l))) (Engine.code Engine.product a)

private theorem dispatch (exit : T) (pc : Label p → T) (k : PC p) (i : Cmd) (f : Files)
    (c d : Micro.Core) (hi : distinct i) (h : Micro.step c = some d) :
    eval (code exit pc (label (.active k i f c))) (halves (data (.active k i f c))) =
      (pc (label (.active k i f d)),halves (data (.active k i f d))) := by
  have e : code exit pc (label (.active k i f c)) =
      route (sides (port i)) (fun l => pc (.inr (k,i,l))) (Engine.code Engine.product (Engine.label c)) := by
    cases c <;> first | rfl | contradiction
  rw [e]
  apply route_cursors (port i) (inject i hi) (fun l => pc (.inr (k,i,l))) _ _ _ _ _
    (project k i f c hi) (project k i f d hi) _ _ (Engine.correct _ Engine.product_correct c d h)
  rintro (s|j) hs
  · have a : s ≠ i.left := fun q => hs Engine.X (by simp [port,q])
    have b : s ≠ i.right := fun q => hs Engine.Y (by simp [port,q])
    have z : s ≠ i.dest := fun q => hs Engine.Z (by simp [port,q])
    simp [data,ProductCode.view,write,a,b,z]
  · exact (hs (.inr j) rfl).elim

private theorem same (i : Cmd) (f : Files) (b : Product.Banks) :
    write (Micro.park f i) i (Micro.start i.op (f i.left) (f i.right) (f i.dest) b) = f := by
  funext j
  change update (update (update (update (update (update f i.left ⟨[],[]⟩) i.right ⟨[],[]⟩) i.dest ⟨[],[]⟩)
    i.left _) i.right _) i.dest _ j = f j
  cases ho : i.op <;>
    by_cases e : j=i.dest <;> by_cases r : j=i.right <;> by_cases l : j=i.left <;>
    simp only [Function.update_apply,Micro.start,Engine.files,Engine.triple,Product.atOrigins,
      e,r,l,if_pos,if_false] <;> first | rfl | simp_all

theorem correct (exit : T) (pc : Label p → T) (well : ∀ i ∈ p, distinct i)
    (s t : Machine p) (vs : valid s) (h : Micro.stepTable s = some t) :
    valid t ∧ eval (code exit pc (label s)) (halves (data s)) = (pc (label t),halves (data t)) := by
  cases s with
  | ready k a =>
    obtain ⟨_|⟨i,is⟩,hmem⟩ := k
    · contradiction
    cases h
    refine ⟨well i (hmem.subset (by simp)),?_⟩
    simp only [label,code,data,eval,same]
    cases ho : i.op <;> simp [entry,ho,Engine.label,Engine.bank,Micro.start,Product.atOrigins]
  | active k i f c =>
    by_cases hd : ∃ x y z b, c = .done x y z b
    · obtain ⟨x,y,z,b,rfl⟩ := hd
      cases h; exact ⟨trivial,rfl⟩
    · have hm : (Micro.step c).map (.active k i f) = some t := by
        cases c <;> first | exact h | simp at hd
      obtain ⟨d,hc,rfl⟩ := Option.map_eq_some_iff.mp hm
      exact ⟨vs,dispatch exit pc k i f c d vs hc⟩

end Plan
end CoconutDecember.PEJ11PositionMachineTime.J5Adapter.Native

namespace CoconutDecember.PEJ11PositionMachineTime.J5Adapter.Native

open PEJ11PositionMachine.Series
open PEJ3ScoreTape (Cell Cursor)
open PEJ3FixedTape PEJ3PhysicalHorner
open PEJ3FixedStack
open PEJ5WindowMachineTime.EntryMachine (Ports Labels Symbol Config Stmt)
open PEJ5WindowMachineTime.MachineCost (Runs)
open Function (update)
open CursorCode (Instr)
variable {A I J K T L S : Type}

namespace SeriesCode
open Micro (Controller Machine cycle placePair dispatch)
open RunningGate (gatePlan Extra vacant load home)
open PhysicalAdvance (Slot swapBank swapFiles bankPlan TapeState)
open PEJ3FixedTape.ThresholdSearch (Stride Phase)

abbrev Lane := Plan.Lane ⊕ Fin 3
abbrev left : Lane := .inl (.inl .leftTerm)
abbrev right : Lane := .inl (.inl .rightTerm)

def flip : Lane → Lane
  | .inl (.inl .nextOrder) => .inr 0
  | .inl (.inl .nextOdd) => .inr 1
  | .inl (.inl .nextNumPower) => .inr 2
  | .inr 0 => .inl (.inl .nextOrder)
  | .inr 1 => .inl (.inl .nextOdd)
  | .inr _ => .inl (.inl .nextNumPower)
  | j => j

def turn : Lane → Lane
  | .inl (.inl j) => .inl (.inl (swapBank j))
  | j => j

theorem flip_twice : Function.Involutive flip := by
  rintro ((a|j)|k)
  · cases a <;> rfl
  · rfl
  · fin_cases k <;> rfl

theorem turn_twice : Function.Involutive turn := by
  rintro ((a|j)|k)
  · cases a <;> rfl
  · rfl
  · rfl

def pair (e : Extra Cursor) (d : Plan.Lane → Cursor) : Lane → Cursor
  | .inl j => d j
  | .inr 0 => e.twiceVSq
  | .inr 1 => e.tolerance
  | .inr _ => e.gap

def store (e : Extra Cursor) (t : TapeState) : Lane → Cursor :=
  pair e (ProductCode.view t.files t.banks)

theorem gate (e : Extra Cursor) (t : TapeState) :
    store (vacant t.files) (load t e) = store e t ∘ flip := by
  funext j
  rcases j with ((a|j)|k)
  · cases a <;> rfl
  · rfl
  · fin_cases k <;> rfl

theorem swapped (e : Extra Cursor) (t : TapeState) :
    store e (swapFiles t) = store e t ∘ turn := by
  funext j
  rcases j with ((a|j)|k) <;> first | rfl | fin_cases k <;> rfl

theorem lift_pair {a b : Plan.Lane → Cursor} {k : T} (e : Extra Cursor)
    (op : Instr (Side Plan.Lane) T) (h : eval op (halves a) = (k,halves b))
    (r : Lane → Lane) (hr : Function.Involutive r) :
    eval (route (sides (fun j => r (.inl j))) id op) (halves (pair e a ∘ r)) =
      (k,halves (pair e b ∘ r)) := by
  refine route_cursors (fun j => r (.inl j)) (fun _ _ q => Sum.inl.inj (hr.injective q)) id op
    a b _ _ ?_ ?_ ?_ k h
  · intro j; rw [Function.comp_apply,hr]; rfl
  · intro j; rw [Function.comp_apply,hr]; rfl
  · intro j hj
    simp only [Function.comp_apply]
    cases z : r j with
    | inl i => exact (hj i (by rw [← z,hr])).elim
    | inr i => cases i using Fin.cases with
      | zero => rfl
      | succ i => fin_cases i <;> rfl

def withPair (e : Extra Cursor) (t : TapeState) (x y : Cursor) :=
  update (update (store e t) left x) right y

theorem replace (e : Extra Cursor) (t : TapeState) (x y : Cursor) :
    store e (placePair t x y) = withPair e t x y := by
  funext j
  rcases j with ((a|j)|k)
  · cases a <;> rfl
  · rfl
  · fin_cases k <;> rfl

theorem again (e : Extra Cursor) (t : TapeState) (x y x' y' : Cursor) :
    update (update (withPair e t x y) left x') right y' = withPair e t x' y' := by
  funext j
  by_cases a : j = right <;> by_cases b : j = left <;> simp [withPair,Function.update_apply,a,b]

theorem park (e : Extra Cursor) (t : TapeState) (x y x' y' : Cursor) :
    withPair e (placePair t x y) x' y' = withPair e t x' y' := by
  unfold withPair
  rw [replace,again]; rfl

inductive Label where
  | start (seed : Bool)
  | gate (seed : Bool) (lab : Plan.Label gatePlan)
  | enter (seed : Bool)
  | test (seed : Bool) (s : Stride) (p : Phase)
  | advance (seed : Bool) (lab : Plan.Label (bankPlan seed))
  | done

instance : Finite Label := by
  have : Finite Micro.Hardware.Label := Micro.Hardware.finite_control
  have : Finite (Stride × Phase) := Finite.of_injective
    (fun a => (Sum.inr (.inr (.inr (.inl (false,a)))) : Micro.Hardware.Label)) (by simp [Function.Injective])
  let f : Label → Bool ⊕ (Bool × Plan.Label gatePlan) ⊕ Bool ⊕ (Bool × Stride × Phase) ⊕
      (Σ s : Bool, Plan.Label (bankPlan s)) ⊕ Unit
    | .start s => .inl s
    | .gate s k => .inr (.inl (s,k))
    | .enter s => .inr (.inr (.inl s))
    | .test s u v => .inr (.inr (.inr (.inl (s,u,v))))
    | .advance s k => .inr (.inr (.inr (.inr (.inl ⟨s,k⟩))))
    | .done => .inr (.inr (.inr (.inr (.inr ()))))
  exact Finite.of_injective f (by
    intro x y h; cases x <;> cases y <;> simp [f] at h <;> first | contradiction | subst_vars; simp_all
    )

def label : Controller → Label
  | .beginRound b .. => .start b
  | .gate b _ m => .gate b (Plan.label m)
  | .compareStart b .. => .enter b
  | .compare b _ _ q => .test b q.stride q.phase
  | .advance b _ m => .advance b (Plan.label m)
  | .done .. => .done

def valid : Controller → Prop
  | .gate _ _ m => Plan.valid m
  | .advance _ _ m => Plan.valid m
  | _ => True

def data : Controller → Lane → Cursor
  | .beginRound _ e t | .compareStart _ e t | .done e t => store e t
  | .gate _ e m => pair e (Plan.data m) ∘ flip
  | .compare _ e t q => withPair e t q.target q.base
  | .advance _ e m => pair e (Plan.data m)

def crossed : Label → Bool
  | .advance _ (.inl ⟨[],_⟩) => true
  | _ => false

def reply (hit seed : Bool) := if hit then Label.done else .advance seed (.inl (Micro.firstPC _))

def code : Label → Instr (Side Lane) Label
  | .start b => .goto (.gate b (.inl (Micro.firstPC _)))
  | .gate b l => route (sides (fun j => flip (.inl j))) id (Plan.code (.enter b) (.gate b) l)
  | .enter b => DecisionCode.enter left right (.test b .one .start)
  | .test b s p => match Decision.choice ⟨s,p,⟨[],[]⟩,⟨[],[]⟩,⟨[],[]⟩⟩ with
    | none => DecisionCode.code left right (.test b s) s p
    | some hit => DecisionCode.exit left right (reply hit b)
  | .advance b l => route (sides (fun j => (Sum.inl j : Lane))) id (Plan.code (.start false) (.advance b) l)
  | .done => .goto .done

end SeriesCode
end CoconutDecember.PEJ11PositionMachineTime.J5Adapter.Native

namespace CoconutDecember.PEJ11PositionMachineTime.J5Adapter.Native

open PEJ11PositionMachine.Series
open PEJ3ScoreTape (Cell Cursor)
open PEJ3FixedTape PEJ3PhysicalHorner
open PEJ3FixedStack
open PEJ5WindowMachineTime.EntryMachine (Ports Labels Symbol Config Stmt)
open PEJ5WindowMachineTime.MachineCost (Runs)
open Function (update)
open CursorCode (Instr)
variable {A I J K T L S : Type}

namespace SeriesCode
open Micro (Controller Machine cycle placePair dispatch)
open RunningGate (gatePlan Extra vacant load home)
open PhysicalAdvance (Slot swapBank swapFiles bankPlan TapeState)
open PEJ3FixedTape.ThresholdSearch (Stride Phase)

def next (s : Controller) : Lane → Lane := if crossed (label s) then turn else id

def follows (s t : Controller) : Prop := valid t ∧
  eval (code (label s)) (halves (data s)) = (label t,halves (data t ∘ next s))

private theorem ingress (seed : Bool) (e : Extra Cursor) (t : TapeState) (u : Controller)
    (h : cycle (.compareStart seed e t) = some u) : follows (.compareStart seed e t) u := by
  cases hx : PEJ3ScratchStage.advanceOrigin (t.files .leftTerm) with
  | none => simp [cycle,PhysicalGate.branchEntry,hx] at h
  | some a =>
    cases hy : PEJ3ScratchStage.advanceOrigin (t.files .rightTerm) with
    | none => simp [cycle,PhysicalGate.branchEntry,hx,hy] at h
    | some b =>
      simp [cycle,PhysicalGate.branchEntry,hx,hy] at h
      subst u
      refine ⟨trivial,?_⟩
      have hh : PhysicalGate.branchEntry ((store e t) left) ((store e t) right) ⟨[],[]⟩ =
          some ⟨.one,.start,a,b,⟨[],[]⟩⟩ := by
        change PhysicalGate.branchEntry (t.files .leftTerm) (t.files .rightTerm) _ = _
        simp [PhysicalGate.branchEntry,hx,hy]
      simp only [label,data,next,crossed,Bool.false_eq_true,if_false,Function.comp_id,park]
      exact DecisionCode.enter_eval left right (by decide) _ _ _ _ hh

private theorem test (seed : Bool) (e : Extra Cursor) (t : TapeState)
    (q : ThresholdSearch.Config) (u : Controller)
    (h : cycle (.compare seed e t q) = some u) : follows (.compare seed e t q) u := by
  have l : (withPair e t q.target q.base) left = q.target := by simp [withPair,left,right]
  have r : (withPair e t q.target q.base) right = q.base := by simp [withPair]
  have choice : Decision.choice ⟨q.stride,q.phase,⟨[],[]⟩,⟨[],[]⟩,⟨[],[]⟩⟩ = Decision.choice q := rfl
  cases hc : Decision.choice q with
  | none =>
    simp only [cycle,hc,Option.some.injEq] at h
    subst u
    refine ⟨trivial,?_⟩
    have hu := DecisionCode.correct left right (by decide) (Label.test seed q.stride)
      q.stride q.phase (withPair e t q.target q.base) q.markers
    simp only [l,r,again] at hu
    simp only [label,data,next,crossed,Bool.false_eq_true,if_false,Function.comp_id,
      DecisionCode.stride,code,choice,hc]
    exact hu
  | some b =>
    cases hx : home q.target with
    | none => simp [cycle,hc,hx] at h
    | some x =>
      cases hy : home q.base with
      | none => simp [cycle,hc,hx,hy] at h
      | some y =>
        simp [cycle,hc,hx,hy] at h
        subst u
        have hu := DecisionCode.exit_eval left right (by decide) (reply b seed)
          (withPair e t q.target q.base) x y (l.symm ▸ hx) (r.symm ▸ hy)
        rw [again,← replace e t x y] at hu
        constructor
        · cases b <;> exact trivial
        simp only [label,data,next,crossed,Bool.false_eq_true,if_false,Function.comp_id,code,choice,hc]
        cases b <;> exact hu

private theorem insideGate (seed : Bool) (e : Extra Cursor) (m : Machine gatePlan) (t : Controller)
    (v : Plan.valid m) (h : cycle (.gate seed e m) = some t)
    (g : cycle (.gate seed e m) = (Micro.stepTable m).map (.gate seed e)) :
    follows (.gate seed e m) t := by
  rw [g] at h
  obtain ⟨n,hs,rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨vn,he⟩ := Plan.correct (Label.enter seed) (.gate seed) RunningGate.distinct m n v hs
  exact ⟨vn,lift_pair e _ he flip flip_twice⟩

private theorem insideAdvance (seed : Bool) (e : Extra Cursor) (m : Machine (bankPlan seed)) (t : Controller)
    (v : Plan.valid m) (h : cycle (.advance seed e m) = some t)
    (g : cycle (.advance seed e m) = (Micro.stepTable m).map (.advance seed e))
    (hn : crossed (label (.advance seed e m)) = false) :
    follows (.advance seed e m) t := by
  rw [g] at h
  obtain ⟨n,hs,rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨vn,he⟩ := Plan.correct (.start false : Label) (.advance seed) (PhysicalAdvance.bankPlan_distinct seed) m n v hs
  refine ⟨vn,?_⟩
  rw [next,hn]; exact lift_pair e _ he id (fun _ => rfl)

theorem correct (s t : Controller) (v : valid s) (h : cycle s = some t) : follows s t := by
  cases s with
  | beginRound seed e a =>
    cases h
    refine ⟨trivial,?_⟩
    change (_,halves (store e a)) = (_,halves (store (vacant a.files) (load a e) ∘ flip))
    rw [gate,Function.comp_assoc,flip_twice.comp_self,Function.comp_id]; rfl
  | gate seed e m =>
    cases m with
    | ready pc a =>
      obtain ⟨_|⟨i,is⟩,hp⟩ := pc
      · cases h
        refine ⟨trivial,?_⟩
        change (_,halves (store e a ∘ flip)) = (_,halves (store (vacant a.files) (load a e)))
        rw [gate]; rfl
      · exact insideGate seed e _ t v h rfl
    | active => exact insideGate seed e _ t v h rfl
  | compareStart seed e a => exact ingress seed e a t h
  | compare seed e a q => exact test seed e a q t h
  | advance seed e m =>
    cases m with
    | ready pc a =>
      obtain ⟨_|⟨i,is⟩,hp⟩ := pc
      · cases h
        refine ⟨trivial,?_⟩
        change (_,halves (store e a)) = (_,halves (store e (swapFiles a) ∘ turn))
        rw [swapped,Function.comp_assoc,turn_twice.comp_self,Function.comp_id]; rfl
      · exact insideAdvance seed e _ t v h rfl rfl
    | active => exact insideAdvance seed e _ t v h rfl rfl
  | done => contradiction

end SeriesCode
end CoconutDecember.PEJ11PositionMachineTime.J5Adapter.Native

namespace CoconutDecember.PEJ11PositionMachineTime.J5Adapter.Native.CubicCode

open Precision Precision.Cubic
open PEJ11PositionMachine.Series
open PEJ3ScoreTape (Cell Cursor)
open PEJ3PhysicalHorner PEJ3FixedStack
open CursorCode (Instr)
open Function (update)
variable {k : ℕ}

abbrev Lane := Fin 8 ⊕ Multiply.Slot
abbrev Op := Instr (Side Lane)

inductive Label
  | add (l : Engine.Label)
  | copying (p : CopyOrigin.Phase)
  | multiply (p : FixedProducts.Phase)

instance : Finite Label := by
  let pack : Label → Engine.Label ⊕ CopyOrigin.Phase ⊕ FixedProducts.Phase
    | .add l => .inl l
    | .copying p => .inr (.inl p)
    | .multiply p => .inr (.inr p)
  exact Finite.of_injective pack (by intro a b h; cases a <;> cases b <;> simp_all [pack])

def label : ClockState k → Label
  | .add c _ _ => .add (Engine.label c)
  | .copying a .. => .copying a.phase
  | .multiply a .. => .multiply a.phase

def side : ClockState k → Fin k → Cursor
  | .add _ _ s => s
  | .copying a .. => a.side
  | .multiply a .. => a.side

def files (row two x copy coeff square cube output : Cursor) : Fin 8 → Cursor :=
  ![row,two,x,copy,coeff,square,cube,output]

def full (row two x copy coeff square cube output : Cursor) (b : Product.Banks) : Lane → Cursor :=
  ProductCode.view (files row two x copy coeff square cube output) b

def view : ClockState k → Lane → Cursor
  | .add c w _ => full (Engine.files c .left) (Engine.files c .right) (Engine.files c .output)
      w.copy w.coefficient w.square w.cube w.output (Engine.bank c)
  | .copying a row two coeff sq cu out b => full row two a.source a.output coeff sq cu out b
  | .multiply a row two => full row two a.tapes.x a.tapes.copy a.tapes.coeff a.tapes.square
      a.tapes.cube a.tapes.output a.tapes.banks

private abbrev src : Lane := .inl 2
private abbrev dst : Lane := .inl 3

section
variable (row two x copy coeff sq cu out : Cursor) (b : Product.Banks) (c : Cursor)

private theorem get_src : full row two x copy coeff sq cu out b src = x := rfl

private theorem get_dst : full row two x copy coeff sq cu out b dst = copy := rfl

private theorem set_src : update (full row two x copy coeff sq cu out b) src c =
    full row two c copy coeff sq cu out b := by
  funext i
  cases i with
  | inl i => fin_cases i <;> rfl
  | inr i => rfl

private theorem set_dst : update (full row two x copy coeff sq cu out b) dst c =
    full row two x c coeff sq cu out b := by
  funext i
  cases i with
  | inl i => fin_cases i <;> rfl
  | inr i => rfl

end

private def copyCode : CopyOrigin.Phase → Op Label
  | .entry => motion .right src (motion .right dst
      (motion (.writeRight (.sign false)) dst (.goto (.copying (.copying .enter)))))
  | .copying .enter => motion .right src (.goto (.copying (.copying .copy)))
  | .copying .copy => peek src true fun
      | some (.bit d) => motion .right src
          (motion (.writeRight (.bit d)) dst (.goto (.copying (.copying .copy))))
      | _ => CursorCode.writeStay (dst,true) .stop (.goto (.copying (.copying .back)))
  | .copying .back => peek src false fun
      | some (.bit _) => motion .left src (motion .left dst (.goto (.copying (.copying .back))))
      | _ => motion .left src (.goto (.copying (.copying .zeros)))
  | .copying .zeros => peek dst false fun
      | some (.bit _) => motion .left dst (.goto (.copying (.copying .zeros)))
      | _ => motion .left dst (.goto (.copying (.copying .halt)))
  | .copying .halt => motion .left src (motion .left dst (.goto (.copying .halt)))
  | .halt => .goto (.multiply (FixedProducts.start .square))

local macro "copy_result" : tactic =>
  `(tactic| (refine ⟨?_,rfl⟩; simp only [copyCode,motion_eval,peek_left,peek_right,get_src,
      get_dst,set_src,set_dst,move,List.head?_cons,CursorCode.writeStay,eval,changeRight,halves_right,
      List.tail_cons,if_true] <;> rfl))

set_option maxHeartbeats 750000 in
private theorem copy_correct (row two coeff sq cu out : Cursor) (b : Product.Banks)
    (a c : CopyOrigin.State k) (h : CopyOrigin.step a = some c) :
    eval (copyCode a.phase) (halves (full row two a.source a.output coeff sq cu out b)) =
      (.copying c.phase,halves (full row two c.source c.output coeff sq cu out b)) ∧ a.side = c.side := by
  rcases a with ⟨p,⟨l,r⟩,⟨u,v⟩,s⟩
  cases p with
  | halt => contradiction
  | entry =>
    cases r with
    | nil => contradiction
    | cons c r =>
      cases c <;> try contradiction
      cases v with
      | nil => contradiction
      | cons d v => cases d <;> first | contradiction | (cases h; copy_result)
  | copying p =>
    cases p with
    | enter =>
      cases r with
      | nil => contradiction
      | cons c r =>
        cases c <;> try contradiction
        rename_i bit
        cases bit <;> first | contradiction | (cases h; copy_result)
    | copy =>
      cases r with
      | nil => contradiction
      | cons c r => cases c <;> first | contradiction | (cases h; copy_result)
    | back =>
      cases l with
      | nil => contradiction
      | cons c l =>
        cases c with
        | bit => cases u <;> first | contradiction | (cases h; copy_result)
        | sign d => cases d <;> first | contradiction | (cases h; copy_result)
        | _ => contradiction
    | zeros =>
      cases u with
      | nil => contradiction
      | cons c u =>
        cases c <;> try contradiction
        all_goals rename_i d; cases d <;> first | contradiction | (cases h; copy_result)
    | halt =>
      cases l with
      | nil => contradiction
      | cons c l =>
        cases c <;> try contradiction
        cases u with
        | nil => contradiction
        | cons d u => cases d <;> first | contradiction | (cases h; copy_result)

open FixedProducts (Factor Tapes asProduct patch)

private def lanes : Factor → Fin 8 × Fin 8 × Fin 8
  | .square => (2,3,5)
  | .cube => (5,2,6)
  | .coefficient => (4,6,7)

private def unpack (row two : Cursor) (t : Tapes) : Fin 8 → Cursor :=
  files row two t.x t.copy t.coeff t.square t.cube t.output

private theorem read (row two : Cursor) (t : Tapes) (f : Factor) (p : Product.Phase) :
    (⟨p,unpack row two t (lanes f).1,unpack row two t (lanes f).2.1,
      unpack row two t (lanes f).2.2,t.banks⟩ : Product.Config) = asProduct f p t := by
  cases f <;> rfl

private theorem write (row two : Cursor) (t : Tapes) (f : Factor) (p : Product.Config) :
    update (update (update (unpack row two t) (lanes f).1 p.acc) (lanes f).2.1 p.score)
      (lanes f).2.2 p.target = unpack row two (patch f t p) := by
  funext i
  cases f <;> fin_cases i <;> rfl

private theorem written (t : Tapes) (f : Factor) (p : Product.Config) :
    (patch f t p).banks = p.banks := by cases f <;> rfl

private def product (f : Factor) (p : Product.Phase) : Op Label :=
  ProductCode.code (lanes f).1 (lanes f).2.1 (lanes f).2.2 (fun q => .multiply (.active f q)) p

private theorem product_correct (row two : Cursor) (t : Tapes) (f : Factor) (p : Product.Phase) :
    let q := Product.tick (asProduct f p t)
    eval (product f p) (halves (ProductCode.view (unpack row two t) t.banks)) =
      (.multiply (.active f q.phase),halves (ProductCode.view (unpack row two (patch f t q))
        (patch f t q).banks)) := by
  dsimp only
  unfold product
  rw [ProductCode.correct (lanes f).1 (lanes f).2.1 (lanes f).2.2 (by cases f <;> decide) (by cases f <;> decide) (by cases f <;> decide)]
  rw [read,write,written]

private def multiplyCode : FixedProducts.Phase → Op Label
  | .active .square .halt => .goto (.multiply (FixedProducts.start .cube))
  | .active .cube .halt => .goto (.multiply (FixedProducts.start .coefficient))
  | .active .coefficient .halt => .goto (.multiply .halt)
  | .active f p => product f p
  | .halt => .goto (.multiply .halt)

private theorem multiply_correct (row two : Cursor) (a : FixedProducts.State k) :
    let u := FixedProducts.tick a
    eval (multiplyCode a.phase) (halves (view (.multiply a row two))) =
      (.multiply u.phase,halves (view (.multiply u row two))) ∧ a.side = u.side := by
  obtain ⟨ph,t,s⟩ := a
  cases ph with
  | halt => exact ⟨rfl,rfl⟩
  | active f p =>
    have h := product_correct row two t f p
    cases p <;> cases f <;> first | exact ⟨rfl,rfl⟩ | exact ⟨h,rfl⟩


private def routeAdd : Engine.Lane → Lane
  | .inl .left => .inl 0
  | .inl .right => .inl 1
  | .inl .output => .inl 2
  | .inr j => .inr j

private theorem uniqueAdd : Function.Injective routeAdd := by
  rintro (a|a) (b|b) h
  · cases a <;> cases b <;> first | rfl | contradiction
  · cases a <;> contradiction
  · cases b <;> contradiction
  · simpa [routeAdd] using h

private theorem placed (c : Micro.Core) (w : WorkCursor) (s : Fin k → Cursor) (j : Engine.Lane) :
    view (.add c w s) (routeAdd j) = Engine.data c j := by
  cases j with
  | inl a => cases a <;> rfl
  | inr j => rfl

private theorem untouched (c d : Micro.Core) (w : WorkCursor) (s : Fin k → Cursor) (j : Lane)
    (h : ∀ i, routeAdd i ≠ j) : view (.add c w s) j = view (.add d w s) j := by
  cases j with
  | inl a =>
    fin_cases a
    · exact (h (.inl .left) rfl).elim
    · exact (h (.inl .right) rfl).elim
    · exact (h (.inl .output) rfl).elim
    all_goals rfl
  | inr j => exact (h (.inr j) rfl).elim

/-- The row addition hands off at the trim entry. The copy and the three
factor products use the same eight data cursors and six multiplier tapes. -/
def code (prod : Engine.MulOp) : Label → Op Label
  | .add (.trim _) => .goto (.copying .entry)
  | .add l => route (sides routeAdd) .add (Engine.code prod l)
  | .copying p => copyCode p
  | .multiply p => multiplyCode p

private theorem add_correct (prod : Engine.MulOp) (hp : Engine.Computes prod)
    (w : WorkCursor) (s : Fin k → Cursor) (c d : Micro.Core) (h : Micro.rawAddStep c = some d) :
    eval (code prod (label (.add c w s))) (halves (view (.add c w s))) =
      (label (.add d w s),halves (view (.add d w s))) := by
  have hs : Micro.step c = some d := by cases c <;> first | exact h | contradiction
  have he := route_cursors routeAdd uniqueAdd Label.add _ _ _ _ _ (placed c w s) (placed d w s)
    (untouched c d w s) _ (Engine.correct prod hp c d hs)
  cases c <;> first | contradiction | exact he

private theorem both (prod : Engine.MulOp) (hp : Engine.Computes prod)
    (s t : ClockState k) (h : clockStep s = some t) :
    eval (code prod (label s)) (halves (view s)) = (label t,halves (view t)) ∧ side s = side t := by
  cases s with
  | add c w u =>
    have runAdd (a : Micro.Core) (ha : (Micro.rawAddStep a).map
        (fun q => ClockState.add q w u) = some t) :
        eval (code prod (label (.add a w u))) (halves (view (.add a w u))) =
          (label t,halves (view t)) ∧ side (.add a w u) = side t := by
      obtain ⟨d,hd,rfl⟩ := Option.map_eq_some_iff.mp ha
      exact ⟨add_correct prod hp w u a d hd,rfl⟩
    cases c with
    | trim => cases h; exact ⟨rfl,rfl⟩
    | _ => exact runAdd _ h
  | copying a row two coeff sq cu out b =>
    obtain ⟨p,x,y,u⟩ := a
    let pack := fun a : CopyOrigin.State k => ClockState.copying a row two coeff sq cu out b
    cases p with
    | halt => cases h; exact ⟨rfl,rfl⟩
    | _ =>
      change Option.map pack (CopyOrigin.step _) = some t at h
      obtain ⟨d,hd,rfl⟩ := Option.map_eq_some_iff.mp h
      exact copy_correct row two coeff sq cu out b _ _ hd
  | multiply a row two =>
    obtain ⟨p,tapes,u⟩ := a
    cases p with
    | halt => contradiction
    | active f p =>
      cases h
      exact multiply_correct row two ⟨.active f p,tapes,u⟩

theorem correct (prod : Engine.MulOp) (hp : Engine.Computes prod)
    (s t : ClockState k) (h : clockStep s = some t) :
    eval (code prod (label s)) (halves (view s)) = (label t,halves (view t)) :=
  (both prod hp s t h).1

theorem side_eq (s t : ClockState k) (h : clockStep s = some t) : side s = side t :=
  (both Engine.product Engine.product_correct s t h).2

end CoconutDecember.PEJ11PositionMachineTime.J5Adapter.Native.CubicCode

namespace CoconutDecember.PEJ11PositionMachineTime.J5Adapter.Native.ReservedCode

open PEJ3ScoreTape (Cell Cursor)
open Precision
open CursorCode (Instr)
open Function (update)
variable {T : Type} {k : ℕ}

/-- The slots are the two operands of the shift, the two comparison
operands, the exact search receipt and the emitted dyadic power. -/
def bank (q x t b m p : Cursor) : Fin 6 → Cursor := ![q,x,t,b,m,p]

def view (s : Reserved.State k) : Fin 6 → Cursor := bank s.qCopy s.magnitude s.target s.base s.marks s.power

section
variable (q x t b m p u : Cursor)

private theorem get0 : bank q x t b m p 0 = q := rfl
private theorem set0 :
    update (bank q x t b m p) 0 u = bank u x t b m p := by
  funext i
  fin_cases i <;> rfl

private theorem get1 : bank q x t b m p 1 = x := rfl
private theorem set1 :
    update (bank q x t b m p) 1 u = bank q u t b m p := by
  funext i
  fin_cases i <;> rfl

private theorem get2 : bank q x t b m p 2 = t := rfl
private theorem set2 :
    update (bank q x t b m p) 2 u = bank q x u b m p := by
  funext i
  fin_cases i <;> rfl

private theorem get3 : bank q x t b m p 3 = b := rfl
private theorem set3 :
    update (bank q x t b m p) 3 u = bank q x t u m p := by
  funext i
  fin_cases i <;> rfl

private theorem get4 : bank q x t b m p 4 = m := rfl
private theorem set4 :
    update (bank q x t b m p) 4 u = bank q x t b u p := by
  funext i
  fin_cases i <;> rfl

private theorem get5 : bank q x t b m p 5 = p := rfl
private theorem set5 :
    update (bank q x t b m p) 5 u = bank q x t b m u := by
  funext i
  fin_cases i <;> rfl

end

attribute [local simp] get0 get1 get2 get3 get4 get5 set0 set1 set2 set3 set4 set5

private abbrev Op (T : Type) := Instr (Side (Fin 6)) T

/-- With zero on the counter, restore the bits changed by the attempted
borrow. The old left cell is replaced while crossing it toward the right stack. -/
private def undo (next : Op T) : Op T :=
  .read true (0,false) fun _ => .push (0,true) (.bit false) next

private def unary (pc : Unary.Phase → T) : Unary.Phase → Op T
  | .start => peek 0 true fun
    | some (.sign false) => motion .right 0 (.goto (pc .borrow))
    | _ => .goto (pc .fail)
  | .borrow => peek 0 true fun
    | some (.bit false) => motion (.writeRight (.bit true)) 0 (.goto (pc .borrow))
    | some (.bit true) => motion (.writeRight (.bit false)) 0 (.goto (pc .rewind))
    | some .stop => .goto (pc .restoreZero)
    | _ => .goto (pc .fail)
  | .rewind => peek 0 false fun
    | some (.bit _) => motion .left 0 (.goto (pc .rewind))
    | some (.sign false) =>
      motion .left 0 (motion (.writeRight (.bit false)) 2 (.goto (pc .start)))
    | _ => .goto (pc .fail)
  | .restoreZero => peek 0 false fun
    | some (.bit true) => undo (.goto (pc .restoreZero))
    | some (.sign false) => motion .left 0 (.goto (pc .halt))
    | _ => .goto (pc .fail)
  | .halt => .goto (pc .halt)
  | .fail => .goto (pc .fail)

private theorem unary_eval (pc : Unary.Phase → T) (lab : Unary.Phase) (q x t b m p : Cursor) :
    let n := Unary.tick ⟨lab,q,t⟩
    eval (unary pc lab) (halves (bank q x t b m p)) =
      (pc n.phase,halves (bank n.counter x n.output b m p)) := by
  obtain ⟨l,r⟩ := q
  cases lab with
  | start | borrow =>
    cases r with
    | nil => rfl
    | cons c s =>
      cases c <;> (try rename_i d; cases d) <;> simp [unary,Unary.tick,motion_eval,move,eval]
  | rewind | restoreZero =>
    cases l with
    | nil => rfl
    | cons c s =>
      cases c <;> (try rename_i d; cases d) <;> simp [unary,Unary.tick,undo,motion_eval,move,eval]
  | halt | fail => rfl

private def emit (pc : Dyadic.Phase → T) : Dyadic.Phase → Op T
  | .enter => peek 4 false fun
    | some .stop =>
      motion .left 4 (motion (.writeRight (.sign false)) 5 (.goto (pc .copy)))
    | _ => .goto (pc .fail)
  | .copy => peek 4 false fun
    | some (.bit true) =>
      motion .left 4 (motion (.writeRight (.bit false)) 5 (.goto (pc .copy)))
    | some .origin => motion (.writeRight (.bit true)) 5 (.goto (pc .close))
    | _ => .goto (pc .fail)
  | .close => motion (.writeRight .stop) 5 (.goto (pc .rewind))
  | .rewind => peek 5 false fun
    | some (.bit _) | some .stop => motion .left 5 (.goto (pc .rewind))
    | some (.sign false) => motion .left 5 (.goto (pc .halt))
    | _ => .goto (pc .fail)
  | .halt => .goto (pc .halt)
  | .fail => .goto (pc .fail)

private theorem emit_eval (pc : Dyadic.Phase → T) (lab : Dyadic.Phase) (q x t b m p : Cursor) :
    let n := Dyadic.tick ⟨lab,m,p⟩
    eval (emit pc lab) (halves (bank q x t b m p)) =
      (pc n.phase,halves (bank q x t b n.marks n.output)) := by
  obtain ⟨lm,rm⟩ := m
  obtain ⟨lp,rp⟩ := p
  cases lab with
  | enter | copy =>
    cases lm with
    | nil => rfl
    | cons c s =>
      cases c <;> (try rename_i d; cases d) <;> simp [emit,Dyadic.tick,motion_eval,move,eval]
  | close => simp [emit,Dyadic.tick,motion_eval,move,eval]
  | rewind =>
    cases lp with
    | nil => rfl
    | cons c s =>
      cases c <;> (try rename_i d; cases d) <;> simp [emit,Dyadic.tick,motion_eval,move,eval]
  | halt | fail => rfl

private def reserve (pc : Reserve.Phase → T) : Reserve.Phase → Op T
  | .entry => peek 2 true fun
    | some (.sign false) => motion .right 2 (.goto (pc .count))
    | _ => .goto (pc .fail)
  | .count => peek 3 false fun
    | none => peek 2 true fun
      | some (.bit _) => motion .right 2 (.push (3,true) .origin (.goto (pc .count)))
      | some .stop => .goto (pc .back)
      | _ => .goto (pc .fail)
    | _ => .goto (pc .fail)
  | .back => peek 2 false fun
    | some (.bit _) => motion .left 2 (.goto (pc .back))
    | some (.sign false) => motion .left 2 (.goto (pc .restore))
    | _ => .goto (pc .fail)
  | .restore => peek 3 true fun
    | some .origin => motion .right 3 (.goto (pc .restore))
    | some (.sign false) => .goto (pc .halt)
    | _ => .goto (pc .fail)
  | .halt => .goto (pc .halt)
  | .fail => .goto (pc .fail)

private theorem reserve_eval (pc : Reserve.Phase → T) (lab : Reserve.Phase) (q x t b m p : Cursor) :
    let n := Reserve.tick ⟨lab,t,b⟩
    eval (reserve pc lab) (halves (bank q x t b m p)) =
      (pc n.phase,halves (bank q x n.target n.base m p)) := by
  obtain ⟨lt,rt⟩ := t
  obtain ⟨lb,rb⟩ := b
  cases lab with
  | entry =>
    cases rt with
    | nil => rfl
    | cons c s =>
      cases c <;> (try rename_i d; cases d) <;> simp [reserve,Reserve.tick,motion_eval,move,eval]
  | count =>
    cases rt with
    | nil => cases lb <;> rfl
    | cons c s =>
      cases lb <;> cases c <;> simp [reserve,Reserve.tick,motion_eval,move,eval]
  | back =>
    cases lt with
    | nil => rfl
    | cons c s =>
      cases c <;> (try rename_i d; cases d) <;> simp [reserve,Reserve.tick,motion_eval,move,eval]
  | restore =>
    cases rb with
    | nil => rfl
    | cons c s =>
      cases c <;> (try rename_i d; cases d) <;> simp [reserve,Reserve.tick,motion_eval,move,eval]
  | halt | fail => rfl

private def pad (pc : Padding.Phase → T) : Padding.Phase → Op T
  | .enter => motion .right 1 (.goto (pc .copy))
  | .copy => peek 1 true fun
    | some (.bit b) => motion .right 1 (motion (.writeRight (.bit b)) 2 (.goto (pc .copy)))
    | _ => CursorCode.writeStay (2,true) .stop (.goto (pc .back))
  | .back => peek 1 false fun
    | some (.bit _) => motion .left 1 (motion .left 2 (.goto (pc .back)))
    | _ => motion .left 1 (.goto (pc .zeros))
  | .zeros => peek 2 false fun
    | some (.bit _) => motion .left 2 (.goto (pc .zeros))
    | _ => motion .left 2 (.goto (pc .halt))
  | .halt => .goto (pc .halt)

private theorem pad_eval (pc : Padding.Phase → T) (lab : Padding.Phase) (q x t b m p : Cursor)
    (side : Fin k → Cursor) (n : Padding.State k)
    (h : Padding.step ⟨lab,x,t,side⟩ = some n) :
    n.side = side ∧ eval (pad pc lab) (halves (bank q x t b m p)) =
      (pc n.phase,halves (bank q n.source n.output b m p)) := by
  obtain ⟨lx,rx⟩ := x
  obtain ⟨lt,rt⟩ := t
  cases lab with
  | enter =>
    cases rx with
    | nil => contradiction
    | cons c s =>
      cases c <;> (try rename_i d; cases d) <;> first
      | contradiction
      | obtain rfl := Option.some.inj h; simp [pad,motion_eval,move,eval]
  | copy =>
    cases rx with
    | nil => contradiction
    | cons c s =>
      cases c <;> first
      | contradiction
      | obtain rfl := Option.some.inj h; simp [pad,motion_eval,move,eval,CursorCode.writeStay]
  | back =>
    cases lx with
    | nil => contradiction
    | cons c s =>
      cases lt <;> cases c <;> (try rename_i d; cases d) <;> first
      | contradiction
      | obtain rfl := Option.some.inj h; simp [pad,motion_eval,move,eval]
  | zeros =>
    cases lt with
    | nil => contradiction
    | cons c s =>
      cases c <;> (try rename_i d; cases d) <;> first
      | contradiction
      | obtain rfl := Option.some.inj h; simp [pad,motion_eval,move,eval]
  | halt => contradiction

/-- No supplied exponent or marker count. Only the phase determines which
fixed slots the host instruction may inspect. -/
def code (pc : Reserved.Phase → T) : Reserved.Phase → Instr (Side (Fin 6)) T
  | .scale .start => motion (.writeRight (.sign false)) 2 (.goto (pc (.scale (.unary .start))))
  | .scale (.unary .halt) => .goto (pc (.scale (.pad .enter)))
  | .scale (.unary lab) => unary (fun j => pc (.scale (.unary j))) lab
  | .scale (.pad .halt) => .goto (pc (.reserve .entry))
  | .scale (.pad lab) => pad (fun j => pc (.scale (.pad j))) lab
  | .reserve .halt => .goto (pc (.search (.compare .start)))
  | .reserve lab => reserve (fun j => pc (.reserve j)) lab
  | .search (.compare .halt) => .goto (pc (.search (.emit .enter)))
  | .search (.compare lab) => ThresholdCode.code 2 3 4 (fun j => pc (.search (.compare j))) .one lab
  | .search (.emit lab) => emit (fun j => pc (.search (.emit j))) lab

private theorem compare_eval (pc : PEJ3FixedTape.ThresholdSearch.Phase → T)
    (lab : PEJ3FixedTape.ThresholdSearch.Phase) (q x t b m p : Cursor) :
    let n := PEJ3FixedTape.ThresholdSearch.tick ⟨.one,lab,t,b,m⟩
    eval (ThresholdCode.code 2 3 4 pc .one lab) (halves (bank q x t b m p)) =
      (pc n.phase,halves (bank q x n.target n.base n.markers p)) := by
  simpa using ThresholdCode.correct 2 3 4 (by decide) (by decide) (by decide) pc .one lab (bank q x t b m p)

private theorem checked (pc : Reserved.Phase → T) (s u : Reserved.State k)
    (h : Reserved.step s = some u) :
    u.side = s.side ∧ eval (code pc s.phase) (halves (view s)) = (pc u.phase,halves (view u)) := by
  obtain ⟨ph,q,x,t,b,m,p,side⟩ := s
  cases ph with
  | scale lab =>
    cases lab with
    | start =>
      obtain rfl := Option.some.inj h
      exact ⟨rfl,by
        change eval (motion (.writeRight (.sign false)) (2 : Fin 6)
          (.goto (pc (.scale (.unary .start))))) (halves (bank q x t b m p)) =
            (pc (.scale (.unary .start)),halves (bank q x (PEJ3TapeWrite.writeRight (.sign false) t) b m p))
        simp [motion_eval,move,eval]⟩
    | unary l =>
      have aux := unary_eval (fun j => pc (.scale (.unary j))) l q x t b m p
      cases l with
      | halt => obtain rfl := Option.some.inj h; exact ⟨rfl,rfl⟩
      | _ =>
        obtain rfl := Option.some.inj h
        exact ⟨rfl,aux⟩
    | pad l =>
      have aux := pad_eval (fun j => pc (.scale (.pad j))) l q x t b m p side
      cases l with
      | halt => obtain rfl := Option.some.inj h; exact ⟨rfl,rfl⟩
      | _ =>
        simp only [Reserved.step,scaleStep] at h
        obtain ⟨v,hv,rfl⟩ := Option.map_eq_some_iff.mp h
        obtain ⟨n,hn,rfl⟩ := Option.map_eq_some_iff.mp hv
        exact aux n hn
  | reserve l =>
    have aux := reserve_eval (fun j => pc (.reserve j)) l q x t b m p
    cases l with
    | halt => obtain rfl := Option.some.inj h; exact ⟨rfl,rfl⟩
    | _ =>
      obtain rfl := Option.some.inj h
      exact ⟨rfl,aux⟩
  | search l =>
    cases l with
    | compare lab =>
      have aux := compare_eval (fun j => pc (.search (.compare j))) lab q x t b m p
      cases lab with
      | halt => obtain rfl := Option.some.inj h; exact ⟨rfl,rfl⟩
      | _ =>
        obtain rfl := Option.some.inj h
        exact ⟨rfl,aux⟩
    | emit lab =>
      obtain rfl := Option.some.inj h
      exact ⟨rfl,emit_eval (fun j => pc (.search (.emit j))) lab q x t b m p⟩

theorem correct (pc : Reserved.Phase → T) (s t : Reserved.State k)
    (h : Reserved.step s = some t) :
    eval (code pc s.phase) (halves (view s)) = (pc t.phase,halves (view t)) :=
  (checked pc s t h).2

theorem side_eq (s t : Reserved.State k) (h : Reserved.step s = some t) :
    t.side = s.side := (checked id s t h).1

end CoconutDecember.PEJ11PositionMachineTime.J5Adapter.Native.ReservedCode

namespace CoconutDecember.PEJ11PositionMachineTime.J5Adapter.Native

open PEJ11PositionMachine.Series
open PEJ3ScoreTape (Cell Cursor)
open PEJ3FixedTape PEJ3PhysicalHorner
open PEJ3FixedStack
open PEJ5WindowMachineTime.EntryMachine (Ports Labels Symbol Config Stmt)
open PEJ5WindowMachineTime.MachineCost (Runs)
open Function (update)
open CursorCode (Instr)
variable {A I J K T L S : Type}

namespace PrepCode
open Precision
open PhysicalAdvance (Slot)
open Prefix (SeriesEntry Saved)
variable {k : ℕ}

abbrev Lane := SeriesCode.Lane ⊕ Fin 12
abbrev Label := CubicCode.Label ⊕ Reserved.Phase ⊕ SeriesCode.Label

def cub : CubicCode.Lane → Lane
  | .inl 7 => .inr 8
  | .inl i => .inr ⟨i.val,by omega⟩
  | .inr j => .inl (.inl (.inr j))

def tol : Fin 6 → Lane
  | 5 => .inl (.inr 1)
  | i => .inr ⟨(i.val + 7) % 12, Nat.mod_lt _ (by decide)⟩

theorem cub_inj : Function.Injective cub := by
  rintro (a|i) (b|j)
  · fin_cases a <;> fin_cases b <;> decide
  · fin_cases a <;> simp [cub]
  · fin_cases b <;> simp [cub]
  · simp [cub]

theorem tol_inj : Function.Injective tol := by
  intro i j; fin_cases i <;> fin_cases j <;> decide

def extras (row two x copy coefficient square cube q mag target base marks : Cursor) : Fin 12 → Cursor :=
  fun
  | 0 => row | 1 => two | 2 => x | 3 => copy | 4 => coefficient | 5 => square
  | 6 => cube | 7 => q | 8 => mag | 9 => target | 10 => base | _ => marks

def initialTape (r : SeriesEntry) (c : CubicCode.Lane → Cursor) (p : Preparation.Pending) : Lane → Cursor
  | .inl (.inl (.inl i)) => r.files i
  | .inl (.inl (.inr j)) => c (.inr j)
  | .inl (.inr 0) => r.twiceVSq
  | .inl (.inr 1) => p.power
  | .inl (.inr _) => r.gap
  | .inr i => extras (c (.inl 0)) (c (.inl 1)) (c (.inl 2)) (c (.inl 3)) (c (.inl 4))
      (c (.inl 5)) (c (.inl 6)) p.q (c (.inl 7)) p.target p.base p.marks i

def midTape (r : SeriesEntry) (t : Fin 6 → Cursor) (b : Preparation.Retained) : Lane → Cursor
  | .inl (.inl (.inl i)) => r.files i
  | .inl (.inl (.inr j)) => ProductCode.asCursor (b.banks.read j)
  | .inl (.inr 0) => r.twiceVSq
  | .inl (.inr 1) => t 5
  | .inl (.inr _) => r.gap
  | .inr i => extras b.row b.two b.x b.copy b.coefficient b.square b.cube (t 0) (t 1) (t 2) (t 3) (t 4) i

def sumTape (s : SeriesCode.Lane → Cursor) (b : Saved k) : Lane → Cursor
  | .inl i => s i
  | .inr i => extras b.row b.two b.x b.copy b.coefficient b.square b.cube b.q b.magnitude b.target b.base b.marks i

def view : Prefix.State k → Lane → Cursor
  | .prepare (.cubic c p) r => initialTape r (CubicCode.view c) p
  | .prepare (.tolerance c b) r => midTape r (ReservedCode.view c) b
  | .sum s b => sumTape (SeriesCode.data s) b

def label : Prefix.State k → Label
  | .prepare (.cubic c _) _ => .inl (CubicCode.label c)
  | .prepare (.tolerance c _) _ => .inr (.inl c.phase)
  | .sum s _ => .inr (.inr (SeriesCode.label s))

def valid : Prefix.State k → Prop
  | .prepare .. => True
  | .sum s _ => SeriesCode.valid s

def exchange : Lane → Lane
  | .inl j => .inl (SeriesCode.turn j)
  | .inr i => .inr i

theorem exchange_twice : Function.Involutive exchange := by
  rintro (j|i)
  · simp [exchange,SeriesCode.turn_twice j]
  · rfl

def crossed : Label → Bool
  | .inr (.inr a) => SeriesCode.crossed a
  | _ => false

def after (s : Prefix.State k) := if crossed (label s) then exchange else id

def code : Label → Instr (Side Lane) Label
  | .inl (.multiply .halt) => motion .right (cub (.inl 7)) (.goto (.inr (.inl (.scale .start))))
  | .inl a => route (sides cub) Sum.inl (CubicCode.code Engine.product a)
  | .inr (.inl (.search (.emit .halt))) =>
      motion .left (tol 5) (.goto (.inr (.inr (.start true))))
  | .inr (.inl a) => route (sides tol) (fun p => .inr (.inl p)) (ReservedCode.code id a)
  | .inr (.inr a) => route (sides Sum.inl) (fun p => .inr (.inr p)) (SeriesCode.code a)

def follows (s t : Prefix.State k) : Prop :=
  valid t ∧ eval (code (label s)) (halves (view s)) = (label t,halves (view t ∘ after s))

theorem initial_cub (r : SeriesEntry) (c : CubicCode.Lane → Cursor) (p : Preparation.Pending) :
    ∀ i, initialTape r c p (cub i) = c i := by
  rintro (i|j)
  · fin_cases i <;> rfl
  · rfl

theorem mid_tol (r : SeriesEntry) (t : Fin 6 → Cursor) (b : Preparation.Retained) :
    ∀ i, midTape r t b (tol i) = t i := by
  intro i; fin_cases i <;> rfl

theorem initial_other (r : SeriesEntry) (c d : CubicCode.Lane → Cursor) (p : Preparation.Pending) :
    ∀ j, (∀ i, cub i ≠ j) → initialTape r c p j = initialTape r d p j := by
  rintro (((j|a)|m)|n) h
  · rfl
  · exact (h (.inr a) rfl).elim
  · fin_cases m <;> rfl
  · fin_cases n
    · exact (h (.inl 0) rfl).elim
    · exact (h (.inl 1) rfl).elim
    · exact (h (.inl 2) rfl).elim
    · exact (h (.inl 3) rfl).elim
    · exact (h (.inl 4) rfl).elim
    · exact (h (.inl 5) rfl).elim
    · exact (h (.inl 6) rfl).elim
    · rfl
    · exact (h (.inl 7) rfl).elim
    · rfl
    · rfl
    · rfl

theorem mid_other (r : SeriesEntry) (t u : Fin 6 → Cursor) (b : Preparation.Retained) :
    ∀ j, (∀ i, tol i ≠ j) → midTape r t b j = midTape r u b j := by
  rintro (((j|a)|m)|n) h
  · rfl
  · rfl
  · fin_cases m <;> first | rfl | exact (h 5 rfl).elim
  · fin_cases n
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · exact (h 0 rfl).elim
    · exact (h 1 rfl).elim
    · exact (h 2 rfl).elim
    · exact (h 3 rfl).elim
    · exact (h 4 rfl).elim

theorem insideCub (c : Cubic.ClockState k) (p : Preparation.Pending) (r : SeriesEntry)
    (u : Prefix.State k) (h : ((Cubic.clockStep c).map (fun d => Preparation.State.cubic d p)).map
      (fun s => Prefix.State.prepare s r) = some u)
    (eq : code (.inl (CubicCode.label c)) =
      route (sides cub) Sum.inl (CubicCode.code Engine.product (CubicCode.label c))) :
    follows (.prepare (.cubic c p) r) u := by
  obtain ⟨z,hz,rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨d,hd,rfl⟩ := Option.map_eq_some_iff.mp hz
  refine ⟨trivial,?_⟩
  rw [label,eq]
  exact route_cursors cub cub_inj Sum.inl _ _ _ _ _ (initial_cub r _ p) (initial_cub r _ p)
    (initial_other r _ _ p) _ (CubicCode.correct _ Engine.product_correct c d hd)

theorem insideTol (c : Reserved.State k) (b : Preparation.Retained) (r : SeriesEntry)
    (u : Prefix.State k) (h : ((Reserved.step c).map (fun d => Preparation.State.tolerance d b)).map
      (fun s => Prefix.State.prepare s r) = some u)
    (eq : code (.inr (.inl c.phase)) =
      route (sides tol) (fun p => .inr (.inl p)) (ReservedCode.code id c.phase)) :
    follows (.prepare (.tolerance c b) r) u := by
  obtain ⟨z,hz,rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨d,hd,rfl⟩ := Option.map_eq_some_iff.mp hz
  refine ⟨trivial,?_⟩
  rw [label,eq]
  exact route_cursors tol tol_inj (fun p => (Sum.inr (.inl p) : Label)) _ _ _ _ _ (mid_tol r _ b)
    (mid_tol r _ b) (mid_other r _ _ b) _ (ReservedCode.correct id c d hd)

end PrepCode
end CoconutDecember.PEJ11PositionMachineTime.J5Adapter.Native

namespace CoconutDecember.PEJ11PositionMachineTime.J5Adapter.Native

open PEJ11PositionMachine.Series
open PEJ3ScoreTape (Cell Cursor)
open PEJ3FixedTape PEJ3PhysicalHorner
open PEJ3FixedStack
open PEJ5WindowMachineTime.EntryMachine (Ports Labels Symbol Config Stmt)
open PEJ5WindowMachineTime.MachineCost (Runs)
open Function (update)
open CursorCode (Instr)
variable {A I J K T L S : Type}

namespace PrepCode
open Precision
open Prefix (SeriesEntry)
variable {k : ℕ}

private theorem ready (r : SeriesEntry) (p : Preparation.Pending)
    (w : Cubic.FixedProducts.Tapes) (side : Fin k → Cursor) (row two : Cursor)
    (u : Prefix.State k)
    (h : Prefix.step (.prepare (.cubic (.multiply ⟨.halt,w,side⟩ row two) p) r) = some u) :
    follows (.prepare (.cubic (.multiply ⟨.halt,w,side⟩ row two) p) r) u := by
  cases hx : PEJ3ScratchStage.advanceOrigin w.output with
  | none => simp [Prefix.step,Preparation.step,hx] at h
  | some y =>
    simp [Prefix.step,Preparation.step,hx] at h
    subst u
    refine ⟨trivial,?_⟩
    simp only [label,CubicCode.label,view,code,motion_eval,eval,after,crossed,
      Bool.false_eq_true,if_false,Function.comp_id,initial_cub]
    change (_,halves (update _ _ (move .right w.output))) = _
    rw [DecisionCode.advance_eq _ _ hx]
    congr 2
    funext i
    rcases i with (((a|j)|s)|n)
    · rfl
    · rfl
    · fin_cases s <;> rfl
    · fin_cases n <;> rfl

private theorem launch (r : SeriesEntry) (b : Preparation.Retained)
    (q m x d mk p : Cursor) (side : Fin k → Cursor) (u : Prefix.State k)
    (h : Prefix.step (.prepare (.tolerance ⟨.search (.emit .halt),q,m,x,d,mk,p,side⟩ b) r) = some u) :
    follows (.prepare (.tolerance ⟨.search (.emit .halt),q,m,x,d,mk,p,side⟩ b) r) u := by
  rcases p with ⟨_|⟨a,as⟩,y⟩
  · contradiction
  cases a with
  | origin =>
    cases h
    refine ⟨trivial,?_⟩
    simp only [label,SeriesCode.label,view,code,motion_eval,eval,after,crossed,
      Bool.false_eq_true,if_false,Function.comp_id,mid_tol]
    congr 2
    funext i
    rcases i with (((a|j)|s)|n)
    · rfl
    · rfl
    · fin_cases s <;> rfl
    · fin_cases n <;> rfl
  | _ => contradiction

theorem correct (s t : Prefix.State k) (v : valid s) (h : Prefix.step s = some t) :
    follows s t := by
  cases s with
  | prepare c r =>
    cases c with
    | cubic c p =>
      cases c with
      | multiply a row two =>
        rcases a with ⟨ph,w,side⟩
        cases ph with
        | halt => exact ready r p w side row two t h
        | active f a => exact insideCub (.multiply ⟨.active f a,w,side⟩ row two) p r t h rfl
      | copying a row two c sq cu o b => exact insideCub (.copying a row two c sq cu o b) p r t h rfl
      | add a w side => exact insideCub (.add a w side) p r t h rfl
    | tolerance c b =>
      rcases c with ⟨ph,q,m,x,d,mk,p,side⟩
      cases ph with
      | scale a => exact insideTol ⟨.scale a,q,m,x,d,mk,p,side⟩ b r t h rfl
      | reserve a => exact insideTol ⟨.reserve a,q,m,x,d,mk,p,side⟩ b r t h rfl
      | search a =>
        cases a with
        | compare l => exact insideTol ⟨.search (.compare l),q,m,x,d,mk,p,side⟩ b r t h rfl
        | emit l =>
          cases l <;> first | exact launch r b q m x d mk p side t h |
            exact insideTol ⟨.search (.emit _),q,m,x,d,mk,p,side⟩ b r t h rfl
  | sum a b =>
    rw [Prefix.step] at h
    obtain ⟨u,hu,rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨vu,he⟩ := SeriesCode.correct a u v hu
    refine ⟨vu,?_⟩
    refine route_cursors (Sum.inl : SeriesCode.Lane → Lane) Sum.inl_injective
      (fun p => (Sum.inr (.inr p) : Label)) _ _ _ _ _ (fun i => rfl) ?_ ?_ _ he
    · intro i
      change sumTape (SeriesCode.data u) b
          ((if SeriesCode.crossed (SeriesCode.label a) then exchange else id) (.inl i)) =
        SeriesCode.data u ((if SeriesCode.crossed (SeriesCode.label a) then SeriesCode.turn else id) i)
      cases SeriesCode.crossed (SeriesCode.label a) <;> rfl
    · rintro (i|n) hn
      · exact (hn i rfl).elim
      · simp only [Function.comp_apply,after]
        split <;> rfl

end PrepCode
end CoconutDecember.PEJ11PositionMachineTime.J5Adapter.Native

namespace CoconutDecember.PEJ11PositionMachineTime.J5Adapter.Native

open PEJ11PositionMachine.Series
open PEJ3ScoreTape (Cell Cursor)
open PEJ3FixedTape PEJ3PhysicalHorner
open PEJ3FixedStack
open PEJ5WindowMachineTime.EntryMachine (Ports Labels Symbol Config Stmt)
open PEJ5WindowMachineTime.MachineCost (Runs)
open Function (update)
open CursorCode (Instr)
variable {A I J K T L S : Type}

namespace Machine
variable {C : Type} [DecidableEq I]

/-- One physical transition emits one fixed TM2 statement. A bit in the
finite control records which bank currently holds the live registers. -/
structure Program (C I K : Type) [DecidableEq I] where
  tick : C → Option C
  valid : C → Prop
  label : C → K
  exit : K
  data : C → I → Cursor
  code : K → Instr (Side I) K
  cross : K → Bool
  swap : I → I
  twice : Function.Involutive swap
  live : ∀ s t, tick s = some t → label s ≠ exit
  correct : ∀ s t, valid s → tick s = some t →
    valid t ∧ eval (code (label s)) (halves (data s)) =
      (label t,halves (data t ∘ (if cross (label s) then swap else id)))

variable (P : Program C I K)

def wires (parity : Bool) : I → I := if parity then P.swap else id

def outBit (parity : Bool) (k : K) := Bool.xor parity (P.cross k)

def script (pc : Bool → K → T) (b : Bool) (k : K) : Instr (Side I) T :=
  route (sides (wires P b)) (pc (outBit P b k)) (P.code k)

theorem twice (b : Bool) : Function.Involutive (wires P b) := by
  cases b
  · exact fun _ => rfl
  · exact P.twice

theorem next_get (b : Bool) (k : K) (i : I) :
    wires P (outBit P b k) (wires P b i) = (if P.cross k then P.swap else id) i := by
  unfold wires outBit
  cases b <;> cases P.cross k <;> first | rfl | exact P.twice i

def state (b : Bool) (s : C) := P.data s ∘ wires P b

theorem execute (pc : Bool → K → T) (b : Bool) (s t : C) (v : P.valid s) (h : P.tick s = some t) :
    P.valid t ∧ eval (script P pc b (P.label s)) (halves (state P b s)) =
      (pc (outBit P b (P.label s)) (P.label t),halves (state P (outBit P b (P.label s)) t)) := by
  obtain ⟨vt,he⟩ := P.correct s t v h
  refine ⟨vt,route_cursors (wires P b) (twice P b).injective _ _ _ _ _ _ ?_ ?_ ?_ _ he⟩
  · intro i; exact congrArg (P.data s) (twice P b i)
  · intro i; exact congrArg (P.data t) (next_get P b _ i)
  · intro j hj; exact (hj (wires P b j) (twice P b j)).elim

variable [DecidableEq A]

noncomputable def config (p : Side I ↪ Ports A) (pc : Bool → K → Labels L)
    (host : S) (tail : Ports A → List Symbol) (b : Bool) (s : C) : Config A L S :=
  ⟨some (pc b (P.label s)),(none,host),CursorCode.memory
    (image p (fun _ => []) (halves (state P b s))) tail⟩

theorem runs (p : Side I ↪ Ports A) (pc : Bool → K → Labels L)
    (table : Labels L → Stmt A L S)
    (installed : ∀ b k, k ≠ P.exit → table (pc b k) = CursorCode.compile p (script P pc b k))
    (host : S) (tail : Ports A → List Symbol) (safe : ∀ u, CursorCode.Fence (tail (p u)))
    (b : Bool) (s t : C) (n : ℕ) (vs : P.valid s) (h : Runs P.tick s t n) :
    ∃ b', Runs (Turing.TM2.step table) (config P p pc host tail b s) (config P p pc host tail b' t) n := by
  induction n generalizing s b with
  | zero =>
    change some s = some t at h; cases h; exact ⟨b,rfl⟩
  | succ n ih =>
    unfold Runs at h
    rw [Function.iterate_succ_apply,Option.bind_some] at h
    cases he : P.tick s with
    | none =>
      have dead := Function.iterate_fixed
        (f := fun x : Option C => x.bind P.tick) (show none.bind P.tick = none from rfl) n
      rw [he,dead] at h; contradiction
    | some u =>
      rw [he] at h
      obtain ⟨vu,hg⟩ := execute P pc b s u vs he
      obtain ⟨b',hr⟩ := ih (outBit P b (P.label s)) u vu h
      have one := step_of_eval p (fun _ => []) table _ _ _ (installed b (P.label s) (P.live s u he))
        _ _ hg tail safe host
      exact ⟨b',Micro.prepend one hr⟩

end Machine
end CoconutDecember.PEJ11PositionMachineTime.J5Adapter.Native

namespace CoconutDecember.PEJ11PositionMachineTime.Twice

open PEJ3ScoreTape (Cell Cursor encodeWord)
open PEJ3PhysicalHorner
open PEJ3FixedTape.Threshold (unsigned buffer)
open PEJ3PhysicalDivider.Prepare (ready)
open PEJ3BitSubtract (value)
open PEJ3BitMultiply (mul)
open PEJ3WeightEncode (encode)
open PEJ11PhysicalReduction
open PEJ11PositionMachine.Series
open PEJ5WindowMachineTime.MachineCost (Runs)


inductive Control where
  | enter (last : Bool) (phase : Output.Magnitude.Phase)
  | reduce (last : Bool) (phase : Clocked.Controller)
  | multiply (phase : Product.Phase)
  | emit (phase : Output.Phase)

instance : Finite Output.Magnitude.Phase :=
  Finite.of_surjective (fun i : Fin 3 => match i with
    | 0 => Output.Magnitude.Phase.origin | 1 => .sign | _ => .halt)
    (by intro p; cases p; exact ⟨0,rfl⟩; exact ⟨1,rfl⟩; exact ⟨2,rfl⟩)

theorem control_finite : Finite Control :=
  Finite.of_injective (fun p => match p with
    | .enter last p => (Sum.inl (last,p) : (Bool × Output.Magnitude.Phase) ⊕
        (Bool × Clocked.Controller) ⊕ Product.Phase ⊕ Output.Phase)
    | .reduce last p => .inr (.inl (last,p))
    | .multiply p => .inr (.inr (.inl p))
    | .emit p => .inr (.inr (.inr p)))
    (by intro x y h; cases x <;> cases y <;> simp_all)

structure Station where
  gcd : Workspace
  numWork : Workspace
  denWork : Workspace
  num : Cursor
  den : Cursor

/-- Two statically disjoint division stations. The first output numerator
is the multiplier's right operand. The first output denominator stays
on the same tape throughout the multiplication and second division. -/
structure Tapes (k : ℕ) where
  row : Cursor
  rawNum : Cursor
  rawDen : Cursor
  first : Station
  scaled : Cursor
  banks : Product.Banks
  last : Station
  output : Cursor
  side : Fin k → Cursor

structure State (k : ℕ) where
  pc : Control
  t : Tapes k

variable {k : ℕ}

def readMagnitude (t : Tapes k) (last : Bool) (p : Output.Magnitude.Phase) : Output.Magnitude.Config :=
  if last then ⟨p,t.scaled,t.first.den⟩ else ⟨p,t.rawNum,t.rawDen⟩

def inMagnitude (t : Tapes k) (last : Bool) (s : Output.Magnitude.Config) : State k :=
  ⟨.enter last s.phase,if last then {t with scaled := s.num,first := {t.first with den := s.den}}
    else {t with rawNum := s.num,rawDen := s.den}⟩

def Station.read (s : Station) (a b : Cursor) : Clocked.Store :=
  ⟨a,b,s.gcd,s.numWork,s.denWork,s.num,s.den⟩

def station (s : Clocked.Store) : Station :=
  ⟨s.gcdBank,s.numeratorBank,s.denominatorBank,s.numeratorOut,s.denominatorOut⟩

def readFixed (t : Tapes k) (last : Bool) (p : Clocked.Controller) : Clocked.FixedState :=
  ⟨p,if last then t.last.read t.scaled t.first.den else t.first.read t.rawNum t.rawDen⟩

def inFixed (t : Tapes k) (last : Bool) (s : Clocked.FixedState) : State k :=
  let w := s.tapes
  ⟨.reduce last s.ctrl,if last then
      {t with scaled := w.a,first := {t.first with den := w.b},last := station w}
    else {t with rawNum := w.a,rawDen := w.b,first := station w}⟩

def readProduct (t : Tapes k) (p : Product.Phase) : Product.Config :=
  ⟨p,t.row,t.first.num,t.scaled,t.banks⟩

def inProduct (t : Tapes k) (s : Product.Config) : State k :=
  ⟨.multiply s.phase,{t with row := s.acc,first := {t.first with num := s.score}, scaled := s.target,banks := s.banks}⟩

def readOutput (t : Tapes k) (p : Output.Phase) : Output.State k :=
  ⟨p,t.last.num,t.last.den,t.output,t.side⟩

def inOutput (t : Tapes k) (s : Output.State k) : State k :=
  ⟨.emit s.phase,{t with last := {t.last with num := s.numerator,den := s.denominator}, output := s.output,side := s.side}⟩

def release (t : Tapes k) : Option (State k) := do
  let n ← PEJ3ScratchStage.advanceOrigin t.last.num
  let d ← PEJ3ScratchStage.advanceOrigin t.last.den
  return inOutput t ⟨.sign false,n,d,t.output,t.side⟩

/-- This table has no transition parameter for the series order,
arithmetic data, target precision or a loop bound. Each change of
controller costs one transition. -/
def step (s : State k) : Option (State k) :=
  let t := s.t
  match s.pc with
  | .enter last .halt => some ⟨.reduce last (.clone true .copy),t⟩
  | .enter last p => (Output.Magnitude.step (readMagnitude t last p)).map (inMagnitude t last)
  | .reduce last p =>
    let f := readFixed t last p
    if Clocked.terminal f then
      if last then release t else some ⟨.multiply (.loadAcc .origin),t⟩
    else (Clocked.fixedTick last f).map (inFixed t last)
  | .multiply .halt => some ⟨.enter true .origin,t⟩
  | .multiply p => some (inProduct t (Product.tick (readProduct t p)))
  | .emit p => (Output.step (readOutput t p)).map (inOutput t)

theorem magnitude_runs (t : Tapes k) (last : Bool) {s e : Output.Magnitude.Config} {n : ℕ}
    (h : Runs Output.Magnitude.step s e n) :
    Runs step (inMagnitude t last s) (inMagnitude t last e) n := by
  apply Clocked.lift (inMagnitude t last) _ h
  rintro ⟨p,x,y⟩ b hb
  cases p with
  | halt => contradiction
  | _ => cases last <;> exact congrArg (Option.map (inMagnitude t _)) hb

private theorem not_finished {last : Bool} {s e : Clocked.FixedState}
    (h : Clocked.fixedTick last s = some e) : Clocked.terminal s = false := by
  rcases s with ⟨p,t⟩
  cases p with
  | clone | gcd => rfl
  | quotient n f p =>
    cases n with
    | true => rfl
    | false =>
      cases p with
      | division | collect | origin => rfl
      | trim l => cases l <;> first | rfl | contradiction

theorem reduction_runs (t : Tapes k) (last : Bool) {s e : Clocked.FixedState} {n : ℕ}
    (h : Runs (Clocked.fixedTick last) s e n) :
    Runs step (inFixed t last s) (inFixed t last e) n := by
  apply Clocked.lift (inFixed t last) _ h
  intro a b hb
  have hread : readFixed (inFixed t last a).t last a.ctrl = a := by cases last <;> rfl
  have hwrite : inFixed (inFixed t last a).t last b = inFixed t last b := by cases last <;> rfl
  change (if Clocked.terminal (readFixed (inFixed t last a).t last a.ctrl) then _
    else (Clocked.fixedTick last (readFixed (inFixed t last a).t last a.ctrl)).map
      (inFixed (inFixed t last a).t last)) = _
  rw [hread,not_finished hb,if_neg (by decide),hb,Option.map_some,hwrite]

theorem emit_runs (t : Tapes k) {s e : Output.State k} {n : ℕ}
    (h : Runs Output.step s e n) :
    Runs step (inOutput t s) (inOutput t e) n := by
  apply Clocked.lift (inOutput t) _ h
  intro a b hb
  exact congrArg (Option.map (inOutput t)) hb

theorem product_runs (t : Tapes k) (xs ys : List Bool) (xp xr yp yr zp zr : List Cell)
    (h₁ : t.row = unsigned xs xp xr) (h₂ : t.first.num = unsigned ys yp yr)
    (h₃ : t.scaled = buffer zp zr) (hc : PEJ11PositionMachine.Series.PhysicalGate.Clean t.banks) :
    let bits := mul xs ys
    ∃ m banks, m ≤ Product.ticksBound xs.length ys.length + 1 ∧
      Runs step ⟨.multiply (.loadAcc .origin),t⟩
        ⟨.enter true .origin,{t with banks := banks, scaled := unsigned bits zp (zr.drop (bits.length+2))}⟩ m ∧
      PEJ11PositionMachine.Series.PhysicalGate.Clean banks := by
  dsimp only
  obtain ⟨n,hn,he,hx,hy,hz,hb⟩ :=
    Product.product_framed_using (false,xs) (false,ys) xp xr yp yr zp zr t.banks hc
  let a := Product.atOrigins (unsigned xs xp xr) (unsigned ys yp yr) (buffer zp zr) t.banks
  let e := Product.run n a
  change e.phase = .halt at he
  change e.acc = unsigned xs xp xr at hx
  change e.score = unsigned ys yp yr at hy
  change e.target = unsigned (mul xs ys) zp (zr.drop ((mul xs ys).length+2)) at hz
  obtain ⟨m,hm,hr⟩ := Micro.liftUntil Product.tick step (inProduct t) Product.Config.halted
    (by intro q h; cases e : q.phase <;> simp_all [Product.Config.halted,Product.tick])
    (by intro q h; cases q with | mk p x y z b =>
      cases p <;> first | rfl | contradiction) n a
  have hae : inProduct t a = ⟨.multiply (.loadAcc .origin),t⟩ := by
    simp only [a,Product.atOrigins,inProduct,← h₁,← h₂,← h₃]
  change Runs step _ (inProduct t e) m at hr
  rw [hae] at hr
  have hs : step (inProduct t e) = some (State.mk (.enter true .origin)
      {t with banks := e.banks, scaled := unsigned (mul xs ys) zp (zr.drop ((mul xs ys).length+2))}) := by
    simp only [inProduct,he,step,hx,hy,hz,← h₁,← h₂]
  exact ⟨m+1,e.banks,Nat.add_le_add_right (hm.trans hn) _,Clocked.join hr (Micro.one hs),hb⟩

end CoconutDecember.PEJ11PositionMachineTime.Twice

namespace CoconutDecember.PEJ11PositionMachineTime.Twice

open PEJ3ScoreTape (Cell Cursor encodeWord)
open PEJ3PhysicalHorner
open PEJ3FixedTape.Threshold (unsigned buffer)
open PEJ3PhysicalDivider.Prepare (ready)
open PEJ3BitSubtract (value)
open PEJ3BitMultiply (mul)
open PEJ3WeightEncode (encode encode_value)
open PEJ11PhysicalReduction
open PEJ11PositionMachine.Series
open PEJ3CacheRoundCodes (encodeRational)
open PEJ5FramedRowAndCache (fractionOf)
open PEJ5WindowMachineTime.MachineCost (Runs)
variable {k : ℕ}

structure Layout where
  gf : Frames
  nf : Frames
  df : Frames
  np : List Cell
  nt : List Cell
  dp : List Cell
  dt : List Cell
  deriving Inhabited

def Layout.load (l : Layout) : Station :=
  ⟨framed [] [] l.gf,framed [] [] l.nf,framed [] [] l.df,stack l.np l.nt,stack l.dp l.dt⟩

def normClock (n : ℕ) := 40*n^3+160*n^2+206*n+108

private theorem project {last : Bool} {s e : Clocked.WithTapes k} {n : ℕ}
    (h : Runs (Clocked.step last) s e n) : Runs (Clocked.fixedTick last) s.fixed e.fixed n := by
  apply Clocked.lift Clocked.WithTapes.fixed _ h
  intro x y hxy
  obtain ⟨z,hz,rfl⟩ := Option.map_eq_some_iff.mp hxy
  exact hz

/-- Both calls to the divider start at an origin, perform two physical
moves into the magnitude, and route to their own disjoint work tapes. -/
theorem reduction_framed (t : Tapes k) (last : Bool) (l : Layout)
    (hl : (if last then t.last else t.first) = l.load)
    (a b : List Bool) (hb : 0 < value b) (ap ar bp br : List Cell) :
    let x := unsigned a ap ar
    let y := unsigned b bp br
    let r := encodedRat last (value a) (value b)
    ∃ f final nTail dTail ticks,
      Runs step (inMagnitude t last ⟨.origin,x,y⟩)
        (inFixed t last ⟨.quotient false f (.trim .halt),final⟩) ticks ∧
      final.numeratorOut = ⟨l.np.tail,.origin :: encodeWord (decide (r.num < 0),encode r.num.natAbs) ++ nTail⟩ ∧
      final.denominatorOut = unsigned (encode r.den) l.dp.tail dTail ∧
      ticks ≤ 3 + normClock (max a.length b.length) := by
  dsimp only
  let src := Clocked.initial a b (.origin::ap) ar (.origin::bp) br l.np l.nt l.dp l.dt l.gf l.nf l.df
  obtain ⟨f,e,nt,dt,n,hr,_,hn,hd,ht⟩ := Clocked.normalize_fixed last a b hb
    (.origin::ap) ar (.origin::bp) br l.np l.nt l.dp l.dt l.gf l.nf l.df t.side
  have hm := magnitude_runs t last (Output.Magnitude.runs a b ap ar bp br)
  have hstep : step (inMagnitude t last ⟨.halt,ready (.origin::ap) a ar,ready (.origin::bp) b br⟩) =
      some (inFixed t last src) := by
    cases last <;> simp only [Bool.false_eq_true,↓reduceIte] at hl <;>
      simp only [step,inMagnitude,inFixed,src,Clocked.initial,station,hl,Layout.load,
        Bool.false_eq_true,↓reduceIte]
  exact ⟨f,e,nt,dt,2+(1+n),Clocked.join hm (Clocked.precede hstep
    (reduction_runs t last (project hr))),hn,hd,by unfold normClock; omega⟩

theorem release_framed (t : Tapes k) (f : Bool) (r : ℚ) (np nr dp dr : List Cell)
    (hn : t.last.num = ⟨np,.origin :: encodeWord (decide (r.num < 0),encode r.num.natAbs) ++ nr⟩)
    (hd : t.last.den = unsigned (encode r.den) dp dr) :
    let cells := encodeRational (fractionOf r)
    ∃ dst, Runs step ⟨.reduce true (.quotient false f (.trim .halt)),t⟩ ⟨.emit .halt,dst⟩
        (1 + 2*(r.num.natAbs.size + r.den.size + 4)) ∧
      dst.output = ⟨t.output.left,cells ++ t.output.right.drop cells.length⟩ ∧
      dst.row = t.row ∧ dst.banks = t.banks ∧ dst.side = t.side := by
  let w := fractionOf r
  let a := Output.framed w.numerator.1 w.numerator.2 (.origin::np) nr
  let b := Output.framed false w.denominator (.origin::dp) dr
  have hs : step ⟨.reduce true (.quotient false f (.trim .halt)),t⟩ =
      some (inOutput t ⟨.sign false,a,b,t.output,t.side⟩) := by
    change release t = _
    unfold release
    rw [hn,hd]
    rfl
  have h := emit_runs t (Output.fractionOf_runs r (.origin::np) nr (.origin::dp) dr
    t.output.left t.output.right t.side)
  exact ⟨_,Clocked.precede hs h,rfl,rfl,rfl,rfl⟩

theorem positive_num (n d : ℕ) : 0 ≤ (encodedRat false n d).num := by
  rw [Rat.num_nonneg]
  simp only [encodedRat,Bool.false_eq_true,↓reduceIte,Rat.mkRat_eq_div]
  positivity

theorem scaled_value (i n d : ℕ) :
    let x := encodedRat false n d
    encodedRat true (i * x.num.natAbs) x.den = -(↑i * ((n : ℚ) / d)) := by
  let x := encodedRat false n d
  have hx : ((x.num.natAbs : ℕ) : ℚ) / x.den = x := by
    rw [← Int.cast_natCast, Int.natCast_natAbs,abs_of_nonneg (positive_num n d), Rat.num_div_den]
  have hx' : x = (n : ℚ) / d := by
    simp [x,encodedRat,Rat.mkRat_eq_div]
  change mkRat (-(↑(i*x.num.natAbs) : ℤ)) x.den = _
  rw [Rat.mkRat_eq_div, ← hx']
  rw [Int.cast_neg, Int.cast_natCast, Nat.cast_mul,neg_div,mul_div_assoc,hx]


end CoconutDecember.PEJ11PositionMachineTime.Twice

namespace CoconutDecember.PEJ11PositionMachineTime.Twice

open PEJ3ScoreTape (Cell Cursor encodeWord)
open PEJ3PhysicalHorner
open PEJ3FixedTape.Threshold (unsigned buffer)
open PEJ3PhysicalDivider.Prepare (ready)
open PEJ3BitSubtract (value)
open PEJ3BitMultiply (mul)
open PEJ3WeightEncode (encode encode_value)
open PEJ11PhysicalReduction
open PEJ11PositionMachine.Series
open PEJ3CacheRoundCodes (encodeRational)
open PEJ5FramedRowAndCache (fractionOf)
open PEJ5WindowMachineTime.MachineCost (Runs)
variable {k : ℕ}


def signedOffset (i n d : ℕ) : ℚ := -(↑i * ((n : ℚ)/d))

def cost (idx a b : List Bool) :=
  let i := value idx
  let n := value a
  let d := value b
  let x := encodedRat false n d
  let p := mul idx (encode x.num.natAbs)
  let r := signedOffset i n d
  3 + normClock (max a.length b.length) + 1 +
    (Product.ticksBound idx.length (encode x.num.natAbs).length + 1) +
    (3 + normClock (max p.length (encode x.den).length)) +
    (1 + 2*(r.num.natAbs.size + r.den.size + 4))

/-- The first normalization produces a canonical nonnegative numerator
for the following product. Its denominator is consumed in place by
the second reduction. Neither quotient is supplied to this machine. -/
theorem runs (idx a b : List Bool) (hb : 0 < value b) (ip ir ap ar bp br pp pr : List Cell)
    (first last : Layout) (banks : Product.Banks) (hc : PhysicalGate.Clean banks)
    (out : Cursor) (side : Fin k → Cursor) :
    let start : Tapes k := ⟨unsigned idx ip ir,unsigned a ap ar,unsigned b bp br,first.load,
      buffer pp pr,banks,last.load,out,side⟩
    let r := signedOffset (value idx) (value a) (value b)
    let cells := encodeRational (fractionOf r)
    ∃ dst ticks, Runs step ⟨.enter false .origin,start⟩ ⟨.emit .halt,dst⟩ ticks ∧
      ticks ≤ cost idx a b ∧ dst.output = ⟨out.left,cells ++ out.right.drop cells.length⟩ ∧
      dst.row = start.row ∧ PhysicalGate.Clean dst.banks ∧ dst.side = side := by
  dsimp only
  let start : Tapes k := ⟨unsigned idx ip ir,unsigned a ap ar,unsigned b bp br,first.load,
    buffer pp pr,banks,last.load,out,side⟩
  let x := encodedRat false (value a) (value b)
  let y := mul idx (encode x.num.natAbs)
  let r := signedOffset (value idx) (value a) (value b)
  obtain ⟨f,s,nt,dt,n,hn,hnum,hden,hcn⟩ :=
    reduction_framed start false first rfl a b hb ap ar bp br
  let t := (inFixed start false ⟨.quotient false f (.trim .halt),s⟩).t
  change Runs step ⟨.enter false .origin,start⟩ ⟨.reduce false (.quotient false f (.trim .halt)),t⟩ n at hn
  have hn' : t.first.num = unsigned (encode x.num.natAbs) first.np.tail nt := by
    rw [decide_eq_false (not_lt.mpr (positive_num (value a) (value b)))] at hnum
    exact hnum
  have hsw : step ⟨.reduce false (.quotient false f (.trim .halt)),t⟩ =
      some ⟨.multiply (.loadAcc .origin),t⟩ := rfl
  obtain ⟨m,bank',hcm,hm,hclean⟩ := product_runs t idx (encode x.num.natAbs)
    ip ir first.np.tail nt pp pr rfl hn' rfl hc
  let u := {t with banks := bank', scaled := unsigned y pp (pr.drop (y.length+2))}
  change Runs step _ ⟨.enter true .origin,u⟩ m at hm
  have hdy : 0 < value (encode x.den) := by rw [encode_value]; exact x.den_pos
  obtain ⟨g,d,nt',dt',j,hj,hnum',hden',hcj⟩ := reduction_framed u true last rfl y (encode x.den) hdy
    pp (pr.drop (y.length+2)) first.dp.tail dt
  let v := (inFixed u true ⟨.quotient false g (.trim .halt),d⟩).t
  have hds : u.first.den = unsigned (encode x.den) first.dp.tail dt := hden
  rw [← hds] at hj
  change Runs step ⟨.enter true .origin,u⟩ ⟨.reduce true (.quotient false g (.trim .halt)),v⟩ j at hj
  have hv : encodedRat true (value y) (value (encode x.den)) = r := by
    rw [encode_value]
    unfold y
    rw [PEJ3BitMultiply.mul_value,encode_value]
    exact scaled_value (value idx) (value a) (value b)
  rw [hv] at hnum' hden'
  obtain ⟨dst,he,ho,hr,hbanks,hs⟩ :=
    release_framed v g r last.np.tail nt' last.dp.tail dt' hnum' hden'
  have ht := Clocked.join (Clocked.join (Clocked.join
    (Clocked.join hn (Micro.one hsw)) hm) hj) he
  refine ⟨dst,_,ht,?_,ho,hr,?_,hs⟩
  · exact Nat.add_le_add_right (Nat.add_le_add
      (Nat.add_le_add (Nat.add_le_add_right hcn 1) hcm) hcj) _
  · rw [hbanks]
    exact hclean


end CoconutDecember.PEJ11PositionMachineTime.Twice

namespace CoconutDecember.PEJ11PositionMachineTime.Twice

open PEJ3ScoreTape (Cell Cursor encodeWord)
open PEJ3PhysicalHorner
open PEJ3FixedTape.Threshold (unsigned buffer)
open PEJ3PhysicalDivider.Prepare (ready)
open PEJ3BitSubtract (value)
open PEJ3BitMultiply (mul)
open PEJ3WeightEncode (encode encode_value)
open PEJ11PhysicalReduction
open PEJ11PositionMachine.Series
open PEJ3CacheRoundCodes (encodeRational)
open PEJ5FramedRowAndCache (fractionOf)
open PEJ5WindowMachineTime.MachineCost (Runs)
variable {k : ℕ}


open PEJ11PositionBudget
open PEJ11ProductSum (productSum productSum_width stepBits)

private theorem reduced_width (n d : ℕ) (hd : 0 < d) :
    let x := encodedRat false n d
    x.num.natAbs.size ≤ n.size ∧ x.den.size ≤ d.size := by
  simp only [encodedRat,Bool.false_eq_true,↓reduceIte,Rat.num_mkRat,Rat.den_mkRat,
    hd.ne',Int.natAbs_natCast]
  exact ⟨Nat.size_le_size (Nat.div_le_self _ _),Nat.size_le_size (Nat.div_le_self _ _)⟩

private theorem offset_width (i n d : ℕ) (hd : 0 < d) :
    let x := signedOffset i n d
    x.num.natAbs.size ≤ i.size + n.size ∧ x.den.size ≤ d.size := by
  have hx : signedOffset i n d = -(encodedRat false (i*n) d) := by
    simp [signedOffset,encodedRat,Rat.mkRat_eq_div,mul_div_assoc]
  obtain ⟨hnum,hden⟩ := reduced_width (i*n) d hd
  simp [hx]
  exact ⟨hnum.trans (size_mul_le _ _),hden⟩

private theorem norm_mono {x y : ℕ} (h : x ≤ y) : normClock x ≤ normClock y := by
  unfold normClock; gcongr

/-- The cost of both calls to the Euclidean controller includes the
untrimmed multiplication output, which may be padded by high zeroes. -/
theorem cost_cubic (i n d W : ℕ) (hd : 0 < d)
    (hi : i.size ≤ W) (hn : n.size ≤ W) (hden : d.size ≤ W) :
    cost (encode i) (encode n) (encode d) ≤ 10000 * (W+1)^3 := by
  have size (a : ℕ) : (encode a).length = a.size := Nat.size_eq_bits_len a
  let x := encodedRat false n d
  let p := mul (encode i) (encode x.num.natAbs)
  let r := signedOffset i n d
  have hx : x.num.natAbs.size ≤ W := (reduced_width n d hd).1.trans hn
  have hy : x.den.size ≤ W := (reduced_width n d hd).2.trans hden
  have hmul : p.length ≤ 3*W := by
    have hp := PEJ3BitMultiply.mul_length_le (encode i) (encode x.num.natAbs)
    simp only [size] at hp
    unfold p
    omega
  have h1 := norm_mono (max_le hn hden)
  have h2 := norm_mono (max_le hmul (show x.den.size ≤ 3*W by omega))
  have h3 := PhysicalAdvance.productClock_mono hi hx
  have h4 : r.num.natAbs.size ≤ 2*W := (offset_width i n d hd).1.trans (by omega)
  have h5 : r.den.size ≤ W := (offset_width i n d hd).2.trans hden
  simp only [cost,encode_value,size]
  calc _ ≤ 3 + normClock W + 1 + (Product.ticksBound W W + 1) +
        (3 + normClock (3*W)) + (1+2*(2*W+W+4)) := by
          exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_right
            (Nat.add_le_add_left h1 _) _) (Nat.add_le_add_right h3 _))
            (Nat.add_le_add_left h2 _)) (Nat.add_le_add_left
              (Nat.mul_le_mul_left 2 (Nat.add_le_add_right (Nat.add_le_add h4 h5) _)) _)
       _ ≤ _ := by
          unfold normClock Product.ticksBound
          nlinarith only [Nat.zero_le W,Nat.zero_le (W^2),Nat.zero_le (W^3)]

private theorem log_cube (m : ℕ) : (m+1)^3 ≤ 8*(2^m)^2 := by
  induction m with
  | zero => decide
  | succ m ih =>
    rw [Nat.pow_succ 2 m]
    cases m with
    | zero => decide
    | succ j =>
      nlinarith only [ih,Nat.zero_le j,Nat.zero_le (j^2),Nat.zero_le (j^3)]

def scale (v : ℕ) := 2*v+9

/-- Retain the logarithmic per-term growth from the product-denominator
representation through the cubic division cost. A coarse quadratic
integer width followed by cubing would lose one exponent here. -/
theorem width_cube (v M : ℕ) :
    (stepBits v M*M + 1 + 1)^3 ≤ scale v ^ 3 * 72 * (M+1)^5 := by
  let z := (M+3).log2
  have hv := Nat.log2_le_self (v+1)
  have h : stepBits v M + 2 ≤ scale v * (z+1) := by
    change ((v+1).log2 + 1)*2 + (z+1) + 1 + 2 ≤ (2*v+9)*(z+1)
    nlinarith only [hv,Nat.zero_le z,Nat.zero_le (v*z)]
  have ha : stepBits v M*M + 1 + 1 ≤ scale v * (z+1) * (M+1) := by
    apply le_trans _ (Nat.mul_le_mul_right (M+1) h)
    nlinarith only [Nat.zero_le (stepBits v M),Nat.zero_le M]
  have hz : 2^z ≤ 3*(M+1) :=
    (Nat.log2_self_le (n := M+3) (by omega)).trans (by omega)
  have hlog := (log_cube z).trans (Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left hz 2))
  calc _ ≤ (scale v * (z+1) * (M+1))^3 := Nat.pow_le_pow_left ha 3
       _ = scale v^3 * (z+1)^3 * (M+1)^3 := by ring
       _ ≤ scale v^3 * (8*(3*(M+1))^2) * (M+1)^3 := by gcongr
       _ = _ := by ring

def coefficient (B C : ℚ) :=
  10000 * (scale (PELogSeries.argument B).den ^ 3 * 72) * (linearCoefficient B C + 1)^5

theorem row_cost (B C : ℚ) (hB : 1 < B) (hC : 0 < C) (i q : ℕ) :
    let z := PELogSeries.argument B
    let R := PELogSeries.terms B hB (J5.peLogBits q (i+1) C)
    let p := productSum z.num.toNat z.den R
    cost (encode i) (encode p.1) (encode p.2) ≤ coefficient B C * inputUnits i q^5 := by
  dsimp only
  let z := PELogSeries.argument B
  let R := PELogSeries.terms B hB (J5.peLogBits q (i+1) C)
  let p := productSum z.num.toNat z.den R
  let M := units B C i q
  let W := stepBits z.den M * M + 1
  obtain ⟨_,hR,_,hi,_⟩ := row_linear B C hB hC i q
  obtain ⟨hn,hd⟩ := productSum_width _ _ M R (argument_num_lt_den B hB).le hR
  have hi' : i.size ≤ W :=
    hi.trans ((Nat.le_mul_of_pos_left M (show 0 < stepBits z.den M by unfold stepBits; omega)).trans
      (Nat.le_succ _))
  have hp : 0 < p.2 := (PEJ11ProductSum.productSum_value _ _ _ z.den_pos).1
  have h0 := cost_cubic i p.1 p.2 W hp hi' (Nat.size_le.mpr hn) (Nat.size_le.mpr hd)
  have h1 := h0.trans (Nat.mul_le_mul_left 10000 (width_cube z.den M))
  have h2 : M+1 ≤ (linearCoefficient B C+1) * inputUnits i q := by
    unfold M units
    rw [Nat.add_mul,Nat.one_mul]
    have h3 : 1 ≤ inputUnits i q := by unfold inputUnits; omega
    omega
  apply h1.trans
  calc _ ≤ 10000 * (scale z.den ^ 3 * 72 * ((linearCoefficient B C+1) * inputUnits i q)^5) := by gcongr
       _ = _ := by unfold coefficient z; ring


end CoconutDecember.PEJ11PositionMachineTime.Twice

namespace CoconutDecember.PEJ11PositionMachineTime.Twice

open PEJ3ScoreTape (Cell Cursor encodeWord)
open PEJ3PhysicalHorner
open PEJ3FixedTape.Threshold (unsigned buffer)
open PEJ3PhysicalDivider.Prepare (ready)
open PEJ3BitSubtract (value)
open PEJ3BitMultiply (mul)
open PEJ3WeightEncode (encode encode_value)
open PEJ11PhysicalReduction
open PEJ11PositionMachine.Series
open PEJ3CacheRoundCodes (encodeRational)
open PEJ5FramedRowAndCache (fractionOf)
open PEJ5WindowMachineTime.MachineCost (Runs)
variable {k : ℕ}


open J5 PEJ11PositionBudget
open PEJ5FramedOnlineEvaluator (Position PositionResult)
open PhysicalAdvance (TapeState Words Slot Represents)

structure Pending where
  first : Station
  scaled : Cursor
  last : Station
  out : Cursor

def pending (first last : Layout) (pp pr : List Cell) (out : Cursor) : Pending :=
  ⟨first.load,buffer pp pr,last.load,out⟩

def launch (live : TapeState) (row : Cursor) (side : Fin k → Cursor) (w : Pending) : Tapes k :=
  ⟨row,live.files .num,live.files .den,w.first,w.scaled,live.banks,w.last,w.out,side⟩

/-- The sources are the original saved row and the two registers at the
first successful inclusive test, on its returned multiplication banks. -/
theorem row_runs (B C : ℚ) (hB : 1 < B) (hC : 0 < C) (a k0 len i : ℕ)
    (live : TapeState) (old : Words) (row : Cursor) (hrow : PhysicalGate.At row (encode i))
    (side : Fin k → Cursor) (first last : Layout) (pp pr : List Cell) (out : Cursor) :
    let z := PELogSeries.argument B
    let q := rowPrecision a k0 len (i+1)
    let R := PELogSeries.terms B hB (peLogBits q (i+1) C)
    Represents live (Loop.stored z.num.toNat z.den R old) →
    ∃ ref dst ticks,
      (Position.geometric B C).evaluate a k0 len i = some ref ∧
      Runs step ⟨.enter false .origin,launch live row side (pending first last pp pr out)⟩
        ⟨.emit .halt,dst⟩ ticks ∧
      ticks ≤ coefficient B C * inputUnits i q ^ 5 ∧
      dst.row = row ∧ PhysicalGate.Clean dst.banks ∧ dst.side = side ∧
      let cells := encodeRational (fractionOf ref.offset)
      dst.output = ⟨out.left,cells ++ out.right.drop cells.length⟩ := by
  dsimp only
  intro hw
  let z := PELogSeries.argument B
  let q := rowPrecision a k0 len (i+1)
  let R := PELogSeries.terms B hB (peLogBits q (i+1) C)
  let p := PEJ11ProductSum.productSum z.num.toNat z.den R
  let r := signedOffset i p.1 p.2
  have he : (Position.geometric B C).evaluate a k0 len i = some ⟨r,⟨R+1,R⟩⟩ := by
    simp only [Position.evaluate,PEJ11FirstStop.firstStop_eq_terms B hB,Option.map_some]
    change some (⟨-(↑(i+1-1) * ((p.1 : ℚ) / (p.2 : ℚ))),⟨R+1,R⟩⟩ : PositionResult) = _
    rw [Nat.add_sub_cancel]
    rfl
  obtain ⟨ip,ir,hi⟩ := hrow
  obtain ⟨ap,ar,ha⟩ := hw.1 .num
  obtain ⟨bp,br,hb⟩ := hw.1 .den
  change live.files .num = unsigned (encode p.1) ap ar at ha
  change live.files .den = unsigned (encode p.2) bp br at hb
  have hd : 0 < value (encode p.2) := by
    rw [encode_value]
    exact (PEJ11ProductSum.productSum_value _ _ _ z.den_pos).1
  obtain ⟨dst,ticks,hr,ht,ho,hs,hc,htape⟩ := runs (encode i) (encode p.1) (encode p.2)
    hd ip ir ap ar bp br pp pr first last live.banks hw.2 out side
  simp only [encode_value] at ho
  refine ⟨_,dst,ticks,he,?_,ht.trans (row_cost B C hB hC i q),hi.symm ▸ hs,hc,htape,ho⟩
  unfold launch
  rw [hi,ha,hb]
  exact hr

/-- Only inactive heads are parked. The row, the two raw registers and
the work banks move into the active controller without duplicating tapes. -/
structure Parked where
  extra : RunningGate.Extra Cursor
  files : {j : Slot // j ≠ .num ∧ j ≠ .den} → Cursor
  two : Cursor
  x : Cursor
  copy : Cursor
  coefficient : Cursor
  square : Cursor
  cube : Cursor
  q : Cursor
  magnitude : Cursor
  target : Cursor
  base : Cursor
  marks : Cursor

def park (e : RunningGate.Extra Cursor) (live : TapeState) (s : Prefix.Saved k) : Parked :=
  ⟨e,fun j => live.files j.val,s.two,s.x,s.copy,s.coefficient,s.square,s.cube,
    s.q,s.magnitude,s.target,s.base,s.marks⟩

inductive Pipeline (k : ℕ)
  | before (s : Prefix.State k) (w : Pending)
  | after (s : State k) (r : Parked)

def tick : Pipeline k → Option (Pipeline k)
  | .before (.sum (.done e t) s) w =>
    some (.after ⟨.enter false .origin,launch t s.row s.side w⟩ (park e t s))
  | .before c w => (Prefix.step c).map (.before · w)
  | .after d r => (step d).map (.after · r)

theorem before_runs (w : Pending) {s e : Prefix.State k} {n : ℕ}
    (h : Runs Prefix.step s e n) : Runs tick (.before s w) (.before e w) n := by
  apply Clocked.lift (Pipeline.before · w) _ h
  intro x y hxy
  cases x with
  | prepare => exact congrArg (Option.map (fun c : Prefix.State k => Pipeline.before c w)) hxy
  | sum m s => cases m <;> first | contradiction |
      exact congrArg (Option.map (fun c : Prefix.State k => Pipeline.before c w)) hxy

theorem after_runs (r : Parked) {s e : State k} {n : ℕ}
    (h : Runs step s e n) : Runs tick (.after s r) (.after e r) n :=
  Clocked.lift (Pipeline.after · r)
    (by intro _ _ a; exact congrArg (Option.map (fun c : State k => Pipeline.after c r)) a) h


end CoconutDecember.PEJ11PositionMachineTime.Twice

namespace CoconutDecember.PEJ11PositionMachineTime.Twice

open PEJ3ScoreTape (Cell Cursor encodeWord)
open PEJ3PhysicalHorner
open PEJ3FixedTape.Threshold (unsigned buffer)
open PEJ3PhysicalDivider.Prepare (ready)
open PEJ3BitSubtract (value)
open PEJ3BitMultiply (mul)
open PEJ3WeightEncode (encode encode_value)
open PEJ11PhysicalReduction
open PEJ11PositionMachine.Series
open PEJ3CacheRoundCodes (encodeRational)
open PEJ5FramedRowAndCache (fractionOf)
open PEJ5WindowMachineTime.MachineCost (Runs)
variable {k : ℕ}

open Precision J5 PEJ11PositionBudget
open PEJ5FramedOnlineEvaluator (Position)
open PEJ3FixedTape.ThresholdSearch (frame)

def cleanBank := Product.Banks.ofTapes (fun _ => PEJ3FixedStack.Physical.ofStack [])

theorem cleanBank_spec : PhysicalGate.Clean cleanBank := by
  intro i
  rw [cleanBank,Product.Banks.read_ofTapes]
  exact PEJ3FixedStack.Physical.represents_ofStack [] [] (by simp [PEJ3FixedStack.Physical.BlankTail])

def seed (B : ℚ) : Prefix.SeriesEntry :=
  let z := PELogSeries.argument B
  let w := Loop.stored z.num.toNat z.den 0 Micro.empty
  let c := RunningGate.constants z.den z.num.toNat []
  ⟨unsigned c.twiceVSq [] [],unsigned c.gap [] [],fun i => unsigned (w i) [] []⟩

/-- All installed constants depend only on the fixed model. The two live
arguments are exactly the row at its origin and precision at its sign. -/
def boot (C : ℚ) (row prec : Cursor) (side : Fin k → Cursor) : Preparation.State k :=
  let blank := buffer [] []
  let scratch : Cubic.WorkCursor :=
    ⟨unsigned (encode (2*C.num.toNat)) [] [],blank,blank,blank,blank⟩
  Preparation.start row (unsigned [false,true] [] []) prec scratch blank (frame (encode C.den) [] [])
    ⟨[],[]⟩ ⟨[.origin],[]⟩ ⟨[.origin],[]⟩ cleanBank side

def initial (B C : ℚ) (row prec out : Cursor) (side : Fin k → Cursor) : Pipeline k :=
  .before (.prepare (boot C row prec side) (seed B)) (pending default default [] [] out)

def prepCoefficient (C : ℚ) :=
  let L := (encode (2*C.num.toNat)).length
  let D := (encode C.den).length
  600*(L+20)^2 + 60*(L+D+50)^2 + 3

def totalCoefficient (B C : ℚ) :=
  prepCoefficient C + Micro.rowCoefficient B C + coefficient B C

theorem prep_bound (C : ℚ) (i q : ℕ) :
    let L := (encode (2*C.num.toNat)).length
    let D := (encode C.den).length
    let xs := Cubic.operands C (encode i)
    600*(L+5*((encode i).length+3))^2 + 60*(xs.length+(encode q).length+q+D+1)^2 + 1 + 1 + 1 ≤
      prepCoefficient C * inputUnits i q^5 := by
  let L := (encode (2*C.num.toNat)).length
  let D := (encode C.den).length
  let x := PEJ3BitAdd.add (encode i) [false,true]
  let xs := Cubic.operands C (encode i)
  let N := inputUnits i q
  have size (a : ℕ) : (encode a).length = a.size := Nat.size_eq_bits_len a
  have hq : q.size ≤ q := Nat.size_le.mpr Nat.lt_two_pow_self
  have hx : x.length ≤ i.size + 3 := by
    have h := PEJ3BitAdd.add_length_le (encode i) [false,true]
    simp only [List.length_cons,List.length_nil,size] at h
    unfold x
    omega
  have hprod : xs.length ≤ L+10*x.length := by
    have h1 := PEJ3BitMultiply.mul_length_le x x
    have h2 := PEJ3BitMultiply.mul_length_le (mul x x) x
    have h3 := PEJ3BitMultiply.mul_length_le (encode (2*C.num.toNat)) (mul (mul x x) x)
    change (mul (encode (2*C.num.toNat)) (mul (mul x x) x)).length ≤ L + 10*x.length
    unfold L
    omega
  have hN : 1 ≤ N := by unfold N inputUnits; omega
  have hL : L ≤ L*N := by simpa only [Nat.mul_one] using Nat.mul_le_mul_left L hN
  have hD : D ≤ D*N := by simpa only [Nat.mul_one] using Nat.mul_le_mul_left D hN
  have h1 : L+5*((encode i).length+3) ≤ (L+20)*N := by
    rw [Nat.add_mul,size]
    unfold N inputUnits at *
    omega
  have h2 : xs.length+(encode q).length+q+D+1 ≤ (L+D+50)*N := by
    rw [Nat.add_mul,Nat.add_mul,size]
    unfold N inputUnits at *
    omega
  have hpow : N^2 ≤ N^5 := Nat.pow_le_pow_right hN (by decide)
  have hpos : 1 ≤ N^2 := Nat.one_le_pow _ _ hN
  apply le_trans _ (Nat.mul_le_mul_left _ hpow)
  calc _ ≤ 600*((L+20)*N)^2 + 60*((L+D+50)*N)^2 + 1 + 1 + 1 := by
          exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
            (Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h1 _))
              (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h2 _))) _) _) _
       _ ≤ (600*(L+20)^2+60*(L+D+50)^2)*N^2 + 3*N^2 := by
          rw [mul_pow,mul_pow]
          nlinarith only [hpos]
       _ = _ := by rw [← Nat.add_mul]; rfl

set_option maxHeartbeats 1200000 in
/-- No supplied order, tolerance, partial sum, or quotient. This single
physical transition starts at the installed binary row and precision,
executes the first certified hit, both reductions, and the final copy. -/
theorem pipeline_runs (B C : ℚ) (hB : 1 < B) (hC : 0 < C) (a k0 len i : ℕ)
    (out : Cursor) (side : Fin k → Cursor) :
    let q := rowPrecision a k0 len (i+1)
    let row := unsigned (encode i) [] []
    let prec := Unary.frame (encode q) [] []
    ∃ ref dst saved ticks, (Position.geometric B C).evaluate a k0 len i = some ref ∧
      Runs tick (initial B C row prec out side) (.after ⟨.emit .halt,dst⟩ saved) ticks ∧
      ticks ≤ totalCoefficient B C * inputUnits i q^5 ∧
      dst.row = row ∧ PhysicalGate.Clean dst.banks ∧ dst.side = side ∧
      let cells := encodeRational (fractionOf ref.offset)
      dst.output = ⟨out.left,cells ++ out.right.drop cells.length⟩ := by
  dsimp only
  let q := rowPrecision a k0 len (i+1)
  let row := unsigned (encode i) [] []
  let prec := Unary.frame (encode q) [] []
  let w := pending default default [] [] out
  obtain ⟨t,b,hb,ht,hr⟩ := Preparation.runs C hC (encode i) (encode q)
    [] [] [] [] [] [] [] [] [] [] [] [] [] [] [] [] [] [] [] [] [] [] [] [.origin] []
    cleanBank cleanBank_spec side
  simp only [encode_value] at hr ht
  obtain ⟨n,live,old,e,s,hn,hpre,hw,hrow,hside⟩ :=
    Prefix.throughSeries B C hB hC i q (seed B) Micro.empty _ _ _ t hr rfl [] [] rfl
      ⟨[],[],rfl⟩ ⟨[],[],rfl⟩ ⟨fun _ => ⟨[],[],rfl⟩,hb⟩
  change s.row = row at hrow
  change s.side = side at hside
  have hi : PhysicalGate.At s.row (encode i) := ⟨[],[],hrow⟩
  obtain ⟨ref,dst,m,hpos,hpost,hm,hr',hc,hs,ho⟩ :=
    row_runs B C hB hC a k0 len i live old s.row hi s.side default default [] [] out hw
  have hfull := Clocked.join (before_runs w hpre)
    (Clocked.precede (by rfl) (after_runs (park e live s) hpost))
  refine ⟨ref,dst,park e live s,n+(1+m),hpos,hfull,?_,hr'.trans hrow,hc,hs.trans hside,ho⟩
  have hinit := prep_bound C i q
  change m ≤ coefficient B C * inputUnits i q^5 at hm
  change _ ≤ totalCoefficient B C * inputUnits i q^5
  rw [totalCoefficient,Nat.add_mul,Nat.add_mul]
  omega


end CoconutDecember.PEJ11PositionMachineTime.Twice

namespace CoconutDecember.PEJ11PositionMachineTime.J5Adapter.Native.ClockedCode

open PEJ3ScoreTape (Cell Cursor)
open PEJ11PhysicalReduction
open PEJ11PhysicalReduction.Clocked
open CursorCode (Instr)
open Function (update)
variable {T : Type}

/-- Four operand and output slots, plus three disjoint eight-tape workspaces. -/
abbrev Slot := Fin 4 ⊕ (Fin 3 × Fin 8)

def work (w : Workspace) (i : Fin 8) : Cursor :=
  match i.val with
  | 0 => w.a
  | 1 => w.b
  | 2 => w.copy
  | 3 => w.denominator
  | 4 => w.wide
  | 5 => w.trial
  | 6 => w.remainder
  | _ => w.quotient

def store (s : Store) : Slot → Cursor
  | .inl i => ![s.a,s.b,s.numeratorOut,s.denominatorOut] i
  | .inr (i,j) => work (![s.gcdBank,s.numeratorBank,s.denominatorBank] i) j

def view (s : FixedState) : Slot → Cursor := store s.tapes

/-- The quotient path ends division before the Euclidean reset and rotation.
Only the gcd path changes the physical interpretation of the operand slots. -/
def goodQ : QPhase → Prop
  | .division p => afterDivision p = false
  | _ => True

def goodCtrl : Controller → Prop
  | .quotient _ _ p => goodQ p
  | _ => True

def Good (s : FixedState) := goodCtrl s.ctrl

private theorem delay_before (p : PEJ3PhysicalDivider.Prepare.Phase) (n : ℕ) :
    afterDivision (delay p n) = false := by
  unfold delay
  split <;> rfl

private theorem div_live (s t : RState) (hs : afterDivision s.phase = false)
    (h : divTick s = some t) : afterDivision t.phase = false := by
  unfold divTick at h
  split at h
  · contradiction
  rcases s with ⟨p,w⟩
  cases p with
  | resetInput | resetQuotient | route | done => contradiction
  | reverse =>
    unfold roundTick at h
    dsimp only at h
    split at h <;> first | contradiction | cases Option.some.inj h; rfl
  | prepare p =>
    have hh := delay_before (PEJ3PhysicalDivider.Prepare.tick (setup p w)).1.phase
      (ops (PEJ3PhysicalDivider.Prepare.tick (setup p w)).2 - 1)
    cases p with
    | halt => cases Option.some.inj h; rfl
    | reject => contradiction
    | _ =>
      cases Option.some.inj h
      exact hh
  | pad =>
    cases Option.some.inj h
    exact delay_before _ _
  | divide p =>
    cases p with
    | done => rename_i e; exact (e rfl).elim
    | _ =>
      simp only [roundTick] at h
      obtain ⟨d,_,rfl⟩ := Option.map_eq_some_iff.mp h
      rfl

private theorem q_live (neg : Bool) (s t : QState) (hs : goodQ s.phase)
    (h : quotientTick neg s = some t) : goodQ t.phase := by
  rcases s with ⟨p,w,o⟩
  cases p with
  | division p =>
    simp only [quotientTick] at h
    split at h
    · cases Option.some.inj h; trivial
    · obtain ⟨d,hd,rfl⟩ := Option.map_eq_some_iff.mp h
      exact div_live ⟨p,w⟩ d hs hd
  | collect p =>
    cases p with
    | done => cases Option.some.inj h; trivial
    | _ =>
      change (NextDenominator.tick _).map _ = some t at h
      obtain ⟨d,_,rfl⟩ := Option.map_eq_some_iff.mp h
      trivial
  | origin => cases Option.some.inj h; trivial
  | trim l => cases l <;> first | contradiction | cases Option.some.inj h; trivial

theorem output_phase (num f : Bool) (p : QPhase) (w : Store) :
    (outputView num f p w).phase = p := by cases num <;> rfl

theorem good_step (negative : Bool) (s t : FixedState) (hs : Good s)
    (h : fixedTick negative s = some t) : Good t := by
  rcases s with ⟨p,w⟩
  unfold fixedTick at h
  dsimp only at h
  split at h
  · cases Option.some.inj h; trivial
  · cases Option.some.inj h; trivial
  · obtain ⟨d,_,rfl⟩ := Option.map_eq_some_iff.mp h; trivial
  · cases Option.some.inj h; rfl
  · obtain ⟨d,_,rfl⟩ := Option.map_eq_some_iff.mp h; trivial
  · cases Option.some.inj h; rfl
  · obtain ⟨d,hd,rfl⟩ := Option.map_eq_some_iff.mp h
    refine q_live _ _ _ ?_ hd
    rw [output_phase]
    exact hs

end CoconutDecember.PEJ11PositionMachineTime.J5Adapter.Native.ClockedCode

namespace CoconutDecember.PEJ11PositionMachineTime.J5Adapter.Native

open PEJ11PositionMachine.Series
open PEJ3ScoreTape (Cell Cursor)
open PEJ3FixedTape PEJ3PhysicalHorner
open PEJ3FixedStack
open PEJ5WindowMachineTime.EntryMachine (Ports Labels Symbol Config Stmt)
open PEJ5WindowMachineTime.MachineCost (Runs)
open Function (update)
open CursorCode (Instr)
variable {A I J K T L S : Type}

namespace Row
open Twice (Pipeline Tapes Station Pending Parked)
open PhysicalAdvance (Slot)
open PEJ3CacheRoundCodes (encodeRational RationalWord)
open PEJ5FramedRowAndCache (fractionOf)
open PEJ3WeightEncode (encode)
open PEJ11PositionBudget (inputUnits)
open PEJ5FramedOnlineEvaluator (Position)
open PEJ5WindowMachineTime.RowPrecisionMachine (readyBank)
variable {k : ℕ}

abbrev Workspace := Bool × Fin 3 × Fin 8
abbrev Spare := Fin 6 ⊕ Workspace
abbrev Lane := PrepCode.Lane ⊕ Spare
abbrev Final := (Fin 9 ⊕ Workspace) ⊕ Multiply.Slot
abbrev Label := PrepCode.Label ⊕ Twice.Control

theorem label_finite : Finite Label := by
  have : Finite Twice.Control := Twice.control_finite
  infer_instance

theorem lane_finite : Finite Lane := by
  have : Finite Micro.Hardware.Label := Micro.Hardware.finite_control
  have : Finite Slot := Finite.of_injective (fun i => (Sum.inr (.inl (false,.inr
    (Micro.endPC _,⟨.add,.odd,.num,i⟩,.inl 0))) : Micro.Hardware.Label)) (by simp [Function.Injective])
  infer_instance

abbrev ri : Lane := .inl (.inr 0)
abbrev qi : Lane := .inl (.inr 7)
abbrev dst : Lane := .inr (.inl 5)

def link : Final → Lane
  | .inl (.inl 0) => ri
  | .inl (.inl 1) => .inl (.inl (.inl (.inl .num)))
  | .inl (.inl 2) => .inl (.inl (.inl (.inl .den)))
  | .inl (.inl 3) => .inr (.inl 0)
  | .inl (.inl 4) => .inr (.inl 1)
  | .inl (.inl 5) => .inr (.inl 2)
  | .inl (.inl 6) => .inr (.inl 3)
  | .inl (.inl 7) => .inr (.inl 4)
  | .inl (.inl _) => dst
  | .inl (.inr w) => .inr (.inr w)
  | .inr j => .inl (.inl (.inl (.inr j)))

theorem link_inj : Function.Injective link := by
  rintro ((i|w)|a) ((j|v)|b) h
  · fin_cases i <;> fin_cases j <;> first | rfl | contradiction
  · fin_cases i <;> simp [link,ri,dst] at h
  · fin_cases i <;> simp [link,ri,dst] at h
  · fin_cases j <;> simp [link,ri,dst] at h
  · simpa [link] using h
  · contradiction
  · fin_cases j <;> simp [link,ri,dst] at h
  · contradiction
  · simpa [link] using h

def swap : Lane → Lane
  | .inl i => .inl (PrepCode.exchange i)
  | .inr j => .inr j

theorem swap_twice : Function.Involutive swap := by
  rintro (i|j)
  · simp [swap,PrepCode.exchange_twice i]
  · rfl

def spare (w : Pending) : Spare → Cursor
  | .inl 0 => w.first.num
  | .inl 1 => w.first.den
  | .inl 2 => w.scaled
  | .inl 3 => w.last.num
  | .inl 4 => w.last.den
  | .inl _ => w.out
  | .inr (b,i,j) =>
    let s := if b then w.last else w.first
    ClockedCode.work (![s.gcd,s.numWork,s.denWork] i) j

def files (t : Tapes k) (r : Parked) (j : Slot) : Cursor :=
  if h : j = .num then t.rawNum else if h' : j = .den then t.rawDen else r.files ⟨j,h,h'⟩

def save (t : Tapes k) (r : Parked) : Prefix.Saved k :=
  ⟨t.row,r.two,r.x,r.copy,r.coefficient,r.square,r.cube,r.q,r.magnitude,r.target,r.base,r.marks,t.side⟩

def finish (t : Tapes k) (r : Parked) : Lane → Cursor :=
  Sum.elim (PrepCode.sumTape (SeriesCode.store r.extra ⟨files t r,t.banks⟩) (save t r))
    (spare ⟨t.first,t.scaled,t.last,t.output⟩)

def view : Pipeline k → Lane → Cursor
  | .before s w => Sum.elim (PrepCode.view s) (spare w)
  | .after s r => finish s.t r

def label : Pipeline k → Label
  | .before s _ => .inl (PrepCode.label s)
  | .after s _ => .inr s.pc

def cross : Label → Bool
  | .inl l => PrepCode.crossed l
  | .inr _ => false

theorem handover (e : RunningGate.Extra Cursor) (t : PhysicalAdvance.TapeState) (s : Prefix.Saved k)
    (w : Pending) :
    view (.before (.sum (.done e t) s) w) =
    finish (Twice.launch t s.row s.side w) (Twice.park e t s) := by
  have hf : files (Twice.launch t s.row s.side w) (Twice.park e t s) = t.files := by
    funext i; cases i <;> rfl
  unfold finish
  rw [hf]
  rfl

theorem outside (s t : Tapes k) (r : Parked) (j : Lane)
    (h : ∀ i, link i ≠ j) : finish s r j = finish t r j := by
  rcases j with ((((a|x)|i)|n)|(m|w))
  · cases a <;> first | rfl | exact (h (.inl (.inl 1)) rfl).elim | exact (h (.inl (.inl 2)) rfl).elim
  · exact (h (.inr x) rfl).elim
  · fin_cases i <;> rfl
  · fin_cases n
    · exact (h (.inl (.inl 0)) rfl).elim
    all_goals rfl
  · fin_cases m
    · exact (h (.inl (.inl 3)) rfl).elim
    · exact (h (.inl (.inl 4)) rfl).elim
    · exact (h (.inl (.inl 5)) rfl).elim
    · exact (h (.inl (.inl 6)) rfl).elim
    · exact (h (.inl (.inl 7)) rfl).elim
    · exact (h (.inl (.inl 8)) rfl).elim
  · exact (h (.inl (.inr w)) rfl).elim

def blank : Cursor := ⟨[],[]⟩
def fixed (B C : ℚ) := view (Twice.initial B C blank blank blank (fun _ : Fin 0 => blank))

theorem seed_view (B C : ℚ) (x y : Cursor) :
    view (Twice.initial B C x y blank (fun _ : Fin 0 => blank)) =
      update (update (fixed B C) ri x) qi y := by
  funext j
  rcases j with ((((a|b)|i)|n)|m)
  · rfl
  · rfl
  · fin_cases i <;> rfl
  · fin_cases n <;> rfl
  · rfl

end Row
end CoconutDecember.PEJ11PositionMachineTime.J5Adapter.Native

namespace CoconutDecember.PEJ11PositionMachineTime.J5Adapter.Native.TwiceCode

open PEJ3ScoreTape (Cell Cursor)
open PEJ3PhysicalHorner
open PEJ11PhysicalReduction
open PEJ3FixedStack
open PEJ5WindowMachineTime.EntryMachine (Ports Labels Symbol Config Stmt)
open PEJ5WindowMachineTime.MachineCost (Runs)
open CursorCode (Instr)
open Function (update)
open Twice (Control Tapes Station)
variable {k : ℕ} {A L S T : Type}

abbrev Main := Fin 9 ⊕ (Bool × Fin 3 × Fin 8)
abbrev Slot := Main ⊕ Multiply.Slot
abbrev lane (i : Fin 9) : Slot := .inl (.inl i)

def heads (t : Tapes k) : Main → Cursor
  | .inl 0 => t.row
  | .inl 1 => t.rawNum
  | .inl 2 => t.rawDen
  | .inl 3 => t.first.num
  | .inl 4 => t.first.den
  | .inl 5 => t.scaled
  | .inl 6 => t.last.num
  | .inl 7 => t.last.den
  | .inl _ => t.output
  | .inr (last,i,j) =>
    let s := if last then t.last else t.first
    ClockedCode.work (![s.gcd,s.numWork,s.denWork] i) j

def view (t : Tapes k) : Slot → Cursor := ProductCode.view (heads t) t.banks

def wire (last : Bool) : ClockedCode.Slot → Slot
  | .inl 0 => if last then lane 5 else lane 1
  | .inl 1 => if last then lane 4 else lane 2
  | .inl 2 => if last then lane 6 else lane 3
  | .inl _ => if last then lane 7 else lane 4
  | .inr (i,j) => .inl (.inr (last,i,j))

abbrev Reduction := Bool → (Clocked.Controller → Control) → Clocked.Controller →
  Instr (Side ClockedCode.Slot) Control

def Computes (red : Reduction) : Prop :=
  ∀ (negative : Bool) (pc : Clocked.Controller → Control) (s t : Clocked.FixedState),
    ClockedCode.Good s → Clocked.fixedTick negative s = some t →
      eval (red negative pc s.ctrl) (halves (ClockedCode.view s)) =
        (pc t.ctrl,halves (ClockedCode.view t))

def reduction (red : Reduction) (last : Bool) (p : Clocked.Controller) : Instr (Side Slot) Control :=
  route (sides (wire last)) id (red last (.reduce last) p)

def product (p : Product.Phase) : Instr (Side Slot) Control :=
  ProductCode.code (.inl 0) (.inl 3) (.inl 5) .multiply p

def Good (s : Twice.State k) : Prop := match s.pc with
  | .reduce _ p => ClockedCode.goodCtrl p
  | _ => True

end CoconutDecember.PEJ11PositionMachineTime.J5Adapter.Native.TwiceCode

namespace CoconutDecember.PEJ11PositionMachineTime.J5Adapter.Native.Boot

open Turing PEJ3ScoreTape PEJ5WindowMachineTime
open PEJ5WindowMachineTime.EntryMachine (Ports Labels Symbol Config Stmt)
open PEJ5WindowMachineTime.MachineCost (Runs)
open PEJ5WindowMachineTime.RowPrecisionMachine (readyBank)
open PEJ3CacheRoundCodes (RationalWord encodeRational)
open PEJ3FixedTape.Threshold (unsigned)
open PEJ3WeightEncode (encode)
open Function (update)
open Precision
variable {I A L S : Type}

/-- Select the actual position, precision and spill, with two disjoint
destinations for the origin and sign heads. -/
def layout (ports : Fin 7 ↪ Ports A) (p : Side I ↪ Ports A)
    (sep : ∀ u j, p u ≠ ports j) (ri qi : I) (ne : ri ≠ qi) : Fin 5 ↪ Ports A :=
  ⟨![ports 6,ports 5,ports 2,p (ri,true),p (qi,true)], by
    intro a b h
    have swap (i j) : ports j ≠ p i := (sep i j).symm
    fin_cases a <;> fin_cases b <;> first | rfl | simp [sep,swap,ne,ne.symm] at h⟩

noncomputable def tail (p : Side I ↪ Ports A) (bank : Ports A → List Symbol)
    (j : Ports A) : List Symbol := by
  classical
  exact if ∃ u, p u = j then none :: bank j else bank j

@[simp] theorem tail_at (p : Side I ↪ Ports A) (bank : Ports A → List Symbol) (u : Side I) :
    tail p bank (p u) = none :: bank (p u) := by
  simp [tail]

theorem tail_safe (p : Side I ↪ Ports A) (bank : Ports A → List Symbol) (u : Side I) :
    CursorCode.Fence (tail p bank (p u)) := by
  rw [tail_at]
  exact .inr ⟨_,rfl⟩

noncomputable def memory (p : Side I ↪ Ports A) (f : I → Cursor) (bank : Ports A → List Symbol) :=
  CursorCode.memory (image p (fun _ => []) (halves f)) (tail p bank)

@[simp] theorem memory_at (p : Side I ↪ Ports A) (f : I → Cursor)
    (bank : Ports A → List Symbol) (u : Side I) :
    memory p f bank (p u) = cellsCode (halves f u) ++ none :: bank (p u) := by
  simp [memory,CursorCode.memory]

theorem memory_other (p : Side I ↪ Ports A) (f : I → Cursor)
    (bank : Ports A → List Symbol) (j : Ports A) (ho : ∀ u, j ≠ p u) :
    memory p f bank j = bank j := by
  have hn : ¬ ∃ u, p u = j := by rintro ⟨u,e⟩; exact ho u e.symm
  simp [memory,CursorCode.memory,tail,image,hn,cellsCode]

def loaded [DecidableEq I] (f : I → Cursor) (ri qi : I) (i q : ℕ) : I → Cursor :=
  update (update f ri (unsigned (encode i) [] [])) qi (Unary.frame (encode q) [] [])

private def pushWord (j : Ports A) : List Symbol → Stmt A L S → Stmt A L S
  | [],next => next
  | a::as,next => pushWord j as (.push j (fun _ => a) next)

private def contents (f : I → Cursor) (u : Side I) : List Symbol :=
  cellsCode (halves f u) ++ [none]

private def pushAll (p : Side I ↪ Ports A) (f : I → Cursor) :
    List (Side I) → Labels L → Stmt A L S
  | [],next => .goto (fun _ => next)
  | u::us,next => pushWord (p u) (contents f u) (pushAll p f us next)

private noncomputable def order (I : Type) [Finite I] : List (Side I) :=
  letI := Fintype.ofFinite (Side I)
  (Finset.univ : Finset (Side I)).toList

private theorem order_nodup (I : Type) [Finite I] : (order I).Nodup := by
  unfold order
  exact Finset.nodup_toList _

private theorem order_all [Finite I] (u : Side I) : u ∈ order I := by
  simp [order]

/-- A single fixed, finite statement pushes constants and fences. The
variable row and precision are transferred separately by the J.5 block. -/
noncomputable def seed [Finite I] (p : Side I ↪ Ports A) (f : I → Cursor) (next : Labels L) :
    Stmt A L S := pushAll p f (order I) next

section
variable [DecidableEq A]

private theorem push_word (j : Ports A) (xs : List Symbol) (next : Stmt A L S)
    (host : S) (bank : Ports A → List Symbol) :
    TM2.stepAux (pushWord j xs next) (none,host) bank =
      TM2.stepAux next (none,host) (update bank j (xs ++ bank j)) := by
  induction xs generalizing next with
  | nil => simp [pushWord]
  | cons a xs ih => simp [pushWord,ih,TM2.stepAux]

private def put (p : Side I ↪ Ports A) (f : I → Cursor) :
    List (Side I) → (Ports A → List Symbol) → (Ports A → List Symbol)
  | [],bank => bank
  | u::us,bank => put p f us (update bank (p u) (contents f u ++ bank (p u)))

private theorem push_all (p : Side I ↪ Ports A) (f : I → Cursor) (us : List (Side I))
    (next : Labels L) (host : S) (bank : Ports A → List Symbol) :
    TM2.stepAux (pushAll p f us next) (none,host) bank =
      (⟨some next,(none,host),put p f us bank⟩ : Config A L S) := by
  induction us generalizing bank with
  | nil => rfl
  | cons u us ih => rw [pushAll,push_word,ih]; rfl

private theorem put_at [DecidableEq I] (p : Side I ↪ Ports A) (f : I → Cursor)
    (us : List (Side I)) (hn : us.Nodup) (bank : Ports A → List Symbol) (u : Side I) :
    put p f us bank (p u) =
      if u ∈ us then contents f u ++ bank (p u) else bank (p u) := by
  induction us generalizing bank with
  | nil => simp [put]
  | cons v us ih =>
    obtain ⟨ha,hb⟩ := List.nodup_cons.mp hn
    rw [put,ih hb]
    by_cases e : u = v
    · subst v; simp [ha]
    · simp [e]

private theorem put_other (p : Side I ↪ Ports A) (f : I → Cursor)
    (us : List (Side I)) (bank : Ports A → List Symbol) (j : Ports A) (ho : ∀ u, j ≠ p u) :
    put p f us bank j = bank j := by
  induction us generalizing bank with
  | nil => rfl
  | cons v us ih => rw [put,ih,Function.update_of_ne (ho v)]

private theorem put_memory [DecidableEq I] [Finite I] (p : Side I ↪ Ports A) (f : I → Cursor)
    (bank : Ports A → List Symbol) : put p f (order I) bank = memory p f bank := by
  classical
  funext j
  by_cases h : ∃ u, p u = j
  · obtain ⟨u,rfl⟩ := h
    simp [put_at p f _ (order_nodup I),order_all,contents]
  · have ho : ∀ u, j ≠ p u := fun u e => h ⟨u,e.symm⟩
    rw [put_other p f _ _ _ ho,memory_other p f _ _ ho]

private theorem ready_memory (ports : Fin 7 ↪ Ports A) (p : Side I ↪ Ports A)
    (sep : ∀ u j, p u ≠ ports j) (f : I → Cursor) (entry next : Labels L)
    (host : S) (ambient : Ports A → List Symbol) (b a i q : ℕ) :
    (readyBank ports next host (memory p f ambient) b a i q).stk =
      memory p f (readyBank ports entry host ambient b a i q).stk := by
  classical
  funext j
  by_cases h : ∃ u, p u = j
  · obtain ⟨u,rfl⟩ := h
    rw [memory_at]
    simp [readyBank,RowPrecisionMachine.atRow,UnaryProduct.config,StoredFrames.atField,
      StoredFrames.tapes,sep]
  · have ho : ∀ u, j ≠ p u := fun u e => h ⟨u,e.symm⟩
    rw [memory_other p f _ _ ho]
    simp [readyBank,RowPrecisionMachine.atRow,UnaryProduct.config,StoredFrames.atField,
      StoredFrames.tapes,Function.update_apply,memory_other p f _ _ ho]


private theorem loaded_memory [DecidableEq I] (ports : Fin 7 ↪ Ports A) (p : Side I ↪ Ports A)
    (sep : ∀ u j, p u ≠ ports j) (ri qi : I) (ne : ri ≠ qi)
    (f : I → Cursor) (hri : f ri = ⟨[],[]⟩) (hqi : f qi = ⟨[],[]⟩)
    (bank : Ports A → List Symbol) (i q : ℕ) :
    installedBank (layout ports p sep ri qi ne) (memory p f bank) (encode i) (encode q) =
      memory p (loaded f ri qi i q) bank := by
  classical
  have r3 : layout ports p sep ri qi ne 3 = p (ri,true) := rfl
  have q4 : layout ports p sep ri qi ne 4 = p (qi,true) := rfl
  funext j
  by_cases he : ∃ u, p u = j
  · obtain ⟨⟨k,d⟩,rfl⟩ := he
    by_cases hr : k = ri
    · subst k
      cases d <;> simp [installedBank,r3,q4,loaded,ne,hri,unsigned,
        PEJ3FixedTape.Threshold.buffer,sourceCells,cellsCode]
    by_cases hq : k = qi
    · subst k
      cases d <;> simp [installedBank,r3,q4,loaded,ne.symm,hqi,Unary.frame,sourceCells,cellsCode]
    · cases d <;> simp [installedBank,r3,q4,loaded,hr,hq]
  · have ho : ∀ u, j ≠ p u := fun u e => he ⟨u,e.symm⟩
    simp [installedBank,r3,q4,ho,memory_other p _ _ _ ho]

/-- The only variable operands are read from the literal scheduler ports.
The fixed statement installs its data on top of arbitrary old stacks and
the 16-label block materializes the two argument frames. -/
theorem runs [DecidableEq I] [Finite I] (ports : Fin 7 ↪ Ports A) (p : Side I ↪ Ports A)
    (sep : ∀ u j, p u ≠ ports j) (ri qi : I) (ne : ri ≠ qi)
    (f : I → Cursor) (hri : f ri = ⟨[],[]⟩) (hqi : f qi = ⟨[],[]⟩)
    (entry : Labels L) (pc : Fin 16 → Labels L) (done bad : Labels L) (table : Labels L → Stmt A L S)
    (seedCode : table entry = seed p f (pc 0))
    (blockCode : ∀ j, table (pc j) = block (layout ports p sep ri qi ne) pc done bad j)
    (host : S) (ambient : Ports A → List Symbol) (b a i q : ℕ) :
    let src := readyBank ports entry host ambient b a i q
    Runs (TM2.step table) src
      ⟨some done,(none,host),memory p (loaded f ri qi i q) src.stk⟩
      (6*((encode i).length+(encode q).length)+31) := by
  let src := readyBank ports entry host ambient b a i q
  let mid := readyBank ports (pc 0) host (memory p f ambient) b a i q
  have me : mid.stk = memory p f src.stk := ready_memory ports p sep f entry (pc 0) host ambient b a i q
  have first : Runs (TM2.step table) src mid 1 := by
    change some (TM2.stepAux (table entry) (none,host) src.stk) = some mid
    rw [seedCode,seed,push_all,put_memory,← me]
    rfl
  have after := block_runs ports (layout ports p sep ri qi ne) rfl rfl rfl pc done bad table
    blockCode host (memory p f ambient) b a i q
  have full := RowPrecisionMachine.thenRun _ first after
  change Runs _ src ⟨some done,(none,host),installedBank (layout ports p sep ri qi ne)
    mid.stk (encode i) (encode q)⟩ _ at full
  rw [me,loaded_memory ports p sep ri qi ne f hri hqi src.stk i q] at full
  convert full using 1
  omega

noncomputable def returned (p : Side I ↪ Ports A) (out : I) (w : RationalWord)
    (g : I → Cursor) (bank : Ports A → List Symbol) : Ports A → List Symbol :=
  update (memory p g bank) (p (out,true))
    (StoredFrames.wire (encodeRational w) ++ none :: bank (p (out,true)))

@[simp] theorem returned_at (p : Side I ↪ Ports A) (out : I) (w : RationalWord)
    (g : I → Cursor) (bank : Ports A → List Symbol) :
    returned p out w g bank (p (out,true)) =
      StoredFrames.wire (encodeRational w) ++ none :: bank (p (out,true)) := by simp [returned]

theorem returned_other (p : Side I ↪ Ports A) (out : I) (w : RationalWord)
    (g : I → Cursor) (bank : Ports A → List Symbol) (j : Ports A) (ho : ∀ u, j ≠ p u) :
    returned p out w g bank j = bank j := by
  rw [returned,Function.update_of_ne (ho _),memory_other p g bank j ho]

/-- The spill is the scheduler's own empty temporary port. The return
starts on the encoded numerator sign, uses no fresh scratch assumption
and leaves the two wire words above the installed fence. -/
theorem finish (ports : Fin 7 ↪ Ports A) (p : Side I ↪ Ports A)
    (sep : ∀ u j, p u ≠ ports j) (out : I)
    (pc : Fin 5 → Labels L) (done bad : Labels L) (table : Labels L → Stmt A L S)
    (code : ∀ j, table (pc j) = Return.block (p (out,true)) (ports 2) pc done bad j)
    (w : RationalWord) (g : I → Cursor) (hg : (g out).right = encodeRational w)
    (entry : Labels L) (host : S) (ambient : Ports A → List Symbol) (b a i q : ℕ) :
    let src := readyBank ports entry host ambient b a i q
    Runs (TM2.step table) ⟨some (pc 0),(none,host),memory p g src.stk⟩
      ⟨some done,(none,host),returned p out w g src.stk⟩ (2*(encodeRational w).length+1) := by
  let src := readyBank ports entry host ambient b a i q
  apply Return.rational_runs (p (out,true)) (ports 2) (sep _ _) pc done bad table code
    w (none::src.stk (p (out,true))) host (memory p g src.stk)
  · simp [hg]
  · rw [memory_other p g src.stk _ (fun i => (sep i 2).symm)]
    simp [src,readyBank,RowPrecisionMachine.atRow,UnaryProduct.config,StoredFrames.atField,
      StoredFrames.tapes,FeedbackSchedule.markers]

end
end CoconutDecember.PEJ11PositionMachineTime.J5Adapter.Native.Boot

namespace CoconutDecember.PEJ11PositionMachineTime.J5Adapter.Native

open PEJ11PositionMachine.Series
open PEJ3ScoreTape (Cell Cursor)
open PEJ3FixedTape PEJ3PhysicalHorner
open PEJ3FixedStack
open PEJ5WindowMachineTime.EntryMachine (Ports Labels Symbol Config Stmt)
open PEJ5WindowMachineTime.MachineCost (Runs)
open Function (update)
open CursorCode (Instr)
variable {A I J K T L S : Type}

namespace Row
set_option synthInstance.maxSize 512
open Twice (Pipeline Tapes Station Pending Parked)
open PhysicalAdvance (Slot)
open PEJ3CacheRoundCodes (encodeRational RationalWord)
open PEJ5FramedRowAndCache (fractionOf)
open PEJ3WeightEncode (encode)
open PEJ11PositionBudget (inputUnits)
open PEJ5FramedOnlineEvaluator (Position)
open PEJ5WindowMachineTime.RowPrecisionMachine (readyBank)
variable {k : ℕ}

abbrev Body := Twice.Control → Instr (Side Final) Twice.Control

def Works (body : Body) := ∀ s t : Twice.State 0, TwiceCode.Good s → Twice.step s = some t →
    eval (body s.pc) (halves (TwiceCode.view s.t)) = (t.pc,halves (TwiceCode.view t.t)) ∧ TwiceCode.Good t

theorem final_at (t : Tapes k) (r : Parked) : ∀ i, finish t r (link i) = TwiceCode.view t i := by
  rintro ((i|w)|j)
  · fin_cases i <;> rfl
  · rcases w with ⟨b,i,j⟩; rfl
  · rfl

def valid : Pipeline 0 → Prop
  | .before s _ => PrepCode.valid s
  | .after s _ => TwiceCode.Good s

def code (body : Body) : Label → Instr (Side Lane) Label
  | .inl (.inr (.inr .done)) => .goto (.inr (.enter false .origin))
  | .inl a => route (sides Sum.inl) Sum.inl (PrepCode.code a)
  | .inr a => route (sides link) Sum.inr (body a)

def follows (body : Body) (s t : Pipeline 0) :=
  valid t ∧ eval (code body (label s)) (halves (view s)) =
    (label t,halves (view t ∘ (if cross (label s) then swap else id)))

private theorem before (body : Body) (s : Prefix.State 0) (w : Pending) (t : Pipeline 0)
    (hs : PrepCode.valid s) (h : (Prefix.step s).map (fun a => Pipeline.before a w) = some t)
    (e : code body (.inl (PrepCode.label s)) = route (sides Sum.inl) Sum.inl (PrepCode.code (PrepCode.label s))) :
    follows body (.before s w) t := by
  obtain ⟨u,hu,rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨vu,he⟩ := PrepCode.correct s u hs hu
  refine ⟨vu,?_⟩
  rw [label,e]
  refine route_cursors (Sum.inl : PrepCode.Lane → Lane) Sum.inl_injective
    Sum.inl _ _ _ _ _ (fun _ => rfl) ?_ ?_ _ he
  · intro i
    change view (.before u w) ((if PrepCode.crossed (PrepCode.label s) then swap else id) (.inl i)) =
      PrepCode.view u ((if PrepCode.crossed (PrepCode.label s) then PrepCode.exchange else id) i)
    cases PrepCode.crossed (PrepCode.label s) <;> rfl
  · rintro (i|j) hn
    · exact (hn i rfl).elim
    · simp only [Function.comp_apply]; split <;> rfl

theorem correct (body : Body) (ok : Works body) (s t : Pipeline 0)
    (v : valid s) (h : Twice.tick s = some t) : follows body s t := by
  cases s with
  | before a w =>
    cases a with
    | prepare c r =>
      cases c with
      | cubic c p => exact before body (.prepare (.cubic c p) r) w t v h rfl
      | tolerance c b => exact before body (.prepare (.tolerance c b) r) w t v h rfl
    | sum m b =>
      cases m with
      | done e x =>
        cases h; refine ⟨trivial,?_⟩
        rw [handover]
        rfl
      | beginRound s e x => exact before body (.sum (.beginRound s e x) b) w t v h rfl
      | gate s e x => exact before body (.sum (.gate s e x) b) w t v h rfl
      | compareStart s e x => exact before body (.sum (.compareStart s e x) b) w t v h rfl
      | compare s e x q => exact before body (.sum (.compare s e x q) b) w t v h rfl
      | advance s e x => exact before body (.sum (.advance s e x) b) w t v h rfl
  | after a r =>
    rw [Twice.tick] at h
    obtain ⟨u,hu,rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨he,vu⟩ := ok a u v hu
    exact ⟨vu,route_cursors link link_inj Sum.inr _ _ _ _ _ (final_at a.t r) (final_at u.t r)
      (outside a.t u.t r) _ he⟩

abbrev exit : Label := .inr (.emit .halt)
abbrev start : Label := .inl (.inl (.add .enter))

theorem live (s t : Pipeline 0) (h : Twice.tick s = some t) : label s ≠ exit := by
  cases s with
  | before => exact Sum.inl_ne_inr
  | after a r =>
    rcases a with ⟨pc,tapes⟩
    intro he
    have e : pc = Twice.Control.emit .halt := Sum.inr.inj he
    subst pc
    contradiction

def program (body : Body) (ok : Works body) : Machine.Program (Pipeline 0) Lane Label :=
  ⟨Twice.tick,valid,label,exit,view,code body,cross,swap,swap_twice,live,correct body ok⟩

theorem core_runs [DecidableEq A] (body : Body) (ok : Works body) (p : Side Lane ↪ Ports A)
    (pc : Bool → Label → Labels L) (table : Labels L → Stmt A L S)
    (installed : ∀ b l, l ≠ exit → table (pc b l) = CursorCode.compile p (Machine.script (program body ok) pc b l))
    (host : S) (ambient : Ports A → List Symbol)
    (B C : ℚ) (hB : 1 < B) (hC : 0 < C) (a k0 len i : ℕ) :
    let q := J5.rowPrecision a k0 len (i+1)
    ∃ ref ticks parity g,
      (Position.geometric B C).evaluate a k0 len i = some ref ∧
      Runs (Turing.TM2.step table)
        (⟨some (pc false start),(none,host),Boot.memory p (Boot.loaded (fixed B C) ri qi i q) ambient⟩ : Config A L S)
        ⟨some (pc parity exit),(none,host),Boot.memory p g ambient⟩ ticks ∧
      ticks ≤ Twice.totalCoefficient B C * inputUnits i q^5 ∧
      (g dst).right = encodeRational (fractionOf ref.offset) := by
  intro q
  let s := Twice.initial B C (Threshold.unsigned (encode i) [] [])
    (Precision.Unary.frame (encode q) [] []) blank (fun _ : Fin 0 => blank)
  obtain ⟨ref,d,r,n,he,hr,hc,_,_,_,ho⟩ :=
    Twice.pipeline_runs B C hB hC a k0 len i blank (fun _ : Fin 0 => blank)
  let t : Pipeline 0 := .after ⟨.emit .halt,d⟩ r
  obtain ⟨b,h⟩ := Machine.runs (program body ok) p pc table installed host (Boot.tail p ambient)
    (Boot.tail_safe p ambient) false s t n trivial hr
  let g := Machine.state (program body ok) b t
  change Runs _ (⟨some (pc false start),(none,host),Boot.memory p (view s) ambient⟩ : Config A L S)
    ⟨some (pc b exit),(none,host),Boot.memory p g ambient⟩ n at h
  unfold s at h
  rw [seed_view] at h
  refine ⟨ref,n,b,g,he,h,hc,?_⟩
  have hg : g dst = d.output := by cases b <;> rfl
  rw [hg,ho]
  simp [blank]

end Row
end CoconutDecember.PEJ11PositionMachineTime.J5Adapter.Native

namespace CoconutDecember.PEJ11PositionMachineTime.J5Adapter.Native

open PEJ11PositionMachine.Series
open PEJ3ScoreTape (Cell Cursor)
open PEJ3FixedTape PEJ3PhysicalHorner
open PEJ3FixedStack
open PEJ5WindowMachineTime.EntryMachine (Ports Labels Symbol Config Stmt)
open PEJ5WindowMachineTime.MachineCost (Runs)
open Function (update)
open CursorCode (Instr)
variable {A I J K T L S : Type}

namespace Row
open Twice (Pipeline Tapes Station Pending Parked)
open PhysicalAdvance (Slot)
open PEJ3CacheRoundCodes (encodeRational RationalWord)
open PEJ5FramedRowAndCache (fractionOf)
open PEJ3WeightEncode (encode)
open PEJ11PositionBudget (inputUnits)
open PEJ5FramedOnlineEvaluator (Position)
open PEJ5WindowMachineTime.RowPrecisionMachine (readyBank)
variable {k : ℕ}

open PEJ5WindowMachineTime (Recognizer Q windowLength rowPrecision_le_Q Q_le position standardModel)
open J5 (rowPrecision)
open PEJ6CertifiedPositionWindow (positionCoefficient positionCoefficient_pos)
open PEJ6StandardOnlineTrajectory (standardBaseline)
open PEJ5FramedOnlineEvaluator (PositionResult)

def coefficient (B C : ℚ) := 40 + Twice.totalCoefficient B C + Twice.coefficient B C
def bound (B C : ℚ) (i q : ℕ) := coefficient B C * inputUnits i q ^ 5

theorem return_bound (B C : ℚ) (hB : 1 < B) (hC : 0 < C) (a k0 len i : ℕ)
    (ref : PositionResult) (he : (Position.geometric B C).evaluate a k0 len i = some ref) :
    2*(encodeRational (fractionOf ref.offset)).length+1 ≤
      Twice.coefficient B C * inputUnits i (rowPrecision a k0 len (i+1))^5 := by
  let q := rowPrecision a k0 len (i+1)
  let z := PELogSeries.argument B
  let R := PELogSeries.terms B hB (J5.peLogBits q (i+1) C)
  let p := PEJ11ProductSum.productSum z.num.toNat z.den R
  have evaleq : (Position.geometric B C).evaluate a k0 len i =
      some ⟨Twice.signedOffset i p.1 p.2,⟨R+1,R⟩⟩ := by
    simp only [Position.evaluate,PEJ11FirstStop.firstStop_eq_terms B hB,Option.map_some]
    change some (⟨-(↑(i+1-1) * ((p.1 : ℚ) / (p.2 : ℚ))),⟨R+1,R⟩⟩ : PositionResult) = _
    rw [Nat.add_sub_cancel]; rfl
  obtain rfl := Option.some.inj (he.symm.trans evaleq)
  apply le_trans _ (Twice.row_cost B C hB hC i q)
  let r := Twice.signedOffset i p.1 p.2
  change 2*(encodeRational (fractionOf r)).length+1 ≤ Twice.cost (encode i) (encode p.1) (encode p.2)
  have length : (encodeRational (fractionOf r)).length = r.num.natAbs.size + r.den.size + 4 := by
    simp [encodeRational,fractionOf,PEJ3ScoreBitInput.encodeSigned,PEJ3ScoreTape.encodeWord_length,show ∀ n, (encode n).length = n.size from
      fun n => Nat.size_eq_bits_len n]
    omega
  rw [length]
  simp only [Twice.cost,PEJ3WeightEncode.encode_value]
  unfold r
  omega

theorem clock (B C : ℚ) (hB : 1 < B) (hC : 0 < C) (a k0 len i : ℕ)
    (ref : PositionResult) (he : (Position.geometric B C).evaluate a k0 len i = some ref)
    (n : ℕ) :
    let q := rowPrecision a k0 len (i+1)
    n ≤ Twice.totalCoefficient B C * inputUnits i q^5 →
    6*((encode i).length+(encode q).length)+31+n+(2*(encodeRational (fractionOf ref.offset)).length+1)
      ≤ bound B C i q := by
  intro q hn
  have h := return_bound B C hB hC a k0 len i ref he
  have hq : q.size ≤ q := Nat.size_le.mpr Nat.lt_two_pow_self
  have h1 : 1 ≤ inputUnits i q := by unfold inputUnits; omega
  have h2 : inputUnits i q ≤ inputUnits i q^5 := Nat.le_self_pow (by decide) _
  have hb : 6*((encode i).length+(encode q).length)+31 ≤ 40 * inputUnits i q^5 := by
    rw [show (encode i).length = i.size from Nat.size_eq_bits_len i,
      show (encode q).length = q.size from Nat.size_eq_bits_len q]
    unfold inputUnits at *; omega
  rw [bound,coefficient,Nat.add_mul,Nat.add_mul]
  exact Nat.add_le_add (Nat.add_le_add hb hn) h

variable {d depth : ℕ} {net : Fin depth → I4.LayerWeights d}

def fixedC (cfg : Recognizer net) (B : ℚ) : ℚ :=
  positionCoefficient net cfg.eps (standardBaseline (standardModel cfg []) B)

theorem fixedC_pos (cfg : Recognizer net) (B : ℚ) : 0 < fixedC cfg B := by
  unfold fixedC
  exact_mod_cast positionCoefficient_pos net cfg.eps (standardBaseline (standardModel cfg []) B)

theorem fixed_position (cfg : Recognizer net) (B : ℚ) (mode : cfg.encoding = .geometric B)
    (w : List Bool) : position cfg w = .geometric B (fixedC cfg B) := by
  unfold position
  rw [mode]
  rfl

def bitBudget (cfg : Recognizer net) (w : List Bool) (H : ℕ) :=
  2 + Q cfg w H + Nat.clog 2 (windowLength w H+1)

theorem input_le_bits (cfg : Recognizer net) (w : List Bool) (H i : ℕ) (hi : i < windowLength w H) :
    inputUnits i (rowPrecision cfg.a cfg.k0 w.length (i+1)) ≤ bitBudget cfg w H := by
  have hq := rowPrecision_le_Q cfg w H (i := i+1) hi
  have hl : i.size ≤ Nat.clog 2 (windowLength w H + 1) :=
    Nat.size_le.mpr (lt_of_lt_of_le (by omega) (Nat.le_pow_clog (by decide : 1 < 2) _))
  unfold inputUnits bitBudget
  omega

def quadraticCoefficient (B C : ℚ) (a : ℕ) := coefficient B C * (16*a+2)^5

theorem theorem2_clock (cfg : Recognizer net) (w : List Bool) (H i : ℕ) (B C : ℚ)
    (hk : cfg.k0 = 2) (hi : i < windowLength w H) :
    bound B C i (rowPrecision cfg.a cfg.k0 w.length (i+1)) ≤
      quadraticCoefficient B C cfg.a * windowLength w H ^ 10 := by
  let J := windowLength w H
  have hj : 1 ≤ J := Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le _) hi)
  have hs : i.size ≤ J := (Nat.size_le.mpr (Nat.lt_two_pow_self (n := i))).trans hi.le
  have hq := (rowPrecision_le_Q cfg w H (i := i+1) hi).trans (Q_le cfg w H)
  rw [hk] at hq ⊢
  have hx := hq.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (show 2*J+2 ≤ 4*J by omega) 2))
  have hu : inputUnits i (rowPrecision cfg.a 2 w.length (i+1)) ≤ (16*cfg.a+2) * J^2 := by
    unfold inputUnits
    nlinarith only [hj,hs,hx]
  apply le_trans (Nat.mul_le_mul_left (coefficient B C) (Nat.pow_le_pow_left hu 5))
  unfold quadraticCoefficient J
  exact le_of_eq (by ring)

end Row
end CoconutDecember.PEJ11PositionMachineTime.J5Adapter.Native

namespace CoconutDecember.PEJ11PositionMachineTime.J5Adapter.Native

open PEJ11PositionMachine.Series
open PEJ3ScoreTape (Cell Cursor)
open PEJ3FixedTape PEJ3PhysicalHorner
open PEJ3FixedStack
open PEJ5WindowMachineTime.EntryMachine (Ports Labels Symbol Config Stmt)
open PEJ5WindowMachineTime.MachineCost (Runs)
open Function (update)
open CursorCode (Instr)
variable {A I J K T L S : Type}

namespace Row
set_option synthInstance.maxSize 512
local instance : Finite Lane := lane_finite
local instance : Finite Label := label_finite
open Twice (Pipeline Tapes Station Pending Parked)
open PhysicalAdvance (Slot)
open PEJ3CacheRoundCodes (encodeRational RationalWord)
open PEJ5FramedRowAndCache (fractionOf)
open PEJ3WeightEncode (encode)
open PEJ11PositionBudget (inputUnits)
open PEJ5FramedOnlineEvaluator (Position)
open PEJ5WindowMachineTime.RowPrecisionMachine (readyBank)
variable {k : ℕ}

abbrev Address := Unit ⊕ Fin 16 ⊕ (Bool × Label) ⊕ Fin 5
abbrev entry : Address := .inl ()
abbrev setup (j : Fin 16) : Address := .inr (.inl j)
abbrev runPC (b : Bool) (l : Label) : Address := .inr (.inr (.inl (b,l)))
abbrev give (j : Fin 5) : Address := .inr (.inr (.inr j))

theorem address_finite : Finite Address := inferInstance

noncomputable def pc (addr : Address → Labels L) (b : Bool) (l : Label) : Labels L := by
  classical
  exact if l = exit then addr (give 0) else addr (runPC b l)

theorem pc_exit (addr : Address → Labels L) (b : Bool) : pc addr b exit = addr (give 0) := by
  simp [pc]

/-- The instruction table depends on the fixed model only. In particular
its construction never takes i, q, a series order, or any clock bound. -/
noncomputable def block (body : Body) (ok : Works body) (B C : ℚ)
    (ports : Fin 7 ↪ Ports A) (p : Side Lane ↪ Ports A) (sep : ∀ u j, p u ≠ ports j)
    (addr : Address → Labels L) (done bad : Labels L) : Address → Stmt A L S
  | .inl _ => Boot.seed p (fixed B C) (addr (setup 0))
  | .inr (.inl j) => J5Adapter.block (Boot.layout ports p sep ri qi (by decide))
      (addr ∘ setup) (pc addr false start) bad j
  | .inr (.inr (.inl (b,l))) => CursorCode.compile p (Machine.script (program body ok) (pc addr) b l)
  | .inr (.inr (.inr j)) => Return.block (p (dst,true)) (ports 2) (addr ∘ give) done bad j

open PEJ5WindowMachineTime

def Returns (p : Side Lane ↪ Ports A) (w : RationalWord) (src dstBank : Ports A → List Symbol) : Prop :=
  dstBank (p (dst,true)) = StoredFrames.wire (encodeRational w) ++ none :: src (p (dst,true)) ∧
  (∀ j, (∀ u, j ≠ p u) → dstBank j = src j) ∧
  (∀ u, ∃ front : List Symbol, dstBank (p u) = front ++ none :: src (p u))

theorem returns [DecidableEq A] (p : Side Lane ↪ Ports A) (w : RationalWord) (g : Lane → Cursor)
    (bank : Ports A → List Symbol) : Returns p w bank (Boot.returned p dst w g bank) := by
  refine ⟨Boot.returned_at ..,Boot.returned_other p dst w g bank,?_⟩
  intro u
  by_cases hu : u = (dst,true)
  · subst u; exact ⟨_,Boot.returned_at ..⟩
  · rw [Boot.returned,Function.update_of_ne (fun h => hu (p.injective h))]
    exact ⟨_,Boot.memory_at p g bank u⟩

theorem install_runs [DecidableEq A] (body : Body) (ok : Works body) (B C : ℚ)
    (hB : 1 < B) (hC : 0 < C)
    (ports : Fin 7 ↪ Ports A) (p : Side Lane ↪ Ports A) (sep : ∀ u j, p u ≠ ports j)
    (addr : Address → Labels L) (done bad : Labels L) (table : Labels L → Stmt A L S)
    (compiled : ∀ j, table (addr j) = block body ok B C ports p sep addr done bad j)
    (host : S) (ambient : Ports A → List Symbol) (b a k0 len i : ℕ) :
    let q := J5.rowPrecision a k0 len (i+1)
    let src := readyBank ports (addr entry) host ambient b a i q
    ∃ ref dest ticks,
      (Position.geometric B C).evaluate a k0 len i = some ref ∧
      Runs (Turing.TM2.step table) src ⟨some done,(none,host),dest⟩ ticks ∧
      ticks ≤ bound B C i q ∧ Returns p (fractionOf ref.offset) src.stk dest := by
  intro q src
  have load := Boot.runs ports p sep ri qi (by decide) (fixed B C) rfl rfl
    (addr entry) (addr ∘ setup) (pc addr false start) bad table (compiled entry) (fun j => compiled (setup j))
    host ambient b a i q
  have installed (d : Bool) (l : Label) (ne : l ≠ exit) :
      table (pc addr d l) = CursorCode.compile p (Machine.script (program body ok) (pc addr) d l) := by
    rw [pc,if_neg ne]
    exact compiled (runPC d l)
  obtain ⟨ref,n,d,g,he,hr,hc,hg⟩ :=
    core_runs body ok p (pc addr) table installed host src.stk B C hB hC a k0 len i
  rw [pc_exit] at hr
  have giveBack := Boot.finish ports p sep dst (addr ∘ give) done bad table (fun j => compiled (give j))
    (fractionOf ref.offset) g hg (addr entry) host ambient b a i q
  exact ⟨ref,_,_,he,Micro.join (Micro.join load hr) giveBack,clock B C hB hC a k0 len i ref he n hc,returns ..⟩

end Row
end CoconutDecember.PEJ11PositionMachineTime.J5Adapter.Native

namespace CoconutDecember.PEJ11PositionMachineTime.J5Adapter.Native.TwiceCode

open PEJ3ScoreTape (Cell Cursor)
open PEJ3PhysicalHorner
open PEJ11PhysicalReduction
open PEJ3FixedStack
open PEJ5WindowMachineTime.EntryMachine (Ports Labels Symbol Config Stmt)
open PEJ5WindowMachineTime.MachineCost (Runs)
open CursorCode (Instr)
open Function (update)
open Twice (Control Tapes Station)
variable {k : ℕ} {A L S T : Type}

theorem wire_inj (last : Bool) : Function.Injective (wire last) := by
  rintro (x|⟨i,j⟩) (y|⟨u,v⟩) h
  · cases last <;> fin_cases x <;> fin_cases y <;> first | rfl | contradiction
  · fin_cases x <;> cases last <;> cases h
  · fin_cases y <;> cases last <;> cases h
  · simpa [wire] using h

theorem wired (last : Bool) (t : Tapes k) (p : Clocked.Controller) (j : ClockedCode.Slot) :
    view t (wire last j) = ClockedCode.view (Twice.readFixed t last p) j := by
  cases j with
  | inl i => cases last <;> fin_cases i <;> rfl
  | inr v => cases last <;> rfl

theorem written (last : Bool) (t : Tapes k) (e : Clocked.FixedState) (j : ClockedCode.Slot) :
    view (Twice.inFixed t last e).t (wire last j) = ClockedCode.view e j := by
  cases j with
  | inl i => cases last <;> fin_cases i <;> rfl
  | inr v => cases last <;> rfl

theorem untouched (last : Bool) (t : Tapes k) (e : Clocked.FixedState) (j : Slot)
    (h : ∀ i, wire last i ≠ j) : view t j = view (Twice.inFixed t last e).t j := by
  rcases j with (j|j)
  · rcases j with (i|⟨b,i,j⟩)
    · cases last
      · fin_cases i
        · rfl
        · exact (h (.inl 0) rfl).elim
        · exact (h (.inl 1) rfl).elim
        · exact (h (.inl 2) rfl).elim
        · exact (h (.inl 3) rfl).elim
        all_goals rfl
      · fin_cases i
        · rfl
        · rfl
        · rfl
        · rfl
        · exact (h (.inl 1) rfl).elim
        · exact (h (.inl 0) rfl).elim
        · exact (h (.inl 2) rfl).elim
        · exact (h (.inl 3) rfl).elim
        · rfl
    · cases last <;> cases b <;> first | rfl | exact (h (.inr (i,j)) rfl).elim
  · cases last <;> rfl

theorem reduction_eval (red : Reduction) (hr : Computes red) (last : Bool)
    (t : Tapes k) (p : Clocked.Controller) (e : Clocked.FixedState)
    (hg : ClockedCode.goodCtrl p) (he : Clocked.fixedTick last (Twice.readFixed t last p) = some e) :
    eval (reduction red last p) (halves (view t)) =
      (.reduce last e.ctrl,halves (view (Twice.inFixed t last e).t)) :=
  route_cursors (wire last) (wire_inj last) id _ _ _ _ _ (wired last t p) (written last t e)
    (untouched last t e) _ (hr last (.reduce last) (Twice.readFixed t last p) e hg he)

theorem product_eval (t : Tapes k) (p : Product.Phase) :
    let q := Product.tick (Twice.readProduct t p)
    eval (product p) (halves (view t)) =
      (.multiply q.phase,halves (view (Twice.inProduct t q).t)) := by
  let q := Product.tick (Twice.readProduct t p)
  have e : update (update (update (heads t) (.inl 0) q.acc) (.inl 3) q.score) (.inl 5) q.target =
      heads (Twice.inProduct t q).t := by
    funext j
    cases j with
    | inl i => fin_cases i <;> rfl
    | inr j => rcases j with ⟨b,i,w⟩; cases b <;> rfl
  have h := ProductCode.correct (I := Main) (.inl 0) (.inl 3) (.inl 5) (by decide) (by decide)
    (by decide) Control.multiply p (heads t) t.banks
  change _ = (Control.multiply q.phase,halves (ProductCode.view
    (update (update (update (heads t) (.inl 0) q.acc) (.inl 3) q.score) (.inl 5) q.target) q.banks)) at h
  rw [e] at h
  exact h


end CoconutDecember.PEJ11PositionMachineTime.J5Adapter.Native.TwiceCode

namespace CoconutDecember.PEJ11PositionMachineTime.J5Adapter.Native.TwiceCode

open PEJ3ScoreTape (Cell Cursor)
open PEJ3PhysicalHorner
open PEJ11PhysicalReduction
open PEJ3FixedStack
open PEJ5WindowMachineTime.EntryMachine (Ports Labels Symbol Config Stmt)
open PEJ5WindowMachineTime.MachineCost (Runs)
open CursorCode (Instr)
open Function (update)
open Twice (Control Tapes Station)
variable {k : ℕ} {A L S T : Type}



def pair (i j : Slot) (m : Motion) (go : Control) : Instr (Side Slot) Control :=
  motion m i (motion m j (.goto go))

theorem pair_eval (i j : Slot) (h : j ≠ i) (m : Motion) (go : Control) (f : Slot → Cursor) :
    eval (pair i j m go) (halves f) =
      (go,halves (update (update f i (move m (f i))) j (move m (f j)))) := by
  simp only [pair,motion_eval,Function.update_of_ne h,eval]

def left (last : Bool) : Slot := if last then lane 5 else lane 1
def right (last : Bool) : Slot := if last then lane 4 else lane 2

theorem apart (last : Bool) : right last ≠ left last := by cases last <;> decide

def magNext : Output.Magnitude.Phase → Output.Magnitude.Phase
  | .origin => .sign
  | _ => .halt

def mag (last : Bool) (p : Output.Magnitude.Phase) : Instr (Side Slot) Control :=
  pair (left last) (right last) (.writeRight .origin) (.enter last (magNext p))

private theorem mag_step {s e : Output.Magnitude.Config} (h : Output.Magnitude.step s = some e) :
    e = ⟨magNext s.phase,move (.writeRight .origin) s.num,move (.writeRight .origin) s.den⟩ := by
  rcases s with ⟨p,⟨a,b⟩,⟨c,d⟩⟩
  cases p with
  | halt => contradiction
  | origin =>
    rcases b with _|⟨x,b⟩
    · contradiction
    cases x <;> try contradiction
    rcases d with _|⟨y,d⟩
    · contradiction
    cases y <;> first | contradiction | exact (Option.some.inj h).symm
  | sign =>
    rcases b with _|⟨x,b⟩
    · contradiction
    cases x <;> try contradiction
    rename_i u
    cases u
    · rcases d with _|⟨y,d⟩
      · contradiction
      cases y <;> try contradiction
      rename_i v
      cases v <;> first | contradiction | exact (Option.some.inj h).symm
    · contradiction

theorem mag_eval (t : Tapes k) (last : Bool) (p : Output.Magnitude.Phase)
    (e : Output.Magnitude.Config) (h : Output.Magnitude.step (Twice.readMagnitude t last p) = some e) :
    eval (mag last p) (halves (view t)) =
      (.enter last e.phase,halves (view (Twice.inMagnitude t last e).t)) := by
  rw [mag_step h,mag,pair_eval _ _ (apart last)]
  cases last <;> congr 2 <;> funext j <;> rcases j with ((i|⟨b,i,j⟩)|j)
  all_goals first | rfl | (cases b <;> rfl) | (fin_cases i <;> rfl)

def releaseCode : Instr (Side Slot) Control :=
  pair (lane 6) (lane 7) .right (.emit (.sign false))

private theorem moveOrigin {a b : Cursor} (h : PEJ3ScratchStage.advanceOrigin a = some b) :
    move .right a = b := by
  rcases a with ⟨l,_|⟨x,r⟩⟩
  · contradiction
  cases x <;> first | contradiction | exact Option.some.inj h

theorem release_eval (t : Tapes k) (e : Twice.State k) (h : Twice.release t = some e) :
    eval releaseCode (halves (view t)) = (e.pc,halves (view e.t)) ∧ Good e := by
  unfold Twice.release at h
  cases hn : PEJ3ScratchStage.advanceOrigin t.last.num with
  | none => rw [hn] at h; contradiction
  | some n =>
    cases hd : PEJ3ScratchStage.advanceOrigin t.last.den with
    | none => rw [hn,hd] at h; contradiction
    | some d =>
      rw [hn,hd] at h
      cases Option.some.inj h
      refine ⟨?_,trivial⟩
      rw [releaseCode,pair_eval _ _ (by decide)]
      change (_,halves (update (update (view t) (lane 6) (move .right t.last.num))
        (lane 7) (move .right t.last.den))) = _
      rw [moveOrigin hn,moveOrigin hd]
      congr 2
      funext j
      rcases j with ((i|⟨b,i,j⟩)|j)
      · fin_cases i <;> rfl
      · cases b <;> rfl
      · rfl


end CoconutDecember.PEJ11PositionMachineTime.J5Adapter.Native.TwiceCode

namespace CoconutDecember.PEJ11PositionMachineTime.J5Adapter.Native.TwiceCode

open PEJ3ScoreTape (Cell Cursor)
open PEJ3PhysicalHorner
open PEJ11PhysicalReduction
open PEJ3FixedStack
open PEJ5WindowMachineTime.EntryMachine (Ports Labels Symbol Config Stmt)
open PEJ5WindowMachineTime.MachineCost (Runs)
open CursorCode (Instr)
open Function (update)
open Twice (Control Tapes Station)
variable {k : ℕ} {A L S T : Type}



def select (p : Output.Phase) (c : Option Cell) : Triple Output.Phase :=
  let x := c.getD .stop
  match p with
  | .sign false => ⟨.bits false,.right,.stay,.writeRight x⟩
  | .sign true  => ⟨.bits true,.stay,.right,.writeRight x⟩
  | .bits false => ⟨if x = .stop then .sign true else .bits false,.right,.stay,.writeRight x⟩
  | .bits true  => ⟨if x = .stop then .rewind true else .bits true,.stay,.right,.writeRight x⟩
  | .rewind false => ⟨match x with | .sign _ => .halt | _ => .rewind false,.left,.stay,.left⟩
  | .rewind true => ⟨match x with | .sign _ => .rewind false | _ => .rewind true,.stay,.left,.left⟩
  | .halt => ⟨.halt,.stay,.stay,.stay⟩

def readHead : Output.Phase → Fin 9 × Bool
  | .sign true | .bits true => (7,true)
  | .rewind true => (7,false)
  | .rewind false => (6,false)
  | _ => (6,true)

def cell (s : Output.State k) : Option Cell :=
  match s.phase with
  | .sign true | .bits true => s.denominator.right.head?
  | .rewind true => s.denominator.left.head?
  | .rewind false => s.numerator.left.head?
  | _ => s.numerator.right.head?

theorem moves (s e : Output.State k) (h : Output.step s = some e) :
    let a := select s.phase (cell s)
    e = ⟨a.label,move a.x s.numerator,move a.y s.denominator,move a.z s.output,s.side⟩ := by
  rcases s with ⟨p,⟨nl,nr⟩,⟨dl,dr⟩,⟨ol,orr⟩,side⟩
  cases p with
  | halt => contradiction
  | sign b | bits b =>
    cases b
    · rcases nr with _|⟨x,r⟩
      · contradiction
      cases x <;> first | contradiction | exact (Option.some.inj h).symm
    · rcases dr with _|⟨x,r⟩
      · contradiction
      cases x <;> first | contradiction | exact (Option.some.inj h).symm
  | rewind b =>
    rcases ol with _|⟨y,r⟩
    · cases b <;> cases nl <;> cases dl <;> contradiction
    cases b
    · rcases nl with _|⟨x,r⟩
      · contradiction
      cases x <;> first | contradiction | exact (Option.some.inj h).symm
    · rcases dl with _|⟨x,r⟩
      · contradiction
      cases x <;> first | contradiction | exact (Option.some.inj h).symm

def emit (p : Output.Phase) : Instr (Side Slot) Control :=
  let key := readHead p
  peek (lane key.1) key.2 fun c =>
    issue (lane 6) (lane 7) (lane 8) .emit (select p c)

private theorem writtenOut (t : Tapes k) (a b c : Cursor) :
    update (update (update (view t) (lane 6) a) (lane 7) b) (lane 8) c =
      view {t with last := {t.last with num := a,den := b},output := c} := by
  funext j
  rcases j with ((i|⟨u,i,w⟩)|w)
  · fin_cases i <;> rfl
  · cases u <;> rfl
  · rfl

theorem emit_eval (t : Tapes k) (p : Output.Phase)
    (e : Output.State k) (h : Output.step (Twice.readOutput t p) = some e) :
    eval (emit p) (halves (view t)) = (.emit e.phase,halves (view (Twice.inOutput t e).t)) := by
  have head : (halves (view t) (lane (readHead p).1,(readHead p).2)).head? =
      cell (Twice.readOutput t p) := by
    cases p <;> first | rfl | rename_i b; cases b <;> rfl
  rw [moves _ _ h]
  change eval (issue (lane 6) (lane 7) (lane 8) Control.emit
    (select p (halves (view t) (lane (readHead p).1,(readHead p).2)).head?)) (halves (view t)) = _
  rw [head,issue_eval _ _ _ (by decide) (by decide) (by decide),writtenOut]
  rfl


end CoconutDecember.PEJ11PositionMachineTime.J5Adapter.Native.TwiceCode

namespace CoconutDecember.PEJ11PositionMachineTime.J5Adapter.Native.TwiceCode

open PEJ3ScoreTape (Cell Cursor)
open PEJ3PhysicalHorner
open PEJ11PhysicalReduction
open PEJ3FixedStack
open PEJ5WindowMachineTime.EntryMachine (Ports Labels Symbol Config Stmt)
open PEJ5WindowMachineTime.MachineCost (Runs)
open CursorCode (Instr)
open Function (update)
open Twice (Control Tapes Station)
variable {k : ℕ} {A L S T : Type}



def done : Clocked.Controller → Bool
  | .quotient false _ (.trim .halt) => true
  | _ => false

theorem done_eq (t : Tapes k) (last : Bool) (p : Clocked.Controller) :
    Clocked.terminal (Twice.readFixed t last p) = done p := by
  cases p with
  | clone | gcd => rfl
  | quotient a b q =>
    cases a <;> cases q <;> rfl

/-- The two disjoint division stations are selected by a single finite
label bit. The multiplication uses exactly six banks and three operands. -/
def code (red : Reduction) : Control → Instr (Side Slot) Control
  | .enter last .halt => .goto (.reduce last (.clone true .copy))
  | .enter last p => mag last p
  | .reduce last p =>
    if done p then
      if last then releaseCode else .goto (.multiply (.loadAcc .origin))
    else reduction red last p
  | .multiply .halt => .goto (.enter true .origin)
  | .multiply p => product p
  | .emit p => emit p

private theorem enter_step (t : Tapes k) (last : Bool) (p : Output.Magnitude.Phase)
    (e : Twice.State k) (h : (Output.Magnitude.step (Twice.readMagnitude t last p)).map
      (Twice.inMagnitude t last) = some e) :
    eval (mag last p) (halves (view t)) = (e.pc,halves (view e.t)) ∧ Good e := by
  obtain ⟨d,hd,rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨mag_eval t last p d hd,trivial⟩

private theorem reduce_step (red : Reduction) (hr : Computes red) (t : Tapes k)
    (last : Bool) (p : Clocked.Controller) (e : Twice.State k)
    (hs : ClockedCode.goodCtrl p) (h : Twice.step ⟨.reduce last p,t⟩ = some e) :
    eval (code red (.reduce last p)) (halves (view t)) = (e.pc,halves (view e.t)) ∧ Good e := by
  simp only [Twice.step,done_eq] at h
  rw [code]
  cases hd : done p with
  | true =>
    cases last with
    | true =>
      simp only [hd,if_true] at h
      exact release_eval t e h
    | false =>
      simp only [hd,if_true,Bool.false_eq_true,if_false,Option.some.injEq] at h
      subst e
      exact ⟨rfl,trivial⟩
  | false =>
    simp only [hd,Bool.false_eq_true,if_false] at h
    obtain ⟨f,hf,rfl⟩ := Option.map_eq_some_iff.mp h
    exact ⟨reduction_eval red hr last t p f hs hf,
      ClockedCode.good_step last (Twice.readFixed t last p) f hs hf⟩

theorem correct (red : Reduction) (hr : Computes red) (s e : Twice.State k)
    (hs : Good s) (h : Twice.step s = some e) :
    eval (code red s.pc) (halves (view s.t)) = (e.pc,halves (view e.t)) ∧ Good e := by
  rcases s with ⟨p,t⟩
  cases p with
  | enter last q =>
    cases q with
    | halt => cases Option.some.inj h; exact ⟨rfl,trivial⟩
    | origin => exact enter_step t last .origin e h
    | sign => exact enter_step t last .sign e h
  | reduce last q => exact reduce_step red hr t last q e hs h
  | multiply p =>
    cases p <;> cases Option.some.inj h <;>
      first | exact ⟨rfl,trivial⟩ | exact ⟨product_eval t _,trivial⟩
  | emit p =>
    change (Output.step (Twice.readOutput t p)).map (Twice.inOutput t) = some e at h
    obtain ⟨f,hf,rfl⟩ := Option.map_eq_some_iff.mp h
    exact ⟨emit_eval t p f hf,trivial⟩

/-- The same native table executes one transition per physical tick,
preserving the arbitrary framed suffixes and host register. -/
theorem one [DecidableEq A] (red : Reduction) (hr : Computes red)
    (p : Side Slot ↪ Ports A) (base : Ports A → List Cell) (table : Labels L → Stmt A L S)
    (pc : Control → Labels L) (s e : Twice.State k)
    (install : table (pc s.pc) = CursorCode.compile p (route id pc (code red s.pc)))
    (hs : Good s) (h : Twice.step s = some e)
    (tail : Ports A → List Symbol) (safe : ∀ j, CursorCode.Fence (tail (p j))) (host : S) :
    Runs (Turing.TM2.step table)
      (⟨some (pc s.pc),(none,host),CursorCode.memory (image p base (halves (view s.t))) tail⟩ : Config A L S)
      ⟨some (pc e.pc),(none,host),CursorCode.memory (image p base (halves (view e.t))) tail⟩ 1 ∧ Good e := by
  obtain ⟨he,hg⟩ := correct red hr s e hs h
  refine ⟨step_of_eval p base table _ _ _ install _ _ ?_ tail safe host,hg⟩
  rw [jump_eval,he]


end CoconutDecember.PEJ11PositionMachineTime.J5Adapter.Native.TwiceCode

namespace CoconutDecember.PEJ11PositionMachineTime.J5Adapter.Native
open PEJ3ScoreTape (Cell Cursor)
open PEJ5WindowMachineTime.EntryMachine (Ports Labels Symbol Config Stmt)
open PEJ5WindowMachineTime.MachineCost (Runs)
open PEJ5WindowMachineTime.RowPrecisionMachine (readyBank)
open PEJ5FramedRowAndCache (fractionOf)
open PEJ5WindowMachineTime (Recognizer position windowLength)
variable {A L S : Type}

namespace Row
set_option synthInstance.maxSize 512
attribute [local instance] lane_finite label_finite

abbrev Bank := Fin 7 ⊕ Side Lane
abbrev Control := Address ⊕ Bool

def scheduler : Fin 7 ↪ Ports Bank :=
  ⟨fun i => .inr (.inl i),fun _ _ h => Sum.inl.inj (Sum.inr.inj h)⟩

def privateBank : Side Lane ↪ Ports Bank :=
  ⟨fun u => .inr (.inr u),fun _ _ h => Sum.inr.inj (Sum.inr.inj h)⟩

theorem separate (u : Side Lane) (j : Fin 7) : privateBank u ≠ scheduler j := by
  intro h; cases h

def address (j : Address) : Labels Control := .inr (.inl j)
def resume : Labels Control := .inr (.inr true)
def fault : Labels Control := .inr (.inr false)

theorem finite_host : Finite (Ports Bank) ∧ Finite (Labels Control) ∧
    Finite (PEJ5WindowMachineTime.EntryMachine.Register Unit) := by
  exact ⟨inferInstance,inferInstance,inferInstance⟩

noncomputable def standalone (body : Body) (ok : Works body) (B C : ℚ) :
    Labels Control → Stmt Bank Control Unit
  | .inr (.inl j) => block body ok B C scheduler privateBank separate address resume fault j
  | _ => .halt

variable {d depth : ℕ} {net : Fin depth → I4.LayerWeights d}

def Specification [DecidableEq A] (cfg : Recognizer net) (B : ℚ)
    (ports : Fin 7 ↪ Ports A) (p : Side Lane ↪ Ports A)
    (begin done : Labels L) (table : Labels L → Stmt A L S)
    (w : List Bool) (H i : ℕ) (host : S) (ambient : Ports A → List Symbol) : Prop :=
  let q := J5.rowPrecision cfg.a cfg.k0 w.length (i+1)
  let src := readyBank ports begin host ambient (w.length+i+3) cfg.a i q
  let C := fixedC cfg B
  ∃ ref dest ticks, (position cfg w).evaluate cfg.a cfg.k0 w.length i = some ref ∧
    Runs (Turing.TM2.step table) src ⟨some done,(none,host),dest⟩ ticks ∧
    Returns p (fractionOf ref.offset) src.stk dest ∧
    ticks ≤ bound B C i q ∧
    ticks ≤ coefficient B C * bitBudget cfg w H ^ 5 ∧
    (cfg.k0 = 2 → ticks ≤ quadraticCoefficient B C cfg.a * windowLength w H ^ 10)

theorem installed_window [DecidableEq A] (body : Body) (ok : Works body)
    (cfg : Recognizer net) (B : ℚ) (hB : 1 < B) (mode : cfg.encoding = .geometric B)
    (ports : Fin 7 ↪ Ports A) (p : Side Lane ↪ Ports A) (sep : ∀ u j, p u ≠ ports j)
    (addr : Address → Labels L) (done bad : Labels L) (table : Labels L → Stmt A L S)
    (compiled : ∀ j, table (addr j) = block body ok B (fixedC cfg B) ports p sep addr done bad j)
    (w : List Bool) (H i : ℕ) (hi : i < windowLength w H) (host : S) (ambient : Ports A → List Symbol) :
    Specification cfg B ports p (addr entry) done table w H i host ambient := by
  obtain ⟨ref,dest,n,he,hr,hb,hout⟩ := install_runs body ok B (fixedC cfg B) hB (fixedC_pos cfg B)
    ports p sep addr done bad table compiled host ambient (w.length+i+3) cfg.a cfg.k0 w.length i
  rw [← fixed_position cfg B mode w] at he
  exact ⟨ref,dest,n,he,hr,hout,hb,
    hb.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (input_le_bits cfg w H i hi) _)),
    fun hk => hb.trans (theorem2_clock cfg w H i B _ hk hi)⟩

theorem theorem2_sum (cfg : Recognizer net) (w : List Bool) (H : ℕ) (B C : ℚ)
    (hk : cfg.k0 = 2) :
    (∑ i ∈ Finset.range (windowLength w H),
      bound B C i (J5.rowPrecision cfg.a cfg.k0 w.length (i+1))) ≤
      quadraticCoefficient B C cfg.a * windowLength w H ^ 11 := by
  apply le_trans (Finset.sum_le_sum (g := fun _ => quadraticCoefficient B C cfg.a * windowLength w H^10)
    (fun i hi => theorem2_clock cfg w H i B C hk (Finset.mem_range.mp hi)))
  simp only [Finset.sum_const,Finset.card_range,smul_eq_mul]
  exact le_of_eq (by ring)

end Row
end CoconutDecember.PEJ11PositionMachineTime.J5Adapter.Native

namespace CoconutDecember.PEJ11PositionMachineTime.Twice

open PEJ3ScoreTape (Cell Cursor encodeWord)
open PEJ3PhysicalHorner
open PEJ3FixedTape.Threshold (unsigned buffer)
open PEJ3PhysicalDivider.Prepare (ready)
open PEJ3BitSubtract (value)
open PEJ3BitMultiply (mul)
open PEJ3WeightEncode (encode encode_value)
open PEJ11PhysicalReduction
open PEJ11PositionMachine.Series
open PEJ3CacheRoundCodes (encodeRational)
open PEJ5FramedRowAndCache (fractionOf)
open PEJ5WindowMachineTime.MachineCost (Runs)
variable {k : ℕ}


namespace Boundary

private def takeWord : List Cell → List Cell
  | [] => []
  | .stop :: _ => [.stop]
  | a :: xs => a :: takeWord xs

private def capture (s : State 1) : List Cell × List Cell :=
  (takeWord s.t.first.num.right,takeWord s.t.first.den.right)

private def observe : ℕ → Pipeline 1 → ℕ → (List Cell × List Cell) →
    Option ((List Cell × List Cell) × List Cell × Bool × ℕ)
  | _,.after ⟨.emit .halt,t⟩ _,n,mid => some (mid,t.output.right,t.side 0 == ⟨[.endRows],[.bit false]⟩,n)
  | 0,_,_,_ => none
  | m+1,c,n,mid => do
    let keep := match c with
      | .after ⟨.multiply (.loadAcc .origin),t⟩ _ => capture ⟨.multiply (.loadAcc .origin),t⟩
      | _ => mid
    let d ← tick c
    observe m d (n+1) keep

private def test (B C : ℚ) (i q limit : ℕ) :=
  let row := unsigned (encode i) [] []
  let prec := Precision.Unary.frame (encode q) [] []
  observe limit (initial B C row prec ⟨[],[]⟩ (fun _ => ⟨[.endRows],[.bit false]⟩)) 0 ([],[])

private def sample (n d : ℕ) (r : ℚ) (ticks : ℕ) :=
  some ((Cell.origin::encodeWord (false,encode n),Cell.origin::encodeWord (false,encode d)),
    encodeRational (fractionOf r),true,ticks)

#guard test 3 (1/32) 0 0 3536 == sample 1 1 0 3536
#guard test 3 (1/16) 2 1 9068 == none
#guard test 3 (1/16) 2 1 9069 == sample 13 12 (-(13/6)) 9069
#guard test (3/2) 1 1 4 23334 == sample 152 375 (-(152/375)) 23334
#guard test (3/2) (1/32) 0 0 2019 == sample 0 1 0 2019

end Boundary

end CoconutDecember.PEJ11PositionMachineTime.Twice

namespace CoconutDecember.PEJ11PositionMachineTime.J5Adapter.Native
open PEJ3ScoreTape (Cell Cursor)
open PEJ5WindowMachineTime.EntryMachine (Ports Labels Symbol Config Stmt)
open PEJ5WindowMachineTime.MachineCost (Runs)
open PEJ5WindowMachineTime.RowPrecisionMachine (readyBank)
open PEJ5FramedRowAndCache (fractionOf)
open PEJ5WindowMachineTime (Recognizer position windowLength)
variable {A L S : Type}

namespace Row
set_option synthInstance.maxSize 512
attribute [local instance] lane_finite label_finite

local instance : DecidableEq Bank := inferInstance
open PEJ5FramedOnlineEvaluator (Position)
variable {d depth : ℕ} {net : Fin depth → I4.LayerWeights d}

theorem concrete (body : Body) (ok : Works body) (B C : ℚ) (hB : 1 < B) (hC : 0 < C)
    (ambient : Ports Bank → List Symbol) (b a k0 len i : ℕ) :
    let q := J5.rowPrecision a k0 len (i+1)
    let src := readyBank scheduler (address entry) () ambient b a i q
    ∃ ref dest ticks,
      (Position.geometric B C).evaluate a k0 len i = some ref ∧
      Runs (Turing.TM2.step (standalone body ok B C)) src ⟨some resume,(none,()),dest⟩ ticks ∧
      ticks ≤ bound B C i q ∧ Returns privateBank (fractionOf ref.offset) src.stk dest :=
  install_runs body ok B C hB hC scheduler privateBank separate address resume fault (standalone body ok B C) (fun _ => rfl)
    () ambient b a k0 len i

theorem concrete_window (body : Body) (ok : Works body)
    (cfg : Recognizer net) (B : ℚ) (hB : 1 < B) (mode : cfg.encoding = .geometric B)
    (w : List Bool) (H i : ℕ) (hi : i < windowLength w H) (ambient : Ports Bank → List Symbol) :
    Specification cfg B scheduler privateBank (address entry) resume (standalone body ok B (fixedC cfg B))
      w H i () ambient :=
  installed_window body ok cfg B hB mode scheduler privateBank separate address resume fault _ (fun _ => rfl)
    w H i hi () ambient

/-- All seven live scheduler channels, in particular the original position
and precision, remain on their own ports with precisely their original tails. -/
theorem scheduler_preserved (ports : Fin 7 ↪ Ports A) (p : Side Lane ↪ Ports A)
    (sep : ∀ u j, p u ≠ ports j) (w : PEJ3CacheRoundCodes.RationalWord)
    (src dest : Ports A → List Symbol) (hr : Returns p w src dest) :
    ∀ j, dest (ports j) = src (ports j) :=
  fun j => hr.2.1 _ (fun u => (sep u j).symm)

theorem total_clock (cfg : Recognizer net) (w : List Bool) (H : ℕ) (B C : ℚ)
    (times : ℕ → ℕ) (ht : ∀ i < windowLength w H,
      times i ≤ bound B C i (J5.rowPrecision cfg.a cfg.k0 w.length (i+1))) :
    (∑ i ∈ Finset.range (windowLength w H),times i) ≤
      coefficient B C * windowLength w H * bitBudget cfg w H ^ 5 ∧
    (cfg.k0 = 2 → (∑ i ∈ Finset.range (windowLength w H),times i) ≤
      quadraticCoefficient B C cfg.a * windowLength w H ^ 11) := by
  constructor
  · have h (i : ℕ) (hi : i ∈ Finset.range (windowLength w H)) :
        times i ≤ coefficient B C * bitBudget cfg w H ^ 5 :=
      (ht i (Finset.mem_range.mp hi)).trans (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_left (input_le_bits cfg w H i (Finset.mem_range.mp hi)) 5))
    apply le_trans (Finset.sum_le_sum h)
    simp only [Finset.sum_const,Finset.card_range,smul_eq_mul]
    exact le_of_eq (by ring)
  · intro hk
    exact le_trans (Finset.sum_le_sum (fun i hi => ht i (Finset.mem_range.mp hi)))
      (theorem2_sum cfg w H B C hk)

end Row
end CoconutDecember.PEJ11PositionMachineTime.J5Adapter.Native

namespace CoconutDecember.PEJ11PositionMachineTime.J5Adapter.Native.ClockedCode

open PEJ3ScoreTape (Cell Cursor)
open PEJ11PhysicalReduction
open PEJ11PhysicalReduction.Clocked
open CursorCode (Instr)
open Function (update)
variable {T : Type}

def pair (a b : Cursor) : Fin 2 → Cursor := ![a,b]

@[local simp] private theorem left_at (a b : Cursor) : pair a b 0 = a := rfl
@[local simp] private theorem right_at (a b : Cursor) : pair a b 1 = b := rfl
@[local simp] private theorem left_set (a b c : Cursor) :
    update (pair a b) 0 c = pair c b := by funext i; fin_cases i <;> rfl
@[local simp] private theorem right_set (a b c : Cursor) :
    update (pair a b) 1 c = pair a c := by funext i; fin_cases i <;> rfl

def clone (pc : ClonePhase → T) : ClonePhase → Instr (Side (Fin 2)) T
  | .copy => peek 0 true fun
    | some (.bit b) => motion .right 0 (motion (.writeRight (.bit b)) 1 (.goto (pc .copy)))
    | _ => CursorCode.writeStay (1,true) .stop (.goto (pc .source))
  | .source => peek 0 false fun
    | some (.bit _) => motion .left 0 (.goto (pc .source))
    | _ => .goto (pc .destination)
  | .destination => peek 1 false fun
    | some (.bit _) => motion .left 1 (.goto (pc .destination))
    | _ => .goto (pc .done)
  | .done => .goto (pc .done)

theorem clone_eval (pc : ClonePhase → T) (s t : CloneState) (h : cloneTick s = some t) :
    eval (clone pc s.phase) (halves (pair s.src s.dst)) =
      (pc t.phase,halves (pair t.src t.dst)) := by
  rcases s with ⟨p,⟨l,r⟩,⟨u,v⟩⟩
  cases p with
  | copy =>
    cases r with
    | nil => contradiction
    | cons c s =>
      cases c <;> first
      | contradiction
      | obtain rfl := Option.some.inj h; simp [clone,motion_eval,move,eval,CursorCode.writeStay]
  | source =>
    cases l with
    | nil => contradiction
    | cons c s =>
      cases c <;> first
      | contradiction
      | obtain rfl := Option.some.inj h; simp [clone,motion_eval,move,eval]
  | destination =>
    cases u with
    | nil => contradiction
    | cons c s =>
      cases c <;> first
      | contradiction
      | obtain rfl := Option.some.inj h; simp [clone,motion_eval,move,eval]
  | done => contradiction

def collect (pc : NextDenominator.Phase → T) : NextDenominator.Phase → Instr (Side (Fin 2)) T
  | .copy nz => peek 0 false fun
    | some (.bit b) =>
      motion .left 0 (motion (.writeRight (.bit b)) 1 (.goto (pc (.copy (nz || b)))))
    | _ => CursorCode.writeStay (1,true) .stop (.goto (pc (.rewind nz)))
  | .rewind nz => peek 1 false fun
    | some (.bit _) => motion .left 1 (.goto (pc (.rewind nz)))
    | _ => .goto (pc (.done nz))
  | .done nz => .goto (pc (.done nz))

theorem collect_eval (pc : NextDenominator.Phase → T) (s t : NextDenominator.State 0)
    (h : NextDenominator.tick s = some t) :
    eval (collect pc s.phase) (halves (pair s.src s.dst)) =
      (pc t.phase,halves (pair t.src t.dst)) := by
  rcases s with ⟨p,⟨l,r⟩,⟨u,v⟩,side⟩
  cases p with
  | copy =>
    cases l with
    | nil => contradiction
    | cons c s =>
      cases c <;> first
      | contradiction
      | obtain rfl := Option.some.inj h; simp [collect,motion_eval,move,eval,CursorCode.writeStay]
  | rewind =>
    cases u with
    | nil => contradiction
    | cons c s =>
      cases c <;> first
      | contradiction
      | obtain rfl := Option.some.inj h; simp [collect,motion_eval,move,eval]
  | done => contradiction

def reverse (pc : RoundPhase → T) : Instr (Side (Fin 8)) T :=
  peek 0 true fun
    | some (.bit b) => motion .right 0 (.read true (2,false) fun _ =>
      .push (2,true) (.bit b) (.goto (pc .reverse)))
    | _ => .goto (pc (.prepare .copy))

def reset (i : Fin 8) (again next : T) : Instr (Side (Fin 8)) T :=
  peek i false fun
    | some (.bit _) => motion .left i (.goto again)
    | _ => .goto next

@[local simp] private theorem get0 (w : Workspace) : work w 0 = w.a := rfl
@[local simp] private theorem set0 (w : Workspace) (u : Cursor) :
    update (work w) 0 u = work {w with a := u} := by
  funext i; fin_cases i <;> rfl

@[local simp] private theorem get2 (w : Workspace) : work w 2 = w.copy := rfl
@[local simp] private theorem set2 (w : Workspace) (u : Cursor) :
    update (work w) 2 u = work {w with copy := u} := by
  funext i; fin_cases i <;> rfl

@[local simp] private theorem get7 (w : Workspace) : work w 7 = w.quotient := rfl
@[local simp] private theorem set7 (w : Workspace) (u : Cursor) :
    update (work w) 7 u = work {w with quotient := u} := by
  funext i; fin_cases i <;> rfl

theorem reverse_eval (pc : RoundPhase → T) (w : Workspace) (out : RState)
    (h : roundTick ⟨.reverse,w⟩ = some out) :
    eval (reverse pc) (halves (work w)) = (pc out.phase,halves (work out.w)) := by
  rcases w with ⟨⟨l,r⟩,b,c,d,e,f,g,k⟩
  cases r with
  | nil => contradiction
  | cons x xs =>
    cases x <;> first
    | contradiction
    | obtain rfl := Option.some.inj h; simp [reverse,motion_eval,move,eval]

theorem resetA_eval (pc : RoundPhase → T) (w : Workspace) (out : RState)
    (h : roundTick ⟨.resetInput,w⟩ = some out) :
    eval (reset 0 (pc .resetInput) (pc .resetQuotient)) (halves (work w)) =
      (pc out.phase,halves (work out.w)) := by
  rcases w with ⟨⟨l,r⟩,b,c,d,e,f,g,k⟩
  cases l with
  | nil => contradiction
  | cons x xs =>
    cases x <;> first
    | contradiction
    | obtain rfl := Option.some.inj h; simp [reset,motion_eval,move,eval]

theorem resetQ_eval (pc : RoundPhase → T) (w : Workspace) (out : RState)
    (h : roundTick ⟨.resetQuotient,w⟩ = some out) :
    eval (reset 7 (pc .resetQuotient) (pc (.route (.copy false)))) (halves (work w)) =
      (pc out.phase,halves (work out.w)) := by
  rcases w with ⟨a,b,c,d,e,f,g,⟨l,r⟩⟩
  cases l with
  | nil => contradiction
  | cons x xs =>
    cases x <;> first
    | contradiction
    | obtain rfl := Option.some.inj h; simp [reset,motion_eval,move,eval]

end CoconutDecember.PEJ11PositionMachineTime.J5Adapter.Native.ClockedCode

namespace CoconutDecember.PEJ11PositionMachineTime.J5Adapter.Native.ClockedCode.Driver

open PEJ3ScoreTape (Cell Cursor)
open PEJ11PhysicalReduction
open PEJ11PhysicalReduction.Clocked
open CursorCode (Instr)
open Function (update)
variable {T : Type}


def operand (num : Bool) : Fin 4 := if num then 0 else 1
def result (num : Bool) : Fin 4 := if num then 2 else 3
def destBank (num : Bool) : Fin 3 := if num then 1 else 2
def gcdHead (f : Bool) : Fin 8 := if f then 1 else 0

def saveWire (num : Bool) : Fin 2 → Slot
  | 0 => .inl (operand num)
  | _ => .inr (0,gcdHead (!num))

def gcdWire (j : Fin 8) : Slot := .inr (0,j)

/-- Each division uses the physical gcd cursor, accounting for the
orientation of the last Euclidean round. The inactive station retains
its own two operand tapes. -/
def qWire (num f : Bool) : Option (Fin 8) → Slot
  | none => .inl (result num)
  | some 0 => .inl (operand num)
  | some 1 => .inr (0,gcdHead f)
  | some j => .inr (destBank num,j)

def qUnwire : Slot → Option (Fin 8)
  | .inl 0 | .inl 1 => some 0
  | .inl _ => none
  | .inr (0,_) => some 1
  | .inr (_,j) => some j

def qData (s : QState) : Option (Fin 8) → Cursor
  | none => s.out
  | some i => work s.w i

theorem saveInj (num : Bool) : Function.Injective (saveWire num) := by
  intro i j h
  fin_cases i <;> fin_cases j <;> first | rfl | cases h

theorem gcdInj : Function.Injective gcdWire := by
  intro i j h; simpa [gcdWire] using h

theorem qInj (num f : Bool) : Function.Injective (qWire num f) := by
  have h : Function.LeftInverse qUnwire (qWire num f) := by
    intro i
    cases i with
    | none => cases num <;> rfl
    | some i => cases num <;> fin_cases i <;> rfl
  exact h.injective

private theorem keepA (w : Workspace) (a : Cursor) (i : Fin 8) (hi : i ≠ 0) :
    work w i = work {w with a := a} i := by
  fin_cases i <;> first | exact (hi rfl).elim | rfl

private theorem keepB (w : Workspace) (b : Cursor) (i : Fin 8) (hi : i ≠ 1) :
    work w i = work {w with b := b} i := by
  fin_cases i <;> first | exact (hi rfl).elim | rfl

private theorem keepOperands (w d : Workspace) (i : Fin 8) (hi : i = 0 ∨ i = 1) :
    work w i = work {d with a := w.a,b := w.b} i := by
  rcases hi with rfl|rfl <;> rfl

theorem saveBefore (num : Bool) (p : ClonePhase) (s : Store) (i : Fin 2) :
    let a := saveView num p s
    store s (saveWire num i) = pair a.src a.dst i := by
  cases num <;> fin_cases i <;> rfl

theorem saveAfter (num : Bool) (s : Store) (e : CloneState) (i : Fin 2) :
    view (inSave num s e) (saveWire num i) = pair e.src e.dst i := by
  cases num <;> fin_cases i <;> rfl

theorem saveRest (num : Bool) (s : Store) (e : CloneState) (j : Slot)
    (h : ∀ i, saveWire num i ≠ j) : store s j = view (inSave num s e) j := by
  rcases j with (j|⟨r,j⟩)
  · cases num <;> fin_cases j <;> first | rfl | exact (h 0 rfl).elim
  · fin_cases r
    · cases num
      · exact keepB s.gcdBank e.dst j (by intro hj; subst j; exact h 1 rfl)
      · exact keepA s.gcdBank e.dst j (by intro hj; subst j; exact h 1 rfl)
    · cases num <;> rfl
    · cases num <;> rfl

theorem gcdRest (s : Store) (e : EState) (j : Slot)
    (h : ∀ i, gcdWire i ≠ j) : store s j = view (inEuclid s e) j := by
  rcases j with (j|⟨r,j⟩)
  · rfl
  · fin_cases r
    · exact (h j rfl).elim
    · rfl
    · rfl

theorem qBefore (num f : Bool) (p : QPhase) (s : Store) (i : Option (Fin 8)) :
    store s (qWire num f i) = qData (outputView num f p s) i := by
  cases i with
  | none => cases num <;> rfl
  | some i => cases num <;> fin_cases i <;> first | rfl | cases f <;> rfl

theorem qAfter (num f : Bool) (s : Store) (e : QState) (i : Option (Fin 8)) :
    view (inOutput num f s e) (qWire num f i) = qData e i := by
  cases i with
  | none => cases num <;> rfl
  | some i => cases num <;> fin_cases i <;> first | rfl | cases f <;> rfl

private theorem outsideQ (num f : Bool) (j : Fin 8)
    (h : ∀ i, qWire num f i ≠ .inr (destBank num,j)) : j = 0 ∨ j = 1 := by
  fin_cases j
  · exact .inl rfl
  · exact .inr rfl
  · exact (h (some 2) rfl).elim
  · exact (h (some 3) rfl).elim
  · exact (h (some 4) rfl).elim
  · exact (h (some 5) rfl).elim
  · exact (h (some 6) rfl).elim
  · exact (h (some 7) rfl).elim

theorem qRest (num f : Bool) (s : Store) (e : QState) (j : Slot)
    (h : ∀ i, qWire num f i ≠ j) : store s j = view (inOutput num f s e) j := by
  rcases j with (j|⟨r,j⟩)
  · cases num <;> fin_cases j <;> first | rfl | exact (h none rfl).elim | exact (h (some 0) rfl).elim
  · fin_cases r
    · cases f
      · have a := keepA s.gcdBank e.w.b j (by intro hj; subst j; exact h (some 1) rfl)
        cases num <;> exact a
      · have b := keepB s.gcdBank e.w.b j (by intro hj; subst j; exact h (some 1) rfl)
        cases num <;> exact b
    · cases num
      · rfl
      · exact keepOperands s.numeratorBank e.w j (outsideQ true f j h)
    · cases num
      · exact keepOperands s.denominatorBank e.w j (outsideQ false f j h)
      · rfl

end CoconutDecember.PEJ11PositionMachineTime.J5Adapter.Native.ClockedCode.Driver

namespace CoconutDecember.PEJ11PositionMachineTime.J5Adapter.Native.ClockedCode.Driver

open PEJ3ScoreTape (Cell Cursor)
open PEJ11PhysicalReduction
open PEJ11PhysicalReduction.Clocked
open CursorCode (Instr)
open Function (update)
variable {T : Type}




abbrev GcdOp (T : Type) := (RoundPhase → Bool → T) → RoundPhase → Bool → Instr (Side (Fin 8)) T
abbrev QuotOp (T : Type) := Bool → (QPhase → T) → QPhase → Instr (Side (Option (Fin 8))) T

def GcdSpec (op : GcdOp T) : Prop :=
  ∀ (pc : RoundPhase → Bool → T) (s t : EState), euclidTick s = some t →
    eval (op pc s.phase s.flipped) (halves (work s.tapes)) = (pc t.phase t.flipped,halves (work t.tapes))

def QuotSpec (op : QuotOp T) : Prop :=
  ∀ (neg : Bool) (pc : QPhase → T) (s t : QState), goodQ s.phase → quotientTick neg s = some t →
    eval (op neg pc s.phase) (halves (qData s)) = (pc t.phase,halves (qData t))

def saveOp (pc : Controller → T) (num : Bool) (p : ClonePhase) : Instr (Side Slot) T :=
  route (sides (saveWire num)) id (clone (fun a => pc (.clone num a)) p)

def gcdOp (g : GcdOp T) (pc : Controller → T) (p : RoundPhase) (f : Bool) : Instr (Side Slot) T :=
  route (sides gcdWire) id (g (fun a b => pc (.gcd a b)) p f)

def quotOp (q : QuotOp T) (neg : Bool) (pc : Controller → T)
    (num f : Bool) (p : QPhase) : Instr (Side Slot) T :=
  route (sides (qWire num f)) id (q (num && neg) (fun a => pc (.quotient num f a)) p)

theorem saveOp_eval (pc : Controller → T) (num : Bool) (p : ClonePhase) (s : Store) (e : FixedState)
    (h : (cloneTick (saveView num p s)).map (inSave num s) = some e) :
    eval (saveOp pc num p) (halves (store s)) = (pc e.ctrl,halves (view e)) := by
  obtain ⟨d,hd,rfl⟩ := Option.map_eq_some_iff.mp h
  have hv := clone_eval (fun a => pc (.clone num a)) (saveView num p s) d hd
  have he : (saveView num p s).phase = p := by cases num <;> rfl
  rw [he] at hv
  exact route_cursors (saveWire num) (saveInj num) id _ _ _ _ _
    (saveBefore num p s) (saveAfter num s d) (saveRest num s d) _ hv

theorem gcdOp_eval (g : GcdOp T) (hg : GcdSpec g) (pc : Controller → T)
    (p : RoundPhase) (f : Bool) (s : Store) (e : FixedState)
    (h : (euclidTick ⟨p,f,s.gcdBank⟩).map (inEuclid s) = some e) :
    eval (gcdOp g pc p f) (halves (store s)) = (pc e.ctrl,halves (view e)) := by
  obtain ⟨d,hd,rfl⟩ := Option.map_eq_some_iff.mp h
  have hv := hg (fun a b => pc (.gcd a b)) ⟨p,f,s.gcdBank⟩ d hd
  exact route_cursors gcdWire gcdInj id _ (work s.gcdBank) (work d.tapes) _ _
    (fun _ => rfl) (fun _ => rfl) (gcdRest s d) _ hv

theorem quotOp_eval (q : QuotOp T) (hq : QuotSpec q) (neg : Bool) (pc : Controller → T)
    (num f : Bool) (p : QPhase) (s : Store) (e : FixedState) (hs : goodQ p)
    (h : (quotientTick (num && neg) (outputView num f p s)).map (inOutput num f s) = some e) :
    eval (quotOp q neg pc num f p) (halves (store s)) = (pc e.ctrl,halves (view e)) := by
  obtain ⟨d,hd,rfl⟩ := Option.map_eq_some_iff.mp h
  have he : (outputView num f p s).phase = p := by cases num <;> rfl
  have hv := hq (num && neg) (fun a => pc (.quotient num f a)) (outputView num f p s) d (he.symm ▸ hs) hd
  rw [he] at hv
  exact route_cursors (qWire num f) (qInj num f) id _ _ _ _ _
    (qBefore num f p s) (qAfter num f s d) (qRest num f s d) _ hv

def code (g : GcdOp T) (q : QuotOp T) (neg : Bool) (pc : Controller → T) :
    Controller → Instr (Side Slot) T
  | .clone true .done => .goto (pc (.clone false .copy))
  | .clone false .done => .goto (pc (.gcd .reverse false))
  | .clone num p => saveOp pc num p
  | .gcd (.done false) f => .goto (pc (.quotient true f (.division .reverse)))
  | .gcd p f => gcdOp g pc p f
  | .quotient true f (.trim .halt) => .goto (pc (.quotient false f (.division .reverse)))
  | .quotient num f p => quotOp q neg pc num f p

theorem correct (g : GcdOp T) (q : QuotOp T) (hg : GcdSpec g) (hq : QuotSpec q)
    (neg : Bool) (pc : Controller → T) (s e : FixedState) (hs : Good s)
    (h : fixedTick neg s = some e) :
    eval (code g q neg pc s.ctrl) (halves (view s)) = (pc e.ctrl,halves (view e)) := by
  rcases s with ⟨p,t⟩
  cases p with
  | clone num p =>
    cases p with
    | done => cases num <;> cases Option.some.inj h <;> rfl
    | copy => cases num <;> exact saveOp_eval pc _ .copy t e h
    | source => cases num <;> exact saveOp_eval pc _ .source t e h
    | destination => cases num <;> exact saveOp_eval pc _ .destination t e h
  | gcd p f =>
    cases p with
    | done b =>
      cases b
      · cases Option.some.inj h; rfl
      · exact gcdOp_eval g hg pc (.done true) f t e h
    | _ => exact gcdOp_eval g hg pc _ f t e h
  | quotient num f p =>
    cases p with
    | trim l =>
      cases l with
      | halt =>
        cases num
        · contradiction
        · cases Option.some.inj h; rfl
      | origin => cases num <;> exact quotOp_eval q hq neg pc _ f (.trim .origin) t e hs h
      | sign => cases num <;> exact quotOp_eval q hq neg pc _ f (.trim .sign) t e hs h
      | right => cases num <;> exact quotOp_eval q hq neg pc _ f (.trim .right) t e hs h
      | zeros => cases num <;> exact quotOp_eval q hq neg pc _ f (.trim .zeros) t e hs h
      | mark => cases num <;> exact quotOp_eval q hq neg pc _ f (.trim .mark) t e hs h
      | home => cases num <;> exact quotOp_eval q hq neg pc _ f (.trim .home) t e hs h
      | reject => cases num <;> exact quotOp_eval q hq neg pc _ f (.trim .reject) t e hs h
    | division p => cases num <;> exact quotOp_eval q hq neg pc _ f (.division p) t e hs h
    | collect p => cases num <;> exact quotOp_eval q hq neg pc _ f (.collect p) t e hs h
    | origin => cases num <;> exact quotOp_eval q hq neg pc _ f .origin t e hs h


end CoconutDecember.PEJ11PositionMachineTime.J5Adapter.Native.ClockedCode.Driver

namespace CoconutDecember.PEJ11PositionMachineTime.J5Adapter.Native.PrepareCode

open PEJ3ScoreTape (Cell Cursor)
open PEJ3PhysicalDivider.Prepare (Phase Config tick)
open PEJ11PhysicalReduction (ops)
open CursorCode (Instr)
open Function (update)
variable {T : Type}

def bank (s d w t r : Cursor) : Fin 5 → Cursor := ![s,d,w,t,r]

def view (c : Config) : Fin 5 → Cursor := bank c.source c.denominator c.wide c.trial c.remainder

section
variable (s d w t r x : Cursor)

private theorem get0 : bank s d w t r 0 = s := rfl
private theorem set0 : update (bank s d w t r) 0 x = bank x d w t r := by
  funext j
  fin_cases j <;> rfl

private theorem get1 : bank s d w t r 1 = d := rfl
private theorem set1 : update (bank s d w t r) 1 x = bank s x w t r := by
  funext j
  fin_cases j <;> rfl

private theorem get2 : bank s d w t r 2 = w := rfl
private theorem set2 : update (bank s d w t r) 2 x = bank s d x t r := by
  funext j
  fin_cases j <;> rfl

private theorem get3 : bank s d w t r 3 = t := rfl
private theorem set3 : update (bank s d w t r) 3 x = bank s d w x r := by
  funext j
  fin_cases j <;> rfl

private theorem get4 : bank s d w t r 4 = r := rfl
private theorem set4 : update (bank s d w t r) 4 x = bank s d w t x := by
  funext j
  fin_cases j <;> rfl

end

private abbrev Op (T : Type) := Instr (Side (Fin 5)) T

private def three (what : Cell) (next : Op T) : Op T :=
  motion (.writeRight what) 1 (motion (.writeRight what) 2 (motion (.writeRight what) 3 next))

private def previous (pc : Phase → ℕ → T) (after : Phase) (reads : ℕ) : Op T :=
  let bad := Instr.goto (pc .reject reads)
  peek 1 false fun
    | none => bad
    | some _ => peek 2 false fun
      | none => bad
      | some _ => peek 3 false fun
        | none => bad
        | some _ => motion .left 1 (motion .left 2 (motion .left 3 (.goto (pc after (reads+3)))))

/-- The divider prepends a high guard at the source stop and returns its
three work heads together. On a short left stack, none of the three moves
is committed. The continuation receives the physical traffic count. -/
def code (pc : Phase → ℕ → T) : Phase → Op T
  | .copy => peek 0 true fun
    | some (.bit b) => motion .right 0 (motion (.writeRight (.bit b)) 1
        (motion (.writeRight (.bit false)) 2 (motion (.writeRight (.bit false)) 3
          (motion (.writeRight (.bit false)) 4 (.goto (pc .copy 10))))))
    | some .stop => three (.bit false) (.goto (pc .putStops 7))
    | _ => .goto (pc .reject 1)
  | .putStops => three .stop (.goto (pc .backStop 6))
  | .backStop => previous pc .backGuard 0
  | .backGuard => previous pc .back 0
  | .back => peek 0 false fun
    | some _ => motion .left 0 (.goto (pc .inspect 1))
    | none => .goto (pc .reject 0)
  | .inspect => peek 0 true fun
    | some (.bit _) => previous pc .back 1
    | some .origin => motion .right 0 (.goto (pc .halt 2))
    | _ => .goto (pc .reject 1)
  | .halt => .goto (pc .halt 0)
  | .reject => .goto (pc .reject 0)

local macro "prepare_result" : tactic =>
  `(tactic| (simp only [view,code,three,previous,peek_left,peek_right,get0,get1,get2,get3,get4,
      set0,set1,set2,set3,set4,List.head?_cons,List.head?_nil,motion_eval,eval,move] <;> rfl))

set_option maxHeartbeats 750000 in
theorem correct (pc : Phase → ℕ → T) (c : Config) :
    let n := tick c
    eval (code pc c.phase) (halves (view c)) = (pc n.1.phase (ops n.2),halves (view n.1)) := by
  rcases c with ⟨p,⟨a,b⟩,⟨d,g⟩,⟨w,k⟩,⟨t,u⟩,r⟩
  cases p with
  | copy =>
    cases b with
    | nil => prepare_result
    | cons c => cases c <;> prepare_result
  | putStops => prepare_result
  | backStop | backGuard => cases d <;> cases w <;> cases t <;> prepare_result
  | back => cases a <;> prepare_result
  | inspect =>
    cases b with
    | nil => prepare_result
    | cons c =>
      cases c with
      | bit => cases d <;> cases w <;> cases t <;> prepare_result
      | _ => prepare_result
  | halt | reject => rfl

end CoconutDecember.PEJ11PositionMachineTime.J5Adapter.Native.PrepareCode

namespace CoconutDecember.PEJ11PositionMachineTime.J5Adapter.Native.LoopCode

open PEJ3ScoreTape (Cell Cursor)
open PEJ3PhysicalDivider (column)
open PEJ11PhysicalReduction.Clocked (Phase State tick)
open CursorCode (Instr)
open Function (update)
variable {T : Type}

def bank (n w d t r q : Cursor) : Fin 6 → Cursor := ![n,w,d,t,r,q]

def view (s : State) : Fin 6 → Cursor :=
  bank s.tape.numerator s.tape.wide s.tape.denominator s.tape.trial s.tape.remainder s.tape.quotient

section
variable (n w d t r q x : Cursor)

private theorem get0 : bank n w d t r q 0 = n := rfl
private theorem set0 : update (bank n w d t r q) 0 x = bank x w d t r q := by
  funext j
  fin_cases j <;> rfl

private theorem get1 : bank n w d t r q 1 = w := rfl
private theorem set1 : update (bank n w d t r q) 1 x = bank n x d t r q := by
  funext j
  fin_cases j <;> rfl

private theorem get2 : bank n w d t r q 2 = d := rfl
private theorem set2 : update (bank n w d t r q) 2 x = bank n w x t r q := by
  funext j
  fin_cases j <;> rfl

private theorem get3 : bank n w d t r q 3 = t := rfl
private theorem set3 : update (bank n w d t r q) 3 x = bank n w d x r q := by
  funext j
  fin_cases j <;> rfl

private theorem get4 : bank n w d t r q 4 = r := rfl
private theorem set4 : update (bank n w d t r q) 4 x = bank n w d t x q := by
  funext j
  fin_cases j <;> rfl

private theorem get5 : bank n w d t r q 5 = q := rfl
private theorem set5 : update (bank n w d t r q) 5 x = bank n w d t r x := by
  funext j
  fin_cases j <;> rfl

end

private abbrev Op (T : Type) := Instr (Side (Fin 6)) T

private def sweep (src : Fin 6) (again : T) (done : Op T) : Op T :=
  peek src false fun
    | some (.bit _) => motion .left src (.goto again)
    | _ => done

private def subtract (pc : Phase → T) (b : Bool) : Op T :=
  peek 1 true fun x => peek 2 true fun y =>
    match x,y with
    | some (.bit a),some (.bit d) =>
      let c := column a d b
      motion .right 1 (motion .right 2
        (motion (.writeRight (.bit c.1)) 3 (.goto (pc (.delay .subtract c.2)))))
    | some .stop,some .stop => .goto (pc (.delay .dropGuard b))
    | _,_ => .goto (pc (.delay .reject b))

/-- Each subtraction column takes a transition followed by a delay.
The borrow bit selects the old wide word or the trial difference for
the next remainder. The quotient head advances only after the reset. -/
def code (pc : Phase → T) : Phase → Op T
  | .read => peek 0 true fun
    | some (.bit b) => motion .right 0 (motion (.writeRight (.bit b)) 1 (.goto (pc .feed)))
    | _ => .goto (pc .done)
  | .feed => peek 4 false fun
    | some (.bit b) => motion .left 4 (motion (.writeRight (.bit b)) 1 (.goto (pc .feed)))
    | _ => .goto (pc .rewind)
  | .rewind => sweep 1 (pc .rewind) (.goto (pc (.column .subtract false)))
  | .delay l b => .goto (pc (.column l b))
  | .column .halt b => .goto (pc (.resetWide b))
  | .column .reject b => .goto (pc (.column .reject b))
  | .column .subtract b => subtract pc b
  | .column .dropGuard b => peek (if b then 1 else 3) false fun
    | some (.bit _) => motion .left (if b then 1 else 3) (.goto (pc (.column .copy b)))
    | _ => .goto (pc (.column .reject b))
  | .column .copy b => peek (if b then 1 else 3) false fun
    | some (.bit a) => motion .left (if b then 1 else 3)
        (motion (.writeRight (.bit a)) 4 (.goto (pc (.column .copy b))))
    | some .origin => .goto (pc (.column .halt b))
    | _ => .goto (pc (.column .reject b))
  | .resetWide b => sweep 1 (pc (.resetWide b)) (.goto (pc (.resetDen b)))
  | .resetDen b => sweep 2 (pc (.resetDen b)) (.goto (pc (.resetTrial b)))
  | .resetTrial b => sweep 3 (pc (.resetTrial b))
      (motion (.writeRight (.bit (!b))) 5 (.goto (pc .read)))
  | .done => .goto (pc .done)

local macro "loop_result" : tactic =>
  `(tactic| (simp only [view,code,subtract,sweep,peek_left,peek_right,get0,get1,get2,get3,get4,get5,
      set0,set1,set2,set3,set4,set5,List.head?_cons,List.head?_nil,motion_eval,eval,move,if_true,
      if_false,Bool.false_eq_true] <;> rfl))

set_option maxHeartbeats 2000000 in
theorem correct (pc : Phase → T) (s t : State) (h : tick s = some t) :
    eval (code pc s.phase) (halves (view s)) = (pc t.phase,halves (view t)) := by
  rcases s with ⟨p,⟨⟨a,n⟩,⟨w,e⟩,⟨d,g⟩,⟨u,v⟩,⟨r,l⟩,q⟩⟩
  cases p with
  | read => cases n with
    | nil => contradiction
    | cons c => cases c <;> first | contradiction | (cases h; loop_result)
  | feed => cases r with
    | nil => contradiction
    | cons c => cases c <;> first | contradiction | (cases h; loop_result)
  | rewind | resetWide => cases w with
    | nil => contradiction
    | cons c => cases c <;> first | contradiction | (cases h; loop_result)
  | resetDen => cases d with
    | nil => contradiction
    | cons c => cases c <;> first | contradiction | (cases h; loop_result)
  | resetTrial => cases u with
    | nil => contradiction
    | cons c => cases c <;> first | contradiction | (cases h; loop_result)
  | delay => cases h; rfl
  | done => contradiction
  | column lab b =>
    cases lab with
    | halt => cases h; rfl
    | reject => contradiction
    | subtract =>
      cases h
      cases e with
      | nil => loop_result
      | cons c e =>
        cases c <;> cases g with
        | nil => loop_result
        | cons y => cases y <;> loop_result
    | dropGuard | copy =>
      cases h
      cases b with
      | true => cases w with
        | nil => loop_result
        | cons c => cases c <;> loop_result
      | false => cases u with
        | nil => loop_result
        | cons c => cases c <;> loop_result

end CoconutDecember.PEJ11PositionMachineTime.J5Adapter.Native.LoopCode

namespace CoconutDecember.PEJ11PositionMachineTime.J5Adapter.Native.ClockedCode

open PEJ3ScoreTape (Cell Cursor)
open PEJ11PhysicalReduction
open PEJ11PhysicalReduction.Clocked
open CursorCode (Instr)
open Function (update)
variable {T : Type}

private def prep : Fin 5 → Fin 8 := ![1,3,4,5,6]
private def bodyMap : Fin 6 → Fin 8 := ![2,4,3,5,6,7]
private def dest : Fin 2 → Fin 8 := ![6,0]

private theorem prep_inj : Function.Injective prep := by
  intro i j h; fin_cases i <;> fin_cases j <;> first | rfl | contradiction
private theorem body_inj : Function.Injective bodyMap := by
  intro i j h; fin_cases i <;> fin_cases j <;> first | rfl | contradiction
private theorem dest_inj : Function.Injective dest := by
  intro i j h; fin_cases i <;> fin_cases j <;> first | rfl | contradiction

private def prepCode (pc : RoundPhase → T) (p : PEJ3PhysicalDivider.Prepare.Phase) :=
  Native.route (sides prep) id (PrepareCode.code (fun q n => pc (delay q (n-1))) p)
private def bodyCode (pc : RoundPhase → T) (p : Clocked.Phase) :=
  Native.route (sides bodyMap) id (LoopCode.code (fun q => pc (.divide q)) p)
private def destCode (pc : RoundPhase → T) (p : NextDenominator.Phase) :=
  Native.route (sides dest) id (collect (fun q => pc (.route q)) p)

private theorem prep_eval (pc : RoundPhase → T) (p : PEJ3PhysicalDivider.Prepare.Phase)
    (w : Workspace) :
    let n := PEJ3PhysicalDivider.Prepare.tick (setup p w)
    eval (prepCode pc p) (halves (work w)) =
      (pc (delay n.1.phase (ops n.2-1)),halves (work (fromPrep w n.1))) := by
  let n := PEJ3PhysicalDivider.Prepare.tick (setup p w)
  exact route_cursors prep prep_inj id (PrepareCode.code (fun j k => pc (delay j (k-1))) p)
    (PrepareCode.view (setup p w)) (PrepareCode.view n.1) (work w) (work (fromPrep w n.1))
    (by intro i; fin_cases i <;> rfl) (by intro i; fin_cases i <;> rfl)
    (by
      intro i hi
      have h1 : i ≠ 1 := fun h => hi 0 h.symm
      have h3 : i ≠ 3 := fun h => hi 1 h.symm
      have h4 : i ≠ 4 := fun h => hi 2 h.symm
      have h5 : i ≠ 5 := fun h => hi 3 h.symm
      have h6 : i ≠ 6 := fun h => hi 4 h.symm
      have e : i = 0 ∨ i = 2 ∨ i = 7 := by omega
      rcases e with rfl | rfl | rfl <;> rfl) _
    (PrepareCode.correct (fun j n => pc (delay j (n-1))) (setup p w))

private theorem body_eval (pc : RoundPhase → T) (p : Clocked.Phase) (w : Workspace)
    (d : Clocked.State) (h : Clocked.tick ⟨p,Clocked.body w⟩ = some d) :
    eval (bodyCode pc p) (halves (work w)) =
      (pc (.divide d.phase),halves (work (fromBody w d.tape))) := by
  exact route_cursors bodyMap body_inj id (LoopCode.code (fun j => pc (.divide j)) p)
    (LoopCode.view ⟨p,Clocked.body w⟩) (LoopCode.view d) (work w) (work (fromBody w d.tape))
    (by intro i; fin_cases i <;> rfl) (by intro i; fin_cases i <;> rfl)
    (by
      intro i hi
      have h2 : i ≠ 2 := fun h => hi 0 h.symm
      have h4 : i ≠ 4 := fun h => hi 1 h.symm
      have h3 : i ≠ 3 := fun h => hi 2 h.symm
      have h5 : i ≠ 5 := fun h => hi 3 h.symm
      have h6 : i ≠ 6 := fun h => hi 4 h.symm
      have h7 : i ≠ 7 := fun h => hi 5 h.symm
      have e : i = 0 ∨ i = 1 := by omega
      rcases e with rfl | rfl <;> rfl) _
    (LoopCode.correct (fun j => pc (.divide j)) _ d h)

private theorem dest_eval (pc : RoundPhase → T) (p : NextDenominator.Phase) (w : Workspace)
    (d : NextDenominator.State 0) (h : NextDenominator.tick (Clocked.route p w) = some d) :
    eval (destCode pc p) (halves (work w)) =
      (pc (.route d.phase),halves (work (routed w d).w)) := by
  exact route_cursors dest dest_inj id (collect (fun j => pc (.route j)) p)
    (pair w.remainder w.a) (pair d.src d.dst) (work w) (work (routed w d).w)
    (by intro i; fin_cases i <;> rfl) (by intro i; fin_cases i <;> rfl)
    (by
      intro i hi
      have h6 : i ≠ 6 := fun h => hi 0 h.symm
      have h0 : i ≠ 0 := fun h => hi 1 h.symm
      have e : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 7 := by omega
      rcases e with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl) _
    (collect_eval (fun j => pc (.route j)) _ d h)

def division (pc : RoundPhase → T) : RoundPhase → Instr (Side (Fin 8)) T
  | .reverse => reverse pc
  | .prepare .halt => .goto (pc (.divide .read))
  | .prepare p => prepCode pc p
  | .pad p n => .goto (pc (delay p n.val))
  | .divide .done => .goto (pc .resetInput)
  | .divide p => bodyCode pc p
  | .resetInput => reset 0 (pc .resetInput) (pc .resetQuotient)
  | .resetQuotient => reset 7 (pc .resetQuotient) (pc (.route (.copy false)))
  | .route p => destCode pc p
  | .done b => .goto (pc (.done b))

def ordinary : RoundPhase → Prop
  | .route (.done _) => False
  | _ => True

def ongoing : RoundPhase → Prop
  | .done _ => False
  | _ => True

private theorem delay_ongoing (p : PEJ3PhysicalDivider.Prepare.Phase) (n : ℕ) :
    ongoing (delay p n) := by unfold delay; split <;> trivial

theorem division_eval (pc : RoundPhase → T) (s t : RState)
    (hs : ordinary s.phase) (h : roundTick s = some t) :
    ongoing t.phase ∧ eval (division pc s.phase) (halves (work s.w)) =
      (pc t.phase,halves (work t.w)) := by
  rcases s with ⟨p,w⟩
  cases p with
  | reverse | resetInput | resetQuotient =>
    constructor
    · unfold roundTick at h
      dsimp only at h
      split at h <;> first | contradiction | cases Option.some.inj h; trivial
    · first | exact reverse_eval pc w t h | exact resetA_eval pc w t h | exact resetQ_eval pc w t h
  | prepare p =>
    have aux := prep_eval pc p w
    let n := PEJ3PhysicalDivider.Prepare.tick (setup p w)
    have ha := delay_ongoing n.1.phase (ops n.2-1)
    cases p with
    | halt => cases Option.some.inj h; exact ⟨trivial,rfl⟩
    | reject => contradiction
    | _ => cases Option.some.inj h; exact ⟨ha,aux⟩
  | pad p n => cases Option.some.inj h; exact ⟨delay_ongoing p n.val,rfl⟩
  | divide p =>
    cases p with
    | done => cases Option.some.inj h; exact ⟨trivial,rfl⟩
    | _ =>
      simp only [roundTick] at h
      obtain ⟨d,hd,rfl⟩ := Option.map_eq_some_iff.mp h
      exact ⟨trivial,body_eval pc _ w d hd⟩
  | route p =>
    cases p with
    | done => contradiction
    | _ =>
      simp only [roundTick] at h
      obtain ⟨d,hd,rfl⟩ := Option.map_eq_some_iff.mp h
      exact ⟨trivial,dest_eval pc _ w d hd⟩
  | done => contradiction

end CoconutDecember.PEJ11PositionMachineTime.J5Adapter.Native.ClockedCode

namespace CoconutDecember.PEJ11PositionMachineTime.J5Adapter.Native.ClockedCode

open PEJ3ScoreTape (Cell Cursor)
open PEJ11PhysicalReduction
open PEJ11PhysicalReduction.Clocked
open CursorCode (Instr)
open Function (update)
variable {T : Type}



abbrev QSlot := Option (Fin 8)
abbrev qview := Driver.qData

def tagOutput (c : Cell) (go : T) : Instr (Side QSlot) T :=
  .read true (none,false) fun _ => .push (none,true) c (.goto go)

def collectWire : Fin 2 → QSlot
  | 0 => some 7
  | _ => none

def collectOp (pc : QPhase → T) (p : NextDenominator.Phase) : Instr (Side QSlot) T :=
  Native.route (sides collectWire) id (collect (fun a => pc (.collect a)) p)

def divOp (pc : QPhase → T) (p : RoundPhase) : Instr (Side QSlot) T :=
  Native.route (sides some) id (division (fun a => pc (.division a)) p)

def quotient (neg : Bool) (pc : QPhase → T) : QPhase → Instr (Side QSlot) T
  | .division p =>
    if p = .divide .done then .goto (pc (.collect (.copy false))) else divOp pc p
  | .collect (.done nz) => tagOutput (.sign (neg && nz)) (pc .origin)
  | .collect p => collectOp pc p
  | .origin => tagOutput .origin (pc (.trim .origin))
  | .trim p => TrimCode.code none (fun l => pc (.trim l)) p

private theorem updateOut (p u : QPhase) (w : Workspace) (x y : Cursor) :
    update (qview ⟨p,w,x⟩) none y = qview ⟨u,w,y⟩ := by
  funext i; cases i <;> rfl

private theorem tag_eval (p u : QPhase) (w : Workspace) (x : Cursor) (c : Cell) (go : T) :
    eval (tagOutput c go) (halves (qview ⟨p,w,x⟩)) =
      (go,halves (qview ⟨u,w,⟨x.left.tail,c::x.right⟩⟩)) := by
  simp only [tagOutput,eval,if_true,changeLeft,changeRight,halves_left,halves_right,
    Function.update_self,Function.update_idem]
  rw [updateOut p u]; rfl

private theorem collect_inj : Function.Injective collectWire := by
  intro i j h
  fin_cases i <;> fin_cases j <;> first | rfl | cases h

private theorem collectRest (p : NextDenominator.Phase) (w : Workspace) (out : Cursor)
    (e : NextDenominator.State 0) (j : QSlot) (h : ∀ i, collectWire i ≠ j) :
    qview ⟨.collect p,w,out⟩ j =
    qview ⟨.collect e.phase,{w with quotient := e.src},e.dst⟩ j := by
  cases j with
  | none => exact (h 1 rfl).elim
  | some i =>
    have hi : i ≠ 7 := by intro hi; subst i; exact h 0 rfl
    clear h
    fin_cases i <;> first | rfl | exact (hi rfl).elim

private theorem collectOp_eval (pc : QPhase → T) (p : NextDenominator.Phase) (w : Workspace)
    (out : Cursor) (e : NextDenominator.State 0)
    (h : NextDenominator.tick ⟨p,w.quotient,out,fun i => i.elim0⟩ = some e) :
    eval (collectOp pc p) (halves (qview ⟨.collect p,w,out⟩)) =
      (pc (.collect e.phase),halves (qview ⟨.collect e.phase,{w with quotient := e.src},e.dst⟩)) := by
  exact route_cursors collectWire collect_inj id _ (pair w.quotient out) (pair e.src e.dst) _ _
    (by intro j; fin_cases j <;> rfl) (by intro j; fin_cases j <;> rfl)
    (collectRest p w out e) _ (collect_eval (fun a => pc (.collect a)) _ e h)

private theorem divOp_eval (pc : QPhase → T) (p : RoundPhase) (w : Workspace)
    (out : Cursor) (e : RState) (hs : goodQ (.division p)) (h : divTick ⟨p,w⟩ = some e) :
    eval (divOp pc p) (halves (qview ⟨.division p,w,out⟩)) =
      (pc (.division e.phase),halves (qview ⟨.division e.phase,e.w,out⟩)) := by
  have ho : ordinary p := by cases p <;> trivial
  have hd : roundTick ⟨p,w⟩ = some e := by
    unfold divTick at h
    split at h <;> first | contradiction | exact h
  have hv := (division_eval (fun a => pc (.division a)) ⟨p,w⟩ e ho hd).2
  exact route_cursors some (by intro i j h; exact Option.some.inj h) id _
    (work w) (work e.w) (qview ⟨.division p,w,out⟩) (qview ⟨.division e.phase,e.w,out⟩)
    (fun _ => rfl) (fun _ => rfl)
    (by rintro (_|i) hi; exact rfl; exact (hi i rfl).elim) _ hv

private theorem qtrim_eval (pc : QPhase → T) (p : PEJ3FixedTape.Trim.Label) (w : Workspace) (out : Cursor) :
    let e := (PEJ3FixedTape.Trim.tick ⟨p,out⟩).1
    eval (TrimCode.code none (fun l => pc (.trim l)) p) (halves (qview ⟨.trim p,w,out⟩)) =
      (pc (.trim e.label),halves (qview ⟨.trim e.label,w,e.tape⟩)) := by
  dsimp only
  rw [TrimCode.correct,updateOut _ (.trim (PEJ3FixedTape.Trim.tick ⟨p,out⟩).1.label)]
  rfl

theorem quotient_eval (neg : Bool) (pc : QPhase → T) (s e : QState)
    (hs : goodQ s.phase) (h : quotientTick neg s = some e) :
    eval (quotient neg pc s.phase) (halves (qview s)) = (pc e.phase,halves (qview e)) := by
  rcases s with ⟨p,w,out⟩
  cases p with
  | division p =>
    by_cases hdone : p = .divide .done
    · subst p; cases Option.some.inj h; rfl
    · simp only [quotientTick,hdone,if_false] at h
      obtain ⟨t,ht,rfl⟩ := Option.map_eq_some_iff.mp h
      simp only [quotient,hdone,if_false]
      exact divOp_eval pc p w out t hs ht
  | collect p =>
    cases p with
    | done nz =>
      cases Option.some.inj h
      exact tag_eval (.collect (.done nz)) .origin w out _ _
    | copy nz =>
      simp only [quotientTick] at h
      obtain ⟨t,ht,rfl⟩ := Option.map_eq_some_iff.mp h
      exact collectOp_eval pc (.copy nz) w out t ht
    | rewind nz =>
      simp only [quotientTick] at h
      obtain ⟨t,ht,rfl⟩ := Option.map_eq_some_iff.mp h
      exact collectOp_eval pc (.rewind nz) w out t ht
  | origin =>
    cases Option.some.inj h
    exact tag_eval .origin (.trim .origin) w out _ _
  | trim p =>
    cases p <;> first | contradiction | cases Option.some.inj h; exact qtrim_eval pc _ w out


end CoconutDecember.PEJ11PositionMachineTime.J5Adapter.Native.ClockedCode

namespace CoconutDecember.PEJ11PositionMachineTime.J5Adapter.Native.ClockedCode

open PEJ3ScoreTape (Cell Cursor)
open PEJ11PhysicalReduction
open PEJ11PhysicalReduction.Clocked
open CursorCode (Instr)
open Function (update)
variable {T : Type}


private def wires (f : Bool) : Fin 8 → Fin 8 :=
  if f then ![1,0,2,3,4,5,6,7] else id

private theorem twice (f : Bool) (i : Fin 8) : wires f (wires f i) = i := by
  cases f <;> fin_cases i <;> rfl

private theorem wiring (f : Bool) (w : Workspace) (i : Fin 8) :
    work w (wires f i) = work (orient f w) i := by
  cases f <;> fin_cases i <;> rfl

private theorem finish_view (d : RState) (f : Bool) (hd : ongoing d.phase) :
    physical f d = ⟨d.phase,f,orient f d.w⟩ := by
  rcases d with ⟨p,w⟩
  cases p <;> first | contradiction | rfl

private def shifted (pc : RoundPhase → Bool → T) (p : RoundPhase) (f : Bool) :=
  Native.route (sides (wires f)) id (division (fun r => pc r f) p)

private theorem shifted_eval (pc : RoundPhase → Bool → T) (p : RoundPhase) (f : Bool)
    (w : Workspace) (d : RState) (hp : ordinary p)
    (h : roundTick ⟨p,orient f w⟩ = some d) :
    eval (shifted pc p f) (halves (work w)) =
      (pc (physical f d).phase (physical f d).flipped,halves (work (physical f d).tapes)) := by
  obtain ⟨hd,hh⟩ := division_eval (fun r => pc r f) ⟨p,orient f w⟩ d hp h
  rw [finish_view d f hd]
  have inj : Function.Injective (wires f) := Function.LeftInverse.injective (twice f)
  refine route_cursors (wires f) inj id (division (fun r => pc r f) p)
    (work (orient f w)) (work d.w) (work w) (work (orient f d.w))
    (wiring f w) ?_ ?_ _ hh
  · intro i; rw [wiring,orient_twice]
  · intro i hi; exact (hi (wires f i) (twice f i)).elim

/-- Euclidean feedback swaps the interpretation of the two operand
slots through a label bit. No unbounded word is moved at this switch. -/
def euclid (pc : RoundPhase → Bool → T) (p : RoundPhase) (f : Bool) :
    Instr (Side (Fin 8)) T :=
  match p with
  | .done _ => .goto (pc .reverse f)
  | .route (.done b) => .goto (pc (.done b) (!f))
  | _ => shifted pc p f

theorem euclid_eval (pc : RoundPhase → Bool → T) (s t : EState) (h : euclidTick s = some t) :
    eval (euclid pc s.phase s.flipped) (halves (work s.tapes)) =
      (pc t.phase t.flipped,halves (work t.tapes)) := by
  rcases s with ⟨p,f,w⟩
  cases p with
  | done b => cases b with
    | false => contradiction
    | true => cases Option.some.inj h; rfl
  | route j =>
    cases j with
    | done b =>
      cases Option.some.inj h
      cases f <;> rfl
    | _ =>
      simp only [euclidTick] at h
      obtain ⟨d,hd,rfl⟩ := Option.map_eq_some_iff.mp h
      refine shifted_eval pc _ f w d ?_ hd
      trivial
  | _ =>
    simp only [euclidTick] at h
    obtain ⟨d,hd,rfl⟩ := Option.map_eq_some_iff.mp h
    refine shifted_eval pc _ f w d ?_ hd
    trivial

end CoconutDecember.PEJ11PositionMachineTime.J5Adapter.Native.ClockedCode

namespace CoconutDecember.PEJ11PositionMachineTime.J5Adapter.Native

namespace ClockedCode

open PEJ11PhysicalReduction.Clocked
open CursorCode (Instr)
variable {T : Type}

/-- The static clone, Euclid and quotient branches are all actual
finite stack programs. Each invocation reads its sign from the label. -/
def code (negative : Bool) (pc : Controller → T) (p : Controller) : Instr (Side Slot) T :=
  Driver.code euclid quotient negative pc p

theorem correct (negative : Bool) (pc : Controller → T) (s e : FixedState)
    (hs : Good s) (h : fixedTick negative s = some e) :
    eval (code negative pc s.ctrl) (halves (view s)) = (pc e.ctrl,halves (view e)) :=
  Driver.correct euclid quotient euclid_eval quotient_eval negative pc s e hs h

end ClockedCode

namespace TwiceCode

open CursorCode (Instr)
variable {k : ℕ}

def fixed : Twice.Control → Instr (Side Slot) Twice.Control := code ClockedCode.code

/-- Concrete one-tick realization of both normalizations, multiplication,
and final serialization. There is no arithmetic oracle in the hypotheses. -/
theorem fixed_correct (s e : Twice.State k) (hs : Good s) (h : Twice.step s = some e) :
    eval (fixed s.pc) (halves (view s.t)) = (e.pc,halves (view e.t)) ∧ Good e :=
  correct ClockedCode.code ClockedCode.correct s e hs h

end TwiceCode

end CoconutDecember.PEJ11PositionMachineTime.J5Adapter.Native

namespace CoconutDecember.PEJ11PositionMachineTime.J5Adapter.Native
open PEJ3ScoreTape (Cell Cursor)
open PEJ5WindowMachineTime.EntryMachine (Ports Labels Symbol Config Stmt)
open PEJ5WindowMachineTime.MachineCost (Runs)
open PEJ5WindowMachineTime.RowPrecisionMachine (readyBank)
open PEJ5FramedRowAndCache (fractionOf)
open PEJ5WindowMachineTime (Recognizer position windowLength)
variable {A L S : Type}

namespace Row
set_option synthInstance.maxSize 512
attribute [local instance] lane_finite label_finite

open PEJ5FramedOnlineEvaluator (Position)
variable {d depth : ℕ} {net : Fin depth → I4.LayerWeights d}

/-- Frozen 139-page manuscript, Theorem 5 and (J.11)–(J.12). Both
reductions run on the same host as the adaptive series and its tolerance. -/
theorem arithmetic : Works TwiceCode.fixed := TwiceCode.fixed_correct

noncomputable def instructions (B C : ℚ)
    (ports : Fin 7 ↪ Ports A) (p : Side Lane ↪ Ports A) (sep : ∀ u j, p u ≠ ports j)
    (addr : Address → Labels L) (done bad : Labels L) : Address → Stmt A L S :=
  block TwiceCode.fixed arithmetic B C ports p sep addr done bad

/-- The J.5 caller installs this block on its existing table. The supplied
readyBank includes the actual q of position i+1. The return port is
p (dst,true), with the numerator sign first. Nothing is required of the
previous contents of the private stacks. -/
theorem readyBank_runs [DecidableEq A] (cfg : Recognizer net) (B : ℚ) (hB : 1 < B)
    (mode : cfg.encoding = .geometric B)
    (ports : Fin 7 ↪ Ports A) (p : Side Lane ↪ Ports A) (sep : ∀ u j, p u ≠ ports j)
    (addr : Address → Labels L) (done bad : Labels L) (table : Labels L → Stmt A L S)
    (installed : ∀ j, table (addr j) = instructions B (fixedC cfg B) ports p sep addr done bad j)
    (w : List Bool) (H i : ℕ) (hi : i < windowLength w H) (host : S) (ambient : Ports A → List Symbol) :
    Specification cfg B ports p (addr entry) done table w H i host ambient :=
  installed_window TwiceCode.fixed arithmetic cfg B hB mode ports p sep addr done bad table installed
    w H i hi host ambient

noncomputable def table (B C : ℚ) : Labels Control → Stmt Bank Control Unit :=
  standalone TwiceCode.fixed arithmetic B C

local instance : DecidableEq Bank := inferInstance

/-- A single closed table for every pair of fixed rational parameters.
There is no fetch of external arithmetic, scratch space, or an iteration
count. The observation budget is a conclusion of the trace proof. -/
theorem table_runs (B C : ℚ) (hB : 1 < B) (hC : 0 < C)
    (ambient : Ports Bank → List Symbol) (b a k0 len i : ℕ) :
    let q := J5.rowPrecision a k0 len (i+1)
    let src := readyBank scheduler (address entry) () ambient b a i q
    ∃ ref dest ticks,
      (Position.geometric B C).evaluate a k0 len i = some ref ∧
      Runs (Turing.TM2.step (table B C)) src ⟨some resume,(none,()),dest⟩ ticks ∧
      ticks ≤ bound B C i q ∧ Returns privateBank (fractionOf ref.offset) src.stk dest :=
  concrete TwiceCode.fixed arithmetic B C hB hC ambient b a k0 len i

/-- Uniformity in w, H and i is literal: neither the code nor the model
coefficient depends on any of the three. -/
theorem window_runs (cfg : Recognizer net) (B : ℚ) (hB : 1 < B) (mode : cfg.encoding = .geometric B)
    (w : List Bool) (H i : ℕ) (hi : i < windowLength w H) (ambient : Ports Bank → List Symbol) :
    Specification cfg B scheduler privateBank (address entry) resume (table B (fixedC cfg B))
      w H i () ambient :=
  concrete_window TwiceCode.fixed arithmetic cfg B hB mode w H i hi ambient

end Row
end CoconutDecember.PEJ11PositionMachineTime.J5Adapter.Native

namespace CoconutDecember.PEJ11PositionMachineTime.J5Adapter.Native
open PEJ3ScoreTape (Cell Cursor)
open PEJ5WindowMachineTime.EntryMachine (Ports Labels Symbol Config Stmt)
open PEJ5WindowMachineTime.MachineCost (Runs)
open PEJ5WindowMachineTime.RowPrecisionMachine (readyBank)
open PEJ5FramedRowAndCache (fractionOf)
open PEJ5WindowMachineTime (Recognizer position windowLength)
variable {A L S : Type}

namespace Row
set_option synthInstance.maxSize 512
attribute [local instance] lane_finite label_finite

namespace RowChecks
open PEJ3CacheRoundCodes (encodeRational)

/-- Execute the finite cursor instructions, including the physical bank
permutation bit. The external test limit only observes the trace. -/
private def trace (B C : ℚ) (i q limit : ℕ) :=
  let f := Boot.loaded (fixed B C) ri qi i q
  let step (state : (Bool × Label) × (Side Lane → List Cell)) :=
    let b := state.1.1
    let l := state.1.2
    let goto := fun l' => (Bool.xor b (cross l),l')
    eval (route (sides (if b then swap else id)) goto (code TwiceCode.fixed l)) state.2
  let rec go (n : ℕ) (state : (Bool × Label) × (Side Lane → List Cell)) :=
    match state.1.2 with
    | .inr (.emit .halt) => some (limit-n,state.2 (dst,true))
    | _ => match n with
      | 0 => none
      | m+1 => go m (step state)
  go limit ((false,start),halves f)

#guard trace (3/2) (1/32) 0 0 2019 == some (2019,encodeRational (fractionOf 0))
#guard trace 3 (1/16) 2 1 9068 == none
#guard trace 3 (1/16) 2 1 9069 == some (9069,encodeRational (fractionOf (-(13/6))))
#guard trace (3/2) 1 1 4 23334 == some (23334,encodeRational (fractionOf (-(152/375))))

end RowChecks
end Row
end CoconutDecember.PEJ11PositionMachineTime.J5Adapter.Native
