import Coconut.NoPECoefficientDivisionCursor

/-! Scan the actual restored remainder bank, then correct the emitted
little-endian quotient in place with unit carry. Both heads return to
their starting boundary. Signs and carry are finite control flags. -/
namespace Coconut.NoPECoefficientDivisionWriteback
open NoPECoefficientDivisionSweep NoPECoefficientDivisionBank
open NoPECoefficientDivisionCursor

inductive Mode where
  | scanR (seen : Bool)
  | backR (seen : Bool)
  | scanQ (carry seen : Bool)
  | backQ (carry seen : Bool)
  | done (negative overflow : Bool)
deriving Repr

structure Frame where
  mode : Mode
  polarity : Bool
  opposite : Bool
  rLeft : List Cell
  rRight : List Cell
  qLeft : List Bool
  qRight : List Bool
deriving Repr

def start (d : Ready) (opposite : Bool) (q : List Bool) : Frame :=
  ⟨.scanR false,d.polarity,opposite,[],d.tape,[],q⟩

def tick (f : Frame) : Frame :=
  match f.mode with
  | .scanR seen =>
    match f.rRight with
    | [] => { f with mode := .backR seen }
    | x :: xs => { f with mode := .scanR (seen || (bank f.polarity x).active),
                           rLeft := x::f.rLeft, rRight := xs }
  | .backR seen =>
    match f.rLeft with
    | [] => { f with mode := .scanQ (f.opposite && seen) false }
    | x :: xs => { f with rLeft := xs, rRight := x::f.rRight }
  | .scanQ carry seen =>
    match f.qRight with
    | [] => { f with mode := .backQ carry seen }
    | x :: xs =>
      let y := xor x carry
      { f with mode := .scanQ (x && carry) (seen || y), qLeft := y :: f.qLeft, qRight := xs }
  | .backQ carry seen =>
    match f.qLeft with
    | [] => { f with mode := .done (f.opposite && seen) carry }
    | x :: xs => { f with qLeft := xs, qRight := x::f.qRight }
  | .done .. => f

def ticks : ℕ → Frame → Frame
  | 0, f => f
  | n+1, f => ticks n (tick f)

theorem ticks_add (n m : ℕ) (f : Frame) :
    ticks (n+m) f = ticks m (ticks n f) := by
  induction n generalizing f with
  | zero => simp [ticks]
  | succ n ih => rw [Nat.succ_add,ticks,ticks,ih]

def nonzeroR (p : Bool) : List Cell → Bool
  | [] => false
  | x::xs => (bank p x).active || nonzeroR p xs

private theorem sticky_step (x : Bool) (v : ℕ) :
    (x || decide (0 < v)) = decide (0 < bit x + 2*v) := by
  cases x
  · simp only [Bool.false_or,bit,Nat.zero_add]
    have h : (0 < 2*v) = (0 < v) := propext (by omega)
    simp only [h]
  · simp [bit]

theorem nonzeroR_spec (p : Bool) (xs : List Cell) :
    nonzeroR p xs = decide (0 < number Cell.active (xs.map (bank p))) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [nonzeroR,List.map_cons,number,ih]
    exact sticky_step _ _

def correction (c : Bool) : List Bool → List Bool × Bool
  | [] => ([],c)
  | x::xs =>
    let next := correction (x && c) xs
    (xor x c :: next.1,next.2)

def num (q : List Bool) : ℕ := NoPECoefficientSignedDivision.value (q.map bit)

@[simp] theorem num_nil : num [] = 0 := rfl
@[simp] theorem num_cons (x : Bool) (xs : List Bool) :
    num (x::xs) = bit x + 2*num xs := rfl

theorem num_lt (xs : List Bool) : num xs < 2^xs.length := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    simp only [num_cons,List.length_cons,pow_succ]
    cases x <;> simp only [bit] <;> omega

theorem correction_length (c : Bool) (xs : List Bool) :
    (correction c xs).1.length = xs.length := by
  induction xs generalizing c with
  | nil => rfl
  | cons x xs ih => simp [correction,ih]

theorem correction_num (c : Bool) (xs : List Bool) :
    num (correction c xs).1 + 2^xs.length * bit (correction c xs).2 =
    num xs + bit c := by
  induction xs generalizing c with
  | nil => simp [correction]
  | cons x xs ih =>
    have h := ih (x && c)
    simp only [correction,num_cons,List.length_cons,pow_succ]
    rw [mul_comm (2^xs.length) 2, mul_assoc, Nat.add_assoc, ← Nat.mul_add]
    rw [h]
    cases x <;> cases c <;> simp [bit,xor] <;> omega

theorem nonzeroQ (xs : List Bool) : xs.any id = decide (0 < num xs) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.any_cons,id,ih,num_cons]
    exact sticky_step _ _

theorem scan_remainder (p o seen : Bool) (xs ls : List Cell) (q : List Bool) :
    ticks xs.length ⟨.scanR seen,p,o,ls,xs,[],q⟩ =
      ⟨.scanR (seen || nonzeroR p xs),p,o,xs.reverse++ls,[],[],q⟩ := by
  induction xs generalizing seen ls with
  | nil => simp [ticks,nonzeroR]
  | cons x xs ih =>
    simp only [List.length_cons,ticks,tick,ih,List.reverse_cons,List.append_assoc,
      List.singleton_append,nonzeroR,Bool.or_assoc]

theorem rewind_remainder (p o seen : Bool) (xs rs : List Cell) (q : List Bool) :
    ticks xs.length ⟨.backR seen,p,o,xs,rs,[],q⟩ =
      ⟨.backR seen,p,o,[],xs.reverse++rs,[],q⟩ := by
  induction xs generalizing rs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.length_cons,ticks,tick,ih,List.reverse_cons,List.append_assoc,
      List.singleton_append]

theorem scan_quotient (p o c seen : Bool) (rs : List Cell) (xs ls : List Bool) :
    let z := correction c xs
    ticks xs.length ⟨.scanQ c seen,p,o,[],rs,ls,xs⟩ =
      ⟨.scanQ z.2 (seen || z.1.any id),p,o,[],rs,z.1.reverse++ls,[]⟩ := by
  induction xs generalizing c seen ls with
  | nil => simp [ticks,correction]
  | cons x xs ih =>
    simp only [List.length_cons,ticks,tick,ih,correction,List.any_cons,id,
      List.reverse_cons,List.append_assoc,List.singleton_append,Bool.or_assoc]

theorem rewind_quotient (p o c seen : Bool) (rs : List Cell) (xs ls : List Bool) :
    ticks xs.length ⟨.backQ c seen,p,o,[],rs,xs,ls⟩ =
      ⟨.backQ c seen,p,o,[],rs,[],xs.reverse++ls⟩ := by
  induction xs generalizing ls with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.length_cons,ticks,tick,ih,List.reverse_cons,List.append_assoc,
      List.singleton_append]

/-- Exact endpoint; stays in finite control when discovering the sign.
The carry-out remains explicit for arbitrary, possibly malformed frames. -/
theorem endpoint (d : Ready) (o : Bool) (q : List Bool) :
    let z := correction (o && decide (0 < rem d)) q
    ticks (2*d.tape.length+2*q.length+4) (start d o q) =
      ⟨.done (o && decide (0 < num z.1)) z.2,d.polarity,o,[],d.tape,[],z.1⟩ := by
  let m := d.tape.length
  let b := q.length
  have hc : 2*d.tape.length+2*q.length+4 = m+1+m+1+b+1+b+1 := by
    dsimp [m,b]; omega
  have hr := nonzeroR_spec d.polarity d.tape
  change nonzeroR d.polarity d.tape = decide (0 < rem d) at hr
  dsimp only
  rw [hc,ticks_add,ticks_add,ticks_add,ticks_add,ticks_add,ticks_add,ticks_add]
  change ticks 1 (ticks b (ticks 1 (ticks b (ticks 1 (ticks m
    (ticks 1 (ticks m ⟨.scanR false,d.polarity,o,[],d.tape,[],q⟩))))))) = _
  rw [show m = d.tape.length from rfl, show b = q.length from rfl]
  rw [scan_remainder]
  simp only [Bool.false_or,List.append_nil,hr]
  change ticks 1 (ticks q.length (ticks 1 (ticks q.length (ticks 1
    (ticks d.tape.length ⟨.backR (decide (0 < rem d)),d.polarity,o,d.tape.reverse,[],[],q⟩))))) = _
  rw [← (show d.tape.reverse.length = d.tape.length from List.length_reverse),rewind_remainder]
  simp only [List.reverse_reverse,List.append_nil]
  change ticks 1 (ticks q.length (ticks 1 (ticks q.length
    ⟨.scanQ (o && decide (0 < rem d)) false,d.polarity,o,[],d.tape,[],q⟩))) = _
  rw [scan_quotient]
  simp only [Bool.false_or,List.append_nil]
  let z := correction (o && decide (0 < rem d)) q
  change ticks 1 (ticks q.length ⟨.backQ z.2 (z.1.any id),d.polarity,o,[],d.tape,z.1.reverse,[]⟩) = _
  have hl : z.1.reverse.length = q.length := by
    rw [List.length_reverse,correction_length]
  rw [← hl,rewind_quotient]
  simp only [List.reverse_reverse,List.append_nil,ticks,tick,nonzeroQ]
  rfl

theorem correction_fits (c : Bool) (q : List Bool)
    (h : num q + bit c < 2^q.length) :
    (correction c q).2 = false ∧ num (correction c q).1 = num q + bit c := by
  have he := correction_num c q
  cases hc : (correction c q).2
  · simp [hc,bit] at he
    exact ⟨rfl,he⟩
  · simp only [hc,bit,Nat.mul_one] at he
    change num (correction c q).1 + 2^q.length = num q + bit c at he
    omega

theorem quotient_length (s : Ready) (xs : List Bool) :
    (row s xs).quotientBits.length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [row,ih]

def decode (neg : Bool) (q : List Bool) : ℤ :=
  if neg then -(num q : ℤ) else (num q : ℤ)

theorem decode_corrected (o : Bool) (q : List Bool) (r : ℕ)
    (h : num q + bit (o && decide (0 < r)) < 2^q.length) :
    let z := correction (o && decide (0 < r)) q
    z.2 = false ∧
    decode (o && decide (0 < num z.1)) z.1 =
      NoPECoefficientSignedDivision.correctSign o ⟨num q,r,0⟩ := by
  obtain ⟨ho,hv⟩ := correction_fits _ _ h
  dsimp only
  refine ⟨ho,?_⟩
  cases o
  · simp only [Bool.false_and,bit,Nat.add_zero] at hv
    simpa [decode,NoPECoefficientSignedDivision.correctSign] using hv
  · by_cases hz : r = 0
    · simp [hz,bit] at hv
      by_cases hq : num q = 0 <;>
        simp [decode,NoPECoefficientSignedDivision.correctSign,hv,hz,hq,Nat.pos_of_ne_zero]
    · have hr := Nat.pos_of_ne_zero hz
      simp [hr,bit] at hv
      simp [decode,NoPECoefficientSignedDivision.correctSign,hv,hz,hr]

/-- The extra one cannot overflow the already allocated quotient record.
When correction is needed, a positive remainder leaves at least one
unit between the unsigned quotient and the numerator magnitude. -/
theorem signed_row_fits (o : Bool) (orig q : List Bool) (d r : ℕ)
    (hp : 0 < d) (hlen : q.length = orig.length)
    (he : num orig = d*num q+r) :
    num q + bit (o && decide (0 < r)) < 2^q.length := by
  have hl := num_lt q
  have hv := num_lt orig
  have hm : num q ≤ d*num q := by
    simpa using Nat.mul_le_mul_right (num q) hp
  rw [hlen] at hl ⊢
  cases o <;> by_cases hr : 0 < r <;> simp [hr,bit] <;> omega

/-- The driver's next operation consumes the output of the actual
unsigned halt, not a separately initialized quotient or remainder. -/
def entered (o : Bool) (s : Machine) : Option Frame :=
  match s.phase with
  | .halted d => some (start d o s.outputLeft)
  | _ => none

theorem signed_from_cursor (s : Ready) (msb : List Bool) (w : ℕ) (a b : ℤ)
    (hz : rem s = 0) (hb : b ≠ 0) (hw : s.tape.length = w+1)
    (hd : divisor s < 2^w) (hbv : divisor s = b.natAbs)
    (hav : num msb.reverse = a.natAbs) :
    let o := decide ((if b < 0 then -a else a) < 0)
    let u := ticksRow (msb.length*(2*s.tape.length+4)+1)
      ⟨.ready s,msb,[],[]⟩
    ∃ d f q neg,
      u.phase = .halted d ∧
      entered o u = some f ∧
      ticks (2*s.tape.length+2*msb.length+4) f =
        ⟨.done neg false,d.polarity,o,[],d.tape,[],q⟩ ∧
      q.length = msb.length ∧ decode neg q = a.fdiv b := by
  let xs := msb.reverse
  let out := row s xs
  let o := decide ((if b < 0 then -a else a) < 0)
  have hp : 0 < divisor s := hbv ▸ Int.natAbs_pos.mpr hb
  have hbits : ∀ j ∈ xs.map bit, j < 2 := by
    intro j hj
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hj
    cases x <;> decide
  let ref := NoPECoefficientSignedDivision.run (divisor s) (xs.map bit)
  obtain ⟨hm,_,hr,hq,_⟩ := row_refines s xs w hz hp hw hd
  obtain ⟨hv,_,_⟩ :=
    NoPECoefficientSignedDivision.run_invariant (divisor s) hp (xs.map bit) hbits
  have he : num xs = divisor s*num out.quotientBits+rem out.ready := by
    change num xs = divisor s*ref.quotient+ref.remainder at hv
    rw [← hq,← hr] at hv
    exact hv
  have hlen : out.quotientBits.length = msb.length := by
    simp [out,xs,quotient_length]
  have hfit := signed_row_fits o xs out.quotientBits (divisor s) (rem out.ready) hp
    (by simpa only [xs,List.length_reverse] using hlen) he
  let z := correction (o && decide (0 < rem out.ready)) out.quotientBits
  obtain ⟨hcarry,hval⟩ := decode_corrected o out.quotientBits (rem out.ready) hfit
  have hf := NoPECoefficientSignedDivision.divideDigits_spec a b hb (xs.map bit) hbits hav
  have hs : NoPECoefficientSignedDivision.correctSign o ⟨num out.quotientBits,rem out.ready,0⟩ =
      a.fdiv b := by
    change num out.quotientBits = ref.quotient at hq
    rw [hq,hr]
    have hp := congrArg Prod.fst hf
    change NoPECoefficientSignedDivision.correctSign o
      (NoPECoefficientSignedDivision.run b.natAbs (xs.map bit)) = a.fdiv b at hp
    rw [← hbv] at hp
    simpa only [NoPECoefficientSignedDivision.correctSign] using hp
  dsimp only
  rw [(row_endpoint s msb w hz hp hw hd).1]
  refine ⟨out.ready,start out.ready o out.quotientBits,z.1,o && decide (0 < num z.1),rfl,rfl,?_,?_,hval.trans hs⟩
  · have h := endpoint out.ready o out.quotientBits
    dsimp only at h
    rw [show out.ready.tape.length = s.tape.length from hm,hlen,
      show (correction (o && decide (0 < rem out.ready)) out.quotientBits).2 = false from hcarry] at h
    exact h
  · exact (correction_length _ _).trans hlen

/-- One local transition drives both phases, switching upon inspection of
the finite unsigned phase flag, never on a supplied clock or bit width. -/
inductive Driver where
  | unsigned (opposite : Bool) (s : Machine)
  | writeback (consumedInput : List Bool) (f : Frame)
deriving Repr

def step : Driver → Driver
  | .unsigned o s =>
    match entered o s with
    | none => .unsigned o (tickRow s)
    | some f => .writeback s.inputLeft f
  | .writeback original f => .writeback original (tick f)

def run : ℕ → Driver → Driver
  | 0, s => s
  | i+1, s => run i (step s)

theorem run_unsigned (o : Bool) (s : Machine) (n : ℕ)
    (h : ∀ i < n, halted (ticksRow i s) = false) :
    run n (.unsigned o s) = .unsigned o (ticksRow n s) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    have h0 : halted s = false := h 0 (by omega)
    have hnone : entered o s = none := by
      cases s with
      | mk ph r l q => cases ph <;> simp_all [halted,entered]
    simp only [run,step,hnone,ticksRow]
    apply ih
    intro i hi
    exact h (i+1) (by omega)

theorem run_writeback (s : List Bool) (f : Frame) (n : ℕ) :
    run n (.writeback s f) = .writeback s (ticks n f) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih => exact ih (tick f)

theorem run_add (n m : ℕ) (s : Driver) : run (n+m) s = run m (run n s) := by
  induction n generalizing s with
  | zero => simp [run]
  | succ n ih => rw [Nat.succ_add,run,run,ih]

theorem driver_signed (s : Ready) (msb : List Bool) (w : ℕ) (a b : ℤ)
    (hz : rem s = 0) (hb : b ≠ 0) (hw : s.tape.length = w+1)
    (hd : divisor s < 2^w) (hbv : divisor s = b.natAbs)
    (hav : num msb.reverse = a.natAbs) :
    let o := decide ((if b < 0 then -a else a) < 0)
    let u := msb.length*(2*s.tape.length+4)+1
    let t := 2*s.tape.length+2*msb.length+4
    let init : Machine := ⟨.ready s,msb,[],[]⟩
    ∃ (d : Ready) (q : List Bool) (neg : Bool),
      run (u+1+t) (.unsigned o init) =
        .writeback (ticksRow u init).inputLeft ⟨.done neg false,d.polarity,o,[],d.tape,[],q⟩ ∧
      q.length = msb.length ∧ decode neg q = a.fdiv b := by
  let o := decide ((if b < 0 then -a else a) < 0)
  let u := msb.length*(2*s.tape.length+4)+1
  let t := 2*s.tape.length+2*msb.length+4
  let init : Machine := ⟨.ready s,msb,[],[]⟩
  have hp : 0 < divisor s := hbv ▸ Int.natAbs_pos.mpr hb
  have hrun := run_unsigned o init u (fun i hi => row_first_halt s msb w i hz hp hw hd hi)
  obtain ⟨d,f,q,neg,_,hf,ht,hlen,hval⟩ := signed_from_cursor s msb w a b hz hb hw hd hbv hav
  change entered o (ticksRow u init) = some f at hf
  change ticks t f = ⟨.done neg false,d.polarity,o,[],d.tape,[],q⟩ at ht
  change ∃ (d : Ready) (q : List Bool) (neg : Bool), run (u+1+t) (.unsigned o init) = _ ∧ _ ∧ _ 
  refine ⟨d,q,neg,?_,hlen,hval⟩
  rw [run_add (u+1) t,run_add u 1,hrun]
  change run t (step (.unsigned o (ticksRow u init))) = _
  simp only [step,hf,run_writeback,ht]
  rfl

private def sample : Ready :=
  ⟨true,[⟨true,true,false⟩,⟨true,true,false⟩,⟨true,false,false⟩]⟩

private def sampleRun (msb : List Bool) (neg : Bool) : Option (List Bool × Bool × Bool) :=
  match run (msb.length*12+12) (.unsigned neg ⟨.ready sample,msb,[],[]⟩) with
  | .writeback _ f =>
    match f.mode with
    | .done s overflow => some (f.qRight,s,overflow)
    | _ => none
  | _ => none

#guard sampleRun [true,true,false,true] true == some ([true,false,true,false],true,false)
#guard sampleRun [true,true,false,true] false == some ([false,false,true,false],false,false)
#guard sampleRun [] true == some ([],false,false)
#guard sampleRun [true,true] true == some ([true,false],true,false)
#guard correction true [true,true] == ([false,false],true)

end Coconut.NoPECoefficientDivisionWriteback
