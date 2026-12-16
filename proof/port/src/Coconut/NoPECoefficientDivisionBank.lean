import Coconut.NoPECoefficientDivisionSweep

/-! Successive F.3 magnitude-division digits on a single prepared packed
frame. The bank role is one control bit; no sweep copies a track to change
roles. The outer digit list and quotient-bit stream are an interface, not
physical input/output tape implementations. -/
namespace Coconut.NoPECoefficientDivisionBank
open NoPECoefficientDivisionSweep

def bank (p : Bool) (x : Cell) : Cell :=
  if p then ⟨x.spare, x.divisor, x.active⟩ else x

@[simp] theorem bank_twice (p : Bool) (x : Cell) : bank p (bank p x) = x := by
  cases p <;> cases x <;> rfl

@[simp] theorem bank_divisor (p : Bool) (x : Cell) : (bank p x).divisor = x.divisor := by
  cases p <;> rfl

/-- Used only to interpret a physical tape, not to change its layout. -/
def view (p : Bool) (f : Frame) : Frame :=
  ⟨f.mode, f.left.map (bank p), f.right.map (bank p)⟩

def tickBank (p : Bool) (s : Frame) : Frame :=
  match s.mode with
  | .forward f =>
    match s.right with
    | x :: xs =>
      let y := bank p x
      ⟨.forward (advance f y), bank p (writeCell f y) :: s.left, xs⟩
    | [] => ⟨.rewind f.2, s.left, []⟩
  | .rewind b =>
    match s.left with
    | x :: xs => ⟨.rewind b, xs, x :: s.right⟩
    | [] => ⟨.done b, [], s.right⟩
  | .done _ => s

theorem tickBank_view (p : Bool) (f : Frame) :
    view p (tickBank p f) = tick (view p f) := by
  rcases f with ⟨m,l,r⟩
  cases m <;> cases l <;> cases r <;> simp [tickBank, view, tick]

def ticksBank (p : Bool) : ℕ → Frame → Frame
  | 0, s => s
  | n+1, s => ticksBank p n (tickBank p s)

theorem ticksBank_view (p : Bool) (n : ℕ) (f : Frame) :
    view p (ticksBank p n f) = ticks n (view p f) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih => rw [ticksBank, ticks, ih, tickBank_view]

structure Ready where
  polarity : Bool
  tape : List Cell
deriving Repr

def rem (s : Ready) : ℕ := number Cell.active (s.tape.map (bank s.polarity))
def divisor (s : Ready) : ℕ := number Cell.divisor s.tape

theorem divisor_view (p : Bool) (l : List Cell) :
    number Cell.divisor (l.map (bank p)) = number Cell.divisor l := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [number, ih]

def nextPolarity (p b : Bool) : Bool := if b then p else !p

theorem chosen_view (p b : Bool) (l : List Cell) :
    number Cell.active (l.map (bank (nextPolarity p b))) =
      number (if b then Cell.active else Cell.spare) (l.map (bank p)) := by
  cases p <;> cases b <;> induction l <;> simp_all [number, bank, nextPolarity]

def job (s : Ready) (a : Bool) : Frame :=
  ticksBank s.polarity (2*s.tape.length+2) ⟨.forward (a,false), [], s.tape⟩

def borrowOut (f : Frame) : Bool :=
  match f.mode with | .done b => b | _ => false

def consume (s : Ready) (a : Bool) : Ready × Bool :=
  let out := job s a
  let b := borrowOut out
  (⟨nextPolarity s.polarity b, out.right⟩, !b)

theorem number_divisor_congr {a b : List Cell}
    (h : a.map Cell.divisor = b.map Cell.divisor) :
    number Cell.divisor a = number Cell.divisor b := by
  induction a generalizing b with
  | nil => cases b <;> simp_all [number]
  | cons x xs ih =>
    cases b with
    | nil => simp at h
    | cons y ys =>
      simp only [List.map_cons,List.cons.injEq] at h
      simp [number,h.1,ih h.2]

theorem consume_refines (s : Ready) (a : Bool) (q t w : ℕ)
    (hr : rem s < divisor s) (hw : s.tape.length = w+1) (hd : divisor s < 2^w) :
    let out := consume s a
    let ref := NoPECoefficientSignedDivision.step (divisor s) (bit a) ⟨q,rem s,t⟩
    (job s a).left = [] ∧
    out.1.tape.length = s.tape.length ∧ divisor out.1 = divisor s ∧
    rem out.1 = ref.remainder ∧ 2*q+bit out.2 = ref.quotient := by
  let f := job s a
  let xs := s.tape.map (bank s.polarity)
  have hv : view s.polarity f =
      ticks (2*xs.length+2) ⟨.forward (a,false), [], xs⟩ := by
    simpa [f, job, xs, view] using
      (ticksBank_view s.polarity (2*s.tape.length+2)
        ⟨.forward (a,false), [], s.tape⟩)
  have dv : number Cell.divisor xs = divisor s := divisor_view _ _
  obtain ⟨b, hm, hl, hdv, hrem, hq⟩ :=
    frame_refines a xs q t w (by rw [dv]; exact hr) (by simpa [xs]) (by rwa [dv])
  simp only [← hv] at hm hl hdv hrem
  have hwidth : f.right.length = s.tape.length := by
    simpa [view, xs] using congrArg List.length hdv
  have hdiv : number Cell.divisor f.right = divisor s := by
    rw [← dv, ← divisor_view s.polarity f.right]
    exact number_divisor_congr hdv
  have hb : borrowOut f = b := by simp [borrowOut, show f.mode = .done b from hm]
  simp only [consume, ← show f = job s a from rfl, hb, rem] at ⊢
  refine ⟨?_, hwidth, hdiv, ?_, ?_⟩
  · simpa [view] using hl
  · rw [chosen_view]; simpa [view, dv, rem, xs] using hrem
  · simpa [dv, rem, xs] using hq

structure RowResult where
  ready : Ready
  quotientBits : List Bool
  sweepTicks : ℕ
deriving Repr

/-- The specification's little-endian list is consumed from the most
significant end. Each prior output frame is the very next input frame. -/
def row (s : Ready) : List Bool → RowResult
  | [] => ⟨s,[],0⟩
  | a :: as =>
    let prev := row s as
    let output := consume prev.ready a
    ⟨output.1, output.2 :: prev.quotientBits,
      prev.sweepTicks + (2*prev.ready.tape.length+2)⟩

theorem row_refines (s : Ready) (as : List Bool) (w : ℕ)
    (hz : rem s = 0) (hp : 0 < divisor s)
    (hw : s.tape.length = w+1) (hd : divisor s < 2^w) :
    let out := row s as
    let ref := NoPECoefficientSignedDivision.run (divisor s) (as.map bit)
    out.ready.tape.length = s.tape.length ∧
    divisor out.ready = divisor s ∧
    rem out.ready = ref.remainder ∧
    NoPECoefficientSignedDivision.value (out.quotientBits.map bit) = ref.quotient ∧
    out.sweepTicks = as.length * (2*s.tape.length+2) := by
  induction as with
  | nil => simp [row, NoPECoefficientSignedDivision.run, NoPECoefficientSignedDivision.value, hz]
  | cons a as ih =>
    let prev := row s as
    let ref := NoPECoefficientSignedDivision.run (divisor s) (as.map bit)
    obtain ⟨hsize, hdiv, hrem, hq, htime⟩ := ih
    have hlo : ∀ j ∈ as.map bit, j < 2 := by
      intro j hj
      obtain ⟨b, _, rfl⟩ := List.mem_map.mp hj
      cases b <;> decide
    have hb : ref.remainder < divisor s :=
      (NoPECoefficientSignedDivision.run_invariant (divisor s) hp (as.map bit) hlo).2.1
    have hlt : rem prev.ready < divisor prev.ready := by rwa [hdiv, hrem]
    obtain ⟨_, hn, hnewdiv, hnr, hnq⟩ :=
      consume_refines prev.ready a ref.quotient ref.ticks w hlt
        (hsize.trans hw) (hdiv ▸ hd)
    simp only [row, List.map_cons, NoPECoefficientSignedDivision.run,
      NoPECoefficientSignedDivision.value, List.length_cons]
    refine ⟨hn.trans hsize,hnewdiv.trans hdiv,?_,?_,?_⟩
    · dsimp only [prev,ref] at hnr
      rw [hdiv,hrem] at hnr
      exact hnr
    · rw [hq, Nat.add_comm]
      dsimp only [prev,ref] at hnq
      rw [hdiv,hrem] at hnq
      exact hnq
    · simp only [htime,hsize,Nat.succ_mul]

theorem row_divmod (s : Ready) (as : List Bool) (w : ℕ)
    (hz : rem s = 0) (hp : 0 < divisor s)
    (hw : s.tape.length = w+1) (hd : divisor s < 2^w) :
    let out := row s as
    let n := NoPECoefficientSignedDivision.value (as.map bit)
    NoPECoefficientSignedDivision.value (out.quotientBits.map bit) = n / divisor s ∧
    rem out.ready = n % divisor s := by
  obtain ⟨_,_,hr,hq,_⟩ := row_refines s as w hz hp hw hd
  have hbits : ∀ j ∈ as.map bit, j < 2 := by
    intro j hj
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp hj
    cases b <;> decide
  obtain ⟨hv, hlt, _⟩ :=
    NoPECoefficientSignedDivision.run_invariant (divisor s) hp (as.map bit) hbits
  dsimp only at hv hlt ⊢
  rw [hq,hr]
  constructor
  · have he := congrArg (fun j : ℕ => j / divisor s) hv
    rw [Nat.add_comm (divisor s * _), Nat.add_mul_div_left _ _ hp,
      Nat.div_eq_of_lt hlt, Nat.zero_add] at he
    exact he.symm
  · have he := congrArg (fun j : ℕ => j % divisor s) hv
    rw [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hlt] at he
    exact he.symm

private def denom3 (p : Bool) : Ready :=
  ⟨p,[⟨false,true,false⟩,⟨false,true,false⟩,⟨false,false,false⟩]⟩

-- 13 / 3 = 4 r 1, one bank switch; then 31 / 3 = 10 r 1, two switches.
#guard (row (denom3 false) [true,false,true,true]).quotientBits == [false,false,true,false]
#guard rem (row (denom3 false) [true,false,true,true]).ready == 1
#guard (row (denom3 false) [true,false,true,true]).ready.polarity
#guard (row (denom3 true) [true,true,true,true,true]).quotientBits == [false,true,false,true,false]
#guard (row (denom3 true) [true,true,true,true,true]).ready.polarity
#guard rem (row (denom3 true) [true,true,true,true,true]).ready == 1
#guard (row (denom3 true) [true,true,true,true,true]).sweepTicks == 40
#guard (row (denom3 true) []).sweepTicks == 0
#guard rem (row (denom3 true) [false,true,true,false]).ready == 0

end Coconut.NoPECoefficientDivisionBank
