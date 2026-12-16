import Coconut.NoPECoefficientDivisionBank

/-! A local cursor driver for a prepared F.3 unsigned magnitude row.
At an input boundary the next digit is read from the right stack,
and at the return boundary the next quotient bit is written on an
output stack. One fixed step function runs the entire row. -/
namespace Coconut.NoPECoefficientDivisionCursor
open NoPECoefficientDivisionSweep NoPECoefficientDivisionBank

inductive Phase where
  | ready (s : Ready)
  | inside (p : Bool) (f : Frame)
  | halted (s : Ready)
deriving Repr

structure Machine where
  phase : Phase
  inputRight : List Bool
  inputLeft : List Bool
  outputLeft : List Bool
deriving Repr

def tickRow (s : Machine) : Machine :=
  match s.phase with
  | .ready d =>
    match s.inputRight with
    | [] => { s with phase := .halted d }
    | a :: tail =>
      ⟨.inside d.polarity ⟨.forward (a,false),[],d.tape⟩,
        tail,a :: s.inputLeft,s.outputLeft⟩
  | .inside p f =>
    match f.mode with
    | .done b =>
      { s with phase := .ready ⟨nextPolarity p b,f.right⟩,
               outputLeft := (!b) :: s.outputLeft }
    | _ => { s with phase := .inside p (tickBank p f) }
  | .halted _ => s

def ticksRow : ℕ → Machine → Machine
  | 0, s => s
  | k+1, s => ticksRow k (tickRow s)

theorem ticksRow_add (a b : ℕ) (s : Machine) :
    ticksRow (a+b) s = ticksRow b (ticksRow a s) := by
  induction a generalizing s with
  | zero => simp [ticksRow]
  | succ a ih => rw [Nat.succ_add, ticksRow, ticksRow, ih]

def halted (s : Machine) : Bool :=
  match s.phase with | .halted _ => true | _ => false

theorem halted_absorbs {s : Machine} (h : halted s = true) (n : ℕ) :
    ticksRow n s = s := by
  have fixed : tickRow s = s := by
    cases s with
    | mk phase r l q =>
      cases phase <;> simp_all [halted,tickRow]
  induction n with
  | zero => rfl
  | succ n ih => simpa [ticksRow, fixed] using ih

theorem ticksBank_add (a b : ℕ) (p : Bool) (s : Frame) :
    ticksBank p (a+b) s = ticksBank p b (ticksBank p a s) := by
  induction a generalizing s with
  | zero => simp [ticksBank]
  | succ a ih => rw [Nat.succ_add, ticksBank, ticksBank, ih]

def notDone (s : Frame) : Prop := ∀ b, s.mode ≠ .done b

/-- The driver and isolated sweep act identically up to an unfinished
state. Reaching .done in the isolated sweep is absorbing, so the
nonterminal endpoint implies the whole prefix has yet to publish. -/
theorem active_prefix (p : Bool) (n : ℕ) (f : Frame) (r l q : List Bool)
    (h : notDone (ticksBank p n f)) :
    ticksRow n ⟨.inside p f,r,l,q⟩ =
      ⟨.inside p (ticksBank p n f),r,l,q⟩ := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    cases hf : f.mode with
    | forward _ =>
      simp only [ticksRow, tickRow, hf, ticksBank] at ⊢
      exact ih _ h
    | rewind _ =>
      simp only [ticksRow, tickRow, hf, ticksBank] at ⊢
      exact ih _ h
    | done b =>
      have hh : ∀ k, ticksBank p k f = f := by
        intro k
        induction k with
        | zero => rfl
        | succ k hk => simpa only [ticksBank,tickBank,hf] using hk
      rw [hh] at h
      exact False.elim ((h b) hf)

theorem before_return (s : Ready) (a : Bool) :
    let f : Frame := ⟨.forward (a,false),[],s.tape⟩
    let k := s.tape.length+1+s.tape.length
    let out := ticksBank s.polarity k f
    ∃ b, out.mode = .rewind b ∧ out.left = [] := by
  let xs := s.tape.map (bank s.polarity)
  let f : Frame := ⟨.forward (a,false),[],s.tape⟩
  let out := sweep (a,false) xs
  let k := s.tape.length+1+s.tape.length
  have h : view s.polarity (ticksBank s.polarity k f) =
      ⟨.rewind out.flags.2,[],out.cells⟩ := by
    rw [ticksBank_view]
    have hk : k = xs.length+1+xs.length := by simp [k,xs]
    rw [hk, ticks_add (xs.length+1) xs.length, ticks_add xs.length 1]
    change ticks xs.length (ticks 1 (ticks xs.length ⟨.forward (a,false),[],xs⟩)) = _
    rw [forward_run]
    have hr := rewind_run out.flags.2 out.cells.reverse []
    have hr' : ticks xs.length ⟨.rewind out.flags.2,out.cells.reverse,[]⟩ =
        ⟨.rewind out.flags.2,[],out.cells⟩ := by
      simpa only [out, List.length_reverse, sweep_len, List.reverse_reverse, List.append_nil] using hr
    simp only [List.append_nil]
    exact hr'
  refine ⟨out.flags.2,?_,?_⟩
  · exact congrArg Frame.mode h
  · simpa [view] using congrArg Frame.left h

/-- Read one input cell, run the actual forward/rewind ticks, then
write one quotient cell. No remainder array is copied at publication. -/
theorem one_digit (s : Ready) (a : Bool) (r l q : List Bool) :
    ticksRow (2*s.tape.length+4) ⟨.ready s,a::r,l,q⟩ =
      ⟨.ready (consume s a).1,r,a::l,(consume s a).2 :: q⟩ := by
  let f : Frame := ⟨.forward (a,false),[],s.tape⟩
  let k := s.tape.length+1+s.tape.length
  let mid := ticksBank s.polarity k f
  obtain ⟨b, hm, hl⟩ := before_return s a
  have hm' : mid.mode = .rewind b := hm
  have hl' : mid.left = [] := hl
  have hnd : notDone mid := by simp [notDone, hm']
  have j : job s a = ⟨.done b,[],mid.right⟩ := by
    have he : 2*s.tape.length+2 = k+1 := by dsimp [k]; omega
    rw [job,he,ticksBank_add]
    change tickBank s.polarity mid = _
    simp [tickBank,hm',hl']
  have ht : 2*s.tape.length+4 = 1+k+2 := by dsimp [k]; omega
  rw [ht,ticksRow_add (1+k) 2,ticksRow_add 1 k]
  change ticksRow 2 (ticksRow k ⟨.inside s.polarity f,r,a::l,q⟩) = _
  rw [active_prefix s.polarity k f r (a::l) q hnd]
  change tickRow (tickRow ⟨.inside s.polarity mid,r,a::l,q⟩) = _
  have hstep : tickRow ⟨.inside s.polarity mid,r,a::l,q⟩ =
      ⟨.inside s.polarity ⟨.done b,[],mid.right⟩,r,a::l,q⟩ := by
    simp only [tickRow,hm',tickBank,hl']
  rw [hstep]
  simp only [tickRow,consume,j,borrowOut]

/-- The input stack on the right is MSB first. The left stack records
exactly the consumed sequence in reverse; a preexisting suffix on each
port is preserved by this prefix theorem. -/
theorem row_prefix (s : Ready) (xs r l q : List Bool) (w : ℕ)
    (hz : rem s = 0) (hp : 0 < divisor s)
    (hw : s.tape.length = w+1) (hd : divisor s < 2^w) :
    ticksRow (xs.length*(2*s.tape.length+4))
      ⟨.ready s,xs.reverse++r,l,q⟩ =
    ⟨.ready (row s xs).ready,r,xs++l,(row s xs).quotientBits++q⟩ := by
  induction xs generalizing r with
  | nil => simp [row,ticksRow]
  | cons a xs ih =>
    have hs := (row_refines s xs w hz hp hw hd).1
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons]
    rw [Nat.succ_mul xs.length (2*s.tape.length+4)]
    rw [ticksRow_add (xs.length*(2*s.tape.length+4)) (2*s.tape.length+4), ih]
    have hc : 2*s.tape.length+4 = 2*(row s xs).ready.tape.length+4 := by rw [hs]
    rw [hc,one_digit]
    simp [row]

theorem row_endpoint (s : Ready) (msb : List Bool) (w : ℕ)
    (hz : rem s = 0) (hp : 0 < divisor s)
    (hw : s.tape.length = w+1) (hd : divisor s < 2^w) :
    let t := msb.length*(2*s.tape.length+4)
    let result := row s msb.reverse
    ticksRow (t+1) ⟨.ready s,msb,[],[]⟩ =
      ⟨.halted result.ready,[],msb.reverse,result.quotientBits⟩ ∧
    halted (ticksRow t ⟨.ready s,msb,[],[]⟩) = false := by
  have h := row_prefix s msb.reverse [] [] [] w hz hp hw hd
  simp only [List.length_reverse,List.reverse_reverse,List.append_nil] at h
  dsimp only
  rw [ticksRow_add,h]
  simp [ticksRow,tickRow,halted]

theorem row_first_halt (s : Ready) (msb : List Bool) (w j : ℕ)
    (hz : rem s = 0) (hp : 0 < divisor s)
    (hw : s.tape.length = w+1) (hd : divisor s < 2^w)
    (hj : j < msb.length*(2*s.tape.length+4)+1) :
    halted (ticksRow j ⟨.ready s,msb,[],[]⟩) = false := by
  have h := (row_endpoint s msb w hz hp hw hd).2
  cases he : halted (ticksRow j ⟨.ready s,msb,[],[]⟩) with
  | false => rfl
  | true =>
    have hsplit : msb.length*(2*s.tape.length+4) =
        j + (msb.length*(2*s.tape.length+4)-j) := by omega
    rw [hsplit,ticksRow_add,halted_absorbs he,he] at h
    contradiction

/-- At the first halt, the ready frame and the emitted digit record
give the ordinary unsigned remainder and quotient. -/
theorem halts_divmod (s : Ready) (msb : List Bool) (w : ℕ)
    (hz : rem s = 0) (hp : 0 < divisor s)
    (hw : s.tape.length = w+1) (hd : divisor s < 2^w) :
    let n := NoPECoefficientSignedDivision.value (msb.reverse.map bit)
    let out := ticksRow (msb.length*(2*s.tape.length+4)+1)
      ⟨.ready s,msb,[],[]⟩
    ∃ d, out.phase = .halted d ∧ out.inputRight = [] ∧
      out.inputLeft = msb.reverse ∧ divisor d = divisor s ∧
      NoPECoefficientSignedDivision.value (out.outputLeft.map bit) = n / divisor s ∧
      rem d = n % divisor s := by
  dsimp only
  rw [(row_endpoint s msb w hz hp hw hd).1]
  have ar := row_divmod s msb.reverse w hz hp hw hd
  exact ⟨_,rfl,rfl,rfl,(row_refines s msb.reverse w hz hp hw hd).2.1,ar.1,ar.2⟩

private def denom3 : Ready :=
  ⟨false,[⟨false,true,true⟩,⟨false,true,true⟩,⟨false,false,true⟩]⟩

private def thirteen : Machine :=
  ⟨.ready denom3,[true,true,false,true],[],[]⟩

#guard !(halted (ticksRow 40 thirteen))
#guard halted (ticksRow 41 thirteen)
#guard (ticksRow 41 thirteen).outputLeft == [false,false,true,false]
#guard (ticksRow 41 thirteen).inputLeft == [true,false,true,true]
#guard (ticksRow 41 thirteen).inputRight.isEmpty
#guard halted (ticksRow 1 ⟨.ready denom3,[],[],[]⟩)
#guard (ticksRow 20 ⟨.ready denom3,[true,true,false],[false],[true]⟩).inputRight == [false]
#guard (ticksRow 20 ⟨.ready denom3,[true,true,false],[false],[true]⟩).outputLeft ==
  [true,false,true]

end Coconut.NoPECoefficientDivisionCursor
