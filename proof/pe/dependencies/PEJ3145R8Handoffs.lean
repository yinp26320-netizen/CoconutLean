import PEJ3FramedHeadBitTime

section

set_option autoImplicit false

namespace CoconutDecember.PEJ3PhysicalHorner.HornerScheduleTM

open PEJ3ScoreTape (encodeRows)
open PEJ3ScoreBitInput (SignedWord)

def tableClockConstant (c m d : Nat) : Nat := (2*c+7)+m*d+m+(m+1)*(c+2)+5

/-- Convert the actual seed, sign-inspection and return scan budget
of `table_framed` to the window bound, when each realized stage
fits a uniform cubic bound. -/
theorem table_clock_le_window {B c m d : Nat} (hB : 1 ≤ B)
    (seed : SignedWord) (coeffs : List SignedWord)
    (hWidth : ∀ word ∈ seed::coeffs, word.2.length ≤ c*B^2)
    (hCount : coeffs.length ≤ m*B) :
    CoefficientStageTM.Machine.clock seed.2.length + coeffs.length*(d*B^3) +
        coeffs.length + (encodeRows (seed::coeffs)).length + 5 ≤
      tableClockConstant c m d * B^4 := by
  have hB2 : B ≤ B^2 := by
    rw [pow_two]
    simpa using Nat.mul_le_mul_left B hB
  have hB24 : B^2 ≤ B^4 := by
    rw [show B^4 = (B^2)*(B^2) by ring]
    simpa using Nat.mul_le_mul_left (B^2) (hB.trans hB2)
  have hB14 := hB2.trans hB24
  have hOne4 := hB.trans hB14
  have hSeed := hWidth seed List.mem_cons_self
  have hSeedClock : CoefficientStageTM.Machine.clock seed.2.length ≤ (2*c+7)*B^4 := by
    rw [show (2*c+7)*B^4 = 2*(c*B^4)+7*B^4 by ring]
    have hLeft := hSeed.trans (Nat.mul_le_mul_left c hB24)
    have hRight : 7 ≤ 7*B^4 := by simpa using Nat.mul_le_mul_left 7 hOne4
    unfold CoefficientStageTM.Machine.clock
    omega
  have hIter : coeffs.length*(d*B^3) ≤ (m*d)*B^4 :=
    (Nat.mul_le_mul_right (d*B^3) hCount).trans_eq (by ring)
  have hCount4 := hCount.trans (Nat.mul_le_mul_left m hB14)
  have hRows : (seed::coeffs).length ≤ (m+1)*B := by
    rw [Nat.add_mul,Nat.one_mul,List.length_cons]
    omega
  have hFrameBound : c*B^2+2 ≤ (c+2)*B^2 := by
    rw [Nat.add_mul]
    have hTwo : 2 ≤ 2*B^2 := by simpa using Nat.mul_le_mul_left 2 (hB.trans hB2)
    omega
  have hThree4 : B^3 ≤ B^4 := by
    rw [show B^4 = B^3*B by ring]
    simpa using Nat.mul_le_mul_left (B^3) hB
  have hEncoded := PEJ3PhysicalCoeffSeek.encodeRows_length_le (seed::coeffs) (c*B^2) hWidth
  have hCells : (encodeRows (seed::coeffs)).length ≤ ((m+1)*(c+2))*B^4 := calc
    _ ≤ ((m+1)*B)*((c+2)*B^2) := hEncoded.trans (Nat.mul_le_mul hRows hFrameBound)
    _ = ((m+1)*(c+2))*B^3 := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hThree4
  have hPad : 5 ≤ 5*B^4 := by simpa using Nat.mul_le_mul_left 5 hOne4
  calc
    _ ≤ (2*c+7)*B^4 + (m*d)*B^4 + m*B^4 + ((m+1)*(c+2))*B^4 + 5*B^4 :=
      Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hSeedClock hIter)
        hCount4) hCells) hPad
    _ = _ := by unfold tableClockConstant; ring

#print axioms table_clock_le_window

end CoconutDecember.PEJ3PhysicalHorner.HornerScheduleTM

end

section

namespace CoconutDecember.PEJ3FixedTape.GridDividerResetTM

open Turing PETaggedPortsTM
open PETagFrames (StackMap)
open PEJ3ScoreTape (Cell Cursor)
open PEJ3TapeWrite (writeRight writeRight_spec)
open PEJ3PhysicalPrimitive (Traffic)
open PEJ3PhysicalDivider (Config)
open PEJ3PhysicalDivider.Loop (Stream FeedResult sweep sweepFrom reset)
open GridDividerFeedTM (Port frames trialReturn useFed)
open RewindTM (Runs)
open private trialStart streamFinish observedReads from PEJ3FramedHeadBitTime

inductive Slot where
  | wide | denominator | trial
  deriving DecidableEq, Repr

inductive Phase where
  | rewind (slot : Slot) (borrow : Bool)
  | emit (borrow : Bool)
  | loop | reject
  deriving DecidableEq, Repr

private abbrev Code := Pulse Port Cell Phase
private def leftPort : Slot → Port
  | .wide => .wideL
  | .denominator => .denL
  | .trial => .trialL
private def rightPort : Slot → Port
  | .wide => .wideR
  | .denominator => .denR
  | .trial => .trialR
private def nextPhase (i : Slot) (borrow : Bool) : Phase :=
  match i with
  | .wide => .rewind .denominator borrow
  | .denominator => .rewind .trial borrow
  | .trial => .emit borrow

def restore (s : Stream) (i : Slot) (cursor : Cursor) : Stream :=
  match i with
  | .wide => {s with wide := cursor}
  | .denominator => {s with denominator := cursor}
  | .trial => {s with trial := cursor}

private def has (c : Cell) (tag : Option Cell) : Bool := decide (tag = some c)
private def isBit : Option Cell → Bool
  | some (.bit _) => true
  | _ => false

/-- Rewind precisely the selected scratch head, then write the negated
borrow as the next quotient bit. The remainder is already at its trial
return position and never serves as scratch here. -/
def pulse : Phase → Code
  | .rewind i borrow =>
    let move : Code := .pop (leftPort i) (.push (rightPort i) (fun tag => tag.getD .stop) (.jump (.rewind i borrow)))
    .peek (leftPort i) (.branch isBit move
      (.branch (has .origin) (.jump (nextPhase i borrow)) (.jump .reject)))
  | .emit borrow => .pop .quotientR (.push .quotientL (fun _ => .bit (!borrow)) (.jump .loop))
  | p => .jump p

def Active (p : Phase) : Prop := p ≠ .loop ∧ p ≠ .reject

structure Host (tm : FinTM2) (β : Type) where
  feed : GridDividerFeedTM.Host tm β
  labels : Phase ↪ tm.Λ
  loopLink : labels .loop = feed.labels .loop
  installed : ∀ p, Active p → tm.m (labels p) = (pulse p).compile feed.wire feed.register labels

def cfg {tm : FinTM2} {β : Type} (h : Host tm β) (saved : β) (p : Phase) (raw : StackMap tm) : tm.Cfg :=
  ⟨some (h.labels p),h.feed.register.encode (none,saved),raw⟩

variable {tm : FinTM2} {β : Type}

private theorem one (h : Host tm β) (saved : β) (p next : Phase) (before after : Stream)
    (ambient raw : StackMap tm) (matched : h.feed.wire.Matches ambient raw (frames before))
    (active : Active p) (ev : (pulse p).eval none (frames before) = (next,frames after)) :
    ∃ raw', h.feed.wire.Matches ambient raw' (frames after) ∧
      tm.step (cfg h saved p raw) = some (cfg h saved next raw') := by
  change ∃ raw', _ ∧ some (TM2.stepAux (tm.m (h.labels p)) _ _) = _
  rw [h.installed _ active]
  have one := Pulse.compile_eval h.feed.wire h.feed.register h.labels (pulse p) none saved ambient raw (frames before) matched
  dsimp only at one
  rw [ev] at one
  obtain ⟨raw',match',step'⟩ := one
  exact ⟨raw',match',congrArg some step'⟩

private theorem prepend {α : Type} {next : α → Option α} {a b c : α} {n : Nat}
    (first : next a = some b) (rest : Runs next b c n) : Runs next a c (n+1) := by
  unfold Runs at rest ⊢
  rw [Function.iterate_succ_apply]
  change (fun s : Option α => s.bind next)^[n] (next a) = some c
  rw [first,rest]

private theorem chain {α : Type} {next : α → Option α} {a b c : α} {n m : Nat}
    (first : Runs next a b n) (more : Runs next b c m) : Runs next a c (n+m) := by
  unfold Runs at first more ⊢
  rw [Nat.add_comm,Function.iterate_add_apply,first,more]

private theorem scan_bit (h : Host tm β) (saved : β) (i : Slot) (borrow b : Bool) (s : Stream)
    (left right : List Cell) (ambient raw : StackMap tm)
    (matched : h.feed.wire.Matches ambient raw (frames (restore s i ⟨.bit b :: left,right⟩))) :
    ∃ raw', h.feed.wire.Matches ambient raw' (frames (restore s i ⟨left,.bit b :: right⟩)) ∧
      tm.step (cfg h saved (.rewind i borrow) raw) = some (cfg h saved (.rewind i borrow) raw') := by
  apply one h saved _ _ _ _ ambient raw matched (by simp [Active])
  refine Prod.ext ?_ (funext fun p => ?_)
  · cases i <;> rfl
  · cases i <;> cases p <;> rfl

private theorem scan_origin (h : Host tm β) (saved : β) (i : Slot) (borrow : Bool) (s : Stream)
    (past right : List Cell) (ambient raw : StackMap tm)
    (matched : h.feed.wire.Matches ambient raw (frames (restore s i ⟨.origin :: past,right⟩))) :
    ∃ raw', h.feed.wire.Matches ambient raw' (frames (restore s i ⟨.origin :: past,right⟩)) ∧
      tm.step (cfg h saved (.rewind i borrow) raw) = some (cfg h saved (nextPhase i borrow) raw') := by
  apply one h saved _ _ _ _ ambient raw matched (by simp [Active])
  cases i <;> rfl

/-- The exact existing origin sweep costs its adjacent moves, and one
stationary inspection to jump to the next installed phase. -/
theorem sweep_success (h : Host tm β) (saved : β) (i : Slot) (borrow : Bool) (s : Stream)
    (source dst out other : Cursor) (work : Traffic) (ambient raw : StackMap tm)
    (success : sweep false source dst = some (out,other,work))
    (matched : h.feed.wire.Matches ambient raw (frames (restore s i source))) :
    ∃ raw', h.feed.wire.Matches ambient raw' (frames (restore s i out)) ∧
      Runs tm.step (cfg h saved (.rewind i borrow) raw) (cfg h saved (nextPhase i borrow) raw') (work.moves+1) := by
  rcases source with ⟨left,right⟩
  induction left generalizing right raw out other work with
  | nil => simp [sweep,sweepFrom] at success
  | cons cell left ih =>
    cases cell with
    | origin =>
      change some ((⟨.origin :: left,right⟩ : Cursor),dst,(⟨1,0,0⟩ : Traffic)) = _ at success
      cases Option.some.inj success
      exact scan_origin h saved i borrow s left right ambient raw matched
    | bit b =>
      change (sweep false ⟨left,.bit b :: right⟩ dst).map
        (fun (x,y,t) => (x,y,(⟨1,0,1⟩ : Traffic).add t)) = _ at success
      obtain ⟨⟨after,other',work'⟩,rest,eq⟩ := Option.map_eq_some_iff.mp success
      obtain ⟨mid,match',first⟩ := scan_bit h saved i borrow b s left right ambient raw matched
      obtain ⟨last,match'',final⟩ := ih (right := .bit b :: right) (out := after) (other := other')
        (work := work') (raw := mid) rest match'
      cases eq
      exact ⟨last,match'',by simpa [Traffic.add,Nat.add_comm,Nat.add_left_comm] using prepend first final⟩
    | sign | stop | endRows => simp [sweep,sweepFrom] at success

private theorem emit_bit (h : Host tm β) (saved : β) (borrow : Bool) (s : Stream)
    (ambient raw : StackMap tm) (matched : h.feed.wire.Matches ambient raw (frames s)) :
    let out := {s with quotient := writeRight (.bit (!borrow)) s.quotient}
    ∃ raw', h.feed.wire.Matches ambient raw' (frames out) ∧
      tm.step (cfg h saved (.emit borrow) raw) = some (GridDividerFeedTM.cfg h.feed saved .loop raw') := by
  have hEval : (pulse (.emit borrow)).eval none (frames s) =
      (.loop,frames {s with quotient := writeRight (.bit (!borrow)) s.quotient}) := by
    rcases s with ⟨num,wide,den,trial,rem,⟨left,right⟩⟩
    refine Prod.ext rfl (funext fun p => ?_)
    cases p <;> simp [pulse,Pulse.eval,frames,Function.update,writeRight_spec]
  obtain ⟨last,match',run⟩ := one h saved (.emit borrow) .loop s _ ambient raw matched (by simp [Active]) hEval
  have link : cfg h saved .loop last = GridDividerFeedTM.cfg h.feed saved .loop last := by
    unfold cfg GridDividerFeedTM.cfg
    rw [h.loopLink]
  exact ⟨last,match',link ▸ run⟩

/-- Start from the actual trial return and the existing `Loop.reset`
receipt. All three scratch sweeps and the quotient-bit write run in the
same host. The next label is the original outer loop on the live tapes. -/
theorem reset_emit (h : Host tm β) (trial : GridDividerFeedTM.TrialLink h.feed)
    (enter : ∀ borrow, trial.labels (.halt,borrow) = h.labels (.rewind .wide borrow))
    (saved : β) (s : Stream) (c returned : Config) (work : Traffic) (ambient raw : StackMap tm)
    (halted : c.label = .halt) (success : reset c = some (returned,work))
    (matched : h.feed.wire.Matches ambient raw (frames (trialReturn s c))) :
    let out := {trialReturn s returned with quotient := writeRight (.bit (!returned.borrow)) s.quotient}
    ∃ raw', h.feed.wire.Matches ambient raw' (frames out) ∧
      Runs tm.step (GridDividerTrialTM.cfg (trial.host h.feed) saved c raw)
        (GridDividerFeedTM.cfg h.feed saved .loop raw') (work.moves+4) := by
  unfold reset at success
  obtain ⟨⟨wide,_,w⟩,hw,success⟩ := Option.bind_eq_some_iff.mp success
  obtain ⟨⟨den,_,d⟩,hd,success⟩ := Option.bind_eq_some_iff.mp success
  obtain ⟨⟨scratch,_,t⟩,ht,success⟩ := Option.bind_eq_some_iff.mp success
  cases Option.some.inj success
  let start := trialReturn s c
  let afterW := restore start .wide wide
  let afterD := restore afterW .denominator den
  let afterT := restore afterD .trial scratch
  obtain ⟨a,ha,first⟩ := sweep_success h saved .wide c.borrow start c.wide _ _ _ _ ambient raw hw (by exact matched)
  obtain ⟨b,hb,second⟩ := sweep_success h saved .denominator c.borrow afterW c.denominator _ _ _ _ ambient a hd ha
  obtain ⟨e,he,third⟩ := sweep_success h saved .trial c.borrow afterD c.trial _ _ _ _ ambient b ht hb
  obtain ⟨last,hLast,lastStep⟩ := emit_bit h saved c.borrow afterT ambient e he
  have join : GridDividerTrialTM.cfg (trial.host h.feed) saved c raw = cfg h saved (.rewind .wide c.borrow) raw := by
    change (⟨some (trial.labels (c.label,c.borrow)),h.feed.register.encode (none,saved),raw⟩ : tm.Cfg) = _
    rw [halted,enter]
    rfl
  have final : Runs tm.step (cfg h saved (.emit c.borrow) e) (GridDividerFeedTM.cfg h.feed saved .loop last) 1 := lastStep
  have run := chain (chain (chain first second) third) final
  have clock : w.moves+1+(d.moves+1)+(t.moves+1)+1 = (w.add (d.add t)).moves+4 := by
    simp only [Traffic.add]
    omega
  rw [clock] at run
  exact ⟨last,hLast,join.symm ▸ run⟩

private theorem advance_receipts (s : Stream) (out : PEJ3PhysicalDivider.Loop.ColumnResult s)
    (success : PEJ3PhysicalDivider.Loop.advanceToLabel s = some out) :
    ∃ fed ret work,
      PEJ3PhysicalDivider.Loop.feed s.numerator s.remainder s.wide = some fed ∧
      reset (PEJ3PhysicalDivider.runUntilLabel (trialStart s fed)).1 = some (ret,work) ∧
      ret.label = .halt ∧ out.next = streamFinish s fed ret ∧ work.moves ≤ out.traffic.moves := by
  unfold PEJ3PhysicalDivider.Loop.advanceToLabel at success
  split at success
  · contradiction
  · rename_i fed hFed
    obtain ⟨⟨ret,work⟩,hReset,success⟩ := Option.bind_eq_some_iff.mp success
    by_cases stopped : ret.label = .halt
    · simp only [stopped,if_true,pure,Option.some.injEq] at success
      subst out
      refine ⟨fed,ret,work,hFed,hReset,stopped,rfl,?_⟩
      simp only [Traffic.add]
      omega
    · simp [stopped] at success

/-- One entire actual restoring column on a single fixed host, from
its outer loop label back to that same label. Starting and returned
frames match the existing successful `advanceToLabel` call exactly. -/
theorem column_framed (h : Host tm β) (linked : GridDividerFeedTM.TrialLink h.feed)
    (enter : ∀ borrow, linked.labels (.halt,borrow) = h.labels (.rewind .wide borrow))
    (saved : β) (b : Bool) (rem den wideReserve trialReserve : List Bool)
    (hWidth : rem.length = den.length) (hWide : wideReserve.length = den.length+1)
    (hTrial : trialReserve.length = den.length+1)
    (np nt wp wt dp dt tp tt rp rt : List Cell) (quotient : Cursor) (ambient raw : StackMap tm)
    (matched : h.feed.wire.Matches ambient raw (frames
      ⟨⟨np,.bit b :: nt⟩,PEJ3PhysicalDivider.Loop.ready wp wideReserve wt,
        PEJ3PhysicalDivider.Loop.ready dp (den++[false]) dt,PEJ3PhysicalDivider.Loop.ready tp trialReserve tt,
        ⟨rem.map Cell.bit ++ .origin :: rp,rt⟩,quotient⟩)) :
    let before : Stream := ⟨⟨np,.bit b :: nt⟩,PEJ3PhysicalDivider.Loop.ready wp wideReserve wt,
      PEJ3PhysicalDivider.Loop.ready dp (den++[false]) dt,PEJ3PhysicalDivider.Loop.ready tp trialReserve tt,
      ⟨rem.map Cell.bit ++ .origin :: rp,rt⟩,quotient⟩
    ∃ (out : PEJ3PhysicalDivider.Loop.ColumnResult before) (raw' : StackMap tm) (used : Nat),
      PEJ3PhysicalDivider.Loop.advanceToLabel before = some out ∧ used ≤ 14*den.length+22 ∧
      h.feed.wire.Matches ambient raw' (frames out.next) ∧
      Runs tm.step (GridDividerFeedTM.cfg h.feed saved .loop raw)
        (GridDividerFeedTM.cfg h.feed saved .loop raw') used := by
  dsimp only
  let before : Stream := ⟨⟨np,.bit b :: nt⟩,PEJ3PhysicalDivider.Loop.ready wp wideReserve wt,
    PEJ3PhysicalDivider.Loop.ready dp (den++[false]) dt,PEJ3PhysicalDivider.Loop.ready tp trialReserve tt,
    ⟨rem.map Cell.bit ++ .origin :: rp,rt⟩,quotient⟩
  have bounds := PEJ3PhysicalDivider.Loop.advance_framed b rem den wideReserve trialReserve
    hWidth hWide hTrial np nt wp wt dp dt tp tt rp rt quotient
  obtain ⟨out,hAdvance,_,hCost⟩ := PEJ3PhysicalDivider.Loop.advanceToLabel_of_advance bounds
  obtain ⟨fed,mid,trialSteps,hFed,hTrialSteps,halted,hMid,hFirst⟩ := GridDividerFeedTM.feed_then_trial
    h.feed linked saved before b rem den wideReserve trialReserve hWidth hWide
    np nt wp wt dp dt tp tt rp rt ambient raw matched
  obtain ⟨fed',ret,work,hFed',hReset,_,hNext,hWork⟩ := advance_receipts before out hAdvance
  have same := Option.some.inj (hFed'.symm.trans hFed)
  subst fed'
  obtain ⟨last,hLast,hFinal⟩ := reset_emit h linked enter saved (useFed before fed)
    (PEJ3PhysicalDivider.runUntilLabel (trialStart before fed)).1 ret work ambient mid halted hReset hMid
  have hMatch : h.feed.wire.Matches ambient last (frames out.next) := by
    rw [hNext]
    exact hLast
  rw [hCost] at hWork
  refine ⟨out,last,_,hAdvance,?_,hMatch,chain hFirst hFinal⟩
  dsimp only at hWork
  omega

def framedStream (num den rem wideReserve trialReserve : List Bool)
    (np nt wp wt dp dt tp tt rp rt : List Cell) (quotient : Cursor) : Stream :=
  ⟨⟨np,num.map Cell.bit ++ .stop :: nt⟩,PEJ3PhysicalDivider.Loop.ready wp wideReserve wt,
    PEJ3PhysicalDivider.Loop.ready dp (den++[false]) dt,PEJ3PhysicalDivider.Loop.ready tp trialReserve tt,
    ⟨rem.map Cell.bit ++ .origin :: rp,rt⟩,quotient⟩

/-- Repeat the actual restoring column on the returned raw stacks and
stop on the real numerator sentinel. This implements the complete
unsigned restoring loop with its original `runStopped` receipt. -/
theorem runStopped_framed (h : Host tm β) (linked : GridDividerFeedTM.TrialLink h.feed)
    (enter : ∀ borrow, linked.labels (.halt,borrow) = h.labels (.rewind .wide borrow))
    (saved : β) (num den rem wideReserve trialReserve : List Bool)
    (hWidth : rem.length = den.length) (hWide : wideReserve.length = den.length+1)
    (hTrial : trialReserve.length = den.length+1)
    (np nt wp wt dp dt tp tt rp rt : List Cell) (quotient : Cursor) (ambient raw : StackMap tm)
    (matched : h.feed.wire.Matches ambient raw (frames
      (framedStream num den rem wideReserve trialReserve np nt wp wt dp dt tp tt rp rt quotient))) :
    let before := framedStream num den rem wideReserve trialReserve np nt wp wt dp dt tp tt rp rt quotient
    ∃ final cost raw' used, PEJ3PhysicalDivider.Loop.runStopped before = some (final,cost) ∧
      used ≤ num.length*(14*den.length+22)+1 ∧ h.feed.wire.Matches ambient raw' (frames final) ∧
      Runs tm.step (GridDividerFeedTM.cfg h.feed saved .loop raw)
        (GridDividerFeedTM.cfg h.feed saved .finished raw') used := by
  dsimp only
  induction num generalizing rem wideReserve trialReserve np quotient raw with
  | nil =>
    let s := framedStream [] den rem wideReserve trialReserve np nt wp wt dp dt tp tt rp rt quotient
    obtain ⟨hStop,last,hLast,hRun⟩ := GridDividerFeedTM.stop_dispatch_matches h.feed saved s np nt ambient raw matched
    exact ⟨s,_,last,1,hStop,by simp,hLast,hRun⟩
  | cons b num ih =>
    let s := framedStream (b::num) den rem wideReserve trialReserve np nt wp wt dp dt tp tt rp rt quotient
    obtain ⟨col,mid,used,hCol,hUsed,hMid,hRun⟩ := column_framed h linked enter saved b rem den
      wideReserve trialReserve hWidth hWide hTrial np (num.map Cell.bit ++ .stop :: nt)
      wp wt dp dt tp tt rp rt quotient ambient raw matched
    have ref := PEJ3PhysicalDivider.Loop.advance_framed b rem den wideReserve trialReserve hWidth hWide hTrial
      np (num.map Cell.bit ++ .stop :: nt) wp wt dp dt tp tt rp rt quotient
    obtain ⟨col',hCol',hNext,_⟩ := PEJ3PhysicalDivider.Loop.advanceToLabel_of_advance ref
    have same := Option.some.inj (hCol'.symm.trans hCol)
    subst col'
    let shifted := b::rem
    let ext := den++[false]
    let sub := PEJ3BitSubtract.subtractBits shifted ext false
    let lower := (if sub.2 then shifted else sub.1).dropLast
    let nextQuotient := writeRight (.bit (!sub.2)) quotient
    let after := framedStream num den lower shifted sub.1 (.bit b :: np) nt wp wt dp dt tp tt rp rt nextQuotient
    have hNext' : col.next = after := hNext
    have hShifted : shifted.length = den.length+1 := by simp [shifted,hWidth]
    have hExt : ext.length = den.length+1 := by simp [ext]
    have hSub : sub.1.length = den.length+1 :=
      (PEJ3BitSubtract.subtract_spec shifted ext false (hShifted.trans hExt.symm)).1.trans hShifted
    have hLower : lower.length = den.length := by
      unfold lower
      split <;> simp only [List.length_dropLast,hShifted,hSub,Nat.add_sub_cancel]
    have matchAfter : h.feed.wire.Matches ambient mid (frames after) := hNext' ▸ hMid
    obtain ⟨last,cost,final,later,hRest,hLater,hFinal,runRest⟩ := ih lower shifted sub.1 hLower hShifted hSub
      (.bit b :: np) nextQuotient mid matchAfter
    refine ⟨last,observedReads 1 (col.traffic.add cost),final,used+later,?_,?_,hFinal,chain hRun runRest⟩
    · change PEJ3PhysicalDivider.Loop.runStopped s = _
      rw [PEJ3PhysicalDivider.Loop.runStopped]
      change (match PEJ3PhysicalDivider.Loop.advanceToLabel s with
        | none => none
        | some col => (PEJ3PhysicalDivider.Loop.runStopped col.next).map _) = _
      change PEJ3PhysicalDivider.Loop.advanceToLabel s = some col at hCol
      change PEJ3PhysicalDivider.Loop.runStopped after = some (last,cost) at hRest
      rw [hCol]
      change (PEJ3PhysicalDivider.Loop.runStopped col.next).map _ = _
      rw [hNext',hRest]
      rfl
    · calc
        used+later ≤ (14*den.length+22)+(num.length*(14*den.length+22)+1) := Nat.add_le_add hUsed hLater
        _ = (b::num).length*(14*den.length+22)+1 := by
          rw [List.length_cons, Nat.add_mul num.length 1, Nat.one_mul]
          ac_rfl

#print axioms sweep_success
#print axioms reset_emit
#print axioms column_framed
#print axioms runStopped_framed

end CoconutDecember.PEJ3FixedTape.GridDividerResetTM

end

section

set_option autoImplicit false

namespace CoconutDecember.PEJ3FixedTape.GridDividerToFloorTM

open Turing PETaggedPortsTM
open PETagFrames (StackMap)
open PEJ3ScoreTape (Cell Cursor)
open PEJ3PhysicalDivider.Loop (Stream)
open Floor (initial runLeft)
open RewindTM (Runs)

inductive Reader where
  | quotientLeft | quotientRight | remainderLeft | remainderRight

def Reader.feedPort : Reader → GridDividerFeedTM.Port
  | .quotientLeft => .quotientL
  | .quotientRight => .quotientR
  | .remainderLeft => .remL
  | .remainderRight => .remR

def Reader.floorPort : Reader → GridFloorTM.Port
  | .quotientLeft => .qLeft
  | .quotientRight => .qRight
  | .remainderLeft => .rLeft
  | .remainderRight => .rRight

variable {tm : FinTM2} {β : Type}

/-- Use the actual saved sign and the four live quotient/remainder halves
produced by the restoring loop. The output halves already exist. -/
structure Link (feed : GridDividerFeedTM.Host tm β) (floor : GridFloorTM.Host tm β) where
  negative : β → Bool
  key : ∀ p : Reader, feed.wire.port p.feedPort = floor.wire.port p.floorPort
  codec : ∀ (p : Reader) (tag : Cell),
    (key p ▸ feed.wire.encode p.feedPort tag) = floor.wire.encode p.floorPort tag
  jump : tm.m (feed.labels .finished) =
    .load (fun v => floor.register.encode (none,(feed.register.decode v).2))
      (.goto (fun v => floor.labels (.scanRemainder (negative (floor.register.decode v).2) false)))

private theorem sharedPort (feed : GridDividerFeedTM.Host tm β) (floor : GridFloorTM.Host tm β)
    (link : Link feed floor) (raw : StackMap tm) (p : Reader) (bits : List Cell)
    (registered : raw (feed.wire.port p.feedPort) = bits.map (feed.wire.encode p.feedPort)) :
    raw (floor.wire.port p.floorPort) = bits.map (floor.wire.encode p.floorPort) := by
  have agreement {a b : tm.K} (e : a = b) (f : Cell → tm.Γ a) (g : Cell → tm.Γ b)
      (hCodec : ∀ tag, (e ▸ f tag) = g tag) (hData : raw a = bits.map f) :
      raw b = bits.map g := by
    cases e
    rw [hData]
    exact List.map_congr_left (fun tag _ => hCodec tag)
  exact agreement (link.key p) _ _ (link.codec p) registered

theorem handoff (feed : GridDividerFeedTM.Host tm β) (floor : GridFloorTM.Host tm β)
    (link : Link feed floor) (saved : β) (final : Stream) (dst : Cursor)
    (ambient raw : StackMap tm) (hStream : feed.wire.Matches ambient raw (GridDividerFeedTM.frames final))
    (hPast : raw (floor.wire.port .outLeft) = dst.left.map (floor.wire.encode .outLeft))
    (hHead : raw (floor.wire.port .outRight) = dst.right.map (floor.wire.encode .outRight)) :
    let args := initial (link.negative saved) final.quotient final.remainder dst
    tm.step (GridDividerFeedTM.cfg feed saved .finished raw) = some (GridFloorTM.cfg floor saved args raw) ∧
      floor.wire.Matches raw raw (GridFloorTM.frames args) := by
  refine ⟨?_,?_,fun _ _ => rfl⟩
  · change some (TM2.stepAux (tm.m (feed.labels .finished)) (feed.register.encode (none,saved)) raw) = _
    simp only [link.jump,TM2.stepAux,feed.register.decode_encode,floor.register.decode_encode]
    rfl
  · intro port
    cases port with
    | qLeft => exact sharedPort feed floor link raw .quotientLeft _ (hStream.1 .quotientL)
    | qRight => exact sharedPort feed floor link raw .quotientRight _ (hStream.1 .quotientR)
    | rLeft => exact sharedPort feed floor link raw .remainderLeft _ (hStream.1 .remL)
    | rRight => exact sharedPort feed floor link raw .remainderRight _ (hStream.1 .remR)
    | outLeft => exact hPast
    | outRight => exact hHead

/-- Lower the exact floor receipt on the quotient and remainder returned
by the actual restoring machine. Account for the installed dispatch. -/
theorem floor_from_return (feed : GridDividerFeedTM.Host tm β) (floor : GridFloorTM.Host tm β)
    (link : Link feed floor) (saved : β) (final : Stream) (dst : Cursor)
    (ambient raw : StackMap tm) (hStream : feed.wire.Matches ambient raw (GridDividerFeedTM.frames final))
    (hPast : raw (floor.wire.port .outLeft) = dst.left.map (floor.wire.encode .outLeft))
    (hHead : raw (floor.wire.port .outRight) = dst.right.map (floor.wire.encode .outRight))
    (rounded : Floor.Config) (charged : Floor.Traffic)
    (success : runLeft (initial (link.negative saved) final.quotient final.remainder dst) =
      some (rounded,charged)) :
    ∃ out, floor.wire.Matches raw out (GridFloorTM.frames rounded) ∧
      Runs tm.step (GridDividerFeedTM.cfg feed saved .finished raw)
        (GridFloorTM.cfg floor saved rounded out) (charged.ticks+1) := by
  obtain ⟨hEnter,hFloor⟩ := handoff feed floor link saved final dst ambient raw hStream hPast hHead
  obtain ⟨out,hOut,hRun⟩ :=
    GridFloorTM.runLeft_mach floor saved _ rounded charged raw raw hFloor success
  refine ⟨out,hOut,?_⟩
  unfold Runs at hRun ⊢
  rw [Function.iterate_succ_apply]
  change (fun v : Option tm.Cfg => v.bind tm.step)^[charged.ticks]
    (tm.step (GridDividerFeedTM.cfg feed saved .finished raw)) = _
  rw [hEnter, hRun]

/-- The signed division receipt identifies exactly the same unsigned
return. This joins the original floor computation on that result. -/
theorem from_signed_receipt (feed : GridDividerFeedTM.Host tm β) (floor : GridFloorTM.Host tm β)
    (link : Link feed floor) (saved : β) (input final : Stream) (dst : Cursor)
    (ambient raw : StackMap tm) (hStream : feed.wire.Matches ambient raw (GridDividerFeedTM.frames final))
    (hPast : raw (floor.wire.port .outLeft) = dst.left.map (floor.wire.encode .outLeft))
    (hHead : raw (floor.wire.port .outRight) = dst.right.map (floor.wire.encode .outRight))
    (used : PEJ3PhysicalPrimitive.Traffic) (result : Floor.SignedResult)
    (quotient : PEJ3PhysicalDivider.Loop.runStopped input = some (final,used))
    (signed : Floor.runSignedStopped (link.negative saved) input dst = some result) :
    ∃ out, floor.wire.Matches raw out (GridFloorTM.frames result.floor) ∧
      Runs tm.step (GridDividerFeedTM.cfg feed saved .finished raw)
        (GridFloorTM.cfg floor saved result.floor out) (result.floorWork.ticks+1) := by
  unfold Floor.runSignedStopped at signed
  rw [quotient] at signed
  change (runLeft (initial (link.negative saved) final.quotient final.remainder dst)).bind _ =
    some result at signed
  obtain ⟨⟨rounded,steps⟩,hRound,hResult⟩ := Option.bind_eq_some_iff.mp signed
  cases Option.some.inj hResult
  exact floor_from_return feed floor link saved final dst ambient raw hStream hPast hHead
    rounded steps hRound

#print axioms from_signed_receipt
#print axioms floor_from_return
#print axioms handoff

end CoconutDecember.PEJ3FixedTape.GridDividerToFloorTM

end

section

set_option autoImplicit false

namespace CoconutDecember.PEJ3FixedTape.GridSignedDividerTM

open Turing PETaggedPortsTM
open PETagFrames (StackMap)
open PEJ3ScoreTape (Cell Cursor)
open RewindTM (Runs)
open GridDividerResetTM (framedStream)

/-- Execute the actual unsigned restoring calls and then signed floor
on the same machine, sharing the live quotient and remainder tapes.
The initial marked denominator and its fixed-width work area are given. -/
theorem run_framed {tm : FinTM2} {β : Type} (divider : GridDividerResetTM.Host tm β)
    (trial : GridDividerFeedTM.TrialLink divider.feed)
    (enter : ∀ borrow, trial.labels (.halt,borrow) = divider.labels (.rewind .wide borrow))
    (floor : GridFloorTM.Host tm β)
    (link : GridDividerToFloorTM.Link divider.feed floor)
    (saved : β) (num den rem wideReserve trialReserve : List Bool)
    (hWidth : rem.length = den.length) (hWide : wideReserve.length = den.length+1)
    (hTrial : trialReserve.length = den.length+1)
    (np nt wp wt dp dt tp tt rp rt : List Cell) (quotient dst : Cursor)
    (ambient raw : StackMap tm)
    (matched : divider.feed.wire.Matches ambient raw (GridDividerFeedTM.frames
      (framedStream num den rem wideReserve trialReserve np nt wp wt dp dt tp tt rp rt quotient)))
    (apartPast : ∀ p, divider.feed.wire.port p ≠ floor.wire.port .outLeft)
    (apartHead : ∀ p, divider.feed.wire.port p ≠ floor.wire.port .outRight)
    (hPast : ambient (floor.wire.port .outLeft) = dst.left.map (floor.wire.encode .outLeft))
    (hHead : ambient (floor.wire.port .outRight) = dst.right.map (floor.wire.encode .outRight))
    (result : Floor.SignedResult)
    (signed : Floor.runSignedStopped (link.negative saved)
      (framedStream num den rem wideReserve trialReserve np nt wp wt dp dt tp tt rp rt quotient) dst =
      some result) :
    ∃ final out ticks, floor.wire.Matches final out (GridFloorTM.frames result.floor) ∧
      ticks ≤ num.length*(14*den.length+22)+result.floorWork.ticks+2 ∧
      Runs tm.step (GridDividerFeedTM.cfg divider.feed saved .loop raw)
        (GridFloorTM.cfg floor saved result.floor out) ticks := by
  obtain ⟨stream,work,final,used,hUnsigned,hUsed,hMatch,hRun⟩ :=
    GridDividerResetTM.runStopped_framed divider trial enter saved num den rem wideReserve trialReserve
      hWidth hWide hTrial np nt wp wt dp dt tp tt rp rt quotient ambient raw matched
  have hasPast := (hMatch.2 (floor.wire.port .outLeft) apartPast).trans hPast
  have hasHead := (hMatch.2 (floor.wire.port .outRight) apartHead).trans hHead
  obtain ⟨out,hOut,hFloor⟩ := GridDividerToFloorTM.from_signed_receipt divider.feed floor link
    saved _ stream dst ambient final hMatch hasPast hasHead work result hUnsigned signed
  refine ⟨final,out,used+(result.floorWork.ticks+1),hOut,by omega,?_⟩
  unfold Runs at hRun hFloor ⊢
  rw [Nat.add_comm used (result.floorWork.ticks+1),Function.iterate_add_apply,hRun]
  exact hFloor

#print axioms run_framed

end CoconutDecember.PEJ3FixedTape.GridSignedDividerTM

end

section

namespace CoconutDecember.PEJ3FixedTape.GridDividerResetTM

open Turing PETaggedPortsTM
open PETagFrames (RegisterSlice StackMap)
open PEJ3ScoreTape (Cell)
open GridDividerFeedTM (Port frames)

local instance : Fintype Port := Fintype.ofList [.numL,.numR,.wideL,.wideR,.denL,.denR,.trialL,.trialR,
  .remL,.remR,.quotientL,.quotientR] (by intro p; cases p <;> simp)
local instance : Fintype Cell := Fintype.ofList [.origin,.sign false,.sign true,.bit false,.bit true,.stop,.endRows]
  (by intro c; cases c <;> (try (rename_i b; cases b)) <;> simp)
local instance : Fintype GridDividerFeedTM.Phase :=
  Fintype.ofList [.loop,.copyRemainder,.rewindWide,.trial,.finished,.reject] (by intro p; cases p <;> simp)
local instance : Fintype PEJ3PhysicalDivider.Label := Fintype.ofList [.subtract,.dropGuard,.copy,.halt,.reject]
  (by intro p; cases p <;> simp)
local instance : Fintype Phase := Fintype.ofList
  [.rewind .wide false,.rewind .wide true,.rewind .denominator false,.rewind .denominator true,
    .rewind .trial false,.rewind .trial true,.emit false,.emit true,.loop,.reject] (by
      intro p
      cases p with
      | rewind slot borrow => cases slot <;> cases borrow <;> simp
      | emit borrow => cases borrow <;> simp
      | _ => simp)

private abbrev L := GridDividerFeedTM.Phase ⊕ (GridDividerTrialTM.Control ⊕ Phase)
private def toFeed : GridDividerFeedTM.Phase ↪ L := ⟨Sum.inl,fun {_ _} eq => Sum.inl.inj eq⟩

private def trialLabel : GridDividerTrialTM.Control → L
  | (.subtract,false) => .inl .trial
  | (.halt,b) => .inr (.inr (.rewind .wide b))
  | p => .inr (.inl p)
private def backTrial : L → GridDividerTrialTM.Control
  | .inl .trial => (.subtract,false)
  | .inr (.inr (.rewind .wide b)) => (.halt,b)
  | .inr (.inl p) => p
  | _ => (.reject,false)
private def toTrial : GridDividerTrialTM.Control ↪ L :=
  ⟨trialLabel,Function.LeftInverse.injective (g := backTrial) (by
    rintro ⟨p,b⟩; cases p <;> cases b <;> rfl)⟩

private def resetLabel : Phase → L
  | .loop => .inl .loop
  | p => .inr (.inr p)
private def backReset : L → Phase
  | .inl .loop => .loop
  | .inr (.inr p) => p
  | _ => .reject
private def toReset : Phase ↪ L :=
  ⟨resetLabel,Function.LeftInverse.injective (g := backReset) (by intro p; cases p <;> rfl)⟩

private abbrev alphabet : Option Port → Type
  | none => Bool
  | some _ => Cell
private def template : FinTM2 where
  K := Option Port
  k₀ := some .numR
  k₁ := none
  Γ := alphabet
  Γk₀Fin := inferInstanceAs (Fintype Cell)
  Λ := L
  main := .inl .loop
  σ := Option Cell × Bool
  initialState := (none,false)
  m := fun _ => .halt

private def wire : Wiring template Port Cell where
  port := ⟨fun p => some p,fun {_ _} eq => Option.some.inj eq⟩
  encode := fun _ c => c
  decode := fun _ c => some c
  decode_encode := fun _ _ => rfl
private def reg : RegisterSlice template Cell Bool := ⟨id,id,fun _ => rfl⟩
private def trialWire : Wiring template GridDividerTrialTM.Port Cell where
  port := GridDividerFeedTM.trialPorts.trans wire.port
  encode p := wire.encode (GridDividerFeedTM.trialPorts p)
  decode p := wire.decode (GridDividerFeedTM.trialPorts p)
  decode_encode p := wire.decode_encode (GridDividerFeedTM.trialPorts p)

private def schedule : L → template.Stmt
  | .inl .trial => (GridDividerTrialTM.pulse (.subtract,false)).compile trialWire reg toTrial
  | .inl .finished => .halt
  | .inl .reject => .halt
  | .inl phase => (GridDividerFeedTM.pulse phase).compile wire reg toFeed
  | .inr (.inl phase) => (GridDividerTrialTM.pulse phase).compile trialWire reg toTrial
  | .inr (.inr phase) => (pulse phase).compile wire reg toReset
private abbrev machine : FinTM2 := {template with m := schedule}

private def startRaw (s : PEJ3PhysicalDivider.Loop.Stream) : StackMap machine
  | none => [true,false]
  | some p => frames s p
private def eqb {α : Type} [DecidableEq α] (a b : α) : Bool := decide (a = b)
private def advanceToStop : Nat → machine.Cfg → Option (Nat × machine.Cfg)
  | 0, _ => none
  | fuel+1, s =>
    if eqb (α := Option L) s.l (some (.inl .finished)) then some (0,s)
    else (machine.step s).bind fun next => (advanceToStop fuel next).map fun (ticks,res) => (ticks+1,res)

private def ports : List Port := [.numL,.numR,.wideL,.wideR,.denL,.denR,.trialL,.trialR,.remL,.remR,
  .quotientL,.quotientR]
private def tested : PEJ3PhysicalDivider.Loop.Stream := framedStream [true,false,true,false] [true,true]
  [false,false] [false,false,false] [false,false,false] [.origin] [.endRows] [.stop] [.endRows]
  [.stop] [.sign false] [.origin] [.sign true] [.bit false] [Cell.endRows] ⟨[.origin,.stop],[.sign false]⟩

private def execute : Option (Nat × Bool × List Cell × List Cell) := do
  let expected ← PEJ3PhysicalDivider.Loop.runStopped tested
  let start : machine.Cfg := ⟨some (.inl .loop),(none,true),startRaw tested⟩
  let (ticks,last) ← advanceToStop 202 start
  let same := ports.all fun p => eqb (α := List Cell) (last.stk (some p)) (frames expected.1 p)
  return (ticks,same && eqb (α := List Bool) (last.stk none) [true,false] &&
    eqb (α := Option Cell × Bool) last.var (none,true),last.stk (some .quotientL),last.stk (some .remL))

#guard execute == some (105,true,[.bit true,.bit true,.bit false,.bit false,.origin,.stop],
  [.bit true,.bit false,.origin,.bit false])

end CoconutDecember.PEJ3FixedTape.GridDividerResetTM

end

section

set_option autoImplicit false

namespace CoconutDecember.PEJ3FixedTape.GridPreparedToLoopTM

open Turing PETaggedPortsTM
open PETagFrames (StackMap)
open PEJ3ScoreTape (Cell Cursor)
open PEJ3PhysicalDivider
open RewindTM (Runs)

inductive Shared where
  | denL | denR | wideL | wideR | trialL | trialR | remL | remR

def Shared.prep : Shared → GridDividerPrepTM.Port
  | .denL => .denL | .denR => .denR | .wideL => .wideL | .wideR => .wideR
  | .trialL => .trialL | .trialR => .trialR | .remL => .remL | .remR => .remR

def Shared.feed : Shared → GridDividerFeedTM.Port
  | .denL => .denL | .denR => .denR | .wideL => .wideL | .wideR => .wideR
  | .trialL => .trialL | .trialR => .trialR | .remL => .remL | .remR => .remR

inductive Offered where
  | numL | numR | quotientL | quotientR

def Offered.feed : Offered → GridDividerFeedTM.Port
  | .numL => .numL | .numR => .numR | .quotientL => .quotientL | .quotientR => .quotientR

def initialStream (prepared : Prepare.Config) (num quotient : Cursor) : Loop.Stream :=
  ⟨num,prepared.wide,prepared.denominator,prepared.trial,prepared.remainder,quotient⟩

variable {tm : FinTM2} {β : Type}

structure Link (prepare : GridDividerPrepTM.Host tm β) (divider : GridDividerFeedTM.Host tm β) where
  key : ∀ p : Shared, prepare.wire.port p.prep = divider.wire.port p.feed
  codec : ∀ (p : Shared) (tag : Cell),
    (key p ▸ prepare.wire.encode p.prep tag) = divider.wire.encode p.feed tag
  apart : ∀ (p : Offered) q, prepare.wire.port q ≠ divider.wire.port p.feed
  dispatch : tm.m (prepare.labels .halt) =
    .load (fun v => divider.register.encode (none,(prepare.register.decode v).2))
      (.goto (fun _ => divider.labels .loop))

private theorem encode_transfer (raw : StackMap tm) {a b : tm.K} (e : a = b) (f : Cell → tm.Γ a)
    (g : Cell → tm.Γ b) (bits : List Cell) (sf : raw a = bits.map f) (h : ∀ tag, (e ▸ f tag) = g tag) :
    raw b = bits.map g := by
  cases e
  rw [sf]
  exact List.map_congr_left (fun tag _ => h tag)

/-- The divider reads the actual guard words from preparation, and
the unowned numerator and quotient from the same unchanged host stacks. -/
theorem handoff (prepare : GridDividerPrepTM.Host tm β) (divider : GridDividerFeedTM.Host tm β)
    (link : Link prepare divider) (saved : β) (ready : Prepare.Config) (halted : ready.phase = .halt)
    (numerator quotient : Cursor) (ambient raw : StackMap tm)
    (matched : prepare.wire.Matches ambient raw (GridDividerPrepTM.frames ready))
    (offered : ∀ p : Offered, ambient (divider.wire.port p.feed) =
      (GridDividerFeedTM.frames (initialStream ready numerator quotient) p.feed).map
        (divider.wire.encode p.feed)) :
    tm.step (GridDividerPrepTM.cfg prepare saved ready raw) =
      some (GridDividerFeedTM.cfg divider saved .loop raw) ∧
      divider.wire.Matches raw raw (GridDividerFeedTM.frames (initialStream ready numerator quotient)) := by
  refine ⟨?_,?_,fun _ _ => rfl⟩
  · change some (TM2.stepAux (tm.m (prepare.labels ready.phase)) (prepare.register.encode (none,saved)) raw) = _
    simp only [halted,link.dispatch,TM2.stepAux,prepare.register.decode_encode]
    rfl
  · have inherited (p : Offered) : raw (divider.wire.port p.feed) =
        (GridDividerFeedTM.frames (initialStream ready numerator quotient) p.feed).map
          (divider.wire.encode p.feed) := (matched.2 _ (link.apart p)).trans (offered p)
    have shared (p : Shared) : raw (divider.wire.port p.feed) =
        (GridDividerFeedTM.frames (initialStream ready numerator quotient) p.feed).map
          (divider.wire.encode p.feed) := by
      have same : GridDividerPrepTM.frames ready p.prep =
          GridDividerFeedTM.frames (initialStream ready numerator quotient) p.feed := by cases p <;> rfl
      exact encode_transfer raw (link.key p) _ _ _ ((matched.1 p.prep).trans (congrArg
        (fun cells => cells.map (prepare.wire.encode p.prep)) same)) (link.codec p)
    intro port
    cases port
    case numL => exact inherited .numL
    case numR => exact inherited .numR
    case quotientL => exact inherited .quotientL
    case quotientR => exact inherited .quotientR
    case denL => exact shared .denL
    case denR => exact shared .denR
    case wideL => exact shared .wideL
    case wideR => exact shared .wideR
    case trialL => exact shared .trialL
    case trialR => exact shared .trialR
    case remL => exact shared .remL
    case remR => exact shared .remR

/-- From the two shifted operand frames and a positive divisor,
execute preparation, all quotient columns, and signed floor. The
machine uses its stop markers to determine the lengths at runtime. -/
theorem run_prepared_framed (prep : GridDividerPrepTM.Host tm β)
    (divider : GridDividerResetTM.Host tm β) (trial : GridDividerFeedTM.TrialLink divider.feed)
    (enter : ∀ borrow, trial.labels (.halt,borrow) = divider.labels (.rewind .wide borrow))
    (floor : GridFloorTM.Host tm β)
    (toLoop : Link prep divider.feed) (toFloor : GridDividerToFloorTM.Link divider.feed floor)
    (saved : β) (num den : List Bool) (positive : 0 < PEJ3BitSubtract.value den)
    (np nt sp st dp ds wp ws tp ts rp rs qp qt op ot : List Cell) (ambient raw : StackMap tm)
    (matched : prep.wire.Matches ambient raw (GridDividerPrepTM.frames
      ⟨.copy,Prepare.ready sp den st,⟨.origin::dp,ds⟩,⟨.origin::wp,ws⟩,
        ⟨.origin::tp,ts⟩,⟨.origin::rp,rs⟩⟩))
    (offered : ∀ p : Offered, ambient (divider.feed.wire.port p.feed) =
      (GridDividerFeedTM.frames
        (initialStream ⟨.copy,Prepare.ready sp den st,⟨.origin::dp,ds⟩,⟨.origin::wp,ws⟩,
          ⟨.origin::tp,ts⟩,⟨.origin::rp,rs⟩⟩ ⟨np,num.map Cell.bit ++ .stop::nt⟩ ⟨.origin::qp,qt⟩)
        p.feed).map (divider.feed.wire.encode p.feed))
    (prepPast : ∀ p, prep.wire.port p ≠ floor.wire.port .outLeft)
    (prepHead : ∀ p, prep.wire.port p ≠ floor.wire.port .outRight)
    (loopPast : ∀ p, divider.feed.wire.port p ≠ floor.wire.port .outLeft)
    (loopHead : ∀ p, divider.feed.wire.port p ≠ floor.wire.port .outRight)
    (hPast : ambient (floor.wire.port .outLeft) = op.map (floor.wire.encode .outLeft))
    (hHead : ambient (floor.wire.port .outRight) = ot.map (floor.wire.encode .outRight)) :
    let setup : Prepare.Config := ⟨.copy,Prepare.ready sp den st,⟨.origin::dp,ds⟩,⟨.origin::wp,ws⟩,
      ⟨.origin::tp,ts⟩,⟨.origin::rp,rs⟩⟩
    let divisorInput : Cursor := ⟨np,num.map Cell.bit ++ .stop::nt⟩
    let output := PEJ3ScoreTape.encodeWord (PEJ3SignedFloor.floorBits (toFloor.negative saved) num den)
    ∃ receipt beforeFloor last ticks,
      runPreparedStopped (toFloor.negative saved) setup divisorInput ⟨.origin::qp,qt⟩ ⟨op,ot⟩ =
        some receipt ∧ receipt.result.floor.output = ⟨output.reverse++op,ot.drop output.length⟩ ∧
      floor.wire.Matches beforeFloor last (GridFloorTM.frames receipt.result.floor) ∧
      ticks ≤ 3*den.length+6+num.length*(14*den.length+22)+receipt.result.floorWork.ticks+3 ∧
      Runs tm.step (GridDividerPrepTM.cfg prep saved setup raw)
        (GridFloorTM.cfg floor saved receipt.result.floor last) ticks := by
  dsimp only
  let source := Prepare.ready sp den st
  let setup : Prepare.Config := ⟨.copy,source,⟨.origin::dp,ds⟩,⟨.origin::wp,ws⟩,
    ⟨.origin::tp,ts⟩,⟨.origin::rp,rs⟩⟩
  let reserve := List.replicate (den.length+1) false
  let zeroRem := List.replicate den.length false
  let ready : Prepare.Config := ⟨.halt,source,Prepare.ready dp (den++[false]) (ds.drop (den.length+2)),
    Prepare.ready wp reserve (ws.drop (den.length+2)),Prepare.ready tp reserve (ts.drop (den.length+2)),
    ⟨zeroRem.map Cell.bit ++ .origin::rp,rs.drop den.length⟩⟩
  let numerator : Cursor := ⟨np,num.map Cell.bit ++ .stop::nt⟩
  let q : Cursor := ⟨.origin::qp,qt⟩
  let dst : Cursor := ⟨op,ot⟩
  obtain ⟨mid,cPrep,hCost,hPrepare,hMid,hRun⟩ :=
    GridDividerPrepTM.prepare_framed prep saved den sp st dp ds wp ws tp ts rp rs ambient raw matched
  change Prepare.run setup = some (ready,_) at hPrepare
  change prep.wire.Matches ambient mid (GridDividerPrepTM.frames ready) at hMid
  change Runs tm.step (GridDividerPrepTM.cfg prep saved setup raw)
    (GridDividerPrepTM.cfg prep saved ready mid) cPrep at hRun
  have unowned : ∀ p : Offered, ambient (divider.feed.wire.port p.feed) =
      (GridDividerFeedTM.frames (initialStream ready numerator q) p.feed).map
        (divider.feed.wire.encode p.feed) := by
    intro p
    cases p <;> exact offered _
  obtain ⟨hJump,hLoop⟩ := handoff prep divider.feed toLoop saved ready rfl numerator q ambient mid hMid unowned
  obtain ⟨receipt,hReceipt,_,_,_,_,hOutput⟩ :=
    runPreparedStopped_framed (toFloor.negative saved) num den positive np nt sp st dp ds wp ws tp ts rp rs qp qt op ot
  have reference := hReceipt
  change runPreparedStopped (toFloor.negative saved) setup numerator q dst = _ at reference
  unfold runPreparedStopped at reference
  rw [hPrepare] at reference
  change (Floor.runSignedStopped (toFloor.negative saved) (initialStream ready numerator q) dst).bind _ =
    some receipt at reference
  obtain ⟨result,hResult,hIdent⟩ := Option.bind_eq_some_iff.mp reference
  cases Option.some.inj hIdent
  have width : zeroRem.length = den.length := by simp [zeroRem]
  have workWidth : reserve.length = den.length+1 := by simp [reserve]
  obtain ⟨beforeFloor,last,steps,hLast,hSteps,hSigned⟩ := GridSignedDividerTM.run_framed divider
    trial enter floor toFloor saved num den zeroRem reserve reserve width workWidth workWidth
    np nt wp (ws.drop (den.length+2)) dp (ds.drop (den.length+2)) tp (ts.drop (den.length+2))
    rp (rs.drop den.length) q dst mid mid hLoop loopPast loopHead
    ((hMid.2 _ prepPast).trans hPast) ((hMid.2 _ prepHead).trans hHead) result hResult
  have enterLoop : Runs tm.step (GridDividerPrepTM.cfg prep saved setup raw)
    (GridDividerFeedTM.cfg divider.feed saved .loop mid) (cPrep+1) := by
    unfold Runs at hRun ⊢
    rw [Nat.add_comm cPrep 1,Function.iterate_add_apply,Function.iterate_one,hRun]
    exact hJump
  refine ⟨_,beforeFloor,last,cPrep+1+steps,hReceipt,hOutput,hLast,?_,?_⟩
  · change cPrep+1+steps ≤
      3*den.length+6+num.length*(14*den.length+22)+result.floorWork.ticks+3
    omega
  · unfold Runs at enterLoop hSigned ⊢
    rw [Nat.add_comm (cPrep+1) steps,Function.iterate_add_apply,enterLoop]
    exact hSigned

#print axioms run_prepared_framed
#print axioms handoff

end CoconutDecember.PEJ3FixedTape.GridPreparedToLoopTM

end

/-! ### Installed J.3 subroutines

The same finite control can be placed in a larger address space. Five cell
tapes hold the accumulator, multiplier, product, coefficient and the source.
Each has a pair of stacks. The six native binary stacks are shared between
successive multiplications. All remaining pairs are passed through as data.
-/

namespace CoconutDecember.PEJ3Installed

open Turing PETagFrames PEJ3PhysicalHorner PEJ3FixedTape
open PEJ3FixedStack.Multiply (Slot Control program)
open PEJ3ScoreTape (Cell Cursor encodeWord encodeRows)
open PEJ3ScoreBitInput (SignedWord)
open PEJ3WeightBitCost (hornerProduct hornerStep normalizedStep)
open PEJ3FixedStack.Physical (Represents)
open RewindTM (Runs)

set_option autoImplicit false
set_option maxHeartbeats 1300000

scoped instance slotsFinite : Fintype Slot :=
  Fintype.ofList PEJ3MultiplyTM.slots PEJ3MultiplyTM.slots_cover
scoped instance controlsFinite : Fintype Control :=
  Fintype.ofList PEJ3MultiplyTM.controls PEJ3MultiplyTM.coversControls
scoped instance cellsFinite : Fintype Cell :=
  Fintype.ofList [.origin,.sign false,.sign true,.bit false,.bit true,.stop,.endRows] (by
    intro c
    cases c with
    | sign b | bit b => cases b <;> decide
    | _ => decide)

inductive Tape where
  | acc | score | product | coefficient | source
  deriving DecidableEq, Repr

scoped instance tapeFinite : Fintype Tape :=
  Fintype.ofList [.acc,.score,.product,.coefficient,.source] (by intro i; cases i <;> decide)

abbrev Key (A : Type) := Slot ⊕ ((Tape ⊕ A) × Bool)
abbrev Sym {A : Type} : Key A → Type
  | .inl _ => Option Bool
  | .inr _ => Cell
abbrev Register := Option Cell × Option (Slot → Option Bool)
abbrev Instruction (A L : Type) := TM2.Stmt (Sym (A := A)) L Register

structure Table (A L : Type) where
  start : L
  code : L → Instruction A L

variable {A L : Type} [Fintype A] [DecidableEq A] [Fintype L]

abbrev machine (t : Table A L) : FinTM2 where
  K := Key A
  k₀ := .inl .operand
  k₁ := .inr (.inl .acc,true)
  Γ := Sym
  Λ := L
  main := t.start
  σ := Register
  initialState := (none,none)
  m := t.code

abbrev blank (a : L) : Table A L := ⟨a,fun _ => .halt⟩

def tag (t : Table A L) : RegisterSlice (machine t) Cell Unit where
  encode := fun v => (v.1,none)
  decode := fun v => (v.1,())
  decode_encode := by rintro ⟨_,_⟩; rfl

def nativeReg (t : Table A L) : PEJ3StackHost.Slice (machine t) Slot Unit where
  encode := fun v => (none,v.1)
  decode := fun v => (v.2,())
  decode_encode := by rintro ⟨_,_⟩; rfl

def nativePorts (t : Table A L) : PEJ3StackHost.Wiring (machine t) Slot where
  port := Function.Embedding.inl
  encode := fun _ => some
  decode := fun _ => id
  decode_encode := by intros; rfl

def pair (i j : Tape ⊕ A) : Port → ((Tape ⊕ A) × Bool)
  | .sourceLeft => (i,false)
  | .sourceRight => (i,true)
  | .scratchLeft => (j,false)
  | .scratchRight => (j,true)

def wires (t : Table A L) (i j : Tape ⊕ A) (apart : i ≠ j) :
    Wiring (machine t) Cell where
  port := ⟨fun p => .inr (pair i j p),by
    intro p q h
    cases p <;> cases q <;> simp_all [pair,Ne.symm apart]⟩
  encode := fun _ => id
  decode := fun _ => some
  decode_encode := by intros; rfl

def core (t : Table A L) (i j : Tape) (apart : i ≠ j) :=
  wires t (.inl i) (.inl j) (fun h => apart (Sum.inl.inj h))

def onTape (s : Drive.State) : Tape → Cursor
  | .acc => s.acc
  | .score => s.score
  | .product => s.productScratch
  | .coefficient => s.coefficientScratch
  | .source => s.source

def half (c : Cursor) (b : Bool) : List Cell := if b then c.right else c.left

def memory (t : Table A L) (a : A → Cursor) (s : Drive.State) : StackMap (machine t)
  | .inl _ => []
  | .inr (.inl i,b) => half (onTape s i) b
  | .inr (.inr i,b) => half (a i) b

def atPC (t : Table A L) (pc : L) (a : A → Cursor) (s : Drive.State) : (machine t).Cfg :=
  ⟨some pc,(none,none),memory t a s⟩

theorem seq {α : Type} {step : α → Option α} {x y z : α} {m n : Nat}
    (p : Runs step x y m) (q : Runs step y z n) : Runs step x z (m+n) := by
  unfold Runs at *
  rw [Nat.add_comm m n,Function.iterate_add_apply,p]
  exact q

theorem single {α : Type} {step : α → Option α} {x y : α}
    (h : step x = some y) : Runs step x y 1 := h

theorem goto {t : Table A L} {p q : L} (a : A → Cursor) (s : Drive.State)
    (code : t.code p = .goto (fun _ => q)) :
    (machine t).step (atPC t p a s) = some (atPC t q a s) := by
  change some (TM2.stepAux (t.code p) _ _) = _
  rw [code]
  rfl

namespace Multiply

abbrev Load := FactorLoadTM.Phase
abbrev Write := ProductEmitTM.Phase
abbrev Labels := SignedHornerRepeatSmoke.Labels

scoped instance loadFinite : Fintype Load :=
  Fintype.ofList [.openInput,.sign,.scan,.collect,.put false,.put true,.ready,.reject] (by
    intro p
    cases p with
    | put b => cases b <;> decide
    | _ => decide)
scoped instance writeFinite : Fintype Write :=
  Fintype.ofList [.openOutput false,.openOutput true,.sign false,.sign true,.raw,
    .put false,.put true,.stop,.enterRewind,.rewind,.ready,.reject] (by
      intro p
      cases p with
      | openOutput b | sign b | put b => cases b <;> decide
      | _ => decide)

open private SignedHornerRepeatSmoke.selectLeft SignedHornerRepeatSmoke.selectRight SignedHornerRepeatSmoke.leftPC SignedHornerRepeatSmoke.rightPC SignedHornerRepeatSmoke.nativePC SignedHornerRepeatSmoke.nativeReturn SignedHornerRepeatSmoke.writePC SignedHornerRepeatSmoke.drainPC SignedHornerRepeatSmoke.resumed SignedHornerRepeatSmoke.reject from PEJ3FramedHeadBitTime

def beginPC : Labels := SignedHornerRepeatSmoke.selectLeft
def finishPC : Labels := SignedHornerRepeatSmoke.resumed

def lhs (t : Table A L) := core t .score .acc (by decide)
def rhs (t : Table A L) := core t .acc .score (by decide)
def out (t : Table A L) := core t .acc .product (by decide)

def input (t : Table A L) (i j : Tape) (apart : i ≠ j) (neg : Bool) (k : Slot) :
    FactorLoadTM.Output (machine t) (SignedLoadTM.recoded (core t i j apart) neg) where
  key := .inl k
  encode := some
  apart := by intro p; cases p <;> intro h <;> cases h

def output (t : Table A L) : ProductEmitTM.Codec (machine t) (out t) where
  key := .inl .result
  encode := some
  decode := id
  decode_encode := by intros; rfl
  apart := by intro p; cases p <;> intro h <;> cases h

open PEJ3MultiplyTM (slots controls)

def code (pc : Labels ↪ L) (ret : L) : Labels → Instruction A L :=
  let z : Table A L := blank ret
  fun
  | .inl (.inl (.inl none)) =>
    (SignedLoadTM.choosePulse (fun b => pc (SignedHornerRepeatSmoke.leftPC b .openInput)) (pc SignedHornerRepeatSmoke.reject)).compile (lhs z) (tag z) id
  | .inl (.inl (.inl (some (l,.ready)))) =>
    .load (fun _ => (none,none)) (.goto fun _ => pc (SignedHornerRepeatSmoke.selectRight l))
  | .inl (.inl (.inl (some (_, .reject)))) => .halt
  | .inl (.inl (.inl (some (l,p)))) =>
    FactorLoadTM.code (SignedLoadTM.recoded (lhs z) l) (tag z)
      ((SignedHornerRepeatSmoke.leftPC l).trans pc) (input z .score .acc (by decide) l .operand) p
  | .inl (.inl (.inr (l,none))) =>
    (SignedLoadTM.choosePulse (fun b => pc (SignedHornerRepeatSmoke.rightPC l b .openInput)) (pc SignedHornerRepeatSmoke.reject)).compile (rhs z) (tag z) id
  | .inl (.inl (.inr (l,some (r,.ready)))) =>
    .load (fun _ => (none,none)) (.goto fun _ => pc (SignedHornerRepeatSmoke.nativePC (Bool.xor l r) .reverse))
  | .inl (.inl (.inr (_,some (_, .reject)))) => .halt
  | .inl (.inl (.inr (l,some (r,p)))) =>
    FactorLoadTM.code (SignedLoadTM.recoded (rhs z) r) (tag z)
      ((SignedHornerRepeatSmoke.rightPC l r).trans pc) (input z .acc .score (by decide) r .multiplier) p
  | .inl (.inr (.inl (sign,some control))) =>
    PEJ3StackHost.compile (nativePorts z) (nativeReg z) slots controls program control
      ((SignedHornerRepeatSmoke.nativePC sign).trans pc) (pc (SignedHornerRepeatSmoke.nativeReturn sign))
  | .inl (.inr (.inl (sign,none))) =>
    .load (fun _ => (none,none)) (.goto fun _ => pc (SignedHornerRepeatSmoke.writePC (.openOutput sign)))
  | .inl (.inr (.inr (some .ready))) =>
    .load (fun _ => (none,none)) (.goto fun _ => pc (SignedHornerRepeatSmoke.drainPC .operand))
  | .inl (.inr (.inr none)) | .inl (.inr (.inr (some .reject))) => .halt
  | .inl (.inr (.inr (some p))) =>
    ProductEmitTM.code (out z) (tag z) (SignedHornerRepeatSmoke.writePC.trans pc) (output z) p
  | .inr (some p) => NativeDrainTM.code (tag z) ((nativePorts z).port p) (pc (SignedHornerRepeatSmoke.drainPC p))
      ((NativeDrainTM.next p).elim (pc SignedHornerRepeatSmoke.resumed) (SignedHornerRepeatSmoke.drainPC.trans pc))
  | .inr none => .load (fun _ => (none,none)) (.goto fun _ => ret)

structure Installed (t : Table A L) (pc : Labels ↪ L) (ret : L) : Prop where
  atLabel : ∀ p, t.code (pc p) = code pc ret p

variable {t : Table A L} {pc : Labels ↪ L} {ret : L}

namespace Installed
variable (h : Installed t pc ret)
include h

def first (l : Bool) : FactorLoadTM.Host (machine t) Unit where
  wire := SignedLoadTM.recoded (lhs t) l
  register := tag t
  output := input t .score .acc (by decide) l .operand
  labels := (SignedHornerRepeatSmoke.leftPC l).trans pc
  installed := by
    intro p active
    change t.code (pc (SignedHornerRepeatSmoke.leftPC l p)) = _
    rw [h.atLabel]
    cases p with
    | ready => exact (active.1 rfl).elim
    | reject => exact (active.2 rfl).elim
    | _ => rfl

def second (l r : Bool) : FactorLoadTM.Host (machine t) Unit where
  wire := SignedLoadTM.recoded (rhs t) r
  register := tag t
  output := input t .acc .score (by decide) r .multiplier
  labels := (SignedHornerRepeatSmoke.rightPC l r).trans pc
  installed := by
    intro p active
    change t.code (pc (SignedHornerRepeatSmoke.rightPC l r p)) = _
    rw [h.atLabel]
    cases p with
    | ready => exact (active.1 rfl).elim
    | reject => exact (active.2 rfl).elim
    | _ => rfl

def left : SignedLoadTM.Host (machine t) Unit where
  wire := lhs t
  register := tag t
  choose := pc SignedHornerRepeatSmoke.selectLeft
  reject := pc SignedHornerRepeatSmoke.reject
  magnitude := h.first
  modeWire := fun _ => rfl
  modeRegister := fun _ => rfl
  installed := h.atLabel SignedHornerRepeatSmoke.selectLeft

def right (l : Bool) : SignedLoadTM.Host (machine t) Unit where
  wire := rhs t
  register := tag t
  choose := pc (SignedHornerRepeatSmoke.selectRight l)
  reject := pc SignedHornerRepeatSmoke.reject
  magnitude := h.second l
  modeWire := fun _ => rfl
  modeRegister := fun _ => rfl
  installed := h.atLabel (SignedHornerRepeatSmoke.selectRight l)

def native (b : Bool) : PEJ3StackHost.Host (machine t) Slot Control Unit program where
  wire := nativePorts t
  register := nativeReg t
  labels := (SignedHornerRepeatSmoke.nativePC b).trans pc
  ret := pc (SignedHornerRepeatSmoke.nativeReturn b)
  slots := slots
  controls := controls
  unique := PEJ3MultiplyTM.slots_unique
  coversSlots := PEJ3MultiplyTM.slots_cover
  coversControls := PEJ3MultiplyTM.coversControls
  installed := by
    intro c
    change t.code (pc (SignedHornerRepeatSmoke.nativePC b c)) = _
    rw [h.atLabel]
    rfl

def writer : ProductEmitTM.Host (machine t) Unit where
  wire := out t
  register := tag t
  native := output t
  labels := SignedHornerRepeatSmoke.writePC.trans pc
  installed := by
    intro p active
    change t.code (pc (SignedHornerRepeatSmoke.writePC p)) = _
    rw [h.atLabel]
    cases p with
    | ready => exact (active.1 rfl).elim
    | reject => exact (active.2 rfl).elim
    | _ => rfl

def drain : NativeDrainTM.Host (machine t) Unit where
  wire := nativePorts t
  register := tag t
  labels := SignedHornerRepeatSmoke.drainPC.trans pc
  ret := pc SignedHornerRepeatSmoke.resumed
  installed := by
    intro p
    change t.code (pc (SignedHornerRepeatSmoke.drainPC p)) = _
    rw [h.atLabel]
    rfl


open SignedHornerProductTM (productCursor)

def cost (x y : SignedWord) : Nat :=
  NativeDrainTM.productBudget x y + (x.2.length+y.2.length+7) + 1

/-- Both operands are read, the product is written to its own frame,
and every native slot is empty again upon return. This equality also
covers the table and all caller-owned tape pairs. -/
theorem run (a : A → Cursor) (s : Drive.State) (x y : SignedWord)
    (xp xt yp yt pp pt : List Cell)
    (leftAt : s.acc = Drive.atOrigin x xp xt)
    (rightAt : s.score = Drive.atOrigin y yp yt)
    (resultAt : s.productScratch = ⟨pp,.origin :: pt⟩) :
    ∃ used ≤ cost x y, Runs (machine t).step (atPC t (pc beginPC) a s)
      (atPC t ret a {s with productScratch := productCursor pp pt x y}) used := by
  let r := h.right x.1
  let op := h.native (Bool.xor x.1 y.1)
  let raw := memory t a s
  have ltags : ∀ p, raw (h.left.wire.port p) =
      (FactorLoadTM.frames s.score (Drive.atOrigin x xp xt) p).map (h.left.wire.encode p) := by
    rw [← leftAt]
    intro p
    change _ = (FactorLoadTM.frames s.score s.acc p).map id
    rw [List.map_id]
    cases p <;> rfl
  have rtags : ∀ p, raw (r.wire.port p) =
      (FactorLoadTM.frames s.acc (Drive.atOrigin y yp yt) p).map (r.wire.encode p) := by
    rw [← rightAt]
    intro p
    change _ = (FactorLoadTM.frames s.acc s.score p).map id
    rw [List.map_id]
    cases p <;> rfl
  have wtags : ∀ p, raw (h.writer.wire.port p) =
      (FactorLoadTM.frames s.acc ⟨pp,.origin::pt⟩ p).map (h.writer.wire.encode p) := by
    rw [← resultAt]
    intro p
    change _ = (FactorLoadTM.frames s.acc s.productScratch p).map id
    rw [List.map_id]
    cases p <;> rfl
  have prepared := NativeDrainTM.prepared_of_empty h.left r op raw x y
    rfl rfl (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  obtain ⟨n,bound,prior,trace,clean,written,untouched⟩ :=
    NativeDrainTM.product_repeat_ready h.left r op h.writer h.drain rfl () raw x y s.score s.acc
      s.acc xp xt yp yt pp pt
      (by intro p q eq; cases eq) (by intro p eq; cases eq)
      (by intro p eq; cases eq) (by intro p eq; cases eq) rfl (fun _ => rfl)
      (h.atLabel (SignedHornerRepeatSmoke.leftPC x.1 .ready))
      (h.atLabel (SignedHornerRepeatSmoke.rightPC x.1 y.1 .ready))
      (h.atLabel (SignedHornerRepeatSmoke.nativeReturn (Bool.xor x.1 y.1)))
      (h.atLabel (SignedHornerRepeatSmoke.writePC .ready)) ltags rtags wtags prepared
  let prod := productCursor pp pt x y
  let after := {s with productScratch := prod}
  let done := ProductEmitTM.encode h.writer prior ()
    (ProductEmitTM.state .ready s.acc prod [])
  let mem := NativeDrainTM.clearAll h.drain done.stk
  have agree (p : Port) : mem (h.writer.wire.port p) =
      memory t a after (h.writer.wire.port p) := by
    refine (written p).trans ?_
    change h.writer.wire.stacks _ (FactorLoadTM.frames s.acc prod) (h.writer.wire.port p) = _
    rw [Wiring.stacks_port]
    change (FactorLoadTM.frames s.acc prod p).map id = _
    rw [List.map_id]
    cases p <;> rfl
  have exactMem : mem = memory t a after := by
    funext k
    cases k with
    | inl i => exact clean.1 i
    | inr k =>
      by_cases inside : ∃ p, h.writer.wire.port p = Sum.inr k
      · obtain ⟨p,hp⟩ := inside
        rw [← hp]
        exact agree p
      refine (untouched (.inr k) (by intro p eq; cases eq)
        (fun p eq => inside ⟨p,eq⟩) (by intro eq; cases eq) (by intro eq; cases eq)).trans ?_
      rcases k with ⟨i,b⟩
      cases i with
      | inr _ => rfl
      | inl i =>
        cases i with
        | product =>
          cases b
          · exact (inside ⟨.scratchLeft,rfl⟩).elim
          · exact (inside ⟨.scratchRight,rfl⟩).elim
        | _ => rfl
  change Runs (machine t).step (atPC t (pc beginPC) a s)
    ⟨some (pc finishPC),(none,none),mem⟩ (n+(x.2.length+y.2.length+7)) at trace
  rw [exactMem] at trace
  have retStep : (machine t).step (atPC t (pc finishPC) a after) =
      some (atPC t ret a after) := by
    change some (TM2.stepAux (t.code (pc finishPC)) _ _) = _
    rw [h.atLabel]
    rfl
  refine ⟨n+(x.2.length+y.2.length+7)+1,?_,?_⟩
  · unfold cost
    omega
  · exact seq (m := n+(x.2.length+y.2.length+7)) (n := 1) trace (single retStep)

#print axioms run

end Installed
end Multiply
end CoconutDecember.PEJ3Installed

namespace CoconutDecember.PEJ3Installed

open Turing PETagFrames PEJ3PhysicalHorner PEJ3FixedTape
open PEJ3FixedStack.Multiply (Slot Control program)
open PEJ3ScoreTape (Cell Cursor encodeWord encodeRows)
open PEJ3ScoreBitInput (SignedWord)
open PEJ3WeightBitCost (hornerProduct hornerStep normalizedStep)
open PEJ3FixedStack.Physical (Represents)
open RewindTM (Runs)

set_option autoImplicit false
set_option maxHeartbeats 1400000

namespace Update
open UpdateRouteTM (Phase Decision)
open BorrowTrimTM (orderedLeft orderedRight)

scoped instance : Fintype AddParkedTM.Phase :=
  Fintype.ofList [.entry,.arithmetic (.carry false),.arithmetic (.carry true),
    .arithmetic .writeStop,.arithmetic .halt,.arithmetic .reject,
    .startBack .left,.startBack .right,.startBack .result,.back .left,.back .right,.back .result,
    .ready,.reject] (by
    intro phase
    cases phase with
    | arithmetic state => cases state <;> (try (rename_i bit; cases bit)) <;> simp
    | startBack tape | back tape => cases tape <;> simp
    | _ => simp)

scoped instance : Fintype Trim.Label :=
  Fintype.ofList Trim.labels (fun p => by cases p <;> simp [Trim.labels])

private def allOrders : List Ordering := [.lt,.eq,.gt]

private def allPhases : List Phase :=
  [.openOrigins,.signs,.reject] ++
    ([false,true].flatMap fun p => [false,true].flatMap fun c => allOrders.flatMap fun o =>
      [.compare p c o,.rewindCoefficient ⟨p,c,o⟩,.rewindProduct ⟨p,c,o⟩,
        .closeOrigins ⟨p,c,o⟩,.ready ⟨p,c,o⟩])

scoped instance : Fintype Phase := Fintype.ofList allPhases (by
  intro phase
  cases phase with
  | openOrigins | signs | reject => simp [allPhases]
  | compare p c o => cases p <;> cases c <;> cases o <;> simp [allPhases,allOrders]
  | rewindCoefficient d | rewindProduct d | closeOrigins d | ready d =>
    rcases d with ⟨p,c,o⟩
    cases p <;> cases c <;> cases o <;> simp [allPhases,allOrders])

scoped instance : Fintype BorrowParkedTM.Phase :=
  Fintype.ofList [.entry false,.entry true,.arithmetic (.borrow false),.arithmetic (.borrow true),
    .arithmetic (.halt false),.arithmetic (.halt true),.arithmetic .reject,
    .startBack .left,.startBack .right,.startBack .result,.back .left,.back .right,.back .result,
    .ready,.reject] (by
    intro phase
    cases phase with
    | arithmetic state => cases state <;> (try (rename_i bit; cases bit)) <;> simp
    | startBack tape | back tape => cases tape <;> simp
    | entry bit => cases bit <;> simp
    | _ => simp)


abbrev Labels := Phase ⊕ AddParkedTM.Phase ⊕ (Bool × BorrowParkedTM.Phase) ⊕ (Bool × Trim.Label)

def routePC : Phase ↪ Labels := Function.Embedding.inl
def addPC : AddParkedTM.Phase ↪ Labels := Function.Embedding.inl.trans Function.Embedding.inr
def borrowPC (rev : Bool) : BorrowParkedTM.Phase ↪ Labels :=
  ⟨fun p => .inr (.inr (.inl (rev,p))),by intro x y h; simpa using h⟩
def trimPC (rev : Bool) : Trim.Label ↪ Labels :=
  ⟨fun p => .inr (.inr (.inr (rev,p))),by intro x y h; simpa using h⟩

def switch (decision : Decision) : Labels :=
  match decision.branch with
  | .add _ => addPC .entry
  | .subtract rev negative => borrowPC rev (.entry negative)

def layout (rev : Bool) : PEJ3SixPorts.Port → Tape × Bool
  | .leftPast => (if rev then .coefficient else .product,false)
  | .leftHead => (if rev then .coefficient else .product,true)
  | .rightPast => (if rev then .product else .coefficient,false)
  | .rightHead => (if rev then .product else .coefficient,true)
  | .outPast => (.acc,false)
  | .outHead => (.acc,true)

variable {A L : Type} [Fintype A] [DecidableEq A] [Fintype L]

def six (t : Table A L) (rev : Bool) : PEJ3SixPorts.Wiring (machine t) Cell where
  port := ⟨fun p => .inr (.inl (layout rev p).1,(layout rev p).2),by
    intro p q h
    cases rev <;> cases p <;> cases q <;> cases h <;> rfl⟩
  encode := fun _ => id
  decode := fun _ => some
  decode_encode := by intros; rfl

def trimW (t : Table A L) (rev : Bool) :=
  core t (if rev then .coefficient else .product) .acc (by cases rev <;> decide)

def routeW (t : Table A L) := core t .product .coefficient (by decide)

/-- Equal signs use the adder. Opposite signs select the two input pairs
in the order chosen by the comparison, without copying either operand. -/
def code (pc : Labels ↪ L) (ret : L) : Labels → Instruction A L :=
  let z : Table A L := blank ret
  let add := addPC.trans pc
  fun
  | .inl (.ready d) => .goto (fun _ => pc (switch d))
  | .inl .reject => .halt
  | .inl p => (UpdateRouteTM.pulse p).compile (routeW z) (tag z) (routePC.trans pc)
  | .inr (.inl .ready) => .goto (fun _ => pc (trimPC false .origin))
  | .inr (.inl .reject) => .halt
  | .inr (.inl (.arithmetic (.carry b))) =>
    (AddCoreTM.pulse (.carry b)).compile (six z false) (tag z) (add ∘ AddParkedTM.Phase.arithmetic)
  | .inr (.inl (.arithmetic .writeStop)) =>
    (AddCoreTM.pulse .writeStop).compile (six z false) (tag z) (add ∘ AddParkedTM.Phase.arithmetic)
  | .inr (.inl p) => (AddParkedTM.localPulse p).compile (six z false) (tag z) add
  | .inr (.inr (.inl (r,.ready))) => .goto (fun _ => pc (trimPC r .origin))
  | .inr (.inr (.inl (_,.reject))) => .halt
  | .inr (.inr (.inl (r,.arithmetic (.borrow b)))) =>
    (BorrowCoreTM.pulse (.borrow b)).compile (six z r) (tag z)
      ((borrowPC r).trans pc ∘ BorrowParkedTM.Phase.arithmetic)
  | .inr (.inr (.inl (r,p))) =>
    (BorrowParkedTM.localPulse p).compile (six z r) (tag z) ((borrowPC r).trans pc)
  | .inr (.inr (.inr (_,.halt))) => .goto (fun _ => ret)
  | .inr (.inr (.inr (_,.reject))) => .halt
  | .inr (.inr (.inr (r,p))) => (TrimTM.pulse p).compile (trimW z r) (tag z) ((trimPC r).trans pc)

structure Installed (t : Table A L) (pc : Labels ↪ L) (ret : L) : Prop where
  atLabel : ∀ p, t.code (pc p) = code pc ret p

namespace Installed

variable {t : Table A L} {pc : Labels ↪ L} {ret : L} (h : Installed t pc ret)
include h

def router : UpdateRouteTM.Host (machine t) Unit where
  wire := routeW t
  register := tag t
  labels := routePC.trans pc
  installed := by
    intro p act
    change t.code (pc (routePC p)) = _
    rw [h.atLabel]
    cases p with
    | ready | reject => cases act
    | _ => rfl

def adder : AddParkedTM.Host (machine t) Unit where
  wire := six t false
  register := tag t
  labels := addPC.trans pc
  localInstalled := by
    intro p act
    change t.code (pc (addPC p)) = _
    rw [h.atLabel]
    cases p with
    | arithmetic l => cases l <;> first | rfl | cases act
    | startBack i | back i => cases i <;> rfl
    | ready | reject => cases act
    | _ => rfl
  addInstalled := by
    intro p act
    change t.code (pc (addPC (.arithmetic p))) = _
    rw [h.atLabel]
    cases p with
    | halt | reject => cases act
    | carry b => cases b <;> rfl
    | writeStop => rfl

def borrower (r : Bool) : BorrowParkedTM.Host (machine t) Unit where
  wire := six t r
  register := tag t
  labels := (borrowPC r).trans pc
  localInstalled := by
    intro p act
    change t.code (pc (borrowPC r p)) = _
    rw [h.atLabel]
    cases p with
    | arithmetic l =>
      cases l with
      | halt b => cases b <;> rfl
      | _ => cases act
    | startBack i | back i => cases i <;> rfl
    | ready | reject => cases act
    | _ => rfl
  borrowInstalled := by
    intro p act
    change t.code (pc (borrowPC r (.arithmetic p))) = _
    rw [h.atLabel]
    cases p with
    | halt | reject => cases act
    | _ => rfl

def trimmer (r : Bool) : TrimTM.Host (machine t) Unit where
  wire := trimW t r
  register := tag t
  labels := (trimPC r).trans pc
  installed := by
    intro p act
    change t.code (pc (trimPC r p)) = _
    rw [h.atLabel]
    cases p with
    | halt | reject => cases act
    | _ => rfl

def addLink : UpdateRouteAddTM.Link h.router h.adder where
  key := by intro p; cases p <;> rfl
  codec := by intro p c; cases p <;> rfl
  handoff := id
  dispatch := by
    intro d he
    right
    refine ⟨?_,fun _ => rfl⟩
    change t.code (pc (routePC (.ready d))) = _
    rw [h.atLabel]
    have hs : switch d = addPC .entry := by simp [switch,Decision.branch,he]
    change TM2.Stmt.goto (fun _ => pc (switch d)) = _
    rw [hs]
    rfl

theorem addTrim : AddTrimTM.Link h.adder (h.trimmer false) :=
  ⟨by intro p; cases p <;> rfl, by intro p c; cases p <;> rfl, rfl, h.atLabel (addPC .ready)⟩

theorem borrowLink (r : Bool) : BorrowTrimTM.RouterLink h.router (h.borrower r) r :=
  ⟨by intro p; cases r <;> cases p <;> rfl, by intro p c; cases r <;> cases p <;> rfl, rfl⟩

theorem borrowTrim (r : Bool) : BorrowTrimTM.Link (h.borrower r) (h.trimmer r) :=
  ⟨by intro p; cases r <;> cases p <;> rfl, by intro p c; cases r <;> cases p <;> rfl,
    rfl, h.atLabel (borrowPC r .ready)⟩

theorem borrow_dispatch (d : Decision) (r neg : Bool) (route : d.branch = .subtract r neg) :
    (machine t).m (h.router.labels (.ready d)) = .goto (fun _ => (h.borrower r).labels (.entry neg)) := by
  change t.code (pc (routePC (.ready d))) = _
  rw [h.atLabel]
  have hs : switch d = borrowPC r (.entry neg) := by simp [switch,route]
  change TM2.Stmt.goto (fun _ => pc (switch d)) = _
  rw [hs]
  rfl

end Installed
end Update
end CoconutDecember.PEJ3Installed

namespace CoconutDecember.PEJ3Installed

open Turing PETagFrames PEJ3PhysicalHorner PEJ3FixedTape
open PEJ3FixedStack.Multiply (Slot Control program)
open PEJ3ScoreTape (Cell Cursor encodeWord encodeRows)
open PEJ3ScoreBitInput (SignedWord)
open PEJ3WeightBitCost (hornerProduct hornerStep normalizedStep)
open PEJ3FixedStack.Physical (Represents)
open RewindTM (Runs)

set_option autoImplicit false
set_option maxHeartbeats 1400000

variable {A L : Type} [Fintype A] [DecidableEq A] [Fintype L]

namespace Update
open UpdateRouteTM (decision Decision)
open BorrowTrimTM (orderedLeft orderedRight)
open HornerScheduleTM (updateClock)

/-- On both operand orders the trim and arithmetic routines own just
the output pair in the final memory. In particular the score and the
post-copy table head do not need to be restored by an extra scan. -/
theorem six_frame (t : Table A L) (a : A → Cursor) (s : Drive.State) (r : Bool) (out : Cursor) :
    (six t r).stacks (memory t a s)
      (AddParkedTM.frame (orderedLeft r s.productScratch s.coefficientScratch)
        (orderedRight r s.productScratch s.coefficientScratch) out) =
    memory t a {s with acc := out} := by
  funext k
  by_cases inside : ∃ p, (six t r).port p = k
  · obtain ⟨p,rfl⟩ := inside
    rw [PEJ3SixPorts.Wiring.stacks_port]
    change (AddParkedTM.frame _ _ _ p).map id = _
    rw [List.map_id]
    cases r <;> cases p <;> rfl
  rw [PEJ3SixPorts.Wiring.stacks_other _ _ _ _ (fun p eq => inside ⟨p,eq⟩)]
  cases k with
  | inl _ => rfl
  | inr k =>
    rcases k with ⟨i,b⟩
    cases i with
    | inr _ => rfl
    | inl i =>
      cases i with
      | acc =>
        cases b
        · exact (inside ⟨.outPast,rfl⟩).elim
        · exact (inside ⟨.outHead,rfl⟩).elim
      | _ => rfl

theorem borrow_frame (t : Table A L) (a : A → Cursor) (s : Drive.State) (r : Bool) (out : Cursor) :
    (six t r).stacks (memory t a s)
      (BorrowParkedTM.frame (orderedLeft r s.productScratch s.coefficientScratch)
        (orderedRight r s.productScratch s.coefficientScratch) out) =
    memory t a {s with acc := out} := by
  have frame (x y : Cursor) : BorrowParkedTM.frame x y out = AddParkedTM.frame x y out := by
    funext p
    cases p <;> rfl
  rw [frame,six_frame]

def updated (s : Drive.State) (x y c : SignedWord) (op ot : List Cell) : Drive.State :=
  {s with acc := Drive.atOrigin (normalizedStep x y c) op (Drive.accumulatorTail x y c ot)}

namespace Installed
variable {t : Table A L} {pc : Labels ↪ L} {ret : L} (h : Installed t pc ret)
include h

theorem finish (a : A → Cursor) (s : Drive.State) (r : Bool) :
    (machine t).step (atPC t (pc (trimPC r .halt)) a s) = some (atPC t ret a s) :=
  goto a s (h.atLabel (trimPC r .halt))

theorem equal_signs (a : A → Cursor) (s : Drive.State) (x y c : SignedWord)
    (pp pt cp ct op ot : List Cell)
    (prodAt : s.productScratch = Drive.atOrigin (hornerProduct x y) pp pt)
    (coefAt : s.coefficientScratch = Drive.atOrigin c cp ct)
    (destAt : s.acc = ⟨op,.origin::ot⟩) (same : (hornerProduct x y).1 = c.1) :
    ∃ used ≤ updateClock (hornerProduct x y) c,
      Runs (machine t).step (atPC t (pc (routePC .openOrigins)) a s)
        (atPC t (pc (trimPC false .halt)) a (updated s x y c op ot)) used := by
  let raw := hornerStep x y c
  let kept := normalizedStep x y c
  let stale := (List.replicate (raw.2.length-kept.2.length) (Cell.bit false) ++
    .stop :: ot.drop (raw.2.length+2)).tail
  let write := Drive.atOrigin raw op (ot.drop (raw.2.length+2))
  let final := Drive.atOrigin kept op stale
  let before := AddParkedTM.cfg h.adder (memory t a s) () .entry
    s.productScratch s.coefficientScratch s.acc
  let written := AddParkedTM.cfg h.adder (memory t a s) () .ready
    s.productScratch s.coefficientScratch write
  let trimmed := TrimTM.cfg (h.trimmer false) written.stk () s.productScratch ⟨.halt,final⟩
  have initial : before.stk = memory t a s := six_frame t a s false s.acc
  have last : trimmed.stk = memory t a (updated s x y c op ot) := by
    have finish := HornerWritebackLayout.add_final h.addTrim (memory t a s) ()
      s.productScratch s.coefficientScratch write final
    have eq : updated s x y c op ot = {s with acc := final} := by
      simp only [updated, Drive.accumulatorTail, same, if_true]
      rfl
    rw [eq]
    exact finish.trans (six_frame t a s false final)
  obtain ⟨n,bound,trace⟩ :=
    UpdateRouteAddTM.horner_framed h.addLink h.addTrim (memory t a s) () x y c same pp pt cp ct op ot
  rw [← prodAt,← coefAt,← destAt] at trace
  change Runs (machine t).step ⟨some (pc (routePC .openOrigins)),(none,none),before.stk⟩
    ⟨some (pc (trimPC false .halt)),(none,none),trimmed.stk⟩ n at trace
  rw [initial,last] at trace
  refine ⟨n,?_,trace⟩
  unfold updateClock
  omega


theorem opposite_signs (a : A → Cursor) (s : Drive.State) (x y c : SignedWord)
    (pp pt cp ct op ot : List Cell)
    (prodAt : s.productScratch = Drive.atOrigin (hornerProduct x y) pp pt)
    (coefAt : s.coefficientScratch = Drive.atOrigin c cp ct)
    (destAt : s.acc = ⟨op,.origin::ot⟩) (opp : (hornerProduct x y).1 ≠ c.1)
    (rev neg : Bool) (route : (decision (hornerProduct x y) c).branch = .subtract rev neg) :
    ∃ used ≤ updateClock (hornerProduct x y) c,
      Runs (machine t).step (atPC t (pc (routePC .openOrigins)) a s)
        (atPC t (pc (trimPC rev .halt)) a (updated s x y c op ot)) used := by
  let prod := hornerProduct x y
  let raw := hornerStep x y c
  let kept := normalizedStep x y c
  let stale := (List.replicate (raw.2.length-kept.2.length) (Cell.bit false) ++
    .stop :: ot.drop (max prod.2.length c.2.length+2)).tail
  let write := Drive.atOrigin raw op (ot.drop (raw.2.length+2))
  let final := Drive.atOrigin kept op stale
  let l := orderedLeft rev s.productScratch s.coefficientScratch
  let r := orderedRight rev s.productScratch s.coefficientScratch
  let prev := BorrowParkedTM.cfg (h.borrower rev) (memory t a s) () (.entry neg) l r s.acc
  let written := BorrowParkedTM.cfg (h.borrower rev) (memory t a s) () .ready l r write
  let trimmed := TrimTM.cfg (h.trimmer rev) written.stk () l ⟨.halt,final⟩
  let init := UpdateRouteTM.cfg h.router prev.stk () ⟨.openOrigins,s.productScratch,s.coefficientScratch⟩
  have initial : init.stk = memory t a s :=
    (BorrowTrimTM.router_shared_stacks (h.borrowLink rev) (memory t a s) () .openOrigins neg
      s.productScratch s.coefficientScratch s.acc).trans (borrow_frame t a s rev s.acc)
  have last : trimmed.stk = memory t a (updated s x y c op ot) := by
    have endFrame := HornerWritebackLayout.borrow_final (h.borrowTrim rev) (memory t a s) ()
      l r write final
    have eq : updated s x y c op ot = {s with acc := final} := by
      simp only [updated,Drive.accumulatorTail,if_neg opp]
      rfl
    rw [eq]
    exact endFrame.trans (borrow_frame t a s rev final)
  obtain ⟨n,bound,trace⟩ := BorrowTrimTM.routed_horner_framed (h.borrowLink rev)
    (h.borrowTrim rev) (memory t a s) () x y c opp route (h.borrow_dispatch _ _ _ route)
    pp pt cp ct op ot
  rw [← prodAt,← coefAt,← destAt] at trace
  change Runs (machine t).step ⟨some (pc (routePC .openOrigins)),(none,none),init.stk⟩
    ⟨some (pc (trimPC rev .halt)),(none,none),trimmed.stk⟩ n at trace
  rw [initial,last] at trace
  exact ⟨n,bound.trans (HornerScheduleTM.updateClock_cover_borrow _ _),trace⟩

/-- Compare the actual inputs, take either arithmetic arm and return
with all ports specified, including the stale suffix of the result. -/
theorem run (a : A → Cursor) (s : Drive.State) (x y c : SignedWord)
    (pp pt cp ct op ot : List Cell)
    (prodAt : s.productScratch = Drive.atOrigin (hornerProduct x y) pp pt)
    (coefAt : s.coefficientScratch = Drive.atOrigin c cp ct)
    (destAt : s.acc = ⟨op,.origin::ot⟩) :
    ∃ used ≤ updateClock (hornerProduct x y) c+1,
      Runs (machine t).step (atPC t (pc (routePC .openOrigins)) a s)
        (atPC t ret a (updated s x y c op ot)) used := by
  have route : ∃ rev n, n ≤ updateClock (hornerProduct x y) c ∧
      Runs (machine t).step (atPC t (pc (routePC .openOrigins)) a s)
        (atPC t (pc (trimPC rev .halt)) a (updated s x y c op ot)) n := by
    by_cases same : (hornerProduct x y).1 = c.1
    · exact ⟨false,h.equal_signs a s x y c pp pt cp ct op ot prodAt coefAt destAt same⟩
    have arms : ∃ rev neg, (decision (hornerProduct x y) c).branch = .subtract rev neg := by
      let d := decision (hornerProduct x y) c
      have diff : d.productNegative ≠ d.coefficientNegative := same
      change ∃ r n, d.branch = .subtract r n
      rw [Decision.branch,if_neg diff]
      cases d.magnitude <;> exact ⟨_,_,rfl⟩
    obtain ⟨r,n,hroute⟩ := arms
    exact ⟨r,h.opposite_signs a s x y c pp pt cp ct op ot prodAt coefAt destAt same r n hroute⟩
  obtain ⟨rev,n,hn,htrace⟩ := route
  exact ⟨n+1,Nat.succ_le_succ hn,seq (m := n) (n := 1) htrace (single (h.finish a _ rev))⟩

#print axioms run

end Installed
end Update
end CoconutDecember.PEJ3Installed

namespace CoconutDecember.PEJ3Installed

open Turing PETagFrames PEJ3PhysicalHorner PEJ3FixedTape
open PEJ3FixedStack.Multiply (Slot Control program)
open PEJ3ScoreTape (Cell Cursor encodeWord encodeRows)
open PEJ3ScoreBitInput (SignedWord)
open PEJ3WeightBitCost (hornerProduct hornerStep normalizedStep)
open PEJ3FixedStack.Physical (Represents)
open RewindTM (Runs)

set_option autoImplicit false
set_option maxHeartbeats 1400000

variable {A L : Type} [Fintype A] [DecidableEq A] [Fintype L]

namespace Horner
open HornerScheduleTM (Phase StageFrames driveCfg Packing framedStageClock)
open scoped Multiply Update

scoped instance phaseFinite : Fintype Phase :=
  Fintype.ofList [.enter,.seed,.check,.work,.retreat,.done,.reject] (fun p => by cases p <;> decide)
scoped instance loaderFinite : Fintype CoefficientStageTM.Machine.Phase :=
  Fintype.ofList CoefficientStageTM.Machine.labels CoefficientStageTM.Machine.phase_mem

abbrev Labels := Phase ⊕ (Bool × CoefficientStageTM.Machine.Phase) ⊕ Multiply.Labels ⊕ Update.Labels

def mainPC : Phase ↪ Labels := Function.Embedding.inl
def loaderPC (seed : Bool) : CoefficientStageTM.Machine.Phase ↪ Labels :=
  ⟨fun p => .inr (.inl (seed,p)),by intro x y h; simpa using h⟩
def mulPC : Multiply.Labels ↪ Labels :=
  ⟨fun p => .inr (.inr (.inl p)),by intro x y h; simpa using h⟩
def updatePC : Update.Labels ↪ Labels :=
  ⟨fun p => .inr (.inr (.inr p)),by intro x y h; simpa using h⟩

def loadWire (t : Table A L) (seed : Bool) :=
  core t .source (if seed then .acc else .coefficient) (by cases seed <;> decide)

def code (pc : Labels ↪ L) (ret : L) : Labels → Instruction A L :=
  let z : Table A L := blank ret
  fun
  | .inl .seed => .goto fun _ => pc (loaderPC true .openScratch)
  | .inl .work => .load (fun _ => (none,none)) (.goto fun _ => pc (loaderPC false .openScratch))
  | .inl .done => .goto fun _ => ret
  | .inl .reject => .halt
  | .inl p => (HornerScheduleTM.pulse p).compile (loadWire z true) (tag z) (mainPC.trans pc)
  | .inr (.inl (true,.halt)) => .goto fun _ => pc (mainPC .check)
  | .inr (.inl (false,.halt)) =>
    .load (fun _ => (none,none)) (.goto fun _ => pc (mulPC Multiply.beginPC))
  | .inr (.inl (_,.reject)) => .halt
  | .inr (.inl (b,p)) =>
    (CoefficientStageTM.pulse p).compile (loadWire z b) (tag z) ((loaderPC b).trans pc)
  | .inr (.inr (.inl p)) =>
    Multiply.code (mulPC.trans pc) (pc (updatePC (Update.routePC .openOrigins))) p
  | .inr (.inr (.inr p)) => Update.code (updatePC.trans pc) (pc (mainPC .check)) p

structure Installed (t : Table A L) (pc : Labels ↪ L) (ret : L) : Prop where
  atLabel : ∀ p, t.code (pc p) = code pc ret p

namespace Installed
variable {t : Table A L} {pc : Labels ↪ L} {ret : L} (h : Installed t pc ret)
include h

def main : HornerScheduleTM.Host (machine t) Unit where
  wire := loadWire t true
  register := tag t
  labels := mainPC.trans pc
  installed := by
    intro p act
    change t.code (pc (mainPC p)) = _
    rw [h.atLabel]
    cases p with
    | enter | check | retreat => rfl
    | _ => cases act

def loader (b : Bool) : CoefficientStageTM.Host (machine t) Unit where
  wire := loadWire t b
  register := tag t
  labels := (loaderPC b).trans pc
  installed := by
    intro p act
    change t.code (pc (loaderPC b p)) = _
    rw [h.atLabel]
    cases p with
    | halt => exact (act.1 rfl).elim
    | reject => exact (act.2 rfl).elim
    | _ => cases b <;> rfl

theorem multiply : Multiply.Installed t (mulPC.trans pc)
    (pc (updatePC (Update.routePC .openOrigins))) := ⟨fun p => h.atLabel (mulPC p)⟩

theorem update : Update.Installed t (updatePC.trans pc) (pc (mainPC .check)) :=
  ⟨fun p => h.atLabel (updatePC p)⟩

/-- The scheduler and the arithmetic use identical physical stacks.
The two native-bank zippers are immaterial when the slots are empty. -/
theorem drive (a : A → Cursor) (p : Phase) (s : Drive.State) :
    driveCfg h.main (Packing.accumulator (memory t a)) () p s =
      atPC t (pc (mainPC p)) a s := by
  suffices e : (driveCfg h.main (Packing.accumulator (memory t a)) () p s).stk =
      memory t a s by
    change (⟨_,_,(driveCfg h.main (Packing.accumulator (memory t a)) () p s).stk⟩ :
      (machine t).Cfg) = _
    rw [e]
    rfl
  change h.main.wire.stacks (memory t a {s with acc := ⟨[],[]⟩,source := ⟨[],[]⟩})
    (RewindTM.frames .source s.source s.acc) = _
  funext k
  by_cases inside : ∃ q, h.main.wire.port q = k
  · obtain ⟨q,rfl⟩ := inside
    rw [Wiring.stacks_port]
    change (RewindTM.frames .source s.source s.acc q).map id = _
    rw [List.map_id]
    cases q <;> rfl
  rw [Wiring.stacks_other _ _ _ _ (fun q eq => inside ⟨q,eq⟩)]
  cases k with
  | inl _ => rfl
  | inr k =>
    rcases k with ⟨i,b⟩
    cases i with
    | inr _ => rfl
    | inl i =>
      cases i with
      | acc =>
        cases b
        · exact (inside ⟨.scratchLeft,rfl⟩).elim
        · exact (inside ⟨.scratchRight,rfl⟩).elim
      | source =>
        cases b
        · exact (inside ⟨.sourceLeft,rfl⟩).elim
        · exact (inside ⟨.sourceRight,rfl⟩).elim
      | _ => rfl

theorem copied_memory (a : A → Cursor) (s : Drive.State) (phase : CoefficientStageTM.Machine.Phase)
    (src coeff : Cursor) :
    (CoefficientStageTM.encode (h.loader false) (memory t a s) () ⟨phase,src,coeff⟩).stk =
      memory t a {s with source := src,coefficientScratch := coeff} := by
  change (h.loader false).wire.stacks (memory t a s)
    (CoefficientStageTM.frames ⟨phase,src,coeff⟩) = _
  funext k
  by_cases inside : ∃ q, (h.loader false).wire.port q = k
  · obtain ⟨q,rfl⟩ := inside
    rw [Wiring.stacks_port]
    change (CoefficientStageTM.frames ⟨phase,src,coeff⟩ q).map id = _
    rw [List.map_id]
    cases q <;> rfl
  rw [Wiring.stacks_other _ _ _ _ (fun q eq => inside ⟨q,eq⟩)]
  cases k with
  | inl _ => rfl
  | inr k =>
    rcases k with ⟨i,b⟩
    cases i with
    | inr _ => rfl
    | inl i =>
      cases i with
      | coefficient =>
        cases b
        · exact (inside ⟨.scratchLeft,rfl⟩).elim
        · exact (inside ⟨.scratchRight,rfl⟩).elim
      | source =>
        cases b
        · exact (inside ⟨.sourceLeft,rfl⟩).elim
        · exact (inside ⟨.sourceRight,rfl⟩).elim
      | _ => rfl


def loaded (f : StageFrames) (banks : Product.Banks) : Drive.State :=
  {f.before banks with
    source := ⟨(encodeWord f.coefficient).reverse ++ f.tablePast,f.tableTail⟩
    coefficientScratch := Drive.atOrigin f.coefficient f.coefficientPast
      (f.coefficientStale.drop (f.coefficient.2.length+2))}

/-- The next input comes from the moving table head. Neither the
coefficient nor its bit length is passed to the installed instructions. -/
theorem copy_coefficient (a : A → Cursor) (f : StageFrames) (banks : Product.Banks) :
    ∃ n ≤ CoefficientStageTM.Machine.clock f.coefficient.2.length + 2,
      Runs (machine t).step (atPC t (pc (mainPC .work)) a (f.before banks))
        (atPC t (pc (mulPC Multiply.beginPC)) a (loaded f banks)) n := by
  let s := f.before banks
  let pack := Packing.accumulator (memory t a)
  have same :
      (driveCfg h.main pack () .work s).stk =
      (CoefficientStageTM.encode (h.loader false) (memory t a s) ()
        ⟨.openScratch,s.source,s.coefficientScratch⟩).stk := by
    rw [h.copied_memory]
    unfold pack
    rw [h.drive]
    rfl
  obtain ⟨w,n,_,hSrc,hCoeff,hN,hRun⟩ := HornerScheduleTM.work_copies
    h.main pack () (h.loader false) (memory t a s) s f.coefficient
    f.tablePast f.tableTail f.coefficientPast f.coefficientStale rfl rfl same
    (h.atLabel (mainPC .work))
  have next := HornerScheduleTM.coefficient_to_product (h.loader false) h.multiply.left
    (memory t a s) () w (h.atLabel (loaderPC false .halt))
  have trace := seq (m := n) (n := 1) hRun (single next)
  have keys : (CoefficientStageTM.encode (h.loader false) (memory t a s) ()
      ⟨.halt,w.source,w.coefficient⟩).stk = memory t a (loaded f banks) := by
    rw [h.copied_memory,hSrc,hCoeff]
    rfl
  unfold pack at trace
  rw [h.drive,keys] at trace
  exact ⟨n+1,Nat.succ_le_succ hN,trace⟩

open SignedHornerProductTM (productCursor)

/-- One full multiply-and-add. The multiplication drains its native
slots, the comparison navigates the two live frames and the terminal
trim jumps to the same table inspection label, including on a tie. -/
theorem stage (a : A → Cursor) (f : StageFrames) (banks : Product.Banks) :
    ∃ n ≤ framedStageClock f.accumulator f.score f.coefficient,
      Runs (machine t).step (atPC t (pc (mainPC .work)) a (f.before banks))
        (atPC t (pc (mainPC .check)) a (f.after banks)) n := by
  let prod := hornerProduct f.accumulator f.score
  let ready := {loaded f banks with
    productScratch := productCursor f.productPast f.productStale f.accumulator f.score}
  obtain ⟨i,hi,copy⟩ := h.copy_coefficient a f banks
  obtain ⟨j,hj,mul⟩ := h.multiply.run a (loaded f banks) f.accumulator f.score
    f.accumulatorPast f.accumulatorTail f.scorePast f.scoreTail f.productPast f.productStale rfl rfl rfl
  have productAt : ready.productScratch =
      Drive.atOrigin prod f.productPast (f.productStale.drop (prod.2.length+2)) := by
    change productCursor f.productPast f.productStale f.accumulator f.score = _
    simp only [productCursor,PEJ3ScoreTape.encodeWord_length]
    rfl
  obtain ⟨k,hk,add⟩ := h.update.run a ready f.accumulator f.score f.coefficient
    f.productPast (f.productStale.drop (prod.2.length+2)) f.coefficientPast
    (f.coefficientStale.drop (f.coefficient.2.length+2)) f.accumulatorPast
    (encodeWord f.accumulator ++ f.accumulatorTail) productAt rfl rfl
  have final : Update.updated ready f.accumulator f.score f.coefficient
      f.accumulatorPast (encodeWord f.accumulator ++ f.accumulatorTail) = f.after banks := by
    simp only [Update.updated,ready,productCursor,PEJ3ScoreTape.encodeWord_length]
    rfl
  rw [final] at add
  refine ⟨i+j+k,?_,seq (m := i+j) (n := k) (seq (m := i) (n := j) copy mul) add⟩
  unfold framedStageClock
  unfold Multiply.Installed.cost at hj
  omega

#print axioms copy_coefficient
#print axioms stage


open private stageBound_le sign_of_drive_step from PEJ3FramedHeadBitTime

/-- Remaining space for the accumulator depends on how many table
words remain. Stale suffixes are unrestricted at every iteration. -/
def invariant (fuel : List Unit) (W S C : Nat) (s : Drive.State) : Prop :=
  ∃ x y : SignedWord, ∃ cs : List SignedWord, ∃ xp xt yp yt pp pt cp ct sp st : List Cell,
    s = Drive.atFrames x y xp xt yp yt pp pt cp ct ⟨sp,encodeRows cs ++ .endRows :: st⟩ s.banks ∧
    (∀ i, Represents (s.banks.read i) []) ∧ Drive.FuelEnough fuel.length y x cs ∧
    y.2.length ≤ S ∧ (∀ w ∈ cs, w.2.length ≤ C) ∧ max x.2.length C + cs.length*(2*S+1) ≤ W

/-- This constructs the scheduler's arithmetic continuation from code
equations alone. A receipt is used only to identify the next state. -/
theorem bridge (a : A → Cursor) (fuel : List Unit) (W S C : Nat) :
    HornerScheduleTM.StageBridge h.main (Packing.accumulator (memory t a)) () fuel
      (invariant fuel W S C) (fun _ => Drive.uniformStageBound W S C) := by
  constructor
  intro s result valid step
  obtain ⟨x,y,cs,xp,xt,yp,yt,pp,pt,cp,ct,sp,st,shape,clean,enough,sy,width,size⟩ := valid
  cases cs with
  | nil =>
    obtain ⟨neg,tail,signed⟩ := sign_of_drive_step step
    rw [shape] at signed
    cases signed
  | cons c cs =>
    let f : StageFrames := ⟨x,y,c,xp,xt,yp,yt,pp,pt,cp,ct,sp,encodeRows cs ++ .endRows :: st⟩
    have sf : s = f.before s.banks := by
      simpa only [StageFrames.before,f,PEJ3ScoreTape.encodeRows_cons,List.append_assoc] using shape
    have via : Drive.step fuel (f.before s.banks) = some result :=
      (congrArg (Drive.step fuel) sf.symm).trans step
    obtain ⟨r,legacy,after,free,_⟩ := Drive.step_framed fuel x y c xp xt yp yt pp pt cp ct sp
      (encodeRows cs ++ .endRows :: st) s.banks clean enough.1
    have same : r = result := Option.some.inj (legacy.symm.trans via)
    subst r
    have final : result.state = f.after result.state.banks := after
    obtain ⟨n,hn,actual⟩ := h.stage a f s.banks
    have wc := width c List.mem_cons_self
    have wx : x.2.length ≤ W := by omega
    refine ⟨n,hn.trans ((HornerScheduleTM.framedStageClock_le _ _ _).trans
      (stageBound_le wx sy wc)),?_,?_⟩
    · refine ⟨normalizedStep x y c,y,cs,xp,Drive.accumulatorTail x y c (encodeWord x ++ xt),
        yp,yt,pp,encodeWord (hornerProduct x y) ++ pt.drop ((hornerProduct x y).2.length+2),
        cp,encodeWord c ++ ct.drop (c.2.length+2),(encodeWord c).reverse ++ sp,st,
        final,free,enough.2,sy,(fun w hw => width w (List.mem_cons_of_mem c hw)),?_⟩
      rw [List.length_cons,Nat.succ_mul] at size
      have hStep := Drive.normalizedStep_width x y c
      omega
    · rw [h.drive,h.drive]
      rw [sf,final]
      exact actual

#print axioms bridge


open Weight.TapeReplay (stageConstant accumulatorConstant accumulator_width uniformStageBound_le_window)
open HornerScheduleTM (tableClockConstant table_clock_le_window)
open PEJ3WeightBitCost (scanBits)
open PEJ3PhysicalCoeffSeek (tableCursor)

def unitClock (s c m : Nat) :=
  tableClockConstant c m (stageConstant (accumulatorConstant s c m) s c)

/-- Widths, rather than a supplied clock for any step, pay for the
complete table traversal, both dispatches, all arithmetic and the rewind.
The control reads the stop markers. The list named fuel is used solely by
the relational specification, and never passed to the instruction table. -/
theorem run {B s c m : Nat} (hB : 1 ≤ B) (a : A → Cursor)
    (seed score : SignedWord) (cs : List SignedWord)
    (ap atail yp yt pp pt cp ct sp st : List Cell) (banks : Product.Banks)
    (clean : ∀ i, Represents (banks.read i) [])
    (ys : score.2.length ≤ s*B)
    (ws : ∀ w ∈ seed::cs, w.2.length ≤ c*B^2)
    (count : cs.length ≤ m*B)
    (fuel : List Unit) (enough : Drive.FuelEnough fuel.length score seed cs) :
    let src := tableCursor (seed::cs) sp st
    let start := Drive.initialized score ap atail yp yt pp pt cp ct src banks
    let stale := Drive.tailsAfter score seed cs ⟨atail.drop (seed.2.length+2),pt,ct⟩
    ∃ receipt ticks, Drive.runFromTable fuel start = some receipt ∧
      receipt.result.state = Drive.atFrames (scanBits score seed cs) score ap stale.acc yp yt
        pp stale.product cp stale.coefficient src receipt.result.state.banks ∧
      (∀ i, Represents (receipt.result.state.banks.read i) []) ∧
      ticks ≤ unitClock s c m*B^4+1 ∧
      Runs (machine t).step (atPC t (pc (mainPC .enter)) a start)
        (atPC t ret a receipt.result.state) ticks := by
  dsimp only
  let S := s*B
  let C := c*B^2
  let W := C+cs.length*(2*S+1)
  let clock := Drive.uniformStageBound W S C
  let d := stageConstant (accumulatorConstant s c m) s c
  have wc : W ≤ accumulatorConstant s c m * B^2 :=
    accumulator_width hB (S := S) (C := C) le_rfl le_rfl count
  have cost : clock ≤ d*B^3 := uniformStageBound_le_window hB wc le_rfl le_rfl
  have seedBound := ws seed List.mem_cons_self
  have cap : max seed.2.length C + cs.length*(2*S+1) ≤ W := by
    rw [max_eq_right seedBound]
  obtain ⟨receipt,n,read,_,free,bound,trace⟩ :=
    HornerScheduleTM.table_framed h.main (h.loader true) (memory t a) () rfl rfl
      (h.atLabel (mainPC .seed)) (h.atLabel (loaderPC true .halt)) fuel
      (invariant fuel W S C) (fun _ => clock) (h.bridge a fuel W S C)
      seed score cs ap atail yp yt pp pt cp ct sp st banks clean enough
      ⟨seed,score,cs,ap,atail.drop (seed.2.length+2),yp,yt,pp,pt,cp,ct,
        (encodeWord seed).reverse ++ .origin::sp,st,rfl,clean,enough,ys,
        fun w hw => ws w (List.mem_cons_of_mem seed hw),cap⟩
  obtain ⟨ref,spec,state,_,_,_,_,_,num,_⟩ := Drive.runFromTable_framed
    fuel cs seed score ap atail yp yt pp pt cp ct sp st banks clean enough
  have shared : ref = receipt := Option.some.inj (spec.symm.trans read)
  subst ref
  have sum : (receipt.result.stages.map (fun _ => clock)).sum ≤ cs.length*(d*B^3) := by
    rw [← num]
    simpa only [List.map_const',List.sum_replicate,smul_eq_mul] using
      Nat.mul_le_mul_left receipt.result.stages.length cost
  have hn : n ≤ unitClock s c m*B^4 := bound.trans
    ((Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
      (Nat.add_le_add_left sum _) _) _) _).trans (table_clock_le_window (d := d) hB seed cs ws count))
  rw [h.drive,h.drive] at trace
  have back : (machine t).step (atPC t (pc (mainPC .done)) a receipt.result.state) =
      some (atPC t ret a receipt.result.state) := goto a _ (h.atLabel (mainPC .done))
  exact ⟨receipt,n+1,read,state,free,Nat.succ_le_succ hn,seq (m := n) (n := 1) trace (single back)⟩

#print axioms run

end Installed
end Horner
end CoconutDecember.PEJ3Installed

namespace CoconutDecember.PEJ3Installed

open Turing PETagFrames PEJ3PhysicalHorner PEJ3FixedTape
open PEJ3FixedStack.Multiply (Slot Control program)
open PEJ3ScoreTape (Cell Cursor encodeWord encodeRows)
open PEJ3ScoreBitInput (SignedWord)
open PEJ3WeightBitCost (hornerProduct hornerStep normalizedStep)
open PEJ3FixedStack.Physical (Represents)
open RewindTM (Runs)

set_option autoImplicit false
set_option maxHeartbeats 1400000

variable {A L : Type} [Fintype A] [DecidableEq A] [Fintype L]

open PEJ3WeightBitCost (scanBits)
open PEJ3PhysicalCoeffSeek (tableCursor)

def emptyBanks : Product.Banks :=
  Product.Banks.ofTapes (fun _ => PEJ3FixedStack.Physical.ofStack [])

theorem emptyBanks_clean : ∀ i, Represents (emptyBanks.read i) [] := by
  simp only [emptyBanks,Product.Banks.read_ofTapes]
  exact fun _ => PEJ3FixedStack.Physical.represents_ofStack _ _ (by simp [PEJ3FixedStack.Physical.BlankTail])

theorem banks_irrel (t : Table A L) (p : L) (a : A → Cursor) (s : Drive.State)
    (b : Product.Banks) : atPC t p a {s with banks := b} = atPC t p a s := by
  rfl

namespace Horner
open scoped Multiply Update

def fuel (s c B : Nat) (seed : SignedWord) (cs : List SignedWord) :=
  List.replicate (Product.ticksBound
    (max seed.2.length (c*B^2)+cs.length*(2*(s*B)+1)) (s*B)) ()

theorem enough {s c B : Nat} (seed score : SignedWord) (cs : List SignedWord)
    (ys : score.2.length ≤ s*B)
    (ws : ∀ w ∈ seed::cs, w.2.length ≤ c*B^2) :
    Drive.FuelEnough (fuel s c B seed cs).length score seed cs := by
  rw [fuel,List.length_replicate]
  exact (Drive.run_budget_widths _ _ score seed cs ys
    (fun w hw => ws w (List.mem_cons_of_mem _ hw))).1

/-- The hardware statement has no input fuel, guessed intermediate accumulator,
guessed running time, logical bank representation or success hypothesis. -/
theorem Installed.exec {t : Table A L} {pc : Labels ↪ L} {ret : L} (h : Installed t pc ret)
    {B s c m : Nat} (hB : 1 ≤ B) (a : A → Cursor)
    (seed score : SignedWord) (cs : List SignedWord)
    (ap atail yp yt pp pt cp ct sp st : List Cell)
    (ys : score.2.length ≤ s*B)
    (ws : ∀ w ∈ seed::cs, w.2.length ≤ c*B^2)
    (count : cs.length ≤ m*B) :
    let src := tableCursor (seed::cs) sp st
    let start := Drive.initialized score ap atail yp yt pp pt cp ct src emptyBanks
    let stale := Drive.tailsAfter score seed cs ⟨atail.drop (seed.2.length+2),pt,ct⟩
    let stop := Drive.atFrames (scanBits score seed cs) score ap stale.acc yp yt
        pp stale.product cp stale.coefficient src emptyBanks
    ∃ ticks ≤ Installed.unitClock s c m*B^4+1,
      Runs (machine t).step (atPC t (pc (mainPC .enter)) a start) (atPC t ret a stop) ticks := by
  dsimp only
  obtain ⟨receipt,n,_,state,_,bound,trace⟩ := h.run hB a seed score cs ap atail yp yt pp pt cp ct
    sp st emptyBanks emptyBanks_clean ys ws count _ (enough seed score cs ys ws)
  rw [← banks_irrel t ret a receipt.result.state emptyBanks,state] at trace
  exact ⟨n,bound,trace⟩

abbrev Standalone := Labels ⊕ Unit
def localPC : Labels ↪ Standalone := Function.Embedding.inl
def standalone : Table Bool Standalone :=
  ⟨localPC (mainPC .enter),Sum.elim (code localPC (.inr ())) (fun _ => .halt)⟩

theorem installed : Installed standalone localPC (.inr ()) := ⟨fun _ => rfl⟩

#print axioms Installed.exec
#print axioms installed

end Horner
end CoconutDecember.PEJ3Installed

namespace CoconutDecember.PEJ3Installed

open Turing PETagFrames PEJ3PhysicalHorner PEJ3FixedTape
open PEJ3FixedStack.Multiply (Slot Control program)
open PEJ3ScoreTape (Cell Cursor encodeWord encodeRows)
open PEJ3ScoreBitInput (SignedWord)
open PEJ3WeightBitCost (hornerProduct hornerStep normalizedStep)
open PEJ3FixedStack.Physical (Represents)
open RewindTM (Runs)

set_option autoImplicit false
set_option maxHeartbeats 1400000

variable {A L : Type} [Fintype A] [DecidableEq A] [Fintype L]

/-- Interprets the actual machine. The limit is a diagnostic timeout only. -/
def observe (t : Table A L) (exit : L → Bool) :
    Nat → Nat → (machine t).Cfg → Option (Nat × (machine t).Cfg)
  | 0, _, _ => none
  | n+1, steps, c =>
    if c.l.any exit then some (steps,c) else
      match (machine t).step c with
      | none => none
      | some next => observe t exit n (steps+1) next

def matchesImage (t : Table A L) (extra : List A) (cfg : (machine t).Cfg)
    (a : A → Cursor) (s : Drive.State) : Bool :=
  let ports : List (Tape ⊕ A) := [.inl .acc,.inl .score,.inl .product,.inl .coefficient,.inl .source]
    ++ extra.map Sum.inr
  cfg.var.1.isNone && cfg.var.2.isNone &&
    PEJ3MultiplyTM.slots.all (fun i => (cfg.stk (.inl i)).isEmpty) &&
    ports.all (fun i => [false,true].all fun b =>
      decide ((cfg.stk (.inr (i,b)) : List Cell) = memory t a s (.inr (i,b))))

namespace Horner
open scoped Multiply Update
open PEJ3WeightBitCost (scanBits)
open PEJ3PhysicalCoeffSeek (tableCursor)

def diagnostic (seed score : SignedWord) (cs : List SignedWord) : Option (Nat × Int × Bool) := do
  let a : Bool → Cursor := fun i => ⟨[.bit i,.sign (!i)],[.endRows,.origin]⟩
  let past : List Cell := [.bit true,.endRows]
  let old : List Cell := List.replicate 9 (.bit false) ++ [.stop,.sign true]
  let tab := tableCursor (seed::cs) past old
  let start := Drive.initialized score past old old past past old old old tab emptyBanks
  let stale := Drive.tailsAfter score seed cs ⟨old.drop (seed.2.length+2),old,old⟩
  let word := scanBits score seed cs
  let stop := Drive.atFrames word score past stale.acc old past past stale.product old
    stale.coefficient tab emptyBanks
  let (ticks,cfg) ← observe standalone (fun | .inr () => true | _ => false)
    50000 0 (atPC standalone standalone.start a start)
  return (ticks, PEJ3ScoreBitInput.decodeSigned word, matchesImage standalone [true,false] cfg a stop)

-- x = -2, (1*x+3)*x+2 = 0.  Exercise cancellation, an initially
-- negative seed, stale cells on every workspace and a seed-only table.
#eval diagnostic (false,[true]) (true,[false,true]) [(false,[true,true]),(false,[false,true])]
#eval diagnostic (true,[true,true]) (false,[true,true]) [(false,[true]),(true,[true])]
#eval diagnostic (false,[true]) (false,[]) []
#guard diagnostic (false,[true]) (true,[false,true]) [(false,[true,true]),(false,[false,true])] == some (268,0,true)
#guard diagnostic (true,[true,true]) (false,[true,true]) [(false,[true]),(true,[true])] == some (356,-25,true)
#guard diagnostic (false,[true]) (false,[]) [] == some (18,1,true)
end Horner
end CoconutDecember.PEJ3Installed

namespace CoconutDecember.PEJ3Installed

open Turing PETagFrames PEJ3PhysicalHorner PEJ3FixedTape
open PEJ3FixedStack.Multiply (Slot Control program)
open PEJ3ScoreTape (Cell Cursor encodeWord encodeRows)
open PEJ3ScoreBitInput (SignedWord)
open PEJ3WeightBitCost (hornerProduct hornerStep normalizedStep)
open PEJ3FixedStack.Physical (Represents)
open RewindTM (Runs)

set_option autoImplicit false
set_option maxHeartbeats 1400000

variable {A L : Type} [Fintype A] [DecidableEq A] [Fintype L]
namespace Scan

open Weight Weight.TapeReplay
open PEJ3WeightBitCost (WeightBranch weightBranchBits scanBits clipBits)
open PEJ3PhysicalCoeffSeek (tableCursor)
open PEJ3PhysicalWeightReplay (shifted)
open ClipSelectTM (Pick)
open scoped Horner Multiply Update


inductive SlotName where
  | scores | cutoff | cap | output
  deriving DecidableEq, Repr
scoped instance names : Fintype SlotName :=
  Fintype.ofList [.scores,.cutoff,.cap,.output] (by intro i; cases i <;> decide)

abbrev Aux (A : Type) := SlotName ⊕ A
def bank (a : A → Cursor) (scores cut cap out : Cursor) : Aux A → Cursor
  | .inl .scores => scores
  | .inl .cutoff => cut
  | .inl .cap => cap
  | .inl .output => out
  | .inr i => a i

def here (t : Table (Aux A) L) (p : L) (a : A → Cursor) (s : Drive.State)
    (scores cut cap out : Cursor) := atPC t p (bank a scores cut cap out) s

scoped instance scheduleFinite : Fintype ScanScheduleTM.Phase :=
  Fintype.ofList [.check,.work,.done,.reject] (by intro p; cases p <;> decide)
scoped instance routeFinite : Fintype RouteTM.Phase :=
  Fintype.ofList ([.signs,.rewindScore,.reject,.rewindCut none] ++
    ([false,true].flatMap fun x => [false,true].flatMap fun y =>
      [false,true].flatMap fun b => [false,true].map fun d => .compare x y ⟨b,d⟩) ++
    ([WeightBranch.unitWeight,.cutoff,.taylor].flatMap fun q =>
      [.rewindCut (some q),.passStop q,.ready q])) (by
        intro p
        cases p with
        | compare x y f =>
          rcases f with ⟨b,d⟩
          cases x <;> cases y <;> cases b <;> cases d <;> decide
        | rewindCut q => cases q with
          | none => decide
          | some q => cases q <;> decide
        | passStop q | ready q => cases q <;> decide
        | _ => decide)
scoped instance selectFinite : Fintype ClipSelectTM.Phase :=
  Fintype.ofList ([.enter,.sign,.compare false,.compare true,.park,.done,.reject] ++
    ([Pick.zero,.accumulator,.cap].flatMap fun q => [.rewindCap q,.rewindAcc q,.selected q])) (by
      intro p
      cases p with
      | compare b => cases b <;> decide
      | rewindCap q | rewindAcc q | selected q => cases q <;> decide
      | _ => decide)
scoped instance pickFinite : Fintype Pick :=
  Fintype.ofList [.zero,.accumulator,.cap] (by intro q; cases q <;> decide)
scoped instance emitFinite : Fintype TrivialEmitTM.Phase :=
  Fintype.ofList [.unitSign,.copyMagnitude,.backStop,.backMagnitude,.cutSign,.cutStop,.ready,.reject]
    (by intro p; cases p <;> decide)

abbrev Labels :=
  (ScanScheduleTM.Phase ⊕ RouteTM.Phase ⊕ TrivialEmitTM.Phase) ⊕
  (CoefficientStageTM.Machine.Phase ⊕ Horner.Labels) ⊕
  ClipSelectTM.Phase ⊕ (Pick × TrivialEmitTM.Phase)

def mainPC : ScanScheduleTM.Phase ↪ Labels := ⟨fun p => .inl (.inl p),by intro x y eq; simpa using eq⟩
def routePC : RouteTM.Phase ↪ Labels := ⟨fun p => .inl (.inr (.inl p)),by intro x y eq; simpa using eq⟩
def emitPC : TrivialEmitTM.Phase ↪ Labels := ⟨fun p => .inl (.inr (.inr p)),by intro x y eq; simpa using eq⟩
def loadPC : CoefficientStageTM.Machine.Phase ↪ Labels :=
  ⟨fun p => .inr (.inl (.inl p)),by intro x y eq; simpa using eq⟩
def arithmeticPC : Horner.Labels ↪ Labels := ⟨fun p => .inr (.inl (.inr p)),by intro x y eq; simpa using eq⟩
def selectPC : ClipSelectTM.Phase ↪ Labels :=
  ⟨fun p => .inr (.inr (.inl p)),by intro x y eq; simpa using eq⟩
def clipPC (q : Pick) : TrivialEmitTM.Phase ↪ Labels :=
  ⟨fun p => .inr (.inr (.inr (q,p))),by intro x y eq; simpa using eq⟩

def mainWire (t : Table (Aux A) L) :=
  wires t (.inr (.inl .scores)) (.inr (.inl .output)) (by simp)
def routeWire (t : Table (Aux A) L) :=
  wires t (.inr (.inl .scores)) (.inr (.inl .cutoff)) (by simp)
def emitWire (t : Table (Aux A) L) :=
  wires t (.inr (.inl .cap)) (.inr (.inl .output)) (by simp)
def loadWire (t : Table (Aux A) L) :=
  wires t (.inr (.inl .scores)) (.inl .score) (by simp)
def selectWire (t : Table (Aux A) L) :=
  wires t (.inl .acc) (.inr (.inl .cap)) (by simp)
def clipWire (t : Table (Aux A) L) (q : Pick) :=
  wires t (if q = .cap then .inr (.inl .cap) else .inl .acc) (.inr (.inl .output))
    (by cases q <;> simp)

def nextPC : WeightBranch → Labels
  | .unitWeight => emitPC .unitSign
  | .cutoff => emitPC .cutSign
  | .taylor => loadPC .openScratch

/-- All back edges are to the one score inspector. The state reached by the
loader enters the same Horner table for each nontrivial score. -/
def code (pc : Labels ↪ L) (ret : L) : Labels → Instruction (Aux A) L :=
  let z : Table (Aux A) L := blank ret
  fun
  | .inl (.inl .check) => ScanScheduleTM.inspect.compile (mainWire z) (tag z) (mainPC.trans pc)
  | .inl (.inl .work) => .goto fun _ => pc (routePC .signs)
  | .inl (.inl .done) => .goto fun _ => ret
  | .inl (.inl .reject) => .halt
  | .inl (.inr (.inl (.ready q))) => .goto fun _ => pc (nextPC q)
  | .inl (.inr (.inl .reject)) => .halt
  | .inl (.inr (.inl p)) => (RouteTM.pulse p).compile (routeWire z) (tag z) (routePC.trans pc)
  | .inl (.inr (.inr .ready)) => .goto fun _ => pc (mainPC .check)
  | .inl (.inr (.inr .reject)) => .halt
  | .inl (.inr (.inr p)) => (TrivialEmitTM.pulse p).compile (emitWire z) (tag z) (emitPC.trans pc)
  | .inr (.inl (.inl .halt)) => .goto fun _ => pc (arithmeticPC (Horner.mainPC .enter))
  | .inr (.inl (.inl .reject)) => .halt
  | .inr (.inl (.inl p)) => (CoefficientStageTM.pulse p).compile (loadWire z) (tag z) (loadPC.trans pc)
  | .inr (.inl (.inr p)) => Horner.code (arithmeticPC.trans pc) (pc (selectPC .enter)) p
  | .inr (.inr (.inl (.selected q))) => .goto fun _ => pc (clipPC q (ClipEmitTM.emitEntry q))
  | .inr (.inr (.inl .done)) => .goto fun _ => pc (mainPC .check)
  | .inr (.inr (.inl .reject)) => .halt
  | .inr (.inr (.inl p)) => (ClipSelectTM.pulse p).compile (selectWire z) (tag z) (selectPC.trans pc)
  | .inr (.inr (.inr (_, .ready))) => .goto fun _ => pc (selectPC .park)
  | .inr (.inr (.inr (_, .reject))) => .halt
  | .inr (.inr (.inr (q,p))) =>
    (TrivialEmitTM.pulse p).compile (clipWire z q) (tag z) ((clipPC q).trans pc)

structure Installed (t : Table (Aux A) L) (pc : Labels ↪ L) (ret : L) : Prop where
  atLabel : ∀ p, t.code (pc p) = code pc ret p
namespace Installed
variable {t : Table (Aux A) L} {pc : Labels ↪ L} {ret : L} (h : Installed t pc ret)
include h

def main : ScanScheduleTM.Host (machine t) Unit :=
  ⟨mainWire t,tag t,mainPC.trans pc,h.atLabel (mainPC .check)⟩

def route : RouteTM.Host (machine t) Unit where
  wire := routeWire t
  register := tag t
  labels := routePC.trans pc
  installed := by
    intro p hp
    change t.code (pc (routePC p)) = _
    rw [h.atLabel]
    cases p <;> (first | exact False.elim hp | rfl)

def emit : TrivialEmitTM.Host (machine t) Unit where
  wire := emitWire t
  register := tag t
  labels := emitPC.trans pc
  installed := by
    intro p hp
    change t.code (pc (emitPC p)) = _
    rw [h.atLabel]
    cases p <;> (first | exact False.elim hp | rfl)

def loader : CoefficientStageTM.Host (machine t) Unit where
  wire := loadWire t
  register := tag t
  labels := loadPC.trans pc
  installed := by
    intro p hp
    change t.code (pc (loadPC p)) = _
    rw [h.atLabel]
    cases p with
    | halt => exact (hp.1 rfl).elim
    | reject => exact (hp.2 rfl).elim
    | _ => rfl

theorem horner : Horner.Installed t (arithmeticPC.trans pc) (pc (selectPC .enter)) :=
  ⟨fun p => h.atLabel (arithmeticPC p)⟩

def select : ClipSelectTM.Host (machine t) Unit where
  wire := selectWire t
  register := tag t
  labels := selectPC.trans pc
  installed := by
    intro p hp
    change t.code (pc (selectPC p)) = _
    rw [h.atLabel]
    cases p <;> (first | exact False.elim hp | rfl)

def clipWriter (q : Pick) : TrivialEmitTM.Host (machine t) Unit where
  wire := clipWire t q
  register := tag t
  labels := (clipPC q).trans pc
  installed := by
    intro p hp
    change t.code (pc (clipPC q p)) = _
    rw [h.atLabel]
    cases p <;> (first | exact False.elim hp | rfl)

def clip : ClipEmitTM.Host (machine t) Unit where
  select := h.select
  emit := h.clipWriter
  register := fun _ _ => rfl
  views := by
    intro q raw acc cap out
    funext k
    rcases k with i | ⟨j | j | j,b⟩
    · cases q <;> rfl
    · cases q <;> cases j <;> cases b <;> rfl
    · cases q <;> cases j <;> cases b <;> rfl
    · cases q <;> rfl
  send := fun q => h.atLabel (selectPC (.selected q))
  reopen := fun q => h.atLabel (clipPC q .ready)

omit h in
def packing (t : Table (Aux A) L) (a : A → Cursor) : ScanScheduleTM.Packing (machine t) :=
  ⟨fun s cut cap => memory t (bank a ⟨[],[]⟩ cut cap ⟨[],[]⟩) s⟩

theorem dispatch_view (a : A → Cursor) (s : Drive.State) (p : ScanScheduleTM.Phase)
    (scores cut cap out : Cursor) :
    ScanScheduleTM.scanCfg h.main (packing t a) () p s scores cut cap out =
      here t (pc (mainPC p)) a s scores cut cap out := by
  suffices e : h.main.wire.stacks ((packing t a).ambient s cut cap)
      (RewindTM.frames .source scores out) = memory t (bank a scores cut cap out) s by
    exact congrArg (fun raw => (⟨some (pc (mainPC p)),(none,none),raw⟩ : (machine t).Cfg)) e
  funext k
  rcases k with i | ⟨j | j | j,b⟩
  · rfl
  · rfl
  · cases j <;> cases b <;> first | rfl | exact List.map_id _
  · rfl

theorem route_view (a : A → Cursor) (s : Drive.State) (p : RouteTM.Phase)
    (prev scores cut cap out : Cursor) :
    RouteTM.cfg h.route (memory t (bank a prev cut cap out) s) () ⟨p,scores,cut⟩ =
      here t (pc (routePC p)) a s scores cut cap out := by
  suffices e : (RouteTM.cfg h.route (memory t (bank a prev cut cap out) s) () ⟨p,scores,cut⟩).stk =
      memory t (bank a scores cut cap out) s by
    exact congrArg (fun raw => (⟨some (pc (routePC p)),(none,none),raw⟩ : (machine t).Cfg)) e
  funext k
  rcases k with i | ⟨j | j | j,b⟩
  · rfl
  · rfl
  · cases j <;> cases b <;> first | rfl | exact List.map_id _
  · rfl

theorem trivial_view (a : A → Cursor) (s : Drive.State) (p : TrivialEmitTM.Phase)
    (prev scores cut cap out : Cursor) :
    TrivialEmitTM.cfg h.emit (memory t (bank a scores cut cap prev) s) () ⟨p,cap,out⟩ =
      here t (pc (emitPC p)) a s scores cut cap out := by
  suffices e : (TrivialEmitTM.cfg h.emit (memory t (bank a scores cut cap prev) s) () ⟨p,cap,out⟩).stk =
      memory t (bank a scores cut cap out) s by
    exact congrArg (fun raw => (⟨some (pc (emitPC p)),(none,none),raw⟩ : (machine t).Cfg)) e
  funext k
  rcases k with i | ⟨j | j | j,b⟩
  · rfl
  · rfl
  · cases j <;> cases b <;> first | rfl | exact List.map_id _
  · rfl

theorem load_view (a : A → Cursor) (s : Drive.State) (p : CoefficientStageTM.Machine.Phase)
    (prev scores cut cap out scratch : Cursor) :
    CoefficientStageTM.encode h.loader (memory t (bank a prev cut cap out) s) () ⟨p,scores,scratch⟩ =
      here t (pc (loadPC p)) a {s with score := scratch} scores cut cap out := by
  suffices e : (CoefficientStageTM.encode h.loader (memory t (bank a prev cut cap out) s) () ⟨p,scores,scratch⟩).stk =
      memory t (bank a scores cut cap out) {s with score := scratch} by
    exact congrArg (fun raw => (⟨some (pc (loadPC p)),(none,none),raw⟩ : (machine t).Cfg)) e
  funext k
  rcases k with i | ⟨j | j | j,b⟩
  · rfl
  · cases j <;> cases b <;> first | rfl | exact List.map_id _
  · cases j <;> cases b <;> first | rfl | exact List.map_id _
  · rfl

theorem clip_view (a : A → Cursor) (s : Drive.State) (p : ClipSelectTM.Phase)
    (prev scores cut cap out : Cursor) :
    ClipEmitTM.cfg h.clip (memory t (bank a scores cut cap prev) s) () p s.acc cap out =
      here t (pc (selectPC p)) a s scores cut cap out := by
  suffices e : (ClipEmitTM.cfg h.clip (memory t (bank a scores cut cap prev) s) () p s.acc cap out).stk =
      memory t (bank a scores cut cap out) s by
    exact congrArg (fun raw => (⟨some (pc (selectPC p)),(none,none),raw⟩ : (machine t).Cfg)) e
  funext k
  rcases k with i | ⟨j | j | j,b⟩
  · rfl
  · cases j <;> cases b <;> first | rfl | exact List.map_id _
  · cases j <;> cases b <;> first | rfl | exact List.map_id _
  · rfl

#print axioms horner
#print axioms clip_view
end Installed
end Scan
end CoconutDecember.PEJ3Installed

namespace CoconutDecember.PEJ3Installed

open Turing PETagFrames PEJ3PhysicalHorner PEJ3FixedTape
open PEJ3FixedStack.Multiply (Slot Control program)
open PEJ3ScoreTape (Cell Cursor encodeWord encodeRows)
open PEJ3ScoreBitInput (SignedWord)
open PEJ3WeightBitCost (hornerProduct hornerStep normalizedStep)
open PEJ3FixedStack.Physical (Represents)
open RewindTM (Runs)

set_option autoImplicit false
set_option maxHeartbeats 1400000

variable {A L : Type} [Fintype A] [DecidableEq A] [Fintype L]
namespace Scan

open Weight Weight.TapeReplay
open PEJ3WeightBitCost (WeightBranch weightBranchBits scanBits clipBits)
open PEJ3PhysicalCoeffSeek (tableCursor)
open PEJ3PhysicalWeightReplay (shifted)
open ClipSelectTM (Pick)
open scoped Horner Multiply Update

/-- Data are pre-existing tape frames. No label, instruction or register
alphabet depends on the value of any of these fields. -/
structure Inputs where
  B : Nat
  s : Nat
  c : Nat
  m : Nat
  cut : SignedWord
  seed : SignedWord
  cs : List SignedWord
  cap : List Bool
  positive : 1 ≤ B
  cutWidth : cut.2.length ≤ s*B
  widths : ∀ w ∈ seed::cs, w.2.length ≤ c*B^2
  count : cs.length ≤ m*B
  capWidth : cap.length ≤ c*B^2

namespace Inputs

def valid (d : Inputs) (w : SignedWord) := shifted w = true ∧ w.2.length ≤ d.s*d.B
def fuel (d : Inputs) := Horner.fuel d.s d.c d.B d.seed d.cs
def word (d : Inputs) (w : SignedWord) := referenceBits d.cut w d.seed d.cap d.cs
def table (d : Inputs) := tableCursor (d.seed::d.cs)
def accMax (d : Inputs) := accumulatorConstant d.s d.c d.m*d.B^2
def routeCost (d : Inputs) := 3*(d.s*d.B)+6
def simpleCost (d : Inputs) := 2*(d.c*d.B^2)+5
def arithmeticCost (d : Inputs) :=
  CoefficientStageTM.Machine.clock (d.s*d.B) + 1 +
    (Horner.Installed.unitClock d.s d.c d.m*d.B^4+1) + (5*d.accMax+12) + 1

theorem enough (d : Inputs) {w : SignedWord} (ok : d.valid w) :
    Drive.FuelEnough d.fuel.length w d.seed d.cs :=
  Horner.enough _ _ _ ok.2 d.widths

open private Weight.TapeReplay.endpoint_width from PEJ3FramedHeadBitTime

theorem endpoint (d : Inputs) {w : SignedWord} (ok : d.valid w) :
    (scanBits w d.seed d.cs).2.length ≤ d.accMax := by
  have h := Weight.TapeReplay.endpoint_width w d.seed d.cs _ (d.c*d.B^2) ok.2
    (fun c hc => d.widths c (List.mem_cons_of_mem _ hc))
  rw [max_eq_right (d.widths d.seed List.mem_cons_self)] at h
  exact h.trans (accumulator_width d.positive le_rfl le_rfl d.count)

theorem clip_bound (d : Inputs) {w : SignedWord} (ok : d.valid w) :
    ClipEmitTM.clippingClock (scanBits w d.seed d.cs) d.cap ≤ 5*d.accMax+12 := by
  have hx := d.endpoint ok
  have hc : d.cap.length ≤ d.accMax := d.capWidth.trans
    (Nat.mul_le_mul_right _ (Nat.le_add_right d.c _))
  have e := ClipEmitTM.clippingClock_bound (scanBits w d.seed d.cs) d.cap
  omega

def invariant (d : Inputs) (s : Drive.State) (scores cut cap : Cursor) : Prop :=
  Ready s ∧ (∃ tp tt, s.source = d.table tp tt) ∧
  (∃ words sp st, scores = ⟨sp,encodeRows words ++ .endRows::st⟩ ∧ ∀ w ∈ words, d.valid w) ∧
  (∃ cp ct, cut = ⟨cp,encodeWord d.cut++ct⟩) ∧
  ∃ bp bt, cap = ⟨bp,encodeWord (false,d.cap)++bt⟩

end Inputs
namespace Installed
variable {t : Table (Aux A) L} {pc : Labels ↪ L} {ret : L} (h : Installed t pc ret)
include h

theorem route_run (a : A → Cursor) (d : Inputs) (s : Drive.State)
    (w : SignedWord) (ok : d.valid w) (sp st cp ct : List Cell) (cap out : Cursor) :
    let src : Cursor := ⟨sp,encodeWord w++st⟩
    let cut : Cursor := ⟨cp,encodeWord d.cut++ct⟩
    let q := weightBranchBits w d.cut
    ∃ n ≤ d.routeCost, Runs (machine t).step
      (here t (pc (mainPC .work)) a s src cut cap out)
      (here t (pc (nextPC q)) a s
        (if q = .taylor then src else ⟨(encodeWord w).reverse++sp,st⟩) cut cap out) n := by
  dsimp only
  let src : Cursor := ⟨sp,encodeWord w++st⟩
  let cut : Cursor := ⟨cp,encodeWord d.cut++ct⟩
  let q := weightBranchBits w d.cut
  let last := if q = .taylor then src else (⟨(encodeWord w).reverse++sp,st⟩ : Cursor)
  obtain ⟨steps,bnd,trace⟩ :=
    RouteTM.route_framed h.route (memory t (bank a src cut cap out) s) () w d.cut sp st cp ct ok.1
  rw [h.route_view,h.route_view] at trace
  have pre := goto (t := t) (p := pc (mainPC .work)) (q := pc (routePC .signs))
    (bank a src cut cap out) s (h.atLabel (mainPC .work))
  have post := goto (t := t) (p := pc (routePC (.ready q))) (q := pc (nextPC q))
    (bank a last cut cap out) s (h.atLabel (routePC (.ready q)))
  refine ⟨1+steps+1,?_,seq (m := 1+steps) (n := 1)
    (seq (m := 1) (n := steps) (single pre) trace) (single post)⟩
  have cost := RouteTM.clock_bound w d.cut
  have hw := ok.2
  have hc := d.cutWidth
  unfold Inputs.routeCost
  omega

theorem simple_run (a : A → Cursor) (d : Inputs) (s : Drive.State) (scores cut : Cursor)
    (bp bt op ot : List Cell) (q : WeightBranch) (nontaylor : q ≠ .taylor) :
    let bits := if q = .unitWeight then d.cap else []
    let cap : Cursor := ⟨bp,encodeWord (false,d.cap)++bt⟩
    let frame := encodeWord (false,bits)
    ∃ n ≤ d.simpleCost, Runs (machine t).step
      (here t (pc (nextPC q)) a s scores cut cap ⟨op,ot⟩)
      (here t (pc (mainPC .check)) a s scores cut cap ⟨frame.reverse++op,ot.drop frame.length⟩) n := by
  let cap : Cursor := ⟨bp,encodeWord (false,d.cap)++bt⟩
  let raw := memory t (bank a scores cut cap ⟨op,ot⟩) s
  have retStep (out : Cursor) := goto (t := t) (p := pc (emitPC .ready)) (q := pc (mainPC .check))
    (bank a scores cut cap out) s (h.atLabel (emitPC .ready))
  cases q with
  | taylor => exact (nontaylor rfl).elim
  | unitWeight =>
    obtain ⟨steps,bnd,trace⟩ := TrivialEmitTM.unit_framed h.emit raw () d.cap bp bt op ot
    dsimp only [raw] at trace
    rw [h.trivial_view,h.trivial_view] at trace
    refine ⟨steps+1,?_,seq (m := steps) (n := 1) trace (single (retStep _))⟩
    unfold TrivialEmitTM.capClock at bnd
    unfold Inputs.simpleCost
    have := d.capWidth
    omega
  | cutoff =>
    have trace := TrivialEmitTM.cutoff_framed h.emit raw () cap op ot
    dsimp only [raw] at trace
    rw [h.trivial_view,h.trivial_view] at trace
    exact ⟨2+1,by unfold Inputs.simpleCost; omega,seq (m := 2) (n := 1) trace (single (retStep _))⟩

theorem clip_run (a : A → Cursor) (d : Inputs) (s : Drive.State) (scores cut : Cursor)
    (w : SignedWord) (ok : d.valid w) (ap ar bp bt op ot : List Cell)
    (acc : s.acc = Drive.atOrigin (scanBits w d.seed d.cs) ap ar) :
    let cap : Cursor := ⟨bp,encodeWord (false,d.cap)++bt⟩
    let frame := encodeWord (false,clipBits d.cap (scanBits w d.seed d.cs))
    ∃ n ≤ 5*d.accMax+12+1, Runs (machine t).step
      (here t (pc (selectPC .enter)) a s scores cut cap ⟨op,ot⟩)
      (here t (pc (mainPC .check)) a s scores cut cap ⟨frame.reverse++op,ot.drop frame.length⟩) n := by
  let cap : Cursor := ⟨bp,encodeWord (false,d.cap)++bt⟩
  let frame := encodeWord (false,clipBits d.cap (scanBits w d.seed d.cs))
  let dst : Cursor := ⟨frame.reverse++op,ot.drop frame.length⟩
  obtain ⟨steps,bnd,trace⟩ := ClipEmitTM.clipped_framed h.clip
    (memory t (bank a scores cut cap ⟨op,ot⟩) s) () (scanBits w d.seed d.cs) d.cap ap ar bp bt op ot
  rw [← acc,h.clip_view,h.clip_view] at trace
  have back := goto (t := t) (p := pc (selectPC .done)) (q := pc (mainPC .check))
    (bank a scores cut cap dst) s (h.atLabel (selectPC .done))
  exact ⟨steps+1,Nat.succ_le_succ (bnd.trans (d.clip_bound ok)),seq (m := steps) (n := 1)
    trace (single back)⟩

theorem load_run (a : A → Cursor) (s : Drive.State) (cut cap out : Cursor)
    (w : SignedWord) (sp st yp yt : List Cell) (parked : s.score = ⟨yp,.origin::yt⟩) :
    let src : Cursor := ⟨sp,encodeWord w++st⟩
    let last : Cursor := ⟨(encodeWord w).reverse++sp,st⟩
    let staged := {s with score := Drive.atOrigin w yp (yt.drop (w.2.length+2))}
    ∃ n ≤ CoefficientStageTM.Machine.clock w.2.length+1, Runs (machine t).step
      (here t (pc (loadPC .openScratch)) a s src cut cap out)
      (here t (pc (arithmeticPC (Horner.mainPC .enter))) a staged last cut cap out) n := by
  let src : Cursor := ⟨sp,encodeWord w++st⟩
  let last : Cursor := ⟨(encodeWord w).reverse++sp,st⟩
  let staged := {s with score := Drive.atOrigin w yp (yt.drop (w.2.length+2))}
  obtain ⟨ref,steps,read,bnd,trace⟩ :=
    CoefficientStageTM.nextCoefficient_framed h.loader (memory t (bank a src cut cap out) s)
      () w.1 w.2 sp st yp yt
  rw [Drive.nextCoefficient_framed] at read
  have eq := (Option.some.inj read).symm
  subst ref
  rw [h.load_view,h.load_view,← parked] at trace
  have next := goto (t := t) (p := pc (loadPC .halt)) (q := pc (arithmeticPC (Horner.mainPC .enter)))
    (bank a last cut cap out) staged (h.atLabel (loadPC .halt))
  exact ⟨steps+1,Nat.succ_le_succ bnd,seq (m := steps) (n := 1) trace (single next)⟩

theorem taylor_run (a : A → Cursor) (d : Inputs) (w : SignedWord) (ok : d.valid w)
    (s : Drive.State) (tablePast tableTail sp st bp bt op ot : List Cell) (cut : Cursor)
    (ready : Ready s) (table : s.source = d.table tablePast tableTail) :
    let cap : Cursor := ⟨bp,encodeWord (false,d.cap)++bt⟩
    let src : Cursor := ⟨sp,encodeWord w++st⟩
    ∃ r n, TapeClip.emitTaylor d.fuel cap s src ⟨op,ot⟩ = some r ∧ n ≤ d.arithmeticCost ∧
      Runs (machine t).step (here t (pc (nextPC .taylor)) a s src cut cap ⟨op,ot⟩)
        (here t (pc (mainPC .check)) a r.horner.result.state r.scores cut r.cap r.output) n := by
  dsimp only
  let cap : Cursor := ⟨bp,encodeWord (false,d.cap)++bt⟩
  let src : Cursor := ⟨sp,encodeWord w++st⟩
  let last : Cursor := ⟨(encodeWord w).reverse++sp,st⟩
  let y := scanBits w d.seed d.cs
  let frame := encodeWord (false,clipBits d.cap y)
  obtain ⟨⟨ap,ar,ha⟩,⟨yp,yt,hy⟩,⟨pp,pt,hp⟩,⟨cp,ct,hc⟩,clean⟩ := ready
  let yt' := yt.drop (w.2.length+2)
  let tab := d.table tablePast tableTail
  let staged := Drive.initialized w ap ar yp yt' pp pt cp ct tab s.banks
  have hs : {s with score := Drive.atOrigin w yp yt'} = staged := by
    dsimp only [staged,Drive.initialized,tab]
    rw [ha,hp,hc,table]
  obtain ⟨n,nb,load⟩ := h.load_run a s cut cap ⟨op,ot⟩ w sp st yp yt hy
  rw [hs] at load
  obtain ⟨receipt,j,jread,final,_,jb,arithmetic⟩ := h.horner.run d.positive
    (bank a last cut cap ⟨op,ot⟩) d.seed w d.cs ap ar yp yt' pp pt cp ct tablePast tableTail
    s.banks clean ok.2 d.widths d.count d.fuel (d.enough ok)
  have acc := congrArg Drive.State.acc final
  let stale := Drive.tailsAfter w d.seed d.cs ⟨ar.drop (d.seed.2.length+2),pt,ct⟩
  change receipt.result.state.acc = Drive.atOrigin y ap stale.acc at acc
  obtain ⟨k,kb,write⟩ := h.clip_run a d receipt.result.state last cut w ok
    ap stale.acc bp bt op ot acc
  let r : TapeClip.TaylorResult := ⟨receipt,last,cap,⟨frame.reverse++op,ot.drop frame.length⟩,
    3*(w.2.length+2)+2,(TapeClip.clipTraffic y d.cap).add ⟨2,0,2⟩⟩
  refine ⟨r,n+j+k,?_,?_,seq (m := n+j) (n := k) (seq (m := n) (n := j) load arithmetic) write⟩
  · unfold TapeClip.emitTaylor
    rw [hy,Drive.nextCoefficient_framed]
    change (Drive.runFromTable d.fuel {s with score := Drive.atOrigin w yp yt'}).bind _ = _
    change Drive.runFromTable d.fuel staged = some receipt at jread
    rw [hs,jread]
    simp only [Option.bind_some]
    rw [acc,TapeClip.run_framed]
    simp only [← acc]
    rfl
  · unfold Inputs.arithmeticCost CoefficientStageTM.Machine.clock
    unfold CoefficientStageTM.Machine.clock at nb
    have hw := ok.2
    omega
#print axioms taylor_run

theorem row_run (a : A → Cursor) (d : Inputs) (w : SignedWord) (ok : d.valid w)
    (s : Drive.State) (tp tt sp st cp ct bp bt op ot : List Cell)
    (ready : Ready s) (table : s.source = d.table tp tt) (row : Row)
    (read : TapeReplay.emitOne d.fuel s ⟨sp,encodeWord w++st⟩ ⟨cp,encodeWord d.cut++ct⟩
      ⟨bp,encodeWord (false,d.cap)++bt⟩ ⟨op,ot⟩ = some row) :
    let cap : Cursor := ⟨bp,encodeWord (false,d.cap)++bt⟩
    let src : Cursor := ⟨sp,encodeWord w++st⟩
    let cut : Cursor := ⟨cp,encodeWord d.cut++ct⟩
    ∃ ticks ≤ d.routeCost+d.simpleCost+(row.taylor.toList.map (fun _ => d.arithmeticCost)).sum,
      Runs (machine t).step (here t (pc (mainPC .work)) a s src cut cap ⟨op,ot⟩)
        (here t (pc (mainPC .check)) a row.work row.scores row.cutoff row.cap row.output) ticks := by
  dsimp only
  let cap : Cursor := ⟨bp,encodeWord (false,d.cap)++bt⟩
  let cut : Cursor := ⟨cp,encodeWord d.cut++ct⟩
  let last : Cursor := ⟨(encodeWord w).reverse++sp,st⟩
  obtain ⟨n,nb,front⟩ := h.route_run a d s w ok sp st cp ct cap ⟨op,ot⟩
  have routed := TapeRoute.run_framed w d.cut sp st cp ct
  dsimp only at routed
  rw [if_pos ok.1] at routed
  unfold TapeReplay.emitOne at read
  rw [routed] at read
  cases b : weightBranchBits w d.cut with
  | unitWeight =>
    obtain ⟨k,kb,back⟩ := h.simple_run a d s last cut bp bt op ot .unitWeight (by decide)
    simp only [b,reduceCtorEq,if_false] at front
    simp only [b,bind,Option.bind,reduceCtorEq,if_false,TapeClip.emitUnit_framed] at read
    have he := (Option.some.inj read).symm
    subst row
    exact ⟨n+k,by simp only [Option.toList_none,List.map_nil,List.sum_nil]; omega,
      seq (m := n) (n := k) front back⟩
  | cutoff =>
    obtain ⟨k,kb,back⟩ := h.simple_run a d s last cut bp bt op ot .cutoff (by decide)
    simp only [b,reduceCtorEq,if_false] at front
    simp only [b,bind,Option.bind,reduceCtorEq,if_false,PEJ3TapeWrite.writeRight_spec,List.drop_drop] at read
    have he := (Option.some.inj read).symm
    subst row
    exact ⟨n+k,by simp only [Option.toList_none,List.map_nil,List.sum_nil]; omega,
      seq (m := n) (n := k) front back⟩
  | taylor =>
    obtain ⟨r,k,hr,kb,back⟩ := h.taylor_run a d w ok s tp tt sp st bp bt op ot cut ready table
    simp only [b,if_true] at front
    simp only [b,bind,Option.bind,if_true,hr] at read
    have he := (Option.some.inj read).symm
    subst row
    exact ⟨n+k,by simp only [Option.toList_some,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega,
      seq (m := n) (n := k) front back⟩

theorem bridge (a : A → Cursor) (d : Inputs) :
    ScanScheduleTM.RowBridge h.main (packing t a) () d.fuel d.invariant
      (fun _ => d.routeCost+d.simpleCost) (fun _ => d.arithmeticCost) where
  step := by
    rintro s scores cut cap ⟨op,ot⟩ row
      ⟨ready,⟨tp,tt,table⟩,⟨words,sp,st,rfl,valid⟩,⟨cp,ct,rfl⟩,bp,bt,rfl⟩ read
    cases words with
    | nil =>
      simp [TapeReplay.emitOne,TapeRoute.run,PEJ3ScoreTape.encodeRows] at read
    | cons w ws =>
      have ok := valid w List.mem_cons_self
      rw [PEJ3ScoreTape.encodeRows_cons,List.append_assoc] at read ⊢
      obtain ⟨n,nb,trace⟩ := h.row_run a d w ok s tp tt sp (encodeRows ws ++ .endRows::st)
        cp ct bp bt op ot ready table row read
      obtain ⟨ref,eq,source,cut,cap,_,done,rewound,_⟩ :=
        TapeReplay.emitOne_framed d.fuel d.cut w d.seed d.cap d.cs s tp tt sp (encodeRows ws ++ .endRows::st)
          cp ct bp bt op ot ready table ok.1 (d.enough ok)
      have same := Option.some.inj (eq.symm.trans read)
      subst ref
      refine ⟨n,nb,⟨done,⟨tp,tt,rewound.trans table⟩,
        ⟨ws,_,st,source,fun x hx => valid x (List.mem_cons_of_mem _ hx)⟩,
        ⟨cp,ct,cut⟩,bp,bt,cap⟩,?_⟩
      rw [h.dispatch_view,h.dispatch_view]
      exact trace
#print axioms bridge

end Installed

namespace Inputs

def cost (s c m : Nat) : Nat :=
  5*s + 2*c + Horner.Installed.unitClock s c m + 5*accumulatorConstant s c m + 34

theorem bound (d : Inputs) : d.routeCost + d.simpleCost + d.arithmeticCost + 1 ≤
    cost d.s d.c d.m*d.B^4 := by
  have one := d.positive
  have small : d.B ≤ d.B^4 := Nat.le_self_pow (by decide) _
  have medium : d.B^2 ≤ d.B^4 := Nat.pow_le_pow_right one (by decide)
  have high := one.trans small
  have a := Nat.mul_le_mul_left d.s small
  have c := Nat.mul_le_mul_left d.c medium
  have w := Nat.mul_le_mul_left (accumulatorConstant d.s d.c d.m) medium
  unfold routeCost simpleCost arithmeticCost CoefficientStageTM.Machine.clock accMax cost
  simp only [Nat.add_mul,Nat.mul_assoc]
  omega

def frames (d : Inputs) (words : List SignedWord) : List Cell :=
  encodeRows (words.map fun w => (false,d.word w))

def budget (d : Inputs) (words : List SignedWord) : Nat :=
  words.length*(d.routeCost+d.simpleCost) +
    (words.filter fun w => decide (weightBranchBits w d.cut = .taylor)).length*d.arithmeticCost +
    words.length + 2

theorem budget_le (d : Inputs) (words : List SignedWord) :
    d.budget words ≤ words.length*(cost d.s d.c d.m*d.B^4)+2 := by
  have h := Nat.mul_le_mul_left words.length d.bound
  have e := Nat.mul_le_mul_right d.arithmeticCost
    (List.length_filter_le (fun w => decide (weightBranchBits w d.cut = .taylor)) words)
  rw [Nat.mul_add,Nat.mul_one,Nat.mul_add] at h
  unfold budget
  omega

end Inputs
namespace Installed
variable {t : Table (Aux A) L} {pc : Labels ↪ L} {ret : L} (h : Installed t pc ret)
include h

/-- Inclusive score list, concrete old tails, branch-sensitive clock.
Only the Taylor rows are charged for the installed Horner loop. -/
theorem run (a : A → Cursor) (d : Inputs) (words : List SignedWord)
    (s : Drive.State) (tp tt sp st cp ct bp bt op ot : List Cell)
    (ready : Ready s) (table : s.source = d.table tp tt)
    (valid : ∀ w ∈ words, d.valid w) :
    let scores : Cursor := ⟨sp,encodeRows words ++ .endRows::st⟩
    let cut : Cursor := ⟨cp,encodeWord d.cut++ct⟩
    let cap : Cursor := ⟨bp,encodeWord (false,d.cap)++bt⟩
    let dst : Cursor := ⟨.endRows::((d.frames words).reverse++op),ot.drop ((d.frames words).length+1)⟩
    let last : Cursor := ⟨(encodeRows words).reverse++sp,.endRows::st⟩
    ∃ result ticks, TapeReplay.scan d.fuel words.length s scores cut cap ⟨op,ot⟩ = some result ∧
      Ready result.work ∧ result.work.source = s.source ∧ ticks ≤ d.budget words ∧
      Runs (machine t).step (here t (pc (mainPC .check)) a s scores cut cap ⟨op,ot⟩)
        (here t ret a result.work last cut cap dst) ticks := by
  dsimp only
  have shift := fun w hw => (valid w hw).1
  have enough := fun w hw => d.enough (valid w hw)
  obtain ⟨result,n,read,last,cut,cap,dst,src,clean,_,bound,trace⟩ :=
    ScanScheduleTM.runs_framed h.main (packing t a) () d.fuel d.invariant
      (fun _ => d.routeCost+d.simpleCost) (fun _ => d.arithmeticCost) (h.bridge a d)
      words.length d.cut d.seed d.cap d.cs words s tp tt sp st cp ct bp bt op ot
      le_rfl ready table shift enough
      ⟨ready,⟨tp,tt,table⟩,⟨words,sp,st,rfl,valid⟩,⟨cp,ct,rfl⟩,bp,bt,rfl⟩
  obtain ⟨other,read',_,_,_,_,_,_,rows,taylors,_⟩ :=
    TapeReplay.scan_framed d.fuel words.length d.cut d.seed d.cap d.cs words s
      tp tt sp st cp ct bp bt op ot le_rfl ready table shift enough
  have eq := Option.some.inj (read'.symm.trans read)
  subst other
  have finish := goto (t := t) (p := pc (mainPC .done)) (q := ret)
    (bank a result.input result.cutoff result.cap result.output) result.work (h.atLabel (mainPC .done))
  rw [h.dispatch_view,h.dispatch_view] at trace
  have all := seq (m := n) (n := 1) trace (single finish)
  rw [last,cut,cap,dst] at all
  refine ⟨result,n+1,read,clean,src,?_,all⟩
  simp only [List.map_const',List.sum_replicate,smul_eq_mul,rows,List.length_map,taylors] at bound
  unfold Inputs.budget
  omega

#print axioms run
end Installed
end Scan
end CoconutDecember.PEJ3Installed

namespace CoconutDecember.PEJ3Installed

open Turing PETagFrames PEJ3PhysicalHorner PEJ3FixedTape
open PEJ3FixedStack.Multiply (Slot Control program)
open PEJ3ScoreTape (Cell Cursor encodeWord encodeRows)
open PEJ3ScoreBitInput (SignedWord)
open PEJ3WeightBitCost (hornerProduct hornerStep normalizedStep)
open PEJ3FixedStack.Physical (Represents)
open RewindTM (Runs)

set_option autoImplicit false
set_option maxHeartbeats 1400000

variable {A L : Type} [Fintype A] [DecidableEq A] [Fintype L]
namespace Scan

open Weight Weight.TapeReplay
open PEJ3WeightBitCost (WeightBranch weightBranchBits scanBits clipBits)
open PEJ3PhysicalCoeffSeek (tableCursor)
open PEJ3PhysicalWeightReplay (shifted)
open ClipSelectTM (Pick)
open scoped Horner Multiply Update

open PEJ3FramedHeadBitTime PEJ3FramedHeadBitTime.TapeHead
open PEJ3PhysicalCoeffSeek (coefficientWords)
open PEJ3PhysicalWeightStream (frameWeights)
open PEJ3WeightEncode (encode)
open PEJ3BitSubtract (value)
open PEJ3PhysicalCutoffBuild (cutoffBits)
open CoefficientHandoff (cutoffConstant coefficientConstant)
variable {n k d : Nat} {f : FramedInput n k d} {b : Nat}


/-- Size hypotheses for frames produced by earlier J.3 stages.
The same f determines the scores, denominator, row order, and birth grids. -/
structure Window (f : FramedInput n k d) (b : Nat) where
  B : Nat
  rawFactor : Nat
  denFactor : Nat
  precisionFactor : Nat
  den : List Bool
  precision : List Bool
  positive : 1 ≤ B
  rawWidth : ∀ i, (f.raw i).2.length ≤ rawFactor*B
  denWidth : den.length ≤ denFactor*B
  precisionWidth : precision.length ≤ precisionFactor*B
  expBound : b ≤ precisionFactor*B
  denEq : value den = f.scoreGrid.denominator
  expEq : value precision = b

namespace Window

variable (u : Window f b)
def s := max (u.rawFactor+1) (cutoffConstant u.denFactor u.precisionFactor)
def m := 6*u.precisionFactor+2
def c := coefficientConstant u.denFactor u.m
def cut := cutoffBits u.den u.precision
def cap := encode (PEJ3TaylorBits.commonDen (value u.den) (6*b+2))
def coeffs := coefficientWords (value u.den) (6*b+2)
def seed := u.coeffs.headD (false,[])

theorem split_coeffs : u.coeffs = u.seed :: u.coeffs.tail := by
  have len : u.coeffs.length = 6*b+2+1 := PEJ3PhysicalCoeffSeek.coefficientWords_length _ _
  unfold seed
  cases e : u.coeffs with
  | nil => rw [e,List.length_nil] at len; omega
  | cons => rfl

theorem den_pos : 0 < value u.den := by
  rw [u.denEq]
  exact PEJ3ScoreInput.scoreGrid_den_pos f.query f.scale f.stored f.birth

theorem degree : 6*b+2 ≤ u.m*u.B := taylorDegree_le_window u.positive u.expBound

theorem bounds :
    (∀ w ∈ u.coeffs, w.2.length ≤ u.c*u.B^2) ∧ u.cap.length ≤ u.c*u.B^2 :=
  coefficientAndCap_width u.positive u.den_pos (PEJ3BitSubtract.value_lt_pow u.den).le
    u.denWidth u.degree

open private CoefficientHandoff.cutoff_width from PEJ3FramedHeadBitTime

def spec : Inputs where
  B := u.B
  s := u.s
  c := u.c
  m := u.m
  cut := u.cut
  seed := u.seed
  cs := u.coeffs.tail
  cap := u.cap
  positive := u.positive
  cutWidth := (CoefficientHandoff.cutoff_width u.denWidth u.precisionWidth).trans
    (Nat.mul_le_mul_right _ (Nat.le_max_right _ _))
  widths := by rw [← u.split_coeffs]; exact u.bounds.1
  count := by
    have e : u.coeffs.length = 6*b+2+1 := PEJ3PhysicalCoeffSeek.coefficientWords_length _ _
    rw [List.length_tail,e,Nat.add_sub_cancel]
    exact u.degree
  capWidth := u.bounds.2

theorem valid : ∀ w ∈ QueryHead.shiftedWords f, u.spec.valid w := by
  intro w hw
  refine ⟨(PEJ3PhysicalWeightReplay.shifted_iff _).2 (shiftedWords_nonpos f w hw),?_⟩
  have width := QueryHead.shiftedWords_fit f _ u.rawWidth w hw
  change _ ≤ u.s*u.B
  apply width.trans
  refine le_trans ?_ (Nat.mul_le_mul_right _ (Nat.le_max_left (u.rawFactor+1) _))
  rw [Nat.add_mul,Nat.one_mul]
  exact Nat.add_le_add_left u.positive _

theorem map_words : (QueryHead.shiftedWords f).map u.spec.word = scoreWeightWords f b := by
  have hc : PEJ3ScoreBitInput.decodeSigned u.cut = -(b : Int)*(value u.den : Int) := by
    rw [cut,PEJ3PhysicalCutoffBuild.cutoffBits_value,u.expEq]
  rw [← framedWeights_scoreWeightWords f b u.cut u.cap u.den u.denEq hc rfl]
  exact List.map_congr_left fun w _ => referenceBits_built b u.den u.cap u.cut w _ _ u.split_coeffs

theorem image : u.spec.frames (QueryHead.shiftedWords f) = frameWeights (scoreWeightWords f b) := by
  rw [← u.map_words,frameWeights,List.map_map]
  rfl

theorem word_width : ∀ bits ∈ scoreWeightWords f b, bits.length ≤ u.c*u.B^2 := by
  rw [← shiftedWeights_scoreWeightWords f b (value u.den) u.denEq]
  intro bits hb
  obtain ⟨w,_,rfl⟩ := List.mem_map.mp hb
  have bound := PEJ3WeightWords.word_emission_bound b (PEJ3ScoreBitInput.decodeSigned w)
    (M := 6*b+2) (PEJ3BitSubtract.value_lt_pow u.den).le
  exact bound.1.symm.trans_le (bound.2.trans (denominatorBits_le_window u.positive u.denWidth u.degree))

end Window
#print axioms Window.image
#print axioms Window.word_width

/-- Orientation of the two row tapes before and after inspection. -/
def rowsFront (cells past tail : List Cell) : Cursor := ⟨past,cells ++ .endRows::tail⟩
def rowsEnd (cells past tail : List Cell) : Cursor := ⟨cells.reverse++past,.endRows::tail⟩
def produced (cells past stale : List Cell) : Cursor :=
  ⟨.endRows::(cells.reverse++past),stale.drop (cells.length+1)⟩

namespace Window
variable (u : Window f b)
def scoreImage (_ : Window f b) := encodeRows (QueryHead.shiftedWords f)
def weightImage (_ : Window f b) := frameWeights (scoreWeightWords f b)
def atCut (p r : List Cell) : Cursor := ⟨p,encodeWord u.cut++r⟩
def atCap (p r : List Cell) : Cursor := ⟨p,encodeWord (false,u.cap)++r⟩
def clock := (n+1)*(Inputs.cost u.s u.c u.m*u.B^4)+2
end Window

/-- Connect the score front to the exact ordered integer weights of f.
Input work carries the already-built coefficient table. The cutoff and cap
are supplied in their indicated live cells, with neither frame fabricated
by the transition theorem. This is the scan segment of the head. -/
theorem Installed.generated {t : Table (Aux A) L} {pc : Labels ↪ L} {ret : L}
    (h : Installed t pc ret) (a : A → Cursor) (u : Window f b) (s : Drive.State)
    (tp tt sp st cp ct bp bt op ot : List Cell)
    (ready : Ready s) (table : s.source = tableCursor u.coeffs tp tt) :
    0 < ((scoreWeightWords f b).map value).sum ∧
    ∃ work ticks, Ready work ∧ work.source = s.source ∧ ticks ≤ u.clock ∧
      Runs (machine t).step
        (here t (pc (mainPC .check)) a s (rowsFront u.scoreImage sp st) (u.atCut cp ct)
          (u.atCap bp bt) ⟨op,ot⟩)
        (here t ret a work (rowsEnd u.scoreImage sp st) (u.atCut cp ct)
          (u.atCap bp bt) (produced u.weightImage op ot)) ticks := by
  have tab : s.source = u.spec.table tp tt := by
    change s.source = tableCursor (u.seed::u.coeffs.tail) tp tt
    rw [← u.split_coeffs,table]
  obtain ⟨r,j,_,clean,park,cost,trace⟩ :=
    h.run a u.spec _ s tp tt sp st cp ct bp bt op ot ready tab u.valid
  rw [u.image] at trace
  have bound := cost.trans (u.spec.budget_le _)
  rw [shiftedWords_length] at bound
  exact ⟨scoreWeightWords_mass_pos f b,r.work,j,clean,park,bound,trace⟩

#print axioms Installed.generated

abbrev Standalone := Labels ⊕ Unit
def localPC : Labels ↪ Standalone := Function.Embedding.inl
def standalone : Table (Aux Bool) Standalone :=
  ⟨localPC (mainPC .check),Sum.elim (code localPC (.inr ())) (fun _ => .halt)⟩
theorem installed : Installed standalone localPC (.inr ()) := ⟨fun _ => rfl⟩
#print axioms installed

/-- A small independent execution check. Read the actual installed return
and compare the whole memory with the framed semantics. The output pair
is checked against the integer weight specification independently of scan. -/
def diagnostic (D b : Nat) (scores : List SignedWord) : Option (Nat × List Nat × Bool) := do
  let m := 6*b+2
  let cut := cutoffBits (encode D) (encode b)
  let cap := encode (PEJ3TaylorBits.commonDen D m)
  let a : Bool → Cursor := fun j => ⟨[.stop,.bit j],[.origin,.sign (!j)]⟩
  let past : List Cell := [.stop,.bit true]
  let old : List Cell := [.bit false,.origin,.sign true,.stop,.endRows]
  let table := tableCursor (coefficientWords D m) old past
  let junk : Cursor := ⟨past,.origin::old⟩
  let work : Drive.State := ⟨junk,junk,junk,junk,table,emptyBanks⟩
  let src := rowsFront (encodeRows scores) past old
  let threshold : Cursor := ⟨old,encodeWord cut++past⟩
  let unit : Cursor := ⟨old,encodeWord (false,cap)++past⟩
  let output : Cursor := ⟨.origin::past,List.replicate 96 .stop ++ old⟩
  let (ticks,cfg) ← observe standalone (fun | .inr () => true | _ => false) 150000 0
    (here standalone standalone.start a work src threshold unit output)
  let ref ← TapeReplay.scan (List.replicate 4096 ()) scores.length work src threshold unit output
  let expected := scores.map fun w => PEJ3WeightWords.word b (PEJ3ScoreBitInput.decodeSigned w) D m
  let finish := bank a (rowsEnd (encodeRows scores) past old) threshold unit
    (produced (frameWeights expected) output.left output.right)
  return (ticks,expected.map value,
    matchesImage standalone [.inl .scores,.inl .output,.inl .cutoff,.inl .cap,.inr true,.inr false]
      cfg finish ref.work)

def sample : List SignedWord :=
  [(false,[]),(true,[true]),(true,[false,true]),(true,[false,false])]

#eval diagnostic 1 1 sample
#eval diagnostic 2 1 (sample ++ [(true,[true,true])])
#eval diagnostic 2 1 [(false,[false])]
#eval diagnostic 1 1 []

#guard diagnostic 1 1 sample == some (2589,[40320,14833,0,40320],true)
#guard diagnostic 2 1 (sample ++ [(true,[true,true])]) ==
  some (6631,[10321920,6260561,3797248,10321920,0],true)
#guard diagnostic 2 1 [(false,[false])] == some (66,[10321920],true)
#guard diagnostic 1 1 [] == some (2,[],true)

end Scan
end CoconutDecember.PEJ3Installed

namespace CoconutDecember.PEJ3Installed

open Turing PETagFrames PEJ3PhysicalHorner PEJ3FixedTape
open PEJ3FixedStack.Multiply (Slot Control program)
open PEJ3ScoreTape (Cell Cursor encodeWord encodeRows)
open PEJ3ScoreBitInput (SignedWord)
open PEJ3WeightBitCost (hornerProduct hornerStep normalizedStep)
open PEJ3FixedStack.Physical (Represents)
open RewindTM (Runs)

set_option autoImplicit false
set_option maxHeartbeats 1400000

variable {A L : Type} [Fintype A] [DecidableEq A] [Fintype L]
open scoped Multiply Update Horner Scan

/-- Cell-only interfaces of subroutines on the very same `Table`.
A file describes the visible stacks at a boundary with cleared native slots. -/
abbrev Address (A : Type) := (Tape ⊕ A) × Bool
abbrev File (A : Type) := Address A → List Cell
abbrev PulseAt (A Q : Type) := PETaggedPortsTM.Pulse (Address A) Cell Q

def file (a : A → Cursor) (s : Drive.State) : File A
  | (.inl i,b) => half (onTape s i) b
  | (.inr j,b) => half (a j) b

def stackData (x : File A) : (k : Key A) → List (Sym k)
  | .inl _ => []
  | .inr p => x p

def stackFile (t : Table A L) (x : File A) : StackMap (machine t) := stackData x

def point (t : Table A L) (p : L) (x : File A) : (machine t).Cfg :=
  ⟨some p,(none,none),stackFile t x⟩

theorem point_file (t : Table A L) (p : L) (a : A → Cursor) (s : Drive.State) :
    point t p (file a s) = atPC t p a s := by
  suffices e : stackFile t (file a s) = memory t a s by rw [point,atPC,e]
  funext k
  rcases k with i | ⟨i | i,b⟩ <;> rfl

def allPorts (t : Table A L) : PETaggedPortsTM.Wiring (machine t) (Address A) Cell :=
  ⟨Function.Embedding.inr,fun _ => id,fun _ => some,fun _ _ => rfl⟩

theorem cell_step {Q : Type} (t z : Table A L) (fromPC : L) (toPC : Q → L)
    (instr : PulseAt A Q) (x : File A)
    (code : t.code fromPC = instr.compile (allPorts z) (tag z) toPC) :
    (machine t).step (point t fromPC x) =
      some (point t (toPC (instr.eval none x).1) (instr.eval none x).2) := by
  have known : (allPorts z).Matches (stackFile z x) (stackFile z x) x :=
    ⟨fun i => (List.map_id (x i)).symm,fun _ _ => rfl⟩
  obtain ⟨raw,matched,step⟩ :=
    PETaggedPortsTM.Pulse.compile_eval (allPorts z) (tag z) toPC instr none ()
      (stackFile z x) (stackFile z x) x known
  have final : raw = stackFile z (instr.eval none x).2 := by
    funext k
    cases k with
    | inl i => exact matched.2 _ (fun p h => by cases h)
    | inr p => exact (matched.1 p).trans (List.map_id _)
  change some (TM2.stepAux (t.code fromPC) ((tag z).encode (none,())) (stackFile z x)) = _
  rw [code,step,final]
  rfl

/-- Finitely many instructions, a single entry and a symbolic return.
Serial composition links labels without copying or resetting the tapes. -/
structure Block (A : Type) where
  Label : Type
  [finite : Fintype Label]
  entry : Label
  code : ∀ {L : Type} [Fintype L], (Label ↪ L) → L → Label → Instruction A L

attribute [instance] Block.finite

namespace Block

def Installed (p : Block A) (t : Table A L) (pc : p.Label ↪ L) (ret : L) : Prop :=
  ∀ i, t.code (pc i) = p.code pc ret i

def Exec (p : Block A) (x y : File A) (bound : Nat) : Prop :=
  ∀ (L : Type) [Fintype L] (t : Table A L) (pc : p.Label ↪ L) (ret : L),
    p.Installed t pc ret → ∃ n ≤ bound,
      Runs (machine t).step (point t (pc p.entry) x) (point t ret y) n

variable {p q : Block A} {x y z : File A} {i j : Nat}

theorem Exec.weaken (hx : p.Exec x y i) (le : i ≤ j) : p.Exec x y j := by
  intro L _ t pc ret put
  obtain ⟨n,hn,h⟩ := hx L t pc ret put
  exact ⟨n,hn.trans le,h⟩

def thenDo (p q : Block A) : Block A where
  Label := p.Label ⊕ q.Label
  entry := .inl p.entry
  code := fun pc ret => Sum.elim
    (p.code (Function.Embedding.inl.trans pc) (pc (.inr q.entry)))
    (q.code (Function.Embedding.inr.trans pc) ret)

theorem Exec.thenDo (hx : p.Exec x y i) (hy : q.Exec y z j) :
    (p.thenDo q).Exec x z (i+j) := by
  intro L _ t pc ret put
  obtain ⟨n,hn,s⟩ := hx L t (Function.Embedding.inl.trans pc) (pc (.inr q.entry)) (fun l => put (.inl l))
  obtain ⟨m,hm,r⟩ := hy L t (Function.Embedding.inr.trans pc) ret (fun l => put (.inr l))
  exact ⟨n+m,Nat.add_le_add hn hm,seq (m := n) (n := m) s r⟩

def atom (instr : PulseAt A Unit) : Block A where
  Label := Unit
  entry := ()
  code := fun _ ret _ => instr.compile (allPorts (blank ret)) (tag (blank ret)) (fun _ => ret)

theorem atom_exec (instr : PulseAt A Unit) (x : File A) :
    (atom instr).Exec x (instr.eval none x).2 1 := by
  intro L _ t pc ret put
  exact ⟨1,le_rfl,single (cell_step t (blank ret) _ (fun _ => ret) instr x (put ()))⟩

def gate (key : Address A) (test : Option Cell → Bool) : PulseAt A Bool :=
  .peek key (.branch test (.jump true) (.jump false))

def embedSome {Q : Type} : Q ↪ Option Q := ⟨some,fun _ _ e => Option.some.inj e⟩

def loop (key : Address A) (test : Option Cell → Bool) (p : Block A) : Block A where
  Label := Option p.Label
  entry := none
  code := fun pc ret => fun
    | none => (gate key test).compile (allPorts (blank ret)) (tag (blank ret))
        (fun b : Bool => if b then pc (some p.entry) else ret)
    | some l => p.code (embedSome.trans pc) (pc none) l

variable {key : Address A} {test : Option Cell → Bool}

theorem exit_loop (p : Block A) (h : test (x key).head? = false) :
    (loop key test p).Exec x x 1 := by
  intro L _ t pc ret put
  have e := cell_step t (blank ret) (pc none) (fun b : Bool => if b then pc (some p.entry) else ret)
    (gate key test) x (put none)
  simp only [gate,PETaggedPortsTM.Pulse.eval,h,Bool.false_eq_true,if_false] at e
  exact ⟨1,le_rfl,single e⟩

theorem Exec.iterate (hx : p.Exec x y i) (hy : (loop key test p).Exec y z j)
    (h : test (x key).head? = true) :
    (loop key test p).Exec x z (1+i+j) := by
  intro L _ t pc ret put
  have e := cell_step t (blank ret) (pc none) (fun b : Bool => if b then pc (some p.entry) else ret)
    (gate key test) x (put none)
  simp only [gate,PETaggedPortsTM.Pulse.eval,h,if_true] at e
  obtain ⟨n,hn,s⟩ := hx L t (embedSome.trans pc) (pc none) (fun l => put (some l))
  obtain ⟨m,hm,r⟩ := hy L t pc ret put
  exact ⟨1+n+m,Nat.add_le_add (Nat.add_le_add_left hn 1) hm,seq (m := 1+n) (n := m)
    (seq (m := 1) (n := n) (single e) s) r⟩

def branch (key : Address A) (test : Option Cell → Bool) (yes no : Block A) : Block A where
  Label := Option (yes.Label ⊕ no.Label)
  entry := none
  code := fun pc ret => fun
    | none => (gate key test).compile (allPorts (blank ret)) (tag (blank ret))
        (fun b : Bool => if b then pc (some (.inl yes.entry)) else pc (some (.inr no.entry)))
    | some (.inl l) => yes.code (Function.Embedding.inl.trans (embedSome.trans pc)) ret l
    | some (.inr l) => no.code (Function.Embedding.inr.trans (embedSome.trans pc)) ret l

theorem Exec.left (hx : p.Exec x y i) (q : Block A) (h : test (x key).head? = true) :
    (branch key test p q).Exec x y (1+i) := by
  intro L _ t pc ret put
  have e := cell_step t (blank ret) (pc none)
    (fun b : Bool => if b then pc (some (.inl p.entry)) else pc (some (.inr q.entry)))
    (gate key test) x (put none)
  simp only [gate,PETaggedPortsTM.Pulse.eval,h,if_true] at e
  obtain ⟨n,hn,s⟩ := hx L t (Function.Embedding.inl.trans (embedSome.trans pc)) ret
    (fun l => put (some (.inl l)))
  exact ⟨1+n,Nat.add_le_add_left hn 1,seq (m := 1) (n := n) (single e) s⟩

theorem Exec.right (hy : q.Exec x y i) (p : Block A) (h : test (x key).head? = false) :
    (branch key test p q).Exec x y (1+i) := by
  intro L _ t pc ret put
  have e := cell_step t (blank ret) (pc none)
    (fun b : Bool => if b then pc (some (.inl p.entry)) else pc (some (.inr q.entry)))
    (gate key test) x (put none)
  simp only [gate,PETaggedPortsTM.Pulse.eval,h,Bool.false_eq_true,if_false] at e
  obtain ⟨n,hn,s⟩ := hy L t (Function.Embedding.inr.trans (embedSome.trans pc)) ret
    (fun l => put (some (.inr l)))
  exact ⟨1+n,Nat.add_le_add_left hn 1,seq (m := 1) (n := n) (single e) s⟩

def liftPC (p : Block A) : p.Label ↪ p.Label ⊕ Unit := Function.Embedding.inl
def standalone (p : Block A) : Table A (p.Label ⊕ Unit) :=
  ⟨p.liftPC p.entry,Sum.elim (p.code p.liftPC (.inr ())) (fun _ => .halt)⟩

omit [Fintype A] [DecidableEq A] in
theorem standalone_installed (p : Block A) :
    p.Installed p.standalone p.liftPC (.inr ()) := fun _ => rfl

theorem Exec.standalone (hx : p.Exec x y i) :
    ∃ n ≤ i, Runs (machine p.standalone).step (point p.standalone p.standalone.start x)
      (point p.standalone (.inr ()) y) n :=
  hx _ p.standalone p.liftPC (.inr ()) p.standalone_installed

def scan : Block (Scan.Aux A) where
  Label := Scan.Labels
  entry := Scan.mainPC .check
  code := Scan.code

def arithmetic : Block A where
  Label := Multiply.Labels ⊕ Update.Labels
  entry := .inl Multiply.beginPC
  code := fun pc ret => Sum.elim
    (Multiply.code (Function.Embedding.inl.trans pc) (pc (.inr (Update.routePC .openOrigins))))
    (Update.code (Function.Embedding.inr.trans pc) ret)

theorem scan_generated {n k d b : Nat} {f : PEJ3FramedHeadBitTime.FramedInput n k d}
    (a : A → Cursor) (u : Scan.Window f b) (s : Drive.State)
    (tp tt sp st cp ct bp bt op ot : List Cell)
    (ready : Weight.Ready s) (table : s.source = PEJ3PhysicalCoeffSeek.tableCursor u.coeffs tp tt) :
    ∃ work, Weight.Ready work ∧ work.source = s.source ∧
      scan.Exec
        (file (Scan.bank a (Scan.rowsFront u.scoreImage sp st) (u.atCut cp ct)
          (u.atCap bp bt) ⟨op,ot⟩) s)
        (file (Scan.bank a (Scan.rowsEnd u.scoreImage sp st) (u.atCut cp ct)
          (u.atCap bp bt) (Scan.produced u.weightImage op ot)) work) u.clock := by
  obtain ⟨receipt,_,read,ready',source,_,_⟩ :=
    Scan.installed.run (fun _ => ⟨[],[]⟩) u.spec _ s tp tt sp st cp ct bp bt op ot ready
      (by change s.source = PEJ3PhysicalCoeffSeek.tableCursor (u.seed::u.coeffs.tail) tp tt
          rw [← u.split_coeffs,table]) u.valid
  refine ⟨receipt.work,ready',source,?_⟩
  intro L _ t pc ret put
  have h : Scan.Installed t pc ret := ⟨put⟩
  obtain ⟨r,j,run,_,_,bound,trace⟩ := h.run a u.spec _ s tp tt sp st cp ct bp bt op ot ready
    (by change s.source = PEJ3PhysicalCoeffSeek.tableCursor (u.seed::u.coeffs.tail) tp tt
        rw [← u.split_coeffs,table]) u.valid
  have same := Option.some.inj (run.symm.trans read)
  subst r
  rw [u.image] at trace
  have cost := bound.trans (u.spec.budget_le _)
  rw [PEJ3FramedHeadBitTime.TapeHead.shiftedWords_length] at cost
  rw [point_file,point_file]
  exact ⟨j,cost,trace⟩

#print axioms Exec.standalone
#print axioms scan_generated

open SignedHornerProductTM (productCursor)
open private Drive.stageBound_le from PEJ3FramedHeadBitTime

/-- Arithmetic subroutine for a dot product. At entry, x and y are
the two freshly staged factors. c is a parked copy of the previous sum.
This reuses the Horner multiplier, sign dispatch, trim and slot drain. -/
theorem mac (a : A → Cursor) (s : Drive.State) (x y c : SignedWord)
    (xp xt yp yt pp pt cp ct : List Cell)
    (left : s.acc = Drive.atOrigin x xp xt)
    (right : s.score = Drive.atOrigin y yp yt)
    (product : s.productScratch = ⟨pp,.origin::pt⟩)
    (old : s.coefficientScratch = Drive.atOrigin c cp ct) :
    let finish := Update.updated {s with productScratch := productCursor pp pt x y}
      x y c xp (encodeWord x ++ xt)
    arithmetic.Exec (file a s) (file a finish) (Drive.stageBound x y c) := by
  intro finish L _ t pc ret put
  have mul : Multiply.Installed t (Function.Embedding.inl.trans pc)
      (pc (.inr (Update.routePC .openOrigins))) := ⟨fun i => put (.inl i)⟩
  have add : Update.Installed t (Function.Embedding.inr.trans pc) ret := ⟨fun i => put (.inr i)⟩
  let tmp := {s with productScratch := productCursor pp pt x y}
  have image : tmp.productScratch = Drive.atOrigin (hornerProduct x y) pp
      (pt.drop ((hornerProduct x y).2.length+2)) := by
    simp only [tmp,productCursor,PEJ3ScoreTape.encodeWord_length]
    rfl
  obtain ⟨n,hn,prod⟩ := mul.run a s x y xp xt yp yt pp pt left right product
  obtain ⟨m,hm,upd⟩ := add.run a tmp x y c pp _ cp ct xp (encodeWord x++xt) image old left
  rw [point_file,point_file]
  refine ⟨n+m,?_,seq (m := n) (n := m) prod upd⟩
  apply le_trans _ (HornerScheduleTM.framedStageClock_le x y c)
  unfold HornerScheduleTM.framedStageClock
  unfold Multiply.Installed.cost at hn
  omega

omit [Fintype A] [DecidableEq A] in
theorem clock_mono {x y c : SignedWord} {wx wy wc : Nat}
    (hx : x.2.length ≤ wx) (hy : y.2.length ≤ wy) (hc : c.2.length ≤ wc) :
    Drive.stageBound x y c ≤ Drive.uniformStageBound wx wy wc :=
  Drive.stageBound_le hx hy hc

#print axioms mac
end Block
end CoconutDecember.PEJ3Installed

namespace CoconutDecember.PEJ3Installed

open Turing PETagFrames PEJ3PhysicalHorner PEJ3FixedTape
open PEJ3FixedStack.Multiply (Slot Control program)
open PEJ3ScoreTape (Cell Cursor encodeWord encodeRows)
open PEJ3ScoreBitInput (SignedWord)
open PEJ3WeightBitCost (hornerProduct hornerStep normalizedStep)
open PEJ3FixedStack.Physical (Represents)
open RewindTM (Runs)

set_option autoImplicit false
set_option maxHeartbeats 1400000

variable {A L : Type} [Fintype A] [DecidableEq A] [Fintype L]
open scoped Multiply Update Horner Scan
open Block (Exec atom loop branch)

namespace Move

abbrev Name (A : Type) := Tape ⊕ A

def read (x : File A) (p : Name A) : Cursor := ⟨x (p,false),x (p,true)⟩

def set (x : File A) (p : Name A) (c : Cursor) : File A :=
  fun k => if k.1 = p then half c k.2 else x k

variable {x y : File A} {p q : Name A} {c d : Cursor}

omit [Fintype A] in
@[simp] theorem at_set (x : File A) (p : Name A) (c : Cursor) : read (set x p c) p = c := by
  simp [read,set,half]

omit [Fintype A] in
@[simp] theorem away (x : File A) (c : Cursor) (h : q ≠ p) :
    read (set x p c) q = read x q := by simp [read,set,h]

omit [Fintype A] in
@[simp] theorem reset (x : File A) (p : Name A) (c d : Cursor) :
    set (set x p c) p d = set x p d := by
  funext k
  by_cases h : k.1 = p <;> simp [set,h]

omit [Fintype A] in
theorem current (e : read x p = c) : set x p c = x := by
  subst c
  funext k
  rcases k with ⟨i,b⟩
  by_cases h : i = p
  · subst i; cases b <;> simp [read,set,half]
  · simp [set,h]

omit [Fintype A] in
theorem swap (x : File A) (c d : Cursor) (h : p ≠ q) :
    set (set x p c) q d = set (set x q d) p c := by
  funext k
  by_cases hp : k.1 = p
  · simp [set,hp,h]
  · simp [set,hp]

omit [Fintype A] [DecidableEq A] in
theorem view_ext {x y : File A} (e : ∀ p, read x p = read y p) : x = y := by
  funext k
  rcases k with ⟨i,b⟩
  cases b with
  | false => exact congrArg Cursor.left (e i)
  | true => exact congrArg Cursor.right (e i)

def shift (p : Name A) (fromRight : Bool) : Block A :=
  atom (.peek (p,fromRight) (.pop (p,fromRight)
    (.push (p,!fromRight) (fun c => c.getD .stop) (.jump ()))))

def orient (b : Bool) (src dst : List Cell) : Cursor :=
  if b then ⟨dst,src⟩ else ⟨src,dst⟩


theorem atom_of {instr : PulseAt A Unit} (e : (instr.eval none x).2 = y) :
    (atom instr).Exec x y 1 := e ▸ Block.atom_exec instr x

theorem shift_exec (b : Bool) (u v : List Cell) (tag : Cell)
    (eq : read x p = orient b (tag::u) v) :
    (shift p b).Exec x (set x p (orient b u (tag::v))) 1 := by
  apply atom_of
  funext ⟨i,j⟩
  have left := congrArg Cursor.left eq
  have right := congrArg Cursor.right eq
  by_cases hi : i = p
  · subst i
    cases b <;> cases j <;> simp [orient,read] at left right <;>
      simp [PETaggedPortsTM.Pulse.eval,set,orient,half,left,right]
  · simp [PETaggedPortsTM.Pulse.eval,set,hi]

def sweep (p : Name A) (b : Bool) (test : Option Cell → Bool) :=
  loop (p,b) test (shift p b)

omit [Fintype A] [DecidableEq A] in
theorem head_at (b : Bool) {u v : List Cell} (eq : read x p = orient b u v) :
    (x (p,b)).head? = u.head? := by
  cases b
  · exact congrArg List.head? (congrArg Cursor.left eq)
  · exact congrArg List.head? (congrArg Cursor.right eq)

theorem sweep_exec (b : Bool) (test : Option Cell → Bool) (us rest old : List Cell)
    (eq : read x p = orient b (us++rest) old)
    (positive : ∀ i ∈ us, test (some i) = true) (endTest : test rest.head? = false) :
    (sweep p b test).Exec x (set x p (orient b rest (us.reverse++old))) (2*us.length+1) := by
  induction us generalizing x old with
  | nil =>
    simp only [List.nil_append,List.reverse_nil] at eq ⊢
    rw [current eq]
    exact Block.exit_loop _ (by rw [head_at b eq,endTest])
  | cons u us ih =>
    rw [List.cons_append] at eq
    have move := shift_exec (A := A) b (us++rest) old u eq
    have next := ih (x := set x p (orient b (us++rest) (u::old))) (u::old)
      (at_set ..) (fun _ hi => positive _ (List.mem_cons_of_mem _ hi))
    have go : test (x (p,b)).head? = true := by
      rw [head_at b eq]; exact positive u List.mem_cons_self
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons]
    rw [reset] at next
    exact (move.iterate next go).weaken (by omega)

def untilOrigin (i : Option Cell) : Bool := decide (i ≠ some .origin)
def back (p : Name A) := (sweep p false untilOrigin).thenDo (shift p false)

theorem back_exec (us past rest : List Cell)
    (eq : read x p = ⟨us.reverse ++ .origin::past,rest⟩) (safe : Cell.origin ∉ us) :
    (back p).Exec x (set x p ⟨past,.origin::(us++rest)⟩) (2*us.length+2) := by
  have e := sweep_exec (A := A) false untilOrigin us.reverse (.origin::past) rest eq
    (by intro c hc; have ne : c ≠ .origin := by rintro rfl; exact safe (List.mem_reverse.mp hc)
        simp [untilOrigin,ne]) rfl
  rw [List.reverse_reverse,List.length_reverse] at e
  have last := shift_exec (x := set x p (orient false (.origin::past) (us++rest))) (p := p)
    false past (us++rest) .origin (at_set ..)
  rw [reset] at last
  exact e.thenDo last

def home (p : Name A) := sweep p false Option.isSome

theorem home_exec (us rest : List Cell) (eq : read x p = ⟨us.reverse,rest⟩) :
    (home p).Exec x (set x p ⟨[],us++rest⟩) (2*us.length+1) := by
  have e := sweep_exec (A := A) false Option.isSome us.reverse [] rest
    (p := p) (x := x) (by rw [List.append_nil]; exact eq) (by intros; rfl) rfl
  rw [List.reverse_reverse,List.length_reverse] at e
  exact e

end Move
end CoconutDecember.PEJ3Installed

namespace CoconutDecember.PEJ3Installed

open Turing PETagFrames PEJ3PhysicalHorner PEJ3FixedTape
open PEJ3FixedStack.Multiply (Slot Control program)
open PEJ3ScoreTape (Cell Cursor encodeWord encodeRows)
open PEJ3ScoreBitInput (SignedWord)
open PEJ3WeightBitCost (hornerProduct hornerStep normalizedStep)
open PEJ3FixedStack.Physical (Represents)
open RewindTM (Runs)

set_option autoImplicit false
set_option maxHeartbeats 1400000

variable {A L : Type} [Fintype A] [DecidableEq A] [Fintype L]
open scoped Multiply Update Horner Scan
open Block (Exec atom loop branch)

namespace Move

variable {x y : File A} {p q : Name A} {c d : Cursor}

open CoefficientStageTM.Machine (Phase clock)

def stage (p q : Name A) (ne : p ≠ q) : Block A where
  Label := Phase
  entry := .openScratch
  code := fun pc ret => fun
    | .halt => .goto fun _ => ret
    | .reject => .halt
    | phase => (CoefficientStageTM.pulse phase).compile (wires (blank ret) p q ne)
        (tag (blank ret)) pc

def copier {t : Table A L} {pc : Phase ↪ L} {ret : L} {ne : p ≠ q}
    (put : (stage p q ne).Installed t pc ret) : CoefficientStageTM.Host (machine t) Unit where
  wire := wires t p q ne
  register := tag t
  labels := pc
  installed := by
    intro i active
    change t.code (pc i) = _
    refine (put i).trans ?_
    cases i with
    | halt => exact (active.1 rfl).elim
    | reject => exact (active.2 rfl).elim
    | _ => rfl

theorem copier_view {t : Table A L} {pc : Phase ↪ L} {ret : L} {ne : p ≠ q}
    (put : (stage p q ne).Installed t pc ret) (x : File A) (i : Phase) (u v : Cursor) :
    CoefficientStageTM.encode (copier put) (stackFile t x) () ⟨i,u,v⟩ =
      point t (pc i) (set (set x p u) q v) := by
  suffices e : (copier put).wire.stacks (stackFile t x)
      (CoefficientStageTM.frames ⟨i,u,v⟩) = stackFile t (set (set x p u) q v) by
    exact congrArg (fun raw => (⟨some (pc i),(none,none),raw⟩ : (machine t).Cfg)) e
  funext k
  by_cases inside : ∃ j, (copier put).wire.port j = k
  · obtain ⟨j,rfl⟩ := inside
    rw [Wiring.stacks_port]
    change (CoefficientStageTM.frames ⟨i,u,v⟩ j).map id = stackData _ (.inr (pair p q j))
    rw [List.map_id]
    cases j <;> simp [CoefficientStageTM.frames,pair,stackData,set,half,ne]
  rw [Wiring.stacks_other _ _ _ _ (fun j e => inside ⟨j,e⟩)]
  rcases k with k | ⟨k,b⟩
  · rfl
  have hp : k ≠ p := by
    rintro rfl
    cases b
    · exact inside ⟨.sourceLeft,rfl⟩
    · exact inside ⟨.sourceRight,rfl⟩
  have hq : k ≠ q := by
    rintro rfl
    cases b
    · exact inside ⟨.scratchLeft,rfl⟩
    · exact inside ⟨.scratchRight,rfl⟩
  change x (k,b) = set _ _ _ (k,b)
  simp [set,hp,hq]

theorem stage_exec (ne : p ≠ q) (w : SignedWord) (a b c d : List Cell)
    (src : read x p = ⟨a,encodeWord w ++ b⟩) (dst : read x q = ⟨c,.origin::d⟩) :
    (stage p q ne).Exec x
      (set (set x p ⟨(encodeWord w).reverse++a,b⟩) q (Drive.atOrigin w c (d.drop (w.2.length+2))))
      (clock w.2.length+1) := by
  intro L _ t pc ret put
  obtain ⟨r,j,read',width,run⟩ := CoefficientStageTM.nextCoefficient_framed (copier put)
    (stackFile t x) () w.1 w.2 a b c d
  rw [Drive.nextCoefficient_framed] at read'
  have eq := (Option.some.inj read').symm
  subst r
  rw [copier_view put x .openScratch,copier_view put x .halt,current src,current dst] at run
  have next (y : File A) : (machine t).step (point t (pc Phase.halt) y) = some (point t ret y) := by
    change some (TM2.stepAux (t.code (pc Phase.halt)) _ _) = _
    rw [put Phase.halt]
    rfl
  exact ⟨j+1,Nat.succ_le_succ width,seq (m := j) (n := 1) run (single (next _))⟩

def duplicate (p q : Name A) (ne : p ≠ q) : Block A :=
  ((shift p true).thenDo (stage p q ne)).thenDo (back p)

theorem duplicate_exec (ne : p ≠ q) (w : SignedWord) (a b c d : List Cell)
    (src : read x p = Drive.atOrigin w a b) (dst : read x q = ⟨c,.origin::d⟩) :
    (duplicate p q ne).Exec x
      (set x q (Drive.atOrigin w c (d.drop (w.2.length+2)))) (4*w.2.length+15) := by
  let tmp : Cursor := ⟨.origin::a,encodeWord w++b⟩
  have step := shift_exec (x := x) (p := p) true (encodeWord w++b) a .origin src
  have copy' := stage_exec (x := set x p tmp) ne w (.origin::a) b c d
    (at_set ..) (by rw [away _ _ ne.symm,dst])
  let fin := Drive.atOrigin w c (d.drop (w.2.length+2))
  let last : Cursor := ⟨(encodeWord w).reverse++ .origin::a,b⟩
  let endCopy := set (set (set x p tmp) p last) q fin
  have rewind := back_exec (p := p) (x := endCopy) (encodeWord w) a b
    (by unfold endCopy; rw [away _ _ ne]; exact at_set ..)
    (PEJ3ScoreTape.origin_not_mem_encodeWord w)
  have done := (step.thenDo copy').thenDo rewind
  have endEq : set endCopy p ⟨a,.origin::(encodeWord w++b)⟩ = set x q fin := by
    unfold endCopy
    rw [swap _ _ _ ne.symm,reset,reset]
    exact congrArg (fun z => set z q fin) (current src)
  rw [endEq,PEJ3ScoreTape.encodeWord_length] at done
  exact done.weaken (by unfold clock; omega)

/-- Fixed zero and fixed one each require a bounded instruction tree.
The varying operand stream is always read by `stage`. -/
def small (p : Name A) (one : Bool) : Block A :=
  let r : Address A := (p,true)
  let close : PulseAt A Unit :=
    .push r (fun _ => .sign false) (.push r (fun _ => .origin) (.jump ()))
  let body : PulseAt A Unit :=
    if one then .pop r (.push r (fun _ => .stop) (.push r (fun _ => .bit true) close))
    else .push r (fun _ => .stop) close
  atom (.pop r (.pop r (.pop r body)))

def smallWord (one : Bool) : SignedWord := (false, if one then [true] else [])

theorem small_exec (one : Bool) (a b : List Cell) (eq : read x p = ⟨a,.origin::b⟩) :
    (small p one).Exec x
      (set x p (Drive.atOrigin (smallWord one) a (b.drop ((smallWord one).2.length+2)))) 1 := by
  have left : x (p,false) = a := congrArg Cursor.left eq
  have right : x (p,true) = .origin::b := congrArg Cursor.right eq
  apply atom_of
  funext ⟨i,j⟩
  by_cases hi : i = p
  · subst i
    cases j <;> cases one <;>
      simp [PETaggedPortsTM.Pulse.eval,set,smallWord,Drive.atOrigin,encodeWord,half,left,right,
        ← List.drop_one,List.drop_drop]
  · cases one <;> simp [PETaggedPortsTM.Pulse.eval,set,hi]

#print axioms shift_exec
#print axioms back_exec
#print axioms stage_exec
#print axioms duplicate_exec

end Move
end CoconutDecember.PEJ3Installed

namespace CoconutDecember.PEJ3Installed

open Turing PETagFrames PEJ3PhysicalHorner PEJ3FixedTape
open PEJ3FixedStack.Multiply (Slot Control program)
open PEJ3ScoreTape (Cell Cursor encodeWord encodeRows)
open PEJ3ScoreBitInput (SignedWord)
open PEJ3WeightBitCost (hornerProduct hornerStep normalizedStep)
open PEJ3FixedStack.Physical (Represents)
open RewindTM (Runs)

set_option autoImplicit false
set_option maxHeartbeats 1400000

variable {A L : Type} [Fintype A] [DecidableEq A] [Fintype L]
open scoped Multiply Update Horner Scan
open Block (Exec)
open Move (read set)
open Weight (Ready Parked)
open PEJ3ScoreBitInput (decodeSigned)
open PEJ3WeightBitCost (normalizedStep_value)
open PEJ3ScoreTape (encodeWord_length encodeRows_cons)

namespace Move

omit [Fintype A] [DecidableEq A] in
theorem read_core (a : A → Cursor) (s : Drive.State) (p : Tape) :
    read (file a s) (.inl p) = onTape s p := rfl

omit [Fintype A] [DecidableEq A] in
theorem read_aux (a : A → Cursor) (s : Drive.State) (p : A) :
    read (file a s) (.inr p) = a p := rfl

def coreChange (s : Drive.State) (p : Tape) (c : Cursor) : Drive.State :=
  match p with
  | .acc => {s with acc := c}
  | .score => {s with score := c}
  | .coefficient => {s with coefficientScratch := c}
  | .product => {s with productScratch := c}
  | .source => {s with source := c}

omit [Fintype A] in
theorem set_core (a : A → Cursor) (s : Drive.State) (p : Tape) (c : Cursor) :
    set (file a s) (.inl p) c = file a (coreChange s p c) := by
  funext ⟨i,b⟩
  cases i with
  | inl i => cases p <;> cases i <;> rfl
  | inr i => rfl

omit [Fintype A] in
theorem set_aux (a : A → Cursor) (s : Drive.State) (p : A) (c : Cursor) :
    set (file a s) (.inr p) c = file (Function.update a p c) s := by
  funext ⟨i,b⟩
  cases i with
  | inl i => rfl
  | inr i =>
    by_cases eq : i = p
    · subst i; simp [set,file]
    · simp [set,file,eq]

end Move

namespace Dot

/-- Both sums walk the weight tape. A mass term stages the constant
one and leaves the value tape parked. A value term reads the next
signed word from the value tape. -/
structure Ports (A : Type) where
  weight : A
  val : A
  ne : weight ≠ val

namespace Ports
variable (r : Ports A)

def pair (a : A → Cursor) (w v : Cursor) (i : A) : Cursor :=
  if i = r.weight then w else if i = r.val then v else a i

omit [Fintype A] in
theorem selfPair (a : A → Cursor) : r.pair a (a r.weight) (a r.val) = a := by
  funext i
  unfold pair
  split
  · exact congrArg a (show i = r.weight by assumption).symm
  split
  · exact congrArg a (show i = r.val by assumption).symm
  · rfl

omit [Fintype A] in
theorem set_weight (a : A → Cursor) (s : Drive.State) (w v u : Cursor) :
    set (file (r.pair a w v) s) (.inr r.weight) u = file (r.pair a u v) s := by
  rw [Move.set_aux]
  congr 1
  funext i
  by_cases e : i = r.weight <;> simp [pair,e]

omit [Fintype A] in
theorem set_val (a : A → Cursor) (s : Drive.State) (w v u : Cursor) :
    set (file (r.pair a w v) s) (.inr r.val) u = file (r.pair a w u) s := by
  rw [Move.set_aux]
  congr 1
  funext i
  by_cases e : i = r.val
  · subst i; simp [pair,r.ne.symm]
  · simp [pair,e]

def left (r : Ports A) : Block A :=
  Move.stage (.inr r.weight) (.inl .acc) (by simp)
def right (r : Ports A) (mass : Bool) : Block A :=
  if mass then Move.small (.inl .score) true
  else Move.stage (.inr r.val) (.inl .score) (by simp)

def body (r : Ports A) (mass : Bool) : Block A :=
  (((Move.duplicate (.inl .acc) (.inl .coefficient) (by simp)).thenDo r.left).thenDo
    (r.right mass)).thenDo Block.arithmetic

def hasWord : Option Cell → Bool
  | some (.sign _) => true
  | _ => false

def fold (r : Ports A) (mass : Bool) : Block A :=
  Block.loop (.inr r.weight,true) hasWord (r.body mass)

def termBits (mass : Bool) (v : SignedWord) : List Cell := if mass then [] else encodeWord v
def valueOf (mass : Bool) (v : SignedWord) : SignedWord :=
  if mass then Move.smallWord true else v

def after (x : SignedWord) (r : List Cell) : List Cell := r.drop (x.2.length+2)
def before (w : SignedWord) (past rest : List Cell) : Cursor := ⟨past,encodeWord w++rest⟩
def moved (w : SignedWord) (past rest : List Cell) : Cursor := ⟨(encodeWord w).reverse++past,rest⟩

theorem stage_weight (a : A → Cursor) (s : Drive.State) (w : SignedWord)
    (wp wt ap atail : List Cell) (v : Cursor) (target : s.acc = ⟨ap,.origin::atail⟩) :
    r.left.Exec (file (r.pair a (before w wp wt) v) s)
      (file (r.pair a (moved w wp wt) v) {s with acc := Drive.atOrigin w ap (after w atail)})
      (2*w.2.length+8) := by
  have e := Move.stage_exec (x := file (r.pair a (before w wp wt) v) s)
    (p := .inr r.weight) (q := .inl .acc) (by simp) w wp wt ap atail
    (by rw [Move.read_aux]; simp [pair,before]) target
  rw [r.set_weight,Move.set_core] at e
  exact e.weaken (by unfold CoefficientStageTM.Machine.clock; omega)

theorem stage_value (a : A → Cursor) (s : Drive.State) (v : SignedWord)
    (vp vt yp yt : List Cell) (w : Cursor) (target : s.score = ⟨yp,.origin::yt⟩) (mass : Bool) :
    let iv : Cursor := ⟨vp,termBits mass v++vt⟩
    let ov : Cursor := ⟨(termBits mass v).reverse++vp,vt⟩
    let y := valueOf mass v
    (r.right mass).Exec (file (r.pair a w iv) s)
      (file (r.pair a w ov) {s with score := Drive.atOrigin y yp (after y yt)})
      (2*y.2.length+8) := by
  cases mass with
  | true =>
    have e := Move.small_exec (p := .inl .score) (x := file (r.pair a w ⟨vp,vt⟩) s)
      true yp yt target
    rw [Move.set_core] at e
    exact e.weaken (by omega)
  | false =>
    have e := Move.stage_exec (x := file (r.pair a w (before v vp vt)) s)
      (p := .inr r.val) (q := .inl .score) (by simp) v vp vt yp yt
      (by rw [Move.read_aux]; simp [pair,before,r.ne.symm]) target
    rw [r.set_val,Move.set_core] at e
    exact e.weaken (by change _ ≤ 2*v.2.length+8; unfold CoefficientStageTM.Machine.clock; omega)

def holds (s : Drive.State) (z : SignedWord) : Prop :=
  Ready s ∧ ∃ p t, s.acc = Drive.atOrigin z p t

def stepClock (W U : Nat) := 4*U+15+(2*W+8)+(2*W+8)+Drive.uniformStageBound W W U

open SignedHornerProductTM (productCursor)

theorem term (a : A → Cursor) (s : Drive.State) (w v z : SignedWord)
    (wp wt vp vt : List Cell) (mass : Bool) (W U : Nat)
    (hw : w.2.length ≤ W) (hv : (valueOf mass v).2.length ≤ W)
    (hz : z.2.length ≤ U) (prev : holds s z) :
    let iv : Cursor := ⟨vp,termBits mass v++vt⟩
    let ov : Cursor := ⟨(termBits mass v).reverse++vp,vt⟩
    ∃ last, holds last (normalizedStep w (valueOf mass v) z) ∧ last.source = s.source ∧
      (r.body mass).Exec (file (r.pair a (before w wp wt) iv) s)
        (file (r.pair a (moved w wp wt) ov) last) (stepClock W U) := by
  dsimp only
  let iv : Cursor := ⟨vp,termBits mass v++vt⟩
  let ov : Cursor := ⟨(termBits mass v).reverse++vp,vt⟩
  let y := valueOf mass v
  obtain ⟨⟨_,⟨yp,yt,sy⟩,⟨pp,pt,sp⟩,⟨cp,ct,sc⟩,clean⟩,ap,ar,sa⟩ := prev
  let ot := encodeWord z ++ ar
  let copy := {s with coefficientScratch := Drive.atOrigin z cp (after z ct)}
  let left := {copy with acc := Drive.atOrigin w ap (after w ot)}
  let right := {left with score := Drive.atOrigin y yp (after y yt)}
  let last := Update.updated {right with productScratch := productCursor pp pt w y}
    w y z ap (encodeWord w ++ after w ot)
  have save := Move.duplicate_exec (x := file (r.pair a (before w wp wt) iv) s)
    (p := .inl .acc) (q := .inl .coefficient) (by simp) z ap ar cp ct sa sc
  rw [Move.set_core] at save
  have lw := r.stage_weight a copy w wp wt ap ot iv sa
  have lv := r.stage_value a left v vp vt yp yt (moved w wp wt) sy mass
  have compute := Block.mac (r.pair a (moved w wp wt) ov) right w y z ap (after w ot)
    yp (after y yt) pp pt cp (after z ct) rfl rfl sp rfl
  have joined := ((save.thenDo lw).thenDo lv).thenDo compute
  refine ⟨last,⟨⟨⟨ap,_,rfl⟩,⟨yp,_,rfl⟩,⟨pp,_,rfl⟩,⟨cp,_,rfl⟩,clean⟩,ap,_,rfl⟩,rfl,
    joined.weaken ?_⟩
  have cap := Block.clock_mono hw hv hz
  unfold stepClock
  unfold y
  omega

#print axioms term

def valFrames (mass : Bool) (vs : List SignedWord) : List Cell :=
  if mass then [] else encodeRows vs

def dot (mass : Bool) (ws vs : List SignedWord) : Int :=
  (ws.zipWith (fun w v => decodeSigned w * decodeSigned (valueOf mass v)) vs).sum

theorem valFrames_cons (mass : Bool) (v : SignedWord) (vs : List SignedWord) :
    valFrames mass (v::vs) = termBits mass v ++ valFrames mass vs := by
  cases mass <;> simp [valFrames,termBits,encodeRows_cons]

/-- The remaining width allowance drops by one per term. Each fresh
product is formed from factors of width at most W. The growing sum is
never used as a multiplicand. -/
theorem fold_run (a : A → Cursor) (mass : Bool) (W U : Nat)
    (ws vs : List SignedWord) (s : Drive.State) (z : SignedWord) (wp wt vp vt : List Cell)
    (len : ws.length = vs.length)
    (hw : ∀ x ∈ ws, x.2.length ≤ W)
    (hv : ∀ x ∈ vs, (valueOf mass x).2.length ≤ W)
    (room : max (3*W) z.2.length + ws.length ≤ U) (held : holds s z) :
    let input := r.pair a (Scan.rowsFront (encodeRows ws) wp wt) ⟨vp,valFrames mass vs ++ vt⟩
    let output := r.pair a (Scan.rowsEnd (encodeRows ws) wp wt) ⟨(valFrames mass vs).reverse++vp,vt⟩
    ∃ last total, holds last total ∧ total.2.length ≤ U ∧
      decodeSigned total = dot mass ws vs + decodeSigned z ∧ last.source = s.source ∧
      (r.fold mass).Exec (file input s) (file output last) (ws.length*(1+stepClock W U)+1) := by
  induction ws generalizing vs s z wp vp with
  | nil =>
    have empty : vs = [] := List.length_eq_zero_iff.mp len.symm
    subst vs
    have e : valFrames mass [] = [] := by cases mass <;> rfl
    simp only [List.length_nil,Nat.zero_mul,e,List.reverse_nil,List.nil_append,
      dot,List.zipWith_nil_left,List.sum_nil,zero_add]
    refine ⟨s,z,held,by omega,rfl,rfl,?_⟩
    apply Block.exit_loop
    simp [file,pair,half,Scan.rowsFront,PEJ3ScoreTape.encodeRows,hasWord]
  | cons w ws ih =>
    cases vs with
    | nil => simp at len
    | cons v vs =>
      have xw := hw w List.mem_cons_self
      have yv := hv v List.mem_cons_self
      rw [List.length_cons,List.length_cons] at len
      rw [List.length_cons] at room
      let qw := encodeRows ws ++ .endRows::wt
      let qv := valFrames mass vs ++ vt
      let acc := normalizedStep w (valueOf mass v) z
      obtain ⟨mid,valid,src,one⟩ := r.term a s w v z wp qw vp qv mass W U xw yv (by omega) held
      have next : max (3*W) acc.2.length + ws.length ≤ U := by
        have bound := Drive.normalizedStep_width w (valueOf mass v) z
        unfold acc
        omega
      obtain ⟨last,total,done,width,num,src',tail⟩ :=
        ih vs mid acc ((encodeWord w).reverse++wp) ((termBits mass v).reverse++vp)
          (by omega) (fun _ hx => hw _ (List.mem_cons_of_mem _ hx))
          (fun _ hx => hv _ (List.mem_cons_of_mem _ hx)) next valid
      have cont : hasWord ((file (r.pair a (before w wp qw) ⟨vp,termBits mass v++qv⟩) s)
          (.inr r.weight,true)).head? = true := by
        simp [file,pair,half,before,encodeWord,hasWord]
      have combined := one.iterate tail cont
      refine ⟨last,total,done,width,?_,src'.trans src,?_⟩
      · rw [num]
        unfold acc dot
        rw [normalizedStep_value,List.zipWith_cons_cons,List.sum_cons]
        ring
      · simp only [Scan.rowsFront,Scan.rowsEnd,encodeRows_cons,valFrames_cons,List.reverse_append,
          List.append_assoc,List.length_cons,Nat.succ_mul]
        exact combined.weaken (by omega)

#print axioms fold_run

def sum (r : Ports A) (mass : Bool) : Block A :=
  ((Move.small (.inl .acc) false).thenDo (r.fold mass)).thenDo (Move.home (.inr r.weight))

def cap (W n : Nat) := 3*W+n
def cost (W n : Nat) := 1+(n*(1+stepClock W (cap W n))+1)+(2*(n*(W+2))+1)

theorem words_length (ws : List SignedWord) {W : Nat} (hw : ∀ w ∈ ws, w.2.length ≤ W) :
    (encodeRows ws).length ≤ ws.length*(W+2) := by
  induction ws with
  | nil => simp [PEJ3ScoreTape.encodeRows]
  | cons w ws ih =>
    have a := hw w List.mem_cons_self
    have b := ih (fun _ h => hw _ (List.mem_cons_of_mem _ h))
    rw [encodeRows_cons,List.length_append,encodeWord_length,List.length_cons,Nat.succ_mul]
    omega

theorem sum_run (a : A → Cursor) (mass : Bool) (W : Nat)
    (ws vs : List SignedWord) (s : Drive.State) (wt vp vt : List Cell)
    (len : ws.length = vs.length)
    (hw : ∀ x ∈ ws, x.2.length ≤ W)
    (hv : ∀ x ∈ vs, (valueOf mass x).2.length ≤ W)
    (ready : Ready s) :
    let w := Scan.rowsFront (encodeRows ws) [] wt
    let iv : Cursor := ⟨vp,valFrames mass vs ++ vt⟩
    let ov : Cursor := ⟨(valFrames mass vs).reverse++vp,vt⟩
    ∃ last total, holds last total ∧ total.2.length ≤ cap W ws.length ∧
      decodeSigned total = dot mass ws vs ∧ last.source = s.source ∧
      (r.sum mass).Exec (file (r.pair a w iv) s) (file (r.pair a w ov) last) (cost W ws.length) := by
  dsimp only
  obtain ⟨ap,at',park⟩ := ready.acc
  let iv : Cursor := ⟨vp,valFrames mass vs ++ vt⟩
  let ov : Cursor := ⟨(valFrames mass vs).reverse++vp,vt⟩
  let w := Scan.rowsFront (encodeRows ws) [] wt
  let start := {s with acc := Drive.atOrigin (Move.smallWord false) ap (at'.drop 2)}
  have zero := Move.small_exec (p := .inl .acc) (x := file (r.pair a w iv) s) false ap at' park
  rw [Move.set_core] at zero
  have held : holds start (Move.smallWord false) :=
    ⟨⟨⟨ap,_,rfl⟩,ready.score,ready.product,ready.coefficient,ready.banks⟩,ap,_,rfl⟩
  obtain ⟨last,total,valid,width,num,src,run⟩ :=
    r.fold_run a mass W (cap W ws.length) ws vs start (Move.smallWord false) [] wt vp vt len hw hv
      (by simp [Move.smallWord,cap]) held
  let endPoint := Scan.rowsEnd (encodeRows ws) [] wt
  have rewind := Move.home_exec (x := file (r.pair a endPoint ov) last) (p := .inr r.weight)
    (encodeRows ws) (.endRows::wt) (by rw [Move.read_aux]; simp [pair,endPoint,Scan.rowsEnd])
  rw [r.set_weight] at rewind
  rw [show decodeSigned (Move.smallWord false) = 0 from rfl,add_zero] at num
  refine ⟨last,total,valid,width,num,src,((zero.thenDo run).thenDo rewind).weaken ?_⟩
  have steps := words_length ws hw
  unfold cost
  omega

open PEJ3BitSubtract (value)
open PEJ3PhysicalWeightStream (frameWeights)

def signed (weights : List (List Bool)) : List SignedWord := weights.map fun w => (false,w)

theorem mass_eq (ws : List (List Bool)) :
    dot true (signed ws) (signed ws) = (((ws.map value).sum : Nat) : Int) := by
  induction ws with
  | nil => simp [dot,signed]
  | cons w ws ih =>
    have unit : decodeSigned (valueOf true (false,w)) = 1 := rfl
    have pos : decodeSigned (false,w) = (value w : Int) := rfl
    simp only [dot,signed,List.map_cons,List.zipWith_cons_cons,List.sum_cons,unit,pos,mul_one,
      Nat.cast_add] at ih ⊢
    rw [ih]

theorem coord_eq (ws : List (List Bool)) (vs : List SignedWord) :
    dot false (signed ws) vs =
      PEJ3BitAccumulation.numeratorOf (ws.zipWith PEJ3BirthValueTape.toFactorRow vs) :=
  WeightedDot.weighted_zip_eq ws vs

#print axioms sum_run
#print axioms mass_eq
#print axioms coord_eq

theorem signed_width (ws : List (List Bool)) {W : Nat} (hw : ∀ x ∈ ws, x.length ≤ W) :
    ∀ x ∈ signed ws, x.2.length ≤ W := by
  intro x hx
  obtain ⟨w,mem,rfl⟩ := List.mem_map.mp hx
  exact hw w mem

theorem mass_run (a : A → Cursor) (W : Nat)
    (ws : List (List Bool)) (s : Drive.State) (wt : List Cell) (v : Cursor)
    (one : 1 ≤ W) (hw : ∀ x ∈ ws, x.length ≤ W) (ready : Ready s) :
    let input := r.pair a (Scan.rowsFront (frameWeights ws) [] wt) v
    ∃ last total, holds last total ∧ total.2.length ≤ cap W ws.length ∧
      decodeSigned total = (((ws.map value).sum : Nat) : Int) ∧ last.source = s.source ∧
      (r.sum true).Exec (file input s) (file input last) (cost W ws.length) := by
  obtain ⟨last,total,held,width,num,src,run⟩ :=
    r.sum_run a true W (signed ws) (signed ws) s wt v.left v.right rfl
      (signed_width ws hw) (fun _ _ => one) ready
  rw [mass_eq] at num
  have len : (signed ws).length = ws.length := List.length_map _
  rw [len] at width run
  exact ⟨last,total,held,width,num,src,run⟩

theorem value_run (a : A → Cursor) (W : Nat) (ws : List (List Bool))
    (vs : List SignedWord) (s : Drive.State) (wt vt : List Cell)
    (len : ws.length = vs.length)
    (hw : ∀ x ∈ ws, x.length ≤ W) (hv : ∀ x ∈ vs, x.2.length ≤ W) (ready : Ready s) :
    let weights := Scan.rowsFront (frameWeights ws) [] wt
    let vi := Scan.rowsFront (encodeRows vs) [] vt
    let vo := Scan.rowsEnd (encodeRows vs) [] vt
    ∃ last total, holds last total ∧ total.2.length ≤ cap W ws.length ∧
      decodeSigned total = PEJ3BitAccumulation.numeratorOf
        (ws.zipWith PEJ3BirthValueTape.toFactorRow vs) ∧ last.source = s.source ∧
      (r.sum false).Exec (file (r.pair a weights vi) s) (file (r.pair a weights vo) last)
        (cost W ws.length) := by
  have size : (signed ws).length = ws.length := List.length_map _
  obtain ⟨last,total,held,width,num,src,run⟩ :=
    r.sum_run a false W (signed ws) vs s wt [] (.endRows::vt) (size.trans len)
      (signed_width ws hw) hv ready
  rw [coord_eq] at num
  rw [size] at width run
  exact ⟨last,total,held,width,num,src,run⟩

theorem cost_eq (W n : Nat) : cost W n =
    n*(30*W^2+133*W+21*n+122)+3 := by
  unfold cost stepClock Drive.uniformStageBound Drive.updateBound cap Product.ticksBound
  rw [max_eq_right (show W + 2*W ≤ 3*W+n by omega)]
  ring

theorem cost_bound {W n B J c : Nat} (hB : 1 ≤ B) (hJ : 1 ≤ J) (hw : W ≤ c*B^2)
    (hn : n ≤ J) : cost W n ≤ (30*c^2+133*c+146)*(J^2*B^4) := by
  rw [cost_eq]
  have h4 : 1 ≤ B^4 := one_le_pow₀ hB
  have h2 : B^2 ≤ B^4 := Nat.pow_le_pow_right hB (by decide)
  have hJ' : J ≤ J^2 := Nat.le_self_pow (by decide) _
  have small : n ≤ J^2*B^4 := (hn.trans hJ').trans
    (by simpa only [Nat.mul_one] using Nat.mul_le_mul_left (J^2) h4)
  have mul : n*W ≤ c*(J^2*B^4) := by
    exact (Nat.mul_le_mul (hn.trans hJ') (hw.trans (Nat.mul_le_mul_left _ h2))).trans_eq (by ring)
  have sq : n*W^2 ≤ c^2*(J^2*B^4) := by
    exact (Nat.mul_le_mul (hn.trans hJ') (Nat.pow_le_pow_left hw 2)).trans_eq (by ring)
  have n2 : n^2 ≤ J^2*B^4 := (Nat.pow_le_pow_left hn 2).trans
    (by simpa only [Nat.mul_one] using Nat.mul_le_mul_left (J^2) h4)
  have pos := one_le_mul_of_one_le_of_one_le (hJ.trans hJ') h4
  rw [show n*(30*W^2+133*W+21*n+122)+3 = 30*(n*W^2)+133*(n*W)+21*n^2+122*n+3 by ring]
  rw [show (30*c^2+133*c+146)*(J^2*B^4) =
    30*(c^2*(J^2*B^4))+133*(c*(J^2*B^4))+146*(J^2*B^4) by ring]
  omega

#print axioms mass_run
#print axioms value_run
#print axioms cost_eq
#print axioms cost_bound

end Ports
end Dot
end CoconutDecember.PEJ3Installed

namespace CoconutDecember.PEJ3Installed

open Turing PETagFrames PEJ3PhysicalHorner PEJ3FixedTape
open PEJ3FixedStack.Multiply (Slot Control program)
open PEJ3ScoreTape (Cell Cursor encodeWord encodeRows)
open PEJ3ScoreBitInput (SignedWord)
open PEJ3WeightBitCost (hornerProduct hornerStep normalizedStep)
open PEJ3FixedStack.Physical (Represents)
open RewindTM (Runs)

set_option autoImplicit false
set_option maxHeartbeats 1400000

variable {A L : Type} [Fintype A] [DecidableEq A] [Fintype L]
open scoped Multiply Update Horner Scan
open Block (Exec)
open Move (read set)
open Weight (Ready Parked)
open PEJ3ScoreBitInput (decodeSigned)
open PEJ3WeightBitCost (normalizedStep_value)
open PEJ3ScoreTape (encodeWord_length encodeRows_cons)

namespace Head

open PEJ3FramedHeadBitTime PEJ3FramedHeadBitTime.TapeHead
open PEJ3PhysicalWeightStream (frameWeights)
open PEJ3BitSubtract (value)
open Dot.Ports (holds cap cost)
open Scan (rowsFront rowsEnd produced)
variable {n k d b : Nat} {f : FramedInput n k d}

inductive Role where
  | mass | values | cache | common | grid | dividend | divisor | den | wide | trial
  | remainder | quotient | output
  deriving DecidableEq, Repr

scoped instance finiteRole : Fintype Role :=
  Fintype.ofList [.mass,.values,.cache,.common,.grid,.dividend,.divisor,.den,.wide,.trial,
    .remainder,.quotient,.output] (by intro i; cases i <;> decide)

abbrev Aux (A : Type) := Scan.Aux (Role ⊕ A)
abbrev Bank (A : Type) := Aux A → Cursor
abbrev reg (r : Role) : Aux A := .inr (.inl r)
abbrev loc (r : Role) : Move.Name (Aux A) := .inr (reg r)
abbrev weights : Aux A := .inl .output
def terms : Dot.Ports (Aux A) := ⟨weights,reg .values,by simp [weights,reg]⟩

def put (a : Bank A) (r : Role) (c : Cursor) : Bank A := Function.update a (reg r) c

omit [Fintype A] in
@[simp] theorem read_put (a : Bank A) (r : Role) (c : Cursor) : put a r c (reg r) = c :=
  Function.update_self _ _ _

omit [Fintype A] in
theorem read_away (a : Bank A) {i j : Role} (c : Cursor) (ne : i ≠ j) :
    put a j c (reg i) = a (reg i) := Function.update_of_ne (by simpa [reg]) _ _

omit [Fintype A] in
@[simp] theorem weight_put (a : Bank A) (r : Role) (c : Cursor) :
    put a r c weights = a weights := Function.update_of_ne (by simp [weights,reg]) _ _

def parkMass : Block (Aux A) := Move.duplicate (.inl .acc) (loc .mass) (by simp [loc])
def mass : Block (Aux A) := (terms.sum true).thenDo parkMass

def massClock (W N : Nat) := cost W N + (4*cap W N+15)

def storeMass (a : Bank A) (p t : List Cell) (z : SignedWord) : Bank A :=
  put a .mass (Drive.atOrigin z p (t.drop (z.2.length+2)))

theorem mass_exec (a : Bank A) (s : Drive.State) (ws : List (List Bool)) (W : Nat)
    (wt mp mt : List Cell) (ready : Ready s) (one : 1 ≤ W) (width : ∀ x ∈ ws, x.length ≤ W)
    (input : a weights = rowsFront (frameWeights ws) [] wt)
    (scratch : a (reg .mass) = ⟨mp,.origin::mt⟩) :
    ∃ last z, holds last z ∧ z.2.length ≤ cap W ws.length ∧
      decodeSigned z = (((ws.map value).sum : Nat) : Int) ∧ last.source = s.source ∧
      mass.Exec (file a s) (file (storeMass a mp mt z) last) (massClock W ws.length) := by
  obtain ⟨last,z,held,bound,eq,source,trace⟩ :=
    terms.mass_run a W ws s wt (a terms.val) one width ready
  have same : terms.pair a (rowsFront (frameWeights ws) [] wt) (a terms.val) = a := by
    rw [← input]; exact terms.selfPair a
  rw [same] at trace
  obtain ⟨ap,at',src⟩ := held.2
  have save := Move.duplicate_exec (x := file a last) (p := .inl .acc) (q := loc .mass)
    (by simp [loc]) z ap at' mp mt src scratch
  unfold loc at save
  rw [Move.set_aux] at save
  exact ⟨last,z,held,bound,eq,source,(trace.thenDo save).weaken (by unfold massClock; omega)⟩

def scanMass : Block (Aux A) :=
  (Block.scan.thenDo (Move.home (.inr weights))).thenDo mass

structure Edges where
  sp : List Cell
  st : List Cell
  cp : List Cell
  ct : List Cell
  bp : List Cell
  bt : List Cell
  old : List Cell

def beginScan (a : Role ⊕ A → Cursor) (u : Scan.Window f b) (e : Edges) : Bank A :=
  Scan.bank a (rowsFront u.scoreImage e.sp e.st) (u.atCut e.cp e.ct) (u.atCap e.bp e.bt)
    ⟨[],e.old⟩

def wTail (u : Scan.Window f b) (e : Edges) := e.old.drop (u.weightImage.length+1)

def scanned (a : Role ⊕ A → Cursor) (u : Scan.Window f b) (e : Edges) : Bank A :=
  Scan.bank a (rowsEnd u.scoreImage e.sp e.st) (u.atCut e.cp e.ct) (u.atCap e.bp e.bt)
    (rowsFront u.weightImage [] (wTail u e))

def scanClock (u : Scan.Window f b) :=
  u.clock+(2*(u.weightImage.length+1)+1)+massClock (u.c*u.B^2) (n+1)

theorem rewind_weights (a : Role ⊕ A → Cursor) (u : Scan.Window f b) (e : Edges)
    (s : Drive.State) :
    let start := Scan.bank a (rowsEnd u.scoreImage e.sp e.st) (u.atCut e.cp e.ct)
      (u.atCap e.bp e.bt) (produced u.weightImage [] e.old)
    (Move.home (.inr weights)).Exec (file start s) (file (scanned a u e) s)
      (2*(u.weightImage.length+1)+1) := by
  intro start
  have run := Move.home_exec (x := file start s) (p := .inr weights)
    (u.weightImage++[.endRows]) (wTail u e) (by
      rw [Move.read_aux]
      simp [start,Scan.bank,weights,produced,List.reverse_append,wTail])
  rw [Move.set_aux,List.append_assoc,List.singleton_append,List.length_append,
    List.length_singleton] at run
  have e' : Function.update start weights (rowsFront u.weightImage [] (wTail u e)) =
      scanned a u e := by
    funext i
    rcases i with i | i
    · cases i <;> rfl
    · rfl
  rw [← e']
  exact run

theorem positive_word (z : SignedWord) {m : Nat} (eq : decodeSigned z = (m : Int))
    (pos : 0 < m) : z.1 = false ∧ value z.2 = m := by
  rcases z with ⟨sign,bits⟩
  cases sign
  · exact ⟨rfl,Int.ofNat_inj.mp eq⟩
  · change -(value bits : Int) = (m : Int) at eq
    omega

/-- The mass comes from the very same weight writer. Its tape is
separate from the accumulator that will be reused by each value lane. -/
theorem scan_mass (a : Role ⊕ A → Cursor) (u : Scan.Window f b) (e : Edges)
    (s : Drive.State) (tp tt mp mt : List Cell)
    (ready : Ready s) (table : s.source = PEJ3PhysicalCoeffSeek.tableCursor u.coeffs tp tt)
    (blankMass : a (.inl .mass) = ⟨mp,.origin::mt⟩) :
    ∃ last bits, holds last (false,bits) ∧ bits.length ≤ cap (u.c*u.B^2) (n+1) ∧
      value bits = ((scoreWeightWords f b).map value).sum ∧ 0 < value bits ∧
      last.source = s.source ∧
      scanMass.Exec (file (beginScan a u e) s)
        (file (storeMass (scanned a u e) mp mt (false,bits)) last) (scanClock u) := by
  obtain ⟨mid,clean,src,scan⟩ :=
    Block.scan_generated a u s tp tt e.sp e.st e.cp e.ct e.bp e.bt [] e.old ready table
  have rewind := rewind_weights a u e mid
  have positive : 1 ≤ u.c*u.B^2 :=
    one_le_mul_of_one_le_of_one_le (by unfold Scan.Window.c CoefficientHandoff.coefficientConstant; omega)
      (one_le_pow₀ u.positive)
  obtain ⟨last,z,held,width,num,src',trace⟩ := mass_exec (scanned a u e) mid (scoreWeightWords f b)
    _ (wTail u e) mp mt clean positive u.word_width rfl blankMass
  obtain ⟨sign,mag⟩ := positive_word z num (scoreWeightWords_mass_pos f b)
  rw [scoreWeightWords_length] at width trace
  have ez : (false,z.2) = z := by rw [← sign]
  refine ⟨last,z.2,?_,width,mag,mag.symm ▸ scoreWeightWords_mass_pos f b,src'.trans src,?_⟩
  · rw [ez]; exact held
  · rw [ez]
    exact (scan.thenDo rewind).thenDo trace

#print axioms scan_mass

def sumValue : Block (Aux A) := terms.sum false

theorem sum_value (a : Bank A) (s : Drive.State) (ws : List (List Bool))
    (vs : List SignedWord) (W : Nat) (wt vt : List Cell) (ready : Ready s)
    (len : ws.length = vs.length)
    (hw : ∀ w ∈ ws, w.length ≤ W) (hv : ∀ v ∈ vs, v.2.length ≤ W)
    (weightsAt : a weights = rowsFront (frameWeights ws) [] wt)
    (valuesAt : a (reg .values) = rowsFront (encodeRows vs) [] vt) :
    ∃ last z, holds last z ∧ z.2.length ≤ cap W ws.length ∧
      decodeSigned z = PEJ3BitAccumulation.numeratorOf
        (ws.zipWith PEJ3BirthValueTape.toFactorRow vs) ∧ last.source = s.source ∧
      sumValue.Exec (file a s)
        (file (put a .values (rowsEnd (encodeRows vs) [] vt)) last) (cost W ws.length) := by
  obtain ⟨last,z,held,width,num,src,trace⟩ :=
    terms.value_run a W ws vs s wt vt len hw hv ready
  have first : terms.pair a (rowsFront (frameWeights ws) [] wt)
      (rowsFront (encodeRows vs) [] vt) = a := by
    rw [← weightsAt,← valuesAt]
    exact terms.selfPair a
  have final (y : Cursor) : terms.pair a (rowsFront (frameWeights ws) [] wt) y = put a .values y := by
    rw [← weightsAt]
    funext i
    rcases i with i | i | i
    · cases i <;> rfl
    · cases i <;> rfl
    · rfl
  rw [first,final] at trace
  exact ⟨last,z,held,width,num,src,trace⟩

def joint : Block (Aux A) := scanMass.thenDo sumValue

/-- All cells outside the work areas survive, including the cache,
the original table, and the independently parked positive mass. -/
theorem through_value (a : Role ⊕ A → Cursor) (u : Scan.Window f b) (e : Edges)
    (s : Drive.State) (tp tt mp mt vt : List Cell) (vs : List SignedWord) (W : Nat)
    (ready : Ready s) (table : s.source = PEJ3PhysicalCoeffSeek.tableCursor u.coeffs tp tt)
    (blankMass : a (.inl .mass) = ⟨mp,.origin::mt⟩)
    (valuesAt : a (.inl .values) = rowsFront (encodeRows vs) [] vt)
    (len : vs.length = n+1) (above : u.c*u.B^2 ≤ W) (hv : ∀ v ∈ vs, v.2.length ≤ W) :
    ∃ last z den, holds last z ∧ z.2.length ≤ cap W (n+1) ∧ den.length ≤ cap (u.c*u.B^2) (n+1) ∧
      decodeSigned z = PEJ3BitAccumulation.numeratorOf
        ((scoreWeightWords f b).zipWith PEJ3BirthValueTape.toFactorRow vs) ∧
      value den = ((scoreWeightWords f b).map value).sum ∧ 0 < value den ∧
      last.source = s.source ∧
      joint.Exec (file (beginScan a u e) s)
        (file (put (storeMass (scanned a u e) mp mt (false,den)) .values
          (rowsEnd (encodeRows vs) [] vt)) last) (scanClock u+cost W (n+1)) := by
  obtain ⟨mid,bits,held,width,eq,pos,src,tr⟩ := scan_mass a u e s tp tt mp mt ready table blankMass
  let mem := storeMass (scanned a u e) mp mt (false,bits)
  obtain ⟨last,z,acc,bound,num,src',trace⟩ :=
    sum_value mem mid (scoreWeightWords f b) vs W (wTail u e) vt held.1
      ((scoreWeightWords_length f b).trans len.symm) (fun _ hx => (u.word_width _ hx).trans above) hv
      rfl valuesAt
  rw [scoreWeightWords_length] at trace bound
  exact ⟨last,z,bits,acc,bound,width,num,eq,pos,src'.trans src,tr.thenDo trace⟩

#print axioms through_value

namespace Check
open PEJ3PhysicalCoeffSeek (tableCursor coefficientWords)
open PEJ3WeightEncode (encode)
open PEJ3ScoreTape (readWord)
open PEJ3PhysicalCutoffBuild (cutoffBits)

def get {t : Table A L} (cfg : (machine t).Cfg) (p : Tape ⊕ A) : Cursor :=
  ⟨cfg.stk (.inr (p,false)),cfg.stk (.inr (p,true))⟩

def parkedWord (c : Cursor) : Option SignedWord := do
  let .origin::rest := c.right | none
  return (← readWord ⟨[],rest⟩).1

def old : List Cell := [.bit true,.stop,.endRows,.bit false,.sign true]
def past : List Cell := [.endRows,.bit true]
def work (D b : Nat) : Drive.State :=
  let junk : Cursor := ⟨past,.origin::old⟩
  ⟨junk,junk,junk,junk,tableCursor (coefficientWords D (6*b+2)) past old,emptyBanks⟩

def base (a : Role ⊕ Unit → Cursor) (D b : Nat) (ws : List SignedWord) : Bank Unit :=
  let cut := cutoffBits (encode D) (encode b)
  let cap := encode (PEJ3TaylorBits.commonDen D (6*b+2))
  Scan.bank a (rowsFront (encodeRows ws) past old) ⟨past,encodeWord cut++old⟩
    ⟨past,encodeWord (false,cap)++old⟩ ⟨[],List.replicate 96 .stop ++ old⟩

def cells (D b : Nat) (ws : List SignedWord) : List Cell :=
  frameWeights (ws.map fun w => PEJ3WeightWords.word b (decodeSigned w) D (6*b+2))

def jointCheck (D b : Nat) (ws vs : List SignedWord) : Option (Nat × Int × Int × Bool) := do
  let aux : Role ⊕ Unit → Cursor := fun
    | .inl .values => rowsFront (encodeRows vs) [] old
    | _ => ⟨past,.origin::old⟩
  let mem := base aux D b ws
  let t := (joint (A := Unit)).standalone
  let (n,cfg) ← observe t (fun | .inr () => true | _ => false) 150000 0
    (atPC t t.start mem (work D b))
  let z ← parkedWord (get (t := t) cfg (.inl .acc))
  let den ← parkedWord (get (t := t) cfg (loc .mass))
  let bits := cells D b ws
  let check := decide (get (t := t) cfg (.inr weights) =
      rowsFront bits [] ((mem weights).right.drop (bits.length+1))) &&
    decide (get (t := t) cfg (loc .values) = rowsEnd (encodeRows vs) [] old) &&
    decide (get (t := t) cfg (.inl .source) = (work D b).source) &&
    decide (get (t := t) cfg (loc .cache) = mem (reg .cache)) &&
    decide (get (t := t) cfg (.inr (.inr (.inr ()))) = mem (.inr (.inr ()))) &&
    PEJ3MultiplyTM.slots.all (fun i => (cfg.stk (.inl i)).isEmpty) &&
    cfg.var.1.isNone && cfg.var.2.isNone
  return (n,decodeSigned z,decodeSigned den,check)

def sampleValues : List SignedWord :=
  [(false,[]),(true,[true,true]),(false,[true,true,true]),(false,[true])]

#eval jointCheck 1 1 Scan.sample sampleValues
#eval jointCheck 2 1 (Scan.sample ++ [(true,[true,true])]) (sampleValues ++ [(true,[true])])
#eval jointCheck 1 1 [(false,[])] [(true,[false,false])]

#guard jointCheck 1 1 Scan.sample sampleValues == some (6032,-4179,95473,true)
#guard jointCheck 2 1 (Scan.sample ++ [(true,[true,true])]) (sampleValues ++ [(true,[true])]) ==
  some (12972,18120973,30701649,true)
#guard jointCheck 1 1 [(false,[])] [(true,[false,false])] == some (855,0,40320,true)

end Check
end Head
end CoconutDecember.PEJ3Installed

namespace CoconutDecember.PEJ3Installed

open Turing PETagFrames PEJ3PhysicalHorner PEJ3FixedTape
open PEJ3FixedStack.Multiply (Slot Control program)
open PEJ3ScoreTape (Cell Cursor encodeWord encodeRows)
open PEJ3ScoreBitInput (SignedWord)
open PEJ3WeightBitCost (hornerProduct hornerStep normalizedStep)
open PEJ3FixedStack.Physical (Represents)
open RewindTM (Runs)

set_option autoImplicit false
set_option maxHeartbeats 1400000

variable {A L : Type} [Fintype A] [DecidableEq A] [Fintype L]
open scoped Multiply Update Horner Scan
open Block (Exec atom loop branch)

namespace Move

variable {x y : File A} {p q : Name A} {c d : Cursor}

/-- A forward copy is one fixed instruction tree with an adjacent
move on each tape. The old destination head is consumed, if present. -/
def send (p q : Name A) (f : Cell → Cell) : Block A :=
  atom (.peek (p,true) (.pop (p,true)
    (.push (p,false) (fun i => i.getD .stop) (.pop (q,true)
      (.push (q,false) (fun i => f (i.getD .stop)) (.jump ()))))))

def emit (p : Name A) (c : Cell) : Block A :=
  atom (.pop (p,true) (.push (p,false) (fun _ => c) (.jump ())))

def write (cells : List Cell) (a b : List Cell) : Cursor :=
  ⟨cells.reverse++a,b.drop cells.length⟩

theorem emit_exec (tag : Cell) (a b : List Cell) (h : read x p = ⟨a,b⟩) :
    (emit p tag).Exec x (set x p ⟨tag::a,b.tail⟩) 1 := by
  have l : x (p,false) = a := congrArg Cursor.left h
  have r : x (p,true) = b := congrArg Cursor.right h
  apply atom_of
  funext ⟨i,j⟩
  by_cases e : i = p
  · subst i; cases j <;> simp [PETaggedPortsTM.Pulse.eval,set,half,l,r]
  · simp [PETaggedPortsTM.Pulse.eval,set,e]

theorem send_exec (ne : p ≠ q) (f : Cell → Cell) (tag : Cell)
    (a b c d : List Cell) (src : read x p = ⟨a,tag::b⟩) (dst : read x q = ⟨c,d⟩) :
    (send p q f).Exec x (set (set x p ⟨tag::a,b⟩) q ⟨f tag::c,d.tail⟩) 1 := by
  have pl : x (p,false) = a := congrArg Cursor.left src
  have pr : x (p,true) = tag::b := congrArg Cursor.right src
  have ql : x (q,false) = c := congrArg Cursor.left dst
  have qr : x (q,true) = d := congrArg Cursor.right dst
  apply atom_of
  funext ⟨i,j⟩
  by_cases e : i = p
  · subst i; cases j <;> simp [PETaggedPortsTM.Pulse.eval,set,half,ne,pl,pr]
  by_cases h : i = q
  · subst i; cases j <;> simp [PETaggedPortsTM.Pulse.eval,set,half,ne.symm,ql,qr,pr]
  · simp [PETaggedPortsTM.Pulse.eval,set,e,h]

def copy (p q : Name A) (f : Cell → Cell) (test : Option Cell → Bool) : Block A :=
  loop (p,true) test (send p q f)

theorem copy_exec (ne : p ≠ q) (f : Cell → Cell) (test : Option Cell → Bool)
    (xs a b c d : List Cell) (src : read x p = ⟨a,xs++b⟩) (dst : read x q = ⟨c,d⟩)
    (yes : ∀ i ∈ xs, test (some i) = true) (no : test b.head? = false) :
    (copy p q f test).Exec x
      (set (set x p ⟨xs.reverse++a,b⟩) q (write (xs.map f) c d)) (2*xs.length+1) := by
  induction xs generalizing x a c d with
  | nil =>
    simp only [List.nil_append,List.reverse_nil,List.map_nil,write,List.length_nil,List.drop_zero] at src ⊢
    rw [current src,current dst]
    exact Block.exit_loop _ (by rw [head_at true src]; exact no)
  | cons tag xs ih =>
    rw [List.cons_append] at src
    have first := send_exec ne f tag a (xs++b) c d src dst
    let y := set (set x p ⟨tag::a,xs++b⟩) q ⟨f tag::c,d.tail⟩
    have tail := ih (x := y) (tag::a) (f tag::c) d.tail
      (by unfold y; rw [away _ _ ne,at_set]) (at_set ..)
      (fun _ hi => yes _ (List.mem_cons_of_mem _ hi))
    have h : test (x (p,true)).head? = true := by
      rw [head_at true src]; exact yes tag List.mem_cons_self
    have run := first.iterate tail h
    unfold y at run
    rw [swap _ _ _ ne.symm,reset,reset] at run
    simp only [write,List.map_cons,List.reverse_cons,List.append_assoc,List.singleton_append,
      List.length_map,List.length_cons,← List.drop_one,List.drop_drop, Nat.add_comm 1] at run ⊢
    exact run.weaken (by omega)

def digit : Option Cell → Bool
  | some (.bit _) => true
  | _ => false

open PEJ3ScoreTape (encodeWord_length encodeRows_cons)

def skipOne (p : Name A) :=
  ((shift p true).thenDo (sweep p true digit)).thenDo (shift p true)

theorem skipOne_exec (w : SignedWord) (a b : List Cell)
    (h : read x p = ⟨a,encodeWord w++b⟩) :
    (skipOne p).Exec x (set x p ⟨(encodeWord w).reverse++a,b⟩) (2*(encodeWord w).length) := by
  let bits := w.2.map Cell.bit
  let sign := Cell.sign w.1
  have eq : read x p = ⟨a,sign :: (bits ++ .stop::b)⟩ := by simp [h,sign,bits,encodeWord]
  have open' := shift_exec (p := p) (x := x) true _ _ sign eq
  have walk := sweep_exec (p := p) (x := set x p ⟨sign::a,bits ++ .stop::b⟩)
    true digit bits (.stop::b) (sign::a) (at_set ..)
    (by intro i hi; obtain ⟨_,_,rfl⟩ := List.mem_map.mp hi; rfl) rfl
  rw [reset] at walk
  have close := shift_exec (p := p) (x := set x p ⟨bits.reverse++sign::a,.stop::b⟩)
    true b (bits.reverse++sign::a) .stop (at_set ..)
  rw [reset] at close
  have all := (open'.thenDo walk).thenDo close
  have image : (encodeWord w).reverse++a = .stop::(bits.reverse++sign::a) := by
    simp [encodeWord,bits,sign]
  rw [image,encodeWord_length]
  exact all.weaken (by unfold bits; rw [List.length_map]; omega)

def skip (p : Name A) : Nat → Block A
  | 0 => atom (.jump ())
  | n+1 => (skipOne p).thenDo (skip p n)

theorem skip_exec (ws : List SignedWord) (n : Nat) (len : ws.length = n) (a b : List Cell)
    (h : read x p = ⟨a,encodeRows ws++b⟩) :
    (skip p n).Exec x (set x p ⟨(encodeRows ws).reverse++a,b⟩) (2*(encodeRows ws).length+1) := by
  subst n
  induction ws generalizing x a with
  | nil =>
    change read x p = ⟨a,b⟩ at h
    change (atom (.jump ())).Exec x (set x p ⟨a,b⟩) 1
    rw [current h]
    exact Block.atom_exec _ x
  | cons w ws ih =>
    rw [encodeRows_cons,List.append_assoc] at h
    have first := skipOne_exec w a (encodeRows ws++b) h
    have rest := ih (x := set x p ⟨(encodeWord w).reverse++a,encodeRows ws++b⟩)
      ((encodeWord w).reverse++a) (at_set ..)
    rw [reset] at rest
    rw [List.length_cons,skip,encodeRows_cons,List.reverse_append,List.append_assoc,List.length_append]
    exact (first.thenDo rest).weaken (by omega)

def copyTail (p q : Name A) :=
  (copy p q id digit).thenDo (send p q id)

theorem copyTail_exec (ne : p ≠ q) (bs : List Bool) (a b c d : List Cell)
    (src : read x p = ⟨a,bs.map Cell.bit ++ .stop::b⟩) (dst : read x q = ⟨c,d⟩) :
    let block := bs.map Cell.bit ++ [.stop]
    (copyTail p q).Exec x (set (set x p ⟨block.reverse++a,b⟩) q (write block c d))
      (2*bs.length+2) := by
  let us := bs.map Cell.bit
  have run := copy_exec ne id digit us a (.stop::b) c d src dst
    (by intro i hi; obtain ⟨_,_,rfl⟩ := List.mem_map.mp hi; rfl) rfl
  rw [List.map_id] at run
  let y := set (set x p ⟨us.reverse++a,.stop::b⟩) q (write us c d)
  have last := send_exec (x := y) ne id .stop (us.reverse++a) b (us.reverse++c) (d.drop us.length)
    (by unfold y; rw [away _ _ ne,at_set]) (at_set ..)
  have done := run.thenDo last
  unfold y at done
  rw [swap _ _ _ ne.symm,reset,reset] at done
  dsimp only
  simp only [write,us,id_eq,List.reverse_append,List.reverse_singleton,
    List.cons_append,List.append_assoc,List.length_map,List.length_append,List.length_singleton,
    ← List.drop_one,List.drop_drop] at done ⊢
  exact done

#print axioms copy_exec
#print axioms skip_exec
#print axioms copyTail_exec
end Move
end CoconutDecember.PEJ3Installed

namespace CoconutDecember.PEJ3Installed

open Turing PETagFrames PEJ3PhysicalHorner PEJ3FixedTape
open PEJ3FixedStack.Multiply (Slot Control program)
open PEJ3ScoreTape (Cell Cursor encodeWord encodeRows)
open PEJ3ScoreBitInput (SignedWord)
open PEJ3WeightBitCost (hornerProduct hornerStep normalizedStep)
open PEJ3FixedStack.Physical (Represents)
open RewindTM (Runs)

set_option autoImplicit false
set_option maxHeartbeats 1400000

variable {A L : Type} [Fintype A] [DecidableEq A] [Fintype L]
open scoped Multiply Update Horner Scan
open Block (Exec)
open Move (read set)
open Weight (Ready Parked)
open PEJ3ScoreBitInput (decodeSigned)
open PEJ3WeightBitCost (normalizedStep_value)
open PEJ3ScoreTape (encodeWord_length encodeRows_cons)

namespace Head

open PEJ3FramedHeadBitTime PEJ3FramedHeadBitTime.TapeHead
open PEJ3PhysicalWeightStream (frameWeights)
open PEJ3BitSubtract (value)
open Dot.Ports (holds cap cost)
open Scan (rowsFront rowsEnd produced)
variable {n k d b : Nat} {f : FramedInput n k d}

namespace Projection
open PEJ3BirthValueTape (paddedWords padWord encodeBirth)
open PEJ3CacheValueProjection (CacheRow encodeRecord cacheCells laneWords)
open Move (write)

def pins (a : Bank A) (src marks dst : Cursor) : Bank A
  | .inr (.inl .cache) => src
  | .inr (.inl .common) => marks
  | .inr (.inl .values) => dst
  | i => a i

def view (a : Bank A) (s : Drive.State) (src marks dst : Cursor) :=
  file (pins a src marks dst) s

variable (a : Bank A) (s : Drive.State)

omit [Fintype A] in
theorem replaceCache (src marks dst c : Cursor) :
    set (view a s src marks dst) (loc .cache) c = view a s c marks dst := by
  unfold view loc
  rw [Move.set_aux]
  congr 1
  funext i
  rcases i with _ | i | _
  · rfl
  · cases i <;> rfl
  · rfl

omit [Fintype A] in
theorem replaceCommon (src marks dst c : Cursor) :
    set (view a s src marks dst) (loc .common) c = view a s src c dst := by
  unfold view loc
  rw [Move.set_aux]
  congr 1
  funext i
  rcases i with _ | i | _
  · rfl
  · cases i <;> rfl
  · rfl

omit [Fintype A] in
theorem replaceValues (src marks dst c : Cursor) :
    set (view a s src marks dst) (loc .values) c = view a s src marks c := by
  unfold view loc
  rw [Move.set_aux]
  congr 1
  funext i
  rcases i with _ | i | _
  · rfl
  · cases i <;> rfl
  · rfl

def ones (n : Nat) := List.replicate n (Cell.bit true)
def marker (u v : Nat) (tail : List Cell) : Cursor := ⟨ones u,ones v ++ .stop::tail⟩

/-- The common unary tape and the record move together until the
record's birth stop. The encoder writes back the same true markers. -/
def birth : Block (Aux A) :=
  (Move.copy (loc .cache) (loc .common) id Move.digit).thenDo (Move.shift (loc .cache) true)

theorem birth_run {h S : Nat} (le : h ≤ S) (p t mt : List Cell) (dst : Cursor) :
    birth.Exec
      (view a s ⟨p,encodeBirth h++t⟩ (marker 0 S mt) dst)
      (view a s ⟨(encodeBirth h).reverse++p,t⟩ (marker h (S-h) mt) dst) (2*h+2) := by
  let x := view a s ⟨p,encodeBirth h++t⟩ (marker 0 S mt) dst
  have src : read x (loc .cache) = ⟨p,ones h ++ .stop::t⟩ := by
    change (⟨p,encodeBirth h++t⟩ : Cursor) = _
    simp [encodeBirth,ones]
  have split : ones S = ones h ++ ones (S-h) := by
    unfold ones
    rw [← List.replicate_add,Nat.add_sub_of_le le]
  have move := Move.copy_exec (x := x) (p := loc .cache) (q := loc .common)
    (by simp [loc,reg]) id Move.digit (ones h) p (.stop::t) [] (ones S ++ .stop::mt) src rfl
      (by intro i hi; have e := (List.mem_replicate.mp hi).2; rw [e]; rfl) rfl
  have marked : write ((ones h).map id) [] (ones S ++ .stop::mt) = marker h (S-h) mt := by
    rw [write,List.map_id,List.append_nil,split,List.append_assoc,List.drop_left]
    simp [ones,marker]
  unfold x at move
  rw [replaceCache,replaceCommon,marked,show (ones h).length = h by simp [ones]] at move
  have stop := Move.shift_exec (x := view a s ⟨(ones h).reverse++p,.stop::t⟩ (marker h (S-h) mt) dst)
    (p := loc .cache) true t ((ones h).reverse++p) .stop rfl
  rw [replaceCache] at stop
  have done := move.thenDo stop
  have shape : (encodeBirth h).reverse++p = .stop::((ones h).reverse++p) := by simp [encodeBirth,ones]
  rw [shape]
  exact done

def padding : Block (Aux A) :=
  (Move.copy (loc .common) (loc .values) (fun _ => .bit false) Move.digit).thenDo
    (Move.home (loc .common))

theorem padding_run (h gap : Nat) (src : Cursor) (mt p t : List Cell) :
    padding.Exec (view a s src (marker h gap mt) ⟨p,t⟩)
      (view a s src (marker 0 (h+gap) mt) (write (List.replicate gap (.bit false)) p t))
      (2*gap+1+(2*(h+gap)+1)) := by
  let x := view a s src (marker h gap mt) ⟨p,t⟩
  have cp := Move.copy_exec (x := x) (p := loc .common) (q := loc .values)
    (by simp [loc,reg]) (fun _ => .bit false) Move.digit (ones gap) (ones h) (.stop::mt) p t rfl rfl
    (by intro i hi; have e := (List.mem_replicate.mp hi).2; rw [e]; rfl) rfl
  let out := write (List.replicate gap (.bit false)) p t
  have left : (ones gap).reverse ++ ones h = (ones (h+gap)).reverse := by
    simp [ones,Nat.add_comm]
  have vals : (ones gap).map (fun _ => Cell.bit false) = List.replicate gap (.bit false) := by
    simp [ones]
  unfold x at cp
  rw [replaceCommon,replaceValues,left,vals,show (ones gap).length = gap by simp [ones]] at cp
  have back := Move.home_exec
    (x := view a s src ⟨(ones (h+gap)).reverse,.stop::mt⟩ out) (p := loc .common)
    (ones (h+gap)) (.stop::mt) rfl
  rw [replaceCommon,show (ones (h+gap)).length = h+gap by simp [ones]] at back
  exact cp.thenDo back

def laneCopy : Block (Aux A) :=
  ((Move.send (loc .cache) (loc .values) id).thenDo padding).thenDo
    (Move.copyTail (loc .cache) (loc .values))

theorem laneCopy_run {h S : Nat} (le : h ≤ S) (w : SignedWord)
    (cp ct mt p t : List Cell) :
    laneCopy.Exec
      (view a s ⟨cp,encodeWord w ++ ct⟩ (marker h (S-h) mt) ⟨p,t⟩)
      (view a s ⟨(encodeWord w).reverse++cp,ct⟩ (marker 0 S mt)
        (write (encodeWord (padWord (S-h) w)) p t))
      (2*w.2.length+4*S+5) := by
  let sign := Cell.sign w.1
  let bits := w.2.map Cell.bit
  let src : Cursor := ⟨sign::cp,bits++ .stop::ct⟩
  let gap := S-h
  let zeros := List.replicate gap (Cell.bit false)
  let y := view a s ⟨cp,encodeWord w ++ ct⟩ (marker h gap mt) ⟨p,t⟩
  have step := Move.send_exec (x := y) (p := loc .cache) (q := loc .values)
    (by simp [loc,reg]) id sign cp (bits++ .stop::ct) p t
    (by change (⟨cp,encodeWord w++ct⟩ : Cursor) = _; simp [encodeWord,bits,sign]) rfl
  unfold y at step
  rw [replaceCache,replaceValues] at step
  have grow := padding_run a s h gap src mt (sign::p) t.tail
  rw [show h + gap = S from Nat.add_sub_of_le le] at grow
  have rest := Move.copyTail_exec (x := view a s src (marker 0 S mt) (write zeros (sign::p) t.tail))
    (p := loc .cache) (q := loc .values) (by simp [loc,reg]) w.2 (sign::cp) ct
    (zeros.reverse++sign::p) (t.tail.drop zeros.length) rfl rfl
  dsimp only at rest
  rw [replaceCache,replaceValues] at rest
  have all := (step.thenDo grow).thenDo rest
  have image : (encodeWord w).reverse++cp =
      (bits ++ [Cell.stop]).reverse++sign::cp := by simp [encodeWord,sign,bits]
  have result : write (encodeWord (padWord gap w)) p t =
      write (bits ++ [Cell.stop]) (zeros.reverse++sign::p) (t.tail.drop zeros.length) := by
    simp [write,padWord,encodeWord,sign,bits,zeros,← List.drop_one,List.drop_drop,Nat.add_comm,Nat.add_left_comm]
  rw [image,result]
  exact all.weaken (by unfold gap; omega)

open private PEJ3CacheValueProjection.encodeRecord_split from PEJ3CacheValueProjection

def record (k : Nat) (lane : Fin d) : Block (Aux A) :=
  ((birth.thenDo (Move.skip (loc .cache) (k+lane.val))).thenDo laneCopy).thenDo
    (Move.skip (loc .cache) (d-(lane.val+1)))

theorem record_run (row : CacheRow k d) (lane : Fin d) {S : Nat} (le : row.birth ≤ S)
    (cp ct mt p t : List Cell) :
    let cells := encodeRecord row
    let word := padWord (S-row.birth) (row.values lane)
    (record k lane).Exec
      (view a s ⟨cp,cells++ct⟩ (marker 0 S mt) ⟨p,t⟩)
      (view a s ⟨cells.reverse++cp,ct⟩ (marker 0 S mt) (write (encodeWord word) p t))
      (2*cells.length+4*S+9) := by
  dsimp only
  let pre := List.ofFn row.keys ++ (List.ofFn row.values).take lane.val
  let post := (List.ofFn row.values).drop (lane.val+1)
  let u := encodeBirth row.birth
  let v := encodeRows pre
  let w := row.values lane
  let z := encodeRows post
  have split : encodeRecord row = u ++ v ++ encodeWord w ++ z :=
    PEJ3CacheValueProjection.encodeRecord_split row lane
  have plen : pre.length = k + lane.val := by
    simp [pre,List.length_take]
  have qlen : post.length = d-(lane.val+1) := by simp [post]
  have enter := birth_run a s le cp (v++(encodeWord w++(z++ct))) mt ⟨p,t⟩
  let atKeys : Cursor := ⟨u.reverse++cp,v++(encodeWord w++(z++ct))⟩
  have keys := Move.skip_exec (x := view a s atKeys (marker row.birth (S-row.birth) mt) ⟨p,t⟩)
    (p := loc .cache) pre _ plen (u.reverse++cp) (encodeWord w++(z++ct)) rfl
  rw [replaceCache] at keys
  have target := laneCopy_run a s le w (v.reverse++(u.reverse++cp)) (z++ct) mt p t
  let endValue := write (encodeWord (padWord (S-row.birth) w)) p t
  let atSuffix : Cursor := ⟨(encodeWord w).reverse++(v.reverse++(u.reverse++cp)),z++ct⟩
  have suffix := Move.skip_exec (x := view a s atSuffix (marker 0 S mt) endValue) (p := loc .cache)
    post _ qlen atSuffix.left ct rfl
  rw [replaceCache] at suffix
  have all := ((enter.thenDo keys).thenDo target).thenDo suffix
  simp only [split,List.reverse_append,List.append_assoc,List.length_append]
  apply all.weaken
  have hu : u.length = row.birth + 1 := by simp [u,encodeBirth]
  have hw := encodeWord_length w
  unfold z v
  omega

#print axioms birth_run
#print axioms laneCopy_run
#print axioms record_run

def payload (S : Nat) (lane : Fin d) (rows : List (CacheRow k d)) :=
  encodeRows (paddedWords S (laneWords lane rows))

def more (c : Option Cell) : Bool := decide (c ≠ some .endRows)

def records (k : Nat) (lane : Fin d) : Block (Aux A) :=
  Block.loop (loc .cache,true) more (record k lane)

theorem records_run (rows : List (CacheRow k d)) (lane : Fin d) {S : Nat}
    (le : ∀ row ∈ rows, row.birth ≤ S) (cp ct mt p t : List Cell) :
    (records k lane).Exec
      (view a s (rowsFront (cacheCells rows) cp ct) (marker 0 S mt) ⟨p,t⟩)
      (view a s (rowsEnd (cacheCells rows) cp ct) (marker 0 S mt)
        (write (payload S lane rows) p t))
      (2*(cacheCells rows).length + rows.length*(4*S+10)+1) := by
  induction rows generalizing cp p t with
  | nil =>
    simp only [List.length_nil,Nat.zero_mul,Nat.add_zero]
    change (records k lane).Exec (view a s ⟨cp,.endRows::ct⟩ (marker 0 S mt) ⟨p,t⟩)
      (view a s ⟨cp,.endRows::ct⟩ (marker 0 S mt) ⟨p,t⟩) 1
    exact Block.exit_loop _ rfl
  | cons row rows ih =>
    let frame := encodeRecord row
    let bits := encodeWord (padWord (S-row.birth) (row.values lane))
    let rest := cacheCells rows ++ .endRows::ct
    let x := view a s ⟨cp,frame++rest⟩ (marker 0 S mt) ⟨p,t⟩
    have detect : more (x (loc .cache,true)).head? = true := by
      change more (frame++rest).head? = true
      unfold frame encodeRecord encodeBirth
      cases row.birth <;> simp [List.replicate_succ,more]
    have first := record_run a s row lane (le row List.mem_cons_self) cp rest mt p t
    dsimp only at first
    have tail := ih (fun _ hm => le _ (List.mem_cons_of_mem _ hm)) (frame.reverse++cp)
      (bits.reverse++p) (t.drop bits.length)
    have all := first.iterate tail detect
    have ce : cacheCells (row::rows) = frame ++ cacheCells rows := rfl
    have pe : payload S lane (row::rows) = bits ++ payload S lane rows := by
      simp only [payload,paddedWords,laneWords,List.map_cons,encodeRows_cons]; rfl
    simp only [ce,pe,rowsFront,rowsEnd,write,List.length_cons,List.length_append,
      List.reverse_append,List.append_assoc]
    rw [Nat.succ_mul rows.length]
    simp only [rowsEnd,write,List.drop_drop] at all
    exact all.weaken (by unfold frame; omega)

def project (k : Nat) (lane : Fin d) : Block (Aux A) :=
  (((Move.home (loc .cache)).thenDo (records k lane)).thenDo
    (Move.emit (loc .values) .endRows)).thenDo (Move.home (loc .values))

def fee (C V N S : Nat) :=
  (2*C+1) + (2*C+N*(4*S+10)+1) + 1 + (2*(V+1)+1)

theorem project_run (rows : List (CacheRow k d)) (lane : Fin d) {S : Nat}
    (le : ∀ row ∈ rows, row.birth ≤ S) (ct mt old : List Cell) :
    let cache : Cursor := ⟨(cacheCells rows).reverse,.endRows::ct⟩
    let stream := payload S lane rows
    (project k lane).Exec (view a s cache (marker 0 S mt) ⟨[],old⟩)
      (view a s cache (marker 0 S mt) (rowsFront stream [] (old.drop (stream.length+1))))
      (fee (cacheCells rows).length stream.length rows.length S) := by
  intro cache stream
  let marks := marker 0 S mt
  have front := Move.home_exec (x := view a s cache marks ⟨[],old⟩) (p := loc .cache)
    (cacheCells rows) (.endRows::ct) rfl
  rw [replaceCache] at front
  have body := records_run a s rows lane le [] ct mt [] old
  have back : rowsEnd (cacheCells rows) [] ct = cache := by simp [rowsEnd,cache]
  have written : write stream [] old = ⟨stream.reverse,old.drop stream.length⟩ := by simp [write]
  rw [back,written] at body
  have endRow := Move.emit_exec (p := loc .values)
    (x := view a s cache marks ⟨stream.reverse,old.drop stream.length⟩)
    .endRows stream.reverse (old.drop stream.length) rfl
  rw [replaceValues,← List.drop_one,List.drop_drop] at endRow
  have restore := Move.home_exec (p := loc .values)
    (x := view a s cache marks ⟨.endRows::stream.reverse,old.drop (stream.length+1)⟩)
    (stream++[.endRows]) (old.drop (stream.length+1)) (by simp [view,Move.read_aux,pins,loc,reg])
  rw [replaceValues,List.append_assoc,List.singleton_append,List.length_append,
    List.length_singleton] at restore
  exact ((front.thenDo body).thenDo endRow).thenDo restore

#print axioms project_run

def common (f : FramedInput n k d) := f.scoreGrid.commonBirth

def words (f : FramedInput n k d) (lane : Fin d) :=
  paddedWords (common f) (laneWords lane (List.ofFn f.rows))

def factors (f : FramedInput n k d) (b : Nat) (lane : Fin d) :=
  (scoreWeightWords f b).zipWith PEJ3BirthValueTape.toFactorRow (words f lane)

theorem length (f : FramedInput n k d) (lane : Fin d) : (words f lane).length = n+1 := by
  simp [words,paddedWords,laneWords]

theorem birth_le (f : FramedInput n k d) : ∀ row ∈ List.ofFn f.rows, row.birth ≤ common f := by
  intro row h
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp h
  rw [(f.represented i).1]
  exact PEJ3ScoreInput.birth_le_common f.birth i

def tail (f : FramedInput n k d) (lane : Fin d) (old : List Cell) :=
  old.drop ((encodeRows (words f lane)).length+1)

def clock (f : FramedInput n k d) (lane : Fin d) :=
  fee f.cells.length (encodeRows (words f lane)).length (n+1) (common f)

def projected (f : FramedInput n k d) (lane : Fin d) (old : List Cell) :=
  rowsFront (encodeRows (words f lane)) [] (tail f lane old)

theorem cache_run (f : FramedInput n k d) (lane : Fin d) (mt old : List Cell)
    (cacheAt : a (reg .cache) = f.cacheEnd)
    (gridAt : a (reg .common) = marker 0 (common f) mt)
    (free : a (reg .values) = ⟨[],old⟩) :
    (project k lane).Exec (file a s) (file (put a .values (projected f lane old)) s)
      (clock f lane) := by
  have h := project_run a s (List.ofFn f.rows) lane (birth_le f) f.cacheTail mt old
  dsimp only at h
  rw [List.length_ofFn] at h
  have unchanged : pins a f.cacheEnd (marker 0 (common f) mt) ⟨[],old⟩ = a := by
    funext i
    rcases i with _ | i | _
    · rfl
    · cases i with
      | cache => exact cacheAt.symm
      | common => exact gridAt.symm
      | values => exact free.symm
      | _ => rfl
    · rfl
  have updated (c : Cursor) : pins a f.cacheEnd (marker 0 (common f) mt) c = put a .values c := by
    funext i
    rcases i with _ | i | _
    · rfl
    · cases i with
      | cache => exact cacheAt.symm
      | common => exact gridAt.symm
      | _ => rfl
    · rfl
  change (project k lane).Exec (view a s f.cacheEnd (marker 0 (common f) mt) ⟨[],old⟩)
    (view a s f.cacheEnd (marker 0 (common f) mt) (projected f lane old)) (clock f lane) at h
  unfold view at h
  rw [unchanged,updated] at h
  exact h

def laneSum (k : Nat) (lane : Fin d) : Block (Aux A) :=
  ((project k lane).thenDo sumValue).thenDo (Move.home (loc .values))

def laneCost (f : FramedInput n k d) (lane : Fin d) (W : Nat) :=
  clock f lane + cost W (n+1) + (2*(encodeRows (words f lane)).length+1)

/-- Read the actual cached records, stage each selected magnitude at
the common birth, run the signed sum, and return both stream heads.
The only modified auxiliary pair is the value workspace. -/
theorem lane_run (f : FramedInput n k d) (lane : Fin d) (b W : Nat) (mt old wt : List Cell)
    (cacheAt : a (reg .cache) = f.cacheEnd)
    (gridAt : a (reg .common) = marker 0 (common f) mt)
    (free : a (reg .values) = ⟨[],old⟩)
    (weightsAt : a weights = rowsFront (frameWeights (scoreWeightWords f b)) [] wt)
    (hw : ∀ w ∈ scoreWeightWords f b, w.length ≤ W)
    (hv : ∀ v ∈ words f lane, v.2.length ≤ W) (ready : Ready s) :
    ∃ last z, holds last z ∧ z.2.length ≤ cap W (n+1) ∧
      decodeSigned z = PEJ3BitAccumulation.numeratorOf (factors f b lane) ∧
      last.source = s.source ∧
      (laneSum k lane).Exec (file a s) (file (put a .values (projected f lane old)) last)
        (laneCost f lane W) := by
  have start := cache_run a s f lane mt old cacheAt gridAt free
  let mem := put a .values (projected f lane old)
  let v := encodeRows (words f lane)
  let vt := tail f lane old
  obtain ⟨last,z,held,width,num,source,sum⟩ :=
    sum_value mem s (scoreWeightWords f b) (words f lane) W wt vt ready
      ((scoreWeightWords_length f b).trans (length f lane).symm) hw hv
      ((weight_put ..).trans weightsAt) (read_put ..)
  rw [scoreWeightWords_length] at width sum
  have back := Move.home_exec (p := loc .values)
    (x := file (put mem .values (rowsEnd v [] vt)) last) v (.endRows::vt) (by
      rw [loc,Move.read_aux,read_put]
      simp [rowsEnd])
  unfold loc at back
  rw [Move.set_aux] at back
  have done := (start.thenDo sum).thenDo back
  have same : Function.update (put mem .values (rowsEnd v [] vt)) (reg .values)
      ⟨[],v++ .endRows::vt⟩ = mem := by
    change Function.update (Function.update mem _ _) _ (projected f lane old) = mem
    simp only [mem,put,Function.update_idem]
  rw [same] at done
  exact ⟨last,z,held,width,num,source,done⟩

#print axioms cache_run
#print axioms lane_run
end Projection
end Head
end CoconutDecember.PEJ3Installed

namespace CoconutDecember.PEJ3Installed

open Turing PETagFrames PEJ3PhysicalHorner PEJ3FixedTape
open PEJ3FixedStack.Multiply (Slot Control program)
open PEJ3ScoreTape (Cell Cursor encodeWord encodeRows)
open PEJ3ScoreBitInput (SignedWord)
open PEJ3WeightBitCost (hornerProduct hornerStep normalizedStep)
open PEJ3FixedStack.Physical (Represents)
open RewindTM (Runs)

set_option autoImplicit false
set_option maxHeartbeats 1400000

variable {A L : Type} [Fintype A] [DecidableEq A] [Fintype L]
open scoped Multiply Update Horner Scan
open Block (Exec)
open Move (read set)
open Weight (Ready Parked)
open PEJ3ScoreBitInput (decodeSigned)
open PEJ3WeightBitCost (normalizedStep_value)
open PEJ3ScoreTape (encodeWord_length encodeRows_cons)

namespace Head

open PEJ3FramedHeadBitTime PEJ3FramedHeadBitTime.TapeHead
open PEJ3PhysicalWeightStream (frameWeights)
open PEJ3BitSubtract (value)
open Dot.Ports (holds cap cost)
open Scan (rowsFront rowsEnd produced)
variable {n k d b : Nat} {f : FramedInput n k d}

open Projection (laneSum marker common projected laneCost words factors)

def fromWeights (k : Nat) (lane : Fin d) : Block (Aux A) :=
  scanMass.thenDo (laneSum k lane)

def operands (a : Role ⊕ A → Cursor) (u : Scan.Window f b) (e : Edges)
    (mp mt old : List Cell) (lane : Fin d) (den : List Bool) :=
  put (storeMass (scanned a u e) mp mt (false,den)) .values (projected f lane old)

theorem cache_accumulation (a : Role ⊕ A → Cursor) (u : Scan.Window f b) (e : Edges)
    (s : Drive.State) (tp tt mp mt gt old : List Cell) (lane : Fin d) (W : Nat)
    (ready : Ready s) (table : s.source = PEJ3PhysicalCoeffSeek.tableCursor u.coeffs tp tt)
    (blankMass : a (.inl .mass) = ⟨mp,.origin::mt⟩)
    (cache : a (.inl .cache) = f.cacheEnd)
    (grid : a (.inl .common) = marker 0 (common f) gt)
    (free : a (.inl .values) = ⟨[],old⟩)
    (above : u.c*u.B^2 ≤ W) (hv : ∀ v ∈ words f lane, v.2.length ≤ W) :
    ∃ last z den, holds last z ∧ z.2.length ≤ cap W (n+1) ∧ den.length ≤ cap (u.c*u.B^2) (n+1) ∧
      decodeSigned z = PEJ3BitAccumulation.numeratorOf (factors f b lane) ∧
      value den = ((scoreWeightWords f b).map value).sum ∧ 0 < value den ∧
      last.source = s.source ∧
      (operands a u e mp mt old lane den) (reg .cache) = f.cacheEnd ∧
      (operands a u e mp mt old lane den) (reg .mass) =
        Drive.atOrigin (false,den) mp (mt.drop (den.length+2)) ∧
      (fromWeights k lane).Exec (file (beginScan a u e) s)
        (file (operands a u e mp mt old lane den) last) (scanClock u + laneCost f lane W) := by
  obtain ⟨mid,den,held,width,eq,pos,src,tr⟩ := scan_mass a u e s tp tt mp mt ready table blankMass
  let mem := storeMass (scanned a u e) mp mt (false,den)
  obtain ⟨last,z,valid,bound,num,src',trace⟩ :=
    Projection.lane_run mem mid f lane b W gt old (wTail u e) cache grid free rfl
      (fun _ hx => (u.word_width _ hx).trans above) hv held.1
  exact ⟨last,z,den,valid,bound,width,num,eq,pos,src'.trans src,cache,rfl,tr.thenDo trace⟩

#print axioms cache_accumulation

namespace Check
open PEJ3CacheValueProjection (CacheRow cacheCells laneWords)
open PEJ3BirthValueTape (paddedWords)

def sampleRows : List (CacheRow 1 2) :=
  [⟨0,fun _ => (false,[]), ![(true,[true]),(false,[true,true])]⟩,
   ⟨1,fun _ => (true,[true]), ![(false,[true]),(true,[true,true])]⟩,
   ⟨1,fun _ => (false,[false]), ![(false,[]),(true,[false,false])]⟩]

def sampleScores : List SignedWord := [(false,[]),(true,[true]),(true,[false])]

def sampleCache : Cursor := ⟨(cacheCells sampleRows).reverse,.endRows::old⟩

def exampleAux : Role ⊕ Unit → Cursor
  | .inl .cache => sampleCache
  | .inl .common => marker 0 1 old
  | .inl .values => ⟨[],old⟩
  | _ => ⟨past,.origin::old⟩

/-- Mixed births 0,1,1. With unit scale and scalar query 1 the raw
scores on D=2 are 0,-1,0. The final zero-value row ties for maximum. -/
def cacheCheck (lane : Fin 2) : Option (Nat × Int × Int × Bool) := do
  let t := (fromWeights (A := Unit) 1 lane).standalone
  let mem := base exampleAux 2 1 sampleScores
  let (n,cfg) ← observe t (fun | .inr () => true | _ => false) 150000 0
    (atPC t t.start mem (work 2 1))
  let z ← parkedWord (get (t := t) cfg (.inl .acc))
  let den ← parkedWord (get (t := t) cfg (loc .mass))
  let vs := encodeRows (paddedWords 1 (laneWords lane sampleRows))
  let out := cells 2 1 sampleScores
  let check := decide (get (t := t) cfg (loc .cache) = sampleCache) &&
    decide (get (t := t) cfg (loc .common) = marker 0 1 old) &&
    decide (get (t := t) cfg (loc .values) = rowsFront vs [] (old.drop (vs.length+1))) &&
    decide (get (t := t) cfg (.inr weights) = rowsFront out [] ((mem weights).right.drop (out.length+1))) &&
    decide (get (t := t) cfg (.inl .source) = (work 2 1).source) &&
    PEJ3MultiplyTM.slots.all (fun i => (cfg.stk (.inl i)).isEmpty) &&
    cfg.var.1.isNone && cfg.var.2.isNone
  return (n,decodeSigned z,decodeSigned den,check)

#eval cacheCheck 0
#eval cacheCheck 1
#guard cacheCheck 0 == some (7710,-14383279,26904401,true)
#guard cacheCheck 1 == some (7924,43149837,26904401,true)

end Check
end Head
end CoconutDecember.PEJ3Installed

namespace CoconutDecember.PEJ3Installed

open Turing PETagFrames PEJ3PhysicalHorner PEJ3FixedTape
open PEJ3FixedStack.Multiply (Slot Control program)
open PEJ3ScoreTape (Cell Cursor encodeWord encodeRows)
open PEJ3ScoreBitInput (SignedWord)
open PEJ3WeightBitCost (hornerProduct hornerStep normalizedStep)
open PEJ3FixedStack.Physical (Represents)
open RewindTM (Runs)

set_option autoImplicit false
set_option maxHeartbeats 1400000

variable {A L : Type} [Fintype A] [DecidableEq A] [Fintype L]
open scoped Multiply Update Horner Scan
open Block (Exec atom loop branch)

namespace Move

variable {x y : File A} {p q : Name A} {c d : Cursor}

/-- Move a source bit back to its original position and copy the
encountered high-to-low bit to the next cell on the destination. -/
def pull (p q : Name A) : Block A :=
  atom (.peek (p,false) (.pop (p,false)
    (.push (p,true) (fun i => i.getD .stop) (.pop (q,true)
      (.push (q,false) (fun i => i.getD .stop) (.jump ()))))))

theorem pull_exec (ne : p ≠ q) (tag : Cell)
    (a b c d : List Cell) (src : read x p = ⟨tag::a,b⟩) (dst : read x q = ⟨c,d⟩) :
    (pull p q).Exec x (set (set x p ⟨a,tag::b⟩) q ⟨tag::c,d.tail⟩) 1 := by
  have pl : x (p,false) = tag::a := congrArg Cursor.left src
  have pr : x (p,true) = b := congrArg Cursor.right src
  have ql : x (q,false) = c := congrArg Cursor.left dst
  have qr : x (q,true) = d := congrArg Cursor.right dst
  apply atom_of
  funext ⟨i,j⟩
  by_cases e : i = p
  · subst i; cases j <;> simp [PETaggedPortsTM.Pulse.eval,set,half,ne,pl,pr]
  by_cases h : i = q
  · subst i; cases j <;> simp [PETaggedPortsTM.Pulse.eval,set,half,ne.symm,ql,qr,pl]
  · simp [PETaggedPortsTM.Pulse.eval,set,e,h]

def copyBack (p q : Name A) : Block A := loop (p,false) digit (pull p q)

theorem copyBack_exec (ne : p ≠ q) (us a b c d : List Cell)
    (src : read x p = ⟨us++a,b⟩) (dst : read x q = ⟨c,d⟩)
    (yes : ∀ i ∈ us, digit (some i) = true) (no : digit a.head? = false) :
    (copyBack p q).Exec x (set (set x p ⟨a,us.reverse++b⟩) q (write us c d))
      (2*us.length+1) := by
  induction us generalizing x b c d with
  | nil =>
    simp only [List.nil_append,List.reverse_nil,write,List.length_nil,List.drop_zero] at src ⊢
    rw [current src,current dst]
    exact Block.exit_loop _ (by rw [head_at false src]; exact no)
  | cons tag us ih =>
    rw [List.cons_append] at src
    have first := pull_exec ne tag (us++a) b c d src dst
    let y := set (set x p ⟨us++a,tag::b⟩) q ⟨tag::c,d.tail⟩
    have tail := ih (x := y) (tag::b) (tag::c) d.tail
      (by unfold y; rw [away _ _ ne,at_set]) (at_set ..)
      (fun _ hi => yes _ (List.mem_cons_of_mem _ hi))
    have h : digit (x (p,false)).head? = true := by
      rw [head_at false src]; exact yes tag List.mem_cons_self
    have run := first.iterate tail h
    unfold y at run
    rw [swap _ _ _ ne.symm,reset,reset] at run
    simp only [write,List.reverse_cons,List.append_assoc,List.singleton_append,
      List.length_cons,← List.drop_one,List.drop_drop,Nat.add_comm 1] at run ⊢
    exact run.weaken (by omega)

def parkLeft (p : Name A) := sweep p false untilOrigin

theorem parkLeft_exec (us past rest : List Cell)
    (eq : read x p = ⟨us.reverse ++ .origin::past,rest⟩) (safe : Cell.origin ∉ us) :
    (parkLeft p).Exec x (set x p ⟨.origin::past,us++rest⟩) (2*us.length+1) := by
  have e := sweep_exec false untilOrigin us.reverse (.origin::past) rest eq
    (by intro c hc; have ne : c ≠ .origin := by rintro rfl; exact safe (List.mem_reverse.mp hc)
        simp [untilOrigin,ne]) rfl
  rw [List.reverse_reverse,List.length_reverse] at e
  exact e

def mag (p : Name A) := (shift p true).thenDo (shift p true)

theorem mag_exec (w : SignedWord) (a b : List Cell) (eq : read x p = Drive.atOrigin w a b) :
    (mag p).Exec x (set x p ⟨.sign w.1:: .origin::a, w.2.map Cell.bit ++ .stop::b⟩) 2 := by
  have open' := shift_exec (p := p) (x := x) true (encodeWord w++b) a .origin eq
  have ea : encodeWord w++b = .sign w.1 :: (w.2.map Cell.bit ++ .stop::b) := by simp [encodeWord]
  rw [ea] at open'
  have sign := shift_exec (p := p)
    (x := set x p ⟨.origin::a,.sign w.1::(w.2.map Cell.bit ++ .stop::b)⟩)
    true (w.2.map Cell.bit ++ .stop::b) (.origin::a) (.sign w.1) (at_set ..)
  rw [reset] at sign
  exact open'.thenDo sign

def forwardLE (p q : Name A) := ((mag p).thenDo (copyTail p q)).thenDo (back p)

theorem forwardLE_exec (ne : p ≠ q) (w : SignedWord) (a b c d : List Cell)
    (src : read x p = Drive.atOrigin w a b) (dst : read x q = ⟨c,d⟩) :
    (forwardLE p q).Exec x (set x q (write (w.2.map Cell.bit ++ [.stop]) c d))
      (4*w.2.length+10) := by
  let entry : Cursor := ⟨.sign w.1:: .origin::a,w.2.map Cell.bit ++ .stop::b⟩
  let frame := w.2.map Cell.bit ++ [Cell.stop]
  have one := mag_exec w a b src
  have done := copyTail_exec (x := set x p entry) ne w.2 (.sign w.1:: .origin::a) b c d
    (at_set ..) (by rw [away _ _ ne.symm,dst])
  dsimp only at done
  rw [reset] at done
  have shape : frame.reverse++ .sign w.1:: .origin::a =
      (encodeWord w).reverse ++ .origin::a := by simp [frame,encodeWord]
  let y := set (set x p ⟨frame.reverse++ .sign w.1:: .origin::a,b⟩) q (write frame c d)
  have close := back_exec (p := p) (x := y) (encodeWord w) a b
    (by unfold y; rw [away _ _ ne,at_set,shape]) (PEJ3ScoreTape.origin_not_mem_encodeWord _)
  have all := (one.thenDo done).thenDo close
  have e : set y p ⟨a,.origin::(encodeWord w++b)⟩ = set x q (write frame c d) := by
    unfold y
    rw [swap _ _ _ ne.symm,reset]
    exact congrArg (fun z => set z q (write frame c d)) (current src)
  rw [e,PEJ3ScoreTape.encodeWord_length] at all
  exact all.weaken (by omega)

/-- Copy just the magnitude, most significant bit first. The high
end is located by inspecting the stop, including for the empty word. -/
def reverseBE (p q : Name A) :=
  (((mag p).thenDo (sweep p true digit)).thenDo (copyBack p q)).thenDo (back p)

theorem reverseBE_exec (ne : p ≠ q) (w : SignedWord) (a b c d : List Cell)
    (src : read x p = Drive.atOrigin w a b) (dst : read x q = ⟨c,d⟩) :
    (reverseBE p q).Exec x (set x q (write (w.2.reverse.map Cell.bit) c d))
      (4*w.2.length+8) := by
  let u := w.2.map Cell.bit
  let l := .sign w.1::Cell.origin::a
  have one := mag_exec w a b src
  have walk := sweep_exec (p := p) (x := set x p ⟨l,u ++ .stop::b⟩) true digit u (.stop::b) l
    (at_set ..) (by intro i hi; obtain ⟨_,_,rfl⟩ := List.mem_map.mp hi; rfl) rfl
  rw [reset] at walk
  have done := copyBack_exec (x := set x p ⟨u.reverse++l,.stop::b⟩) ne u.reverse l (.stop::b) c d
    (at_set ..) (by rw [away _ _ ne.symm,dst])
    (by intro i hi; obtain ⟨_,_,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hi); rfl) rfl
  rw [reset,List.reverse_reverse,List.length_reverse] at done
  let y := set (set x p ⟨l,u++ .stop::b⟩) q (write u.reverse c d)
  have close := back_exec (p := p) (x := y) [.sign w.1] a (u++ .stop::b)
    (by unfold y; rw [away _ _ ne,at_set]; rfl) (by simp)
  have all := ((one.thenDo walk).thenDo done).thenDo close
  have e : set y p ⟨a,.origin::([.sign w.1]++(u++ .stop::b))⟩ = set x q (write u.reverse c d) := by
    unfold y
    rw [swap _ _ _ ne.symm,reset]
    apply congrArg (fun z => set z q (write u.reverse c d))
    apply current
    simp [src,Drive.atOrigin,encodeWord,u]
  rw [e] at all
  rw [List.map_reverse]
  exact all.weaken (by simp [u]; omega)

open Head.Projection (marker ones)

def zeros (p q : Name A) :=
  (copy p q (fun _ => .bit false) digit).thenDo (home p)

theorem zeros_exec (ne : p ≠ q) (n : Nat) (t c d : List Cell)
    (src : read x p = marker 0 n t) (dst : read x q = ⟨c,d⟩) :
    (zeros p q).Exec x (set x q (write (List.replicate n (.bit false)) c d)) (4*n+2) := by
  have done := copy_exec ne (fun _ => .bit false) digit (ones n) [] (.stop::t) c d src dst
    (by intro i hi; obtain ⟨_,rfl⟩ := List.mem_replicate.mp hi; rfl) rfl
  simp only [ones,List.append_nil,List.map_replicate,List.length_replicate] at done
  let y := set (set x p ⟨(ones n).reverse,.stop::t⟩) q (write (List.replicate n (.bit false)) c d)
  have close := home_exec (p := p) (x := y) (ones n) (.stop::t)
    (by unfold y; rw [away _ _ ne,at_set])
  have all := done.thenDo close
  have e : set y p ⟨[],ones n ++ .stop::t⟩ = set x q (write (List.replicate n (.bit false)) c d) := by
    unfold y
    rw [swap _ _ _ ne.symm,reset]
    exact congrArg (fun z => set z q (write _ c d)) (current src)
  rw [e,ones,List.length_replicate] at all
  exact all.weaken (by omega)

def stream (bits : List Bool) : List Cell := bits.map Cell.bit ++ [.stop]

omit [Fintype A] [DecidableEq A] in
theorem join_write (bs cs a b : List Cell) :
    write cs (write bs a b).left (write bs a b).right = write (bs++cs) a b := by
  simp [write,List.reverse_append,List.append_assoc,List.drop_drop]

def offered (bs : List Bool) (a b : List Cell) :=
  PEJ3PhysicalDivider.Prepare.ready a bs (b.drop (bs.length+1))

theorem offer_exec (bs : List Bool) (a b : List Cell)
    (h : read x p = write (stream bs) (.origin::a) b) :
    (parkLeft p).Exec x (set x p (offered bs a b)) (2*bs.length+3) := by
  have run := parkLeft_exec (p := p) (x := x) (stream bs) a (b.drop (stream bs).length)
    h (by simp [stream])
  simp only [stream,List.append_assoc,List.singleton_append,List.length_append,List.length_map,
    List.length_singleton] at run
  exact run.weaken (by omega)

omit [Fintype A] [DecidableEq A] in
theorem add_stop (bs a b : List Cell) :
    (⟨Cell.stop::(write bs a b).left,(write bs a b).right.tail⟩ : Cursor) =
      write (bs++[.stop]) a b := by
  simp [write,← List.drop_one,List.drop_drop]

variable {r : Name A}

def prepareBE (p r q : Name A) :=
  (((reverseBE p q).thenDo (zeros r q)).thenDo (emit q .stop)).thenDo (parkLeft q)

def prepareLE (p r q : Name A) :=
  ((zeros r q).thenDo (forwardLE p q)).thenDo (parkLeft q)

def prepareCost (w shift : Nat) := 6*(w+shift)+15

theorem prepareBE_exec (ne : p ≠ q) (nr : r ≠ q) (w : SignedWord) (g : Nat)
    (a b c d t : List Cell) (src : read x p = Drive.atOrigin w a b)
    (mark : read x r = marker 0 g t) (dst : read x q = ⟨.origin::c,d⟩) :
    (prepareBE p r q).Exec x
      (set x q (offered (w.2.reverse ++ List.replicate g false) c d))
      (prepareCost w.2.length g) := by
  let us := w.2.reverse.map Cell.bit
  let vs := List.replicate g (Cell.bit false)
  let first := write us (.origin::c) d
  let both := write (us++vs) (.origin::c) d
  have one := reverseBE_exec ne w a b (.origin::c) d src dst
  have more := zeros_exec (x := set x q first) nr g t first.left first.right
    (by rw [away _ _ nr,mark]) (at_set ..)
  unfold first at more
  rw [reset,join_write] at more
  have stop := emit_exec (x := set x q both) (p := q) .stop both.left both.right (at_set ..)
  unfold both at stop
  rw [reset,add_stop] at stop
  let digits := w.2.reverse ++ List.replicate g false
  have image : (us++vs)++[Cell.stop] = stream digits := by simp [stream,digits,us,vs]
  rw [image] at stop
  have rewind := offer_exec (p := q) (x := set x q (write (stream digits) (.origin::c) d))
    digits c d (at_set ..)
  rw [reset] at rewind
  exact (((one.thenDo more).thenDo stop).thenDo rewind).weaken (by
    simp only [prepareCost,digits,List.length_append,List.length_replicate,List.length_reverse]; omega)

theorem prepareLE_exec (ne : p ≠ q) (nr : r ≠ q) (w : SignedWord) (g : Nat)
    (a b c d t : List Cell) (src : read x p = Drive.atOrigin w a b)
    (mark : read x r = marker 0 g t) (dst : read x q = ⟨.origin::c,d⟩) :
    (prepareLE p r q).Exec x
      (set x q (offered (List.replicate g false ++ w.2) c d))
      (prepareCost w.2.length g) := by
  let us := List.replicate g (Cell.bit false)
  let first := write us (.origin::c) d
  have one := zeros_exec nr g t (.origin::c) d mark dst
  have more := forwardLE_exec (x := set x q first) ne w a b first.left first.right
    (by rw [away _ _ ne,src]) (at_set ..)
  unfold first at more
  rw [reset,join_write] at more
  let digits := List.replicate g false ++ w.2
  have image : us++(w.2.map Cell.bit++[Cell.stop]) = stream digits := by
    simp [stream,digits,us]
  rw [image] at more
  have rewind := offer_exec (p := q) (x := set x q (write (stream digits) (.origin::c) d))
    digits c d (at_set ..)
  rw [reset] at rewind
  exact ((one.thenDo more).thenDo rewind).weaken (by
    simp only [prepareCost,digits,List.length_append,List.length_replicate]; omega)

#print axioms prepareBE_exec
#print axioms prepareLE_exec
end Move
end CoconutDecember.PEJ3Installed

namespace CoconutDecember.PEJ3Installed

open Turing PETagFrames PEJ3PhysicalHorner PEJ3FixedTape
open PEJ3FixedStack.Multiply (Slot Control program)
open PEJ3ScoreTape (Cell Cursor encodeWord encodeRows)
open PEJ3ScoreBitInput (SignedWord)
open PEJ3WeightBitCost (hornerProduct hornerStep normalizedStep)
open PEJ3FixedStack.Physical (Represents)
open RewindTM (Runs)

set_option autoImplicit false
set_option maxHeartbeats 1400000

variable {A L : Type} [Fintype A] [DecidableEq A] [Fintype L]
open scoped Multiply Update Horner Scan
open Block (Exec)
open Move (read set)
open Weight (Ready Parked)
open PEJ3ScoreBitInput (decodeSigned)
open PEJ3WeightBitCost (normalizedStep_value)
open PEJ3ScoreTape (encodeWord_length encodeRows_cons)

namespace Head

open PEJ3FramedHeadBitTime PEJ3FramedHeadBitTime.TapeHead
open PEJ3PhysicalWeightStream (frameWeights)
open PEJ3BitSubtract (value)
open Dot.Ports (holds cap cost)
open Scan (rowsFront rowsEnd produced)
variable {n k d b : Nat} {f : FramedInput n k d}

namespace Division

open PEJ3PhysicalDivider
open GridDividerResetTM (Phase)
open GridDividerFeedTM (Port)

scoped instance finiteFeed : Fintype GridDividerFeedTM.Phase :=
  Fintype.ofList [.loop,.copyRemainder,.rewindWide,.trial,.finished,.reject] (by intro p; cases p <;> simp)
scoped instance finiteTrial : Fintype PEJ3PhysicalDivider.Label :=
  Fintype.ofList [.subtract,.dropGuard,.copy,.halt,.reject] (by intro p; cases p <;> simp)
scoped instance finiteReset : Fintype Phase := Fintype.ofList
  [.rewind .wide false,.rewind .wide true,.rewind .denominator false,.rewind .denominator true,
    .rewind .trial false,.rewind .trial true,.emit false,.emit true,.loop,.reject] (by
      intro p
      cases p with
      | rewind slot borrow => cases slot <;> cases borrow <;> simp
      | emit borrow => cases borrow <;> simp
      | _ => simp)
scoped instance finitePrep : Fintype Prepare.Phase := Fintype.ofList Prepare.phases Prepare.phase_mem
scoped instance finiteFloor : Fintype Floor.Label := Fintype.ofList Floor.labels Floor.label_mem

abbrev Inner := GridDividerFeedTM.Phase ⊕ (GridDividerTrialTM.Control ⊕ Phase)
abbrev Labels := Prepare.Phase ⊕ (Inner ⊕ Floor.Label)
abbrev MT (A L : Type) := Table (Aux A) L

def inner : Inner ↪ Labels := Function.Embedding.inl.trans Function.Embedding.inr
def finish : Floor.Label ↪ Labels := Function.Embedding.inr.trans Function.Embedding.inr
def toFeed : GridDividerFeedTM.Phase ↪ Labels := GridDividerResetTM.toFeed.trans inner
def toReset : GridDividerResetTM.Phase ↪ Labels := GridDividerResetTM.toReset.trans inner
def toTrial : GridDividerTrialTM.Control ↪ Labels := GridDividerResetTM.toTrial.trans inner

def feedKey : GridDividerFeedTM.Port → Role × Bool
  | .numL => (.dividend,false) | .numR => (.dividend,true)
  | .wideL => (.wide,false) | .wideR => (.wide,true)
  | .denL => (.den,false) | .denR => (.den,true)
  | .trialL => (.trial,false) | .trialR => (.trial,true)
  | .remL => (.remainder,false) | .remR => (.remainder,true)
  | .quotientL => (.quotient,false) | .quotientR => (.quotient,true)

def prepKey : GridDividerPrepTM.Port → Role × Bool
  | .srcL => (.divisor,false) | .srcR => (.divisor,true)
  | .denL => (.den,false) | .denR => (.den,true)
  | .wideL => (.wide,false) | .wideR => (.wide,true)
  | .trialL => (.trial,false) | .trialR => (.trial,true)
  | .remL => (.remainder,false) | .remR => (.remainder,true)

def floorKey : GridFloorTM.Port → Role × Bool
  | .qLeft => (.quotient,false) | .qRight => (.quotient,true)
  | .rLeft => (.remainder,false) | .rRight => (.remainder,true)
  | .outLeft => (.output,false) | .outRight => (.output,true)

def wire {α : Type} (t : MT A L) (f : α → Role × Bool) (h : Function.Injective f) :
    PETaggedPortsTM.Wiring (machine t) α Cell where
  port := ⟨fun i => .inr (loc (f i).1,(f i).2),by
    intro i j e
    apply h
    simpa [loc,reg,Prod.ext_iff] using e⟩
  encode := fun _ => id
  decode := fun _ => some
  decode_encode := fun _ _ => rfl

theorem feedInj : Function.Injective feedKey := by
  intro i j; cases i <;> cases j <;> simp [feedKey]

def prepW (t : MT A L) := wire t prepKey (by intro i j; cases i <;> cases j <;> simp [prepKey])
def feedW (t : MT A L) := wire t feedKey feedInj
def trialW (t : MT A L) := wire t (feedKey ∘ GridDividerFeedTM.trialPorts)
  (feedInj.comp GridDividerFeedTM.trialPorts.injective)
def floorW (t : MT A L) := wire t floorKey (by intro i j; cases i <;> cases j <;> simp [floorKey])

/-- In each branch the sign is a control bit in the program counter.
The quotient and remainder pass between components in the same stacks. -/
def code (neg : Bool) (pc : Labels ↪ L) (ret : L) : Labels → Instruction (Aux A) L
  | .inl .halt => .load (fun _ => (none,none)) (.goto (fun _ => pc (toFeed .loop)))
  | .inl p => (GridDividerPrepTM.pulse p).compile (prepW (blank ret)) (tag (blank ret)) (pc ∘ Sum.inl)
  | .inr (.inl (.inl .trial)) =>
      (GridDividerTrialTM.pulse (.subtract,false)).compile (trialW (blank ret))
        (tag (blank ret)) (pc ∘ toTrial)
  | .inr (.inl (.inl .finished)) =>
      .load (fun _ => (none,none)) (.goto (fun _ => pc (finish (.scanRemainder neg false))))
  | .inr (.inl (.inl .reject)) => .halt
  | .inr (.inl (.inl p)) =>
      (GridDividerFeedTM.pulse p).compile (feedW (blank ret)) (tag (blank ret)) (pc ∘ toFeed)
  | .inr (.inl (.inr (.inl p))) =>
      (GridDividerTrialTM.pulse p).compile (trialW (blank ret)) (tag (blank ret)) (pc ∘ toTrial)
  | .inr (.inl (.inr (.inr p))) =>
      (GridDividerResetTM.pulse p).compile (feedW (blank ret)) (tag (blank ret)) (pc ∘ toReset)
  | .inr (.inr .halt) => .goto (fun _ => ret)
  | .inr (.inr p) => (GridFloorTM.pulse p).compile (floorW (blank ret)) (tag (blank ret)) (pc ∘ finish)

def block (neg : Bool) : Block (Aux A) where
  Label := Labels
  entry := .inl .copy
  code := code neg

variable {neg : Bool} {pc : Labels ↪ L} {t : MT A L} {ret : L}

abbrev Has (t : MT A L) (neg : Bool) (pc : Labels ↪ L) (ret : L) :=
  (block neg).Installed t pc ret

namespace Has
variable (h : Has t neg pc ret)

def prepare : GridDividerPrepTM.Host (machine t) Unit where
  wire := prepW t
  register := tag t
  labels := Function.Embedding.inl.trans pc
  installed := by
    intro p hp
    refine (h (.inl p)).trans ?_
    cases p <;> first | rfl | exact (hp.1 rfl).elim

def feed : GridDividerFeedTM.Host (machine t) Unit where
  wire := feedW t
  register := tag t
  labels := toFeed.trans pc
  installed := by
    rintro p (rfl|rfl|rfl) <;> exact h _

def divider : GridDividerResetTM.Host (machine t) Unit where
  feed := h.feed
  labels := toReset.trans pc
  loopLink := rfl
  installed := by
    intro p hp
    refine (h (toReset p)).trans ?_
    cases p <;> first | rfl | exact (hp.1 rfl).elim

def trial : GridDividerFeedTM.TrialLink h.feed where
  labels := toTrial.trans pc
  onTrial := rfl
  installed := by
    intro l b active
    refine (h (toTrial (l,b))).trans ?_
    cases l <;> cases b <;> first | rfl | exact (active.1 rfl).elim

def rounding : GridFloorTM.Host (machine t) Unit where
  wire := floorW t
  register := tag t
  labels := finish.trans pc
  installed := by
    intro p hp
    refine (h (finish p)).trans ?_
    cases p with
    | ripple b => cases b <;> rfl
    | halt => exact (hp.1 rfl).elim
    | _ => rfl

theorem enter : GridPreparedToLoopTM.Link h.prepare h.feed := {
  key := by intro p; cases p <;> rfl
  codec := by intro p cell; cases p <;> rfl
  apart := by
    intro p q
    cases p <;> cases q <;> intro e <;> cases e
  dispatch := h _ }

def toFloor : GridDividerToFloorTM.Link h.feed h.rounding where
  negative := fun _ => neg
  key := by intro p; cases p <;> rfl
  codec := by intro p cell; cases p <;> rfl
  jump := h _

end Has

#print axioms Has.enter
#print axioms Has.toFloor

end Division
end Head
end CoconutDecember.PEJ3Installed

namespace CoconutDecember.PEJ3Installed

open Turing PETagFrames PEJ3PhysicalHorner PEJ3FixedTape
open PEJ3FixedStack.Multiply (Slot Control program)
open PEJ3ScoreTape (Cell Cursor encodeWord encodeRows)
open PEJ3ScoreBitInput (SignedWord)
open PEJ3WeightBitCost (hornerProduct hornerStep normalizedStep)
open PEJ3FixedStack.Physical (Represents)
open RewindTM (Runs)

set_option autoImplicit false
set_option maxHeartbeats 1400000

variable {A L : Type} [Fintype A] [DecidableEq A] [Fintype L]
open scoped Multiply Update Horner Scan
open Block (Exec)
open Move (read set)
open Weight (Ready Parked)
open PEJ3ScoreBitInput (decodeSigned)
open PEJ3WeightBitCost (normalizedStep_value)
open PEJ3ScoreTape (encodeWord_length encodeRows_cons)

namespace Head

open PEJ3FramedHeadBitTime PEJ3FramedHeadBitTime.TapeHead
open PEJ3PhysicalWeightStream (frameWeights)
open PEJ3BitSubtract (value)
open Dot.Ports (holds cap cost)
open Scan (rowsFront rowsEnd produced)
variable {n k d b : Nat} {f : FramedInput n k d}

namespace Division

open PEJ3PhysicalDivider
open GridDividerResetTM (Phase)
open GridDividerFeedTM (Port)

/-- These seven pasts exclude the fixed origin. Every stale right
half is accepted, even if it contains marks used by an older call.
The output is an append cursor, with no condition on either half. -/
structure Zone where
  top : Cursor
  bottom : Cursor
  guardDen : Cursor
  wide : Cursor
  trial : Cursor
  rem : Cursor
  quo : Cursor
  out : Cursor

namespace Zone

def mark (x : Cursor) : Cursor := ⟨.origin::x.left,x.right⟩
def front (bs : List Bool) (x : Cursor) : Cursor := ⟨x.left,bs.map Cell.bit ++ .stop::x.right⟩
def overwrite (bs : List Bool) (x : Cursor) : Cursor := ⟨x.left,x.right.drop (bs.length+1)⟩
def append (w : SignedWord) (x : Cursor) := Move.write (encodeWord w) x.left x.right

def here (z : Zone) (a : Bank A) : Bank A
  | .inr (.inl .dividend) => mark z.top
  | .inr (.inl .divisor) => mark z.bottom
  | .inr (.inl .den) => mark z.guardDen
  | .inr (.inl .wide) => mark z.wide
  | .inr (.inl .trial) => mark z.trial
  | .inr (.inl .remainder) => mark z.rem
  | .inr (.inl .quotient) => mark z.quo
  | .inr (.inl .output) => z.out
  | i => a i

/-- Right halves of the operand tapes already include the drops
paid for by the two preceding copy routines. -/
def input (z : Zone) (ns ds : List Bool) : Zone :=
  {z with top := front ns z.top, bottom := front ds z.bottom}

def tails (z : Zone) (ns ds : List Bool) : Zone :=
  {z with top := overwrite ns z.top, bottom := overwrite ds z.bottom}

def start (z : Zone) (ds : List Bool) : Prepare.Config :=
  ⟨.copy,Prepare.ready z.bottom.left ds z.bottom.right,
    mark z.guardDen,mark z.wide,mark z.trial,mark z.rem⟩

def padded (bs : List Bool) (w : Nat) (c : Cursor) : Cursor :=
  ⟨c.left,bs.map Cell.bit ++ .stop::c.right.drop (w+2)⟩

def ready (z : Zone) (ds : List Bool) : Prepare.Config :=
  let w := ds.length
  let reserve := List.replicate (w+1) false
  ⟨.halt,Prepare.ready z.bottom.left ds z.bottom.right,
    mark (padded (ds++[false]) w z.guardDen),mark (padded reserve w z.wide),
    mark (padded reserve w z.trial),
    ⟨(List.replicate w false).map Cell.bit ++ .origin::z.rem.left,z.rem.right.drop w⟩⟩

def numerator (z : Zone) (ns : List Bool) := mark (front ns z.top)

def unsigned (z : Zone) (ns ds wide trial : List Bool) : Loop.Stream :=
  let r := PEJ3LongDivision.unsignedBits ns ds
  ⟨⟨(ns.map Cell.bit).reverse ++ .origin::z.top.left,.stop::z.top.right⟩,
    mark (padded wide ds.length z.wide),
    mark (padded (ds++[false]) ds.length z.guardDen),
    mark (padded trial ds.length z.trial),
    Floor.leftFrame r.2 z.rem.left (z.rem.right.drop ds.length),
    Floor.leftFrame r.1 z.quo.left (z.quo.right.drop ns.length)⟩

def shifted (bs : List Bool) (n : Nat) (c : Cursor) : Cursor :=
  ⟨c.left,(bs.map Cell.bit).reverse ++ c.right.drop n⟩

def after (z : Zone) (neg : Bool) (ns ds wide trial : List Bool) : Zone :=
  let r := PEJ3LongDivision.unsignedBits ns ds
  ⟨front ns z.top,front ds z.bottom,padded (ds++[false]) ds.length z.guardDen,
    padded wide ds.length z.wide,padded trial ds.length z.trial,
    shifted r.2 ds.length z.rem,shifted r.1 ns.length z.quo,
    append (PEJ3SignedFloor.floorBits neg ns ds) z.out⟩

def rounded (z : Zone) (neg : Bool) (ns ds : List Bool) : Floor.Config :=
  let r := PEJ3LongDivision.unsignedBits ns ds
  ⟨.halt,mark (shifted r.1 ns.length z.quo),mark (shifted r.2 ds.length z.rem),
    append (PEJ3SignedFloor.floorBits neg ns ds) z.out⟩

def spent (z : Zone) (a : Bank A) (neg : Bool) (ns ds wide trial : List Bool) :=
  put ((z.after neg ns ds wide trial).here a) .dividend (z.unsigned ns ds wide trial).numerator

end Zone

open PEJ3SignedFloor (floorBits)
theorem floor_width (neg : Bool) (ns ds : List Bool) (positive : 0 < value ds) :
    (floorBits neg ns ds).2.length ≤ ns.length+1 := by
  let r := PEJ3LongDivision.unsignedBits ns ds
  have hw := (PEJ3SignedFloor.ripple_spec (PEJ3SignedFloor.hasNonzero r.2 && neg) r.1).2.2
  have length : r.1.length = ns.length := (PEJ3LongDivision.unsigned_spec ns ds positive).2.2.1
  rw [length] at hw
  exact hw

variable {neg : Bool} {pc : Labels ↪ L} {t : MT A L} {ret : L}
variable (z : Zone) (a : Bank A) (s : Drive.State) (ns ds : List Bool)

def ambient (t : MT A L) (z : Zone) (a : Bank A) (s : Drive.State) (ns ds : List Bool) :=
  stackFile t (file ((z.input ns ds).here a) s)

theorem matching (h : Has t neg pc ret) :
    h.prepare.wire.Matches (ambient t z a s ns ds) (ambient t z a s ns ds)
      (GridDividerPrepTM.frames (z.start ds)) := by
  refine ⟨?_,fun _ _ => rfl⟩
  intro p
  change _ = (GridDividerPrepTM.frames (z.start ds) p).map id
  rw [List.map_id]
  cases p <;> rfl

theorem available (h : Has t neg pc ret) :
    ∀ p : GridPreparedToLoopTM.Offered, ambient t z a s ns ds (h.feed.wire.port p.feed) =
      (GridDividerFeedTM.frames
        (GridPreparedToLoopTM.initialStream (z.ready ds) (z.numerator ns) (Zone.mark z.quo))
        p.feed).map (h.feed.wire.encode p.feed) := by
  intro p
  change _ = (GridDividerFeedTM.frames _ p.feed).map id
  rw [List.map_id]
  cases p <;> rfl

set_option maxHeartbeats 3600000 in
/-- Track every stack through the three ownership changes. In
particular, a stale stop behind a short new quotient is left in place. -/
theorem image (h : Has t neg pc ret) (wide trial : List Bool)
    (mid pre out : StackMap (machine t))
    (init : h.prepare.wire.Matches (ambient t z a s ns ds) mid
      (GridDividerPrepTM.frames (z.ready ds)))
    (loop : h.feed.wire.Matches mid pre (GridDividerFeedTM.frames (z.unsigned ns ds wide trial)))
    (end' : h.rounding.wire.Matches pre out (GridFloorTM.frames (z.rounded neg ns ds))) :
    out = stackFile t (file (z.spent a neg ns ds wide trial) s) := by
  have viaFloor (i : GridFloorTM.Port) :
      out (h.rounding.wire.port i) = GridFloorTM.frames (z.rounded neg ns ds) i :=
    (end'.1 i).trans (List.map_id _)
  have viaLoop (i : GridDividerFeedTM.Port) (free : ∀ j, h.rounding.wire.port j ≠ h.feed.wire.port i) :
      out (h.feed.wire.port i) = GridDividerFeedTM.frames (z.unsigned ns ds wide trial) i :=
    ((end'.2 _ free).trans (loop.1 i)).trans (List.map_id _)
  have viaPrep (i : GridDividerPrepTM.Port)
      (free : ∀ j, h.rounding.wire.port j ≠ h.prepare.wire.port i)
      (free' : ∀ j, h.feed.wire.port j ≠ h.prepare.wire.port i) :
      out (h.prepare.wire.port i) = GridDividerPrepTM.frames (z.ready ds) i :=
    (((end'.2 _ free).trans (loop.2 _ free')).trans (init.1 i)).trans (List.map_id _)
  have same (i : (machine t).K)
      (r : ∀ j, h.rounding.wire.port j ≠ i) (u : ∀ j, h.feed.wire.port j ≠ i)
      (p : ∀ j, h.prepare.wire.port j ≠ i) :
      out i = ambient t z a s ns ds i :=
    ((end'.2 _ r).trans (loop.2 _ u)).trans (init.2 _ p)
  funext k
  change Key (Aux A) at k
  rcases k with i | ⟨i | i | i | i, b⟩
  · exact same _ (by intros j e; cases e) (by intros j e; cases e) (by intros j e; cases e)
  · exact same _ (by intros j e; cases e) (by intros j e; cases e) (by intros j e; cases e)
  · exact same _ (by intros j e; cases e) (by intros j e; cases e) (by intros j e; cases e)
  · cases i with
    | dividend =>
      cases b
      · exact viaLoop .numL (by intro j; cases j <;> intro e <;> cases e)
      · exact viaLoop .numR (by intro j; cases j <;> intro e <;> cases e)
    | divisor =>
      cases b
      · exact viaPrep .srcL (by intro j; cases j <;> intro e <;> cases e)
          (by intro j; cases j <;> intro e <;> cases e)
      · exact viaPrep .srcR (by intro j; cases j <;> intro e <;> cases e)
          (by intro j; cases j <;> intro e <;> cases e)
    | den =>
      cases b
      · exact viaLoop .denL (by intro j; cases j <;> intro e <;> cases e)
      · exact viaLoop .denR (by intro j; cases j <;> intro e <;> cases e)
    | wide =>
      cases b
      · exact viaLoop .wideL (by intro j; cases j <;> intro e <;> cases e)
      · exact viaLoop .wideR (by intro j; cases j <;> intro e <;> cases e)
    | trial =>
      cases b
      · exact viaLoop .trialL (by intro j; cases j <;> intro e <;> cases e)
      · exact viaLoop .trialR (by intro j; cases j <;> intro e <;> cases e)
    | remainder =>
      cases b
      · exact viaFloor .rLeft
      · exact viaFloor .rRight
    | quotient =>
      cases b
      · exact viaFloor .qLeft
      · exact viaFloor .qRight
    | output =>
      cases b
      · exact viaFloor .outLeft
      · exact viaFloor .outRight
    | _ =>
      exact same _ (by intro j; cases j <;> intro e <;> cases e)
        (by intro j; cases j <;> intro e <;> cases e)
        (by intro j; cases j <;> intro e <;> cases e)
  · exact same _ (by intros j e; cases e) (by intros j e; cases e) (by intros j e; cases e)

def cost (p w : Nat) := 3*w+6+1 + (p*(14*w+22)+1) + (w+(p+1)+2+1) + 1

/-- The same preparation, restoring columns and floor as
`GridPreparedToLoopTM.run_prepared_framed`. Retain the intermediate
frame relations as well, to recover all work tapes on return. -/
theorem execute (neg : Bool) (positive : 0 < value ds) :
    ∃ wide trial : List Bool, wide.length = ds.length+1 ∧ trial.length = ds.length+1 ∧
      (block neg).Exec (file ((z.input ns ds).here a) s)
        (file (z.spent a neg ns ds wide trial) s) (cost ns.length ds.length) := by
  let w := ds.length
  let np := .origin::z.top.left
  let reserve := List.replicate (w+1) false
  let zeros := List.replicate w false
  let wt := z.wide.right.drop (w+2)
  let dt := z.guardDen.right.drop (w+2)
  let tt := z.trial.right.drop (w+2)
  let rt := z.rem.right.drop w
  let input := GridPreparedToLoopTM.initialStream (z.ready ds) (z.numerator ns) (Zone.mark z.quo)
  have wid : reserve.length = ds.length+1 := List.length_replicate
  obtain ⟨wide,trial,hw,ht,hu⟩ := Loop.runStopped_unsigned_framed ns ds reserve reserve positive wid wid
    np z.top.right z.wide.left wt z.guardDen.left dt z.trial.left tt z.rem.left rt z.quo.left z.quo.right
  change Loop.runStopped input = some (z.unsigned ns ds wide trial,_) at hu
  obtain ⟨result,hs,_,_,_,hFloor,hTime⟩ := Floor.runSigned_framed neg ns ds reserve reserve positive wid wid
    np z.top.right z.wide.left wt z.guardDen.left dt z.trial.left tt z.rem.left rt z.quo.left z.quo.right
    z.out.left z.out.right
  have hs' : Floor.runSignedStopped neg input z.out = some (Floor.countStops ns.length result) :=
    Floor.runSignedStopped_matches hs
  change result.floor = z.rounded neg ns ds at hFloor
  have limit : result.floorWork.ticks ≤ ds.length+(ns.length+1)+2 := by
    rw [hTime]
    exact Nat.add_le_add (Nat.add_le_add le_rfl (floor_width neg ns ds positive)) le_rfl
  refine ⟨wide,trial,hw,ht,?_⟩
  intro L _ t pc ret h
  change Has t neg pc ret at h
  let raw := ambient t z a s ns ds
  obtain ⟨mid,i,hi,_,init,runInit⟩ := GridDividerPrepTM.prepare_framed h.prepare () ds
    z.bottom.left z.bottom.right z.guardDen.left z.guardDen.right z.wide.left z.wide.right
    z.trial.left z.trial.right z.rem.left z.rem.right raw raw (matching z a s ns ds h)
  change h.prepare.wire.Matches raw mid (GridDividerPrepTM.frames (z.ready ds)) at init
  change Runs (machine t).step (GridDividerPrepTM.cfg h.prepare () (z.start ds) raw)
    (GridDividerPrepTM.cfg h.prepare () (z.ready ds) mid) i at runInit
  obtain ⟨jump,match'⟩ := GridPreparedToLoopTM.handoff h.prepare h.feed h.enter () (z.ready ds)
    rfl (z.numerator ns) (Zone.mark z.quo) raw mid init (available z a s ns ds h)
  obtain ⟨stream,used,pre,j,quot,hj,matchLoop,runLoop⟩ :=
    GridDividerResetTM.runStopped_framed h.divider h.trial (fun _ => rfl) ()
      ns ds zeros reserve reserve List.length_replicate wid wid
      np z.top.right z.wide.left wt z.guardDen.left dt z.trial.left tt z.rem.left rt
      (Zone.mark z.quo) mid mid match'
  change Loop.runStopped input = some (stream,used) at quot
  have eq := congrArg Prod.fst (Option.some.inj (quot.symm.trans hu))
  change stream = z.unsigned ns ds wide trial at eq
  subst stream
  have unchanged (i : GridFloorTM.Port) (hp : ∀ p, h.prepare.wire.port p ≠ h.rounding.wire.port i)
      (hf : ∀ p, h.feed.wire.port p ≠ h.rounding.wire.port i) :
      pre (h.rounding.wire.port i) = raw (h.rounding.wire.port i) :=
    (matchLoop.2 _ hf).trans (init.2 _ hp)
  have left : pre (h.rounding.wire.port .outLeft) =
      z.out.left.map (h.rounding.wire.encode .outLeft) := by
    rw [unchanged _ (by intro p; cases p <;> intro e <;> cases e)
      (by intro p; cases p <;> intro e <;> cases e)]
    exact (List.map_id _).symm
  have right : pre (h.rounding.wire.port .outRight) =
      z.out.right.map (h.rounding.wire.encode .outRight) := by
    rw [unchanged _ (by intro p; cases p <;> intro e <;> cases e)
      (by intro p; cases p <;> intro e <;> cases e)]
    exact (List.map_id _).symm
  obtain ⟨out,last,runEnd⟩ := GridDividerToFloorTM.from_signed_receipt h.feed h.rounding
    h.toFloor () input (z.unsigned ns ds wide trial) z.out mid pre matchLoop left right used
      (Floor.countStops ns.length result) quot hs'
  change h.rounding.wire.Matches pre out (GridFloorTM.frames result.floor) at last
  change Runs (machine t).step (GridDividerFeedTM.cfg h.feed () .finished pre)
    (GridFloorTM.cfg h.rounding () result.floor out) (result.floorWork.ticks+1) at runEnd
  rw [hFloor] at last runEnd
  rw [image z a s ns ds h wide trial mid pre out init matchLoop last] at runEnd
  have leave : (machine t).step (point t (pc (finish .halt)) (file (z.spent a neg ns ds wide trial) s)) =
      some (point t ret (file (z.spent a neg ns ds wide trial) s)) := by
    change some (TM2.stepAux (t.code (pc (finish .halt))) _ _) = _
    rw [h (finish .halt)]
    rfl
  refine ⟨i+1+j+(result.floorWork.ticks+1)+1,?_,?_⟩
  · unfold cost
    omega
  · exact seq (seq (seq (seq runInit (single jump)) runLoop) runEnd) (single leave)

#print axioms image
#print axioms execute

def negative : Option Cell → Bool
  | some (.sign true) => true
  | _ => false

/-- Dispatch on the sign actually stored on the accumulator. Both
paths put the origin back, even for a negative representation of zero. -/
def dispatch (p : Move.Name A) (go : Bool → Block A) : Block A :=
  (Move.shift p true).thenDo (Block.branch (p,true) negative
    ((Move.shift p false).thenDo (go true)) ((Move.shift p false).thenDo (go false)))

theorem dispatch_exec {p : Move.Name A} {go : Bool → Block A} {x y : File A}
    (w : SignedWord) (u v : List Cell) (src : read x p = Drive.atOrigin w u v)
    {ticks : Nat} (run : (go w.1).Exec x y ticks) :
    (dispatch p go).Exec x y (3+ticks) := by
  let z := set x p ⟨.origin::u,encodeWord w++v⟩
  have e := Move.shift_exec (x := x) (p := p) true (encodeWord w ++ v) u .origin src
  have r := Move.shift_exec (x := z) (p := p) false u (encodeWord w ++ v) .origin (Move.at_set ..)
  have close : set z p (Move.orient false u (.origin::(encodeWord w ++ v))) = x := by
    unfold z
    rw [Move.reset]
    exact Move.current src
  rw [close] at r
  have sign : negative (z (p,true)).head? = w.1 := by
    simp [z,Move.set,half,encodeWord]
    cases w.1 <;> rfl
  have next := r.thenDo run
  cases eq : w.1 with
  | false =>
    rw [eq] at sign next
    exact (e.thenDo (next.right _ sign)).weaken (by omega)
  | true =>
    rw [eq] at sign next
    exact (e.thenDo (next.left _ sign)).weaken (by omega)

def divide : Block (Aux A) :=
  (dispatch (.inl .acc) block).thenDo (Move.parkLeft (loc .dividend))

def divCost (n d : Nat) := 3+cost n d+(2*n+1)

theorem divide_exec (w : SignedWord) (held : holds s w) (positive : 0 < value ds) :
    ∃ wide trial : List Bool, wide.length = ds.length+1 ∧ trial.length = ds.length+1 ∧
      divide.Exec (file ((z.input ns ds).here a) s)
        (file ((z.after w.1 ns ds wide trial).here a) s) (divCost ns.length ds.length) := by
  obtain ⟨p,t,acc⟩ := held.2
  obtain ⟨wide,trial,hw,ht,h⟩ := execute z a s ns ds w.1 positive
  have run := dispatch_exec (p := .inl .acc) (go := block) w p t
    (x := file ((z.input ns ds).here a) s) (by rw [Move.read_core]; exact acc) h
  have back := Move.parkLeft_exec (x := file (z.spent a w.1 ns ds wide trial) s)
    (p := loc .dividend) (ns.map Cell.bit) z.top.left (.stop::z.top.right)
    (by rw [loc,Move.read_aux,Zone.spent,read_put]; rfl) (by simp)
  unfold loc at back
  rw [Move.set_aux,List.length_map] at back
  let clean := (z.after w.1 ns ds wide trial).here a
  have restore : Function.update (z.spent a w.1 ns ds wide trial) (reg .dividend)
      ⟨.origin::z.top.left,ns.map Cell.bit ++ .stop::z.top.right⟩ = clean := by
    change Function.update (Function.update clean _ _) (reg .dividend) (clean (reg .dividend)) = clean
    rw [Function.update_idem,Function.update_eq_self]
  rw [restore] at back
  exact ⟨wide,trial,hw,ht,run.thenDo back⟩

open Projection (marker)

def transfer : Block (Aux A) :=
  (Move.prepareBE (.inl .acc) (loc .grid) (loc .dividend)).thenDo
    (Move.prepareLE (loc .mass) (loc .common) (loc .divisor))

def operands (w : SignedWord) (den : List Bool) (g S : Nat) :=
  PEJ3GridOperands.prepare w.2 den (List.replicate g ()) (List.replicate S ())

def answer (w : SignedWord) (den : List Bool) (g S : Nat) :=
  PEJ3BitDivision.divideGridBits w.1 w.2 den (List.replicate g ()) (List.replicate S ())

theorem operands_eq (w : SignedWord) (den : List Bool) (g S : Nat) :
    operands w den g S =
      (w.2.reverse ++ List.replicate g false, List.replicate S false ++ den) := by
  rw [operands,PEJ3PhysicalGridDivision.prepare_words,List.length_replicate,List.length_replicate]

theorem operands_pos (w : SignedWord) (den : List Bool) (g S : Nat) (pos : 0 < value den) :
    0 < value (operands w den g S).2 := by
  unfold operands
  rw [(PEJ3GridOperands.prepare_spec ..).2.1]
  positivity

def transferCost (p d g S : Nat) := Move.prepareCost p g + Move.prepareCost d S

theorem transfer_exec (w : SignedWord) (den : List Bool) (g S : Nat) (mp mt gt st : List Cell)
    (held : holds s w) (mass : a (reg .mass) = Drive.atOrigin (false,den) mp mt)
    (grid : a (reg .grid) = marker 0 g gt) (birth : a (reg .common) = marker 0 S st) :
    let args := operands w den g S
    let dst := (z.tails args.1 args.2).input args.1 args.2
    transfer.Exec (file (z.here a) s) (file (dst.here a) s)
      (transferCost w.2.length den.length g S) := by
  obtain ⟨p,t,acc⟩ := held.2
  rw [operands_eq]
  let num := w.2.reverse ++ List.replicate g false
  let bot := List.replicate S false ++ den
  let x := file (z.here a) s
  let xn := Move.offered num z.top.left z.top.right
  let xd := Move.offered bot z.bottom.left z.bottom.right
  let y := set x (loc .dividend) xn
  have top := Move.prepareBE_exec (x := x) (p := .inl .acc) (r := loc .grid)
    (q := loc .dividend) (by simp [loc]) (by simp [loc,reg]) w g p t z.top.left z.top.right gt
    (by unfold x; rw [Move.read_core]; exact acc) (by unfold x loc; rw [Move.read_aux]; exact grid) rfl
  have bottom := Move.prepareLE_exec (x := y) (p := loc .mass) (r := loc .common)
    (q := loc .divisor) (by simp [loc,reg]) (by simp [loc,reg]) (false,den) S
    mp mt z.bottom.left z.bottom.right st
    (by unfold y x loc; rw [Move.away _ _ (by simp [reg]), Move.read_aux]; exact mass)
    (by unfold y x loc; rw [Move.away _ _ (by simp [reg]), Move.read_aux]; exact birth)
    (by unfold y x loc; rw [Move.away _ _ (by simp [reg]), Move.read_aux]; rfl)
  have e : set y (loc .divisor) xd = file (((z.tails num bot).input num bot).here a) s := by
    unfold y x loc
    rw [Move.set_aux,Move.set_aux]
    congr 1
    funext i
    rcases i with _ | i | _
    · rfl
    · cases i <;> rfl
    · rfl
  have all := top.thenDo bottom
  change transfer.Exec x (set y (loc .divisor) xd) _ at all
  rw [e] at all
  exact all

def round : Block (Aux A) := transfer.thenDo divide

def budget (p d g S : Nat) := transferCost p d g S + divCost (p+g) (d+S)

def Zone.returned (z : Zone) (w : SignedWord) (den : List Bool) (g S : Nat)
    (wide trial : List Bool) :=
  let u := operands w den g S
  (z.tails u.1 u.2).after w.1 u.1 u.2 wide trial

theorem round_exec (w : SignedWord) (den : List Bool) (g S : Nat) (mp mt gt st : List Cell)
    (held : holds s w) (mass : a (reg .mass) = Drive.atOrigin (false,den) mp mt)
    (grid : a (reg .grid) = marker 0 g gt) (birth : a (reg .common) = marker 0 S st)
    (positive : 0 < value den) :
    ∃ wide trial : List Bool, wide.length = den.length+S+1 ∧ trial.length = den.length+S+1 ∧
      (z.returned w den g S wide trial).out = Zone.append (answer w den g S) z.out ∧
      (answer w den g S).2.length ≤ w.2.length+g+1 ∧
      round.Exec (file (z.here a) s) (file ((z.returned w den g S wide trial).here a) s)
        (budget w.2.length den.length g S) := by
  let args := operands w den g S
  have hpos := operands_pos w den g S positive
  have hn : args.1.length = w.2.length+g := by simp [args,operands_eq]
  have hd : args.2.length = den.length+S := by simp [args,operands_eq,Nat.add_comm]
  have init := transfer_exec z a s w den g S mp mt gt st held mass grid birth
  obtain ⟨wide,trial,hw,ht,run⟩ :=
    divide_exec (z.tails args.1 args.2) a s args.1 args.2 w held hpos
  have width := floor_width w.1 args.1 args.2 hpos
  rw [hd] at hw ht
  rw [hn] at width
  rw [hn,hd] at run
  exact ⟨wide,trial,hw,ht,rfl,width,init.thenDo run⟩

theorem budget_eq (p d g S : Nat) :
    budget p d g S = 14*(p+g)*(d+S)+31*(p+g)+10*(d+S)+47 := by
  unfold budget transferCost Move.prepareCost divCost cost
  ring

#print axioms divide_exec
#print axioms transfer_exec
#print axioms round_exec
#print axioms budget_eq

end Division

namespace Check
open Division (Zone answer operands budget)
open Projection (marker)

def scratch : Cursor := ⟨past,List.replicate 96 .stop ++ .origin::old⟩

def zone : Zone :=
  ⟨scratch,scratch,scratch,scratch,scratch,scratch,scratch,⟨past,scratch.right⟩⟩

def exampleGrid (g S : Nat) : Role ⊕ Unit → Cursor
  | .inl .grid => marker 0 g old
  | .inl .common => marker 0 S old
  | i => exampleAux i

def afterWord (w : SignedWord) (den : List Bool) (g S : Nat) (read : Role → Cursor) : Bool :=
  let u := Division.operands w den g S
  let arg := (zone.tails u.1 u.2).input u.1 u.2
  let out := Zone.append (answer w den g S) zone.out
  let r := PEJ3LongDivision.unsignedBits u.1 u.2
  decide (read .output = out) &&
  decide (read .dividend = Zone.mark arg.top) &&
  decide (read .divisor = Zone.mark arg.bottom) &&
  decide (read .den = Zone.mark (Zone.padded (u.2++[false]) u.2.length zone.guardDen)) &&
  decide (read .quotient = Zone.mark (Zone.shifted r.1 u.1.length zone.quo)) &&
  decide (read .remainder = Zone.mark (Zone.shifted r.2 u.2.length zone.rem)) &&
  decide (read .grid = marker 0 g old) &&
  decide (read .common = marker 0 S old) &&
  decide (read .cache = sampleCache)

def roundCheck (w : SignedWord) (den : List Bool) (g S : Nat) : Option (Nat × Int × Bool) := do
  let a := put (base (exampleGrid g S) 2 1 sampleScores) .mass (Drive.atOrigin (false,den) past old)
  let s := {work 2 1 with acc := Drive.atOrigin w old old}
  let t := (Division.round (A := Unit)).standalone
  let (n,cfg) ← observe t (fun | .inr () => true | _ => false) 100000 0
    (atPC t t.start (zone.here a) s)
  let read := fun r => get (t := t) cfg (loc r)
  let (z,_) ← PEJ3ScoreTape.readWord ⟨[], (read .output).left.reverse.drop past.length⟩
  let good := afterWord w den g S read &&
    decide (read .mass = a (reg .mass)) && decide (get (t := t) cfg (.inl .acc) = s.acc) &&
    decide (n ≤ budget w.2.length den.length g S)
  return (n,decodeSigned z,good)

#eval roundCheck (true,[false,true,true,true]) [false,true,true] 2 3
#eval roundCheck (true,[]) [true] 0 0
#eval roundCheck (false,[false,true]) [false,true] 1 1

def oneLane (k : Nat) (lane : Fin d) : Block (Aux A) :=
  (fromWeights k lane).thenDo Division.round

def oneCheck (lane : Fin 2) : Option (Nat × Int × Bool) := do
  let mem := zone.here (base (exampleGrid 3 1) 2 1 sampleScores)
  let t := (oneLane (A := Unit) 1 lane).standalone
  let (n,cfg) ← observe t (fun | .inr () => true | _ => false) 150000 0
    (atPC t t.start mem (work 2 1))
  let read := fun r => get (t := t) cfg (loc r)
  let num ← parkedWord (get (t := t) cfg (.inl .acc))
  let den ← parkedWord (read .mass)
  let (z,_) ← PEJ3ScoreTape.readWord ⟨[], (read .output).left.reverse.drop past.length⟩
  return (n,decodeSigned z,afterWord num den.2 3 1 read && decide (decodeSigned den = 26904401))

#eval oneCheck 0
#eval oneCheck 1

#guard roundCheck (true,[false,true,true,true]) [false,true,true] 2 3 == some (459,-2,true)
#guard roundCheck (true,[]) [true] 0 0 == some (55,0,true)
#guard roundCheck (false,[false,true]) [false,true] 1 1 == some (198,1,true)
#guard oneCheck 0 == some (12848,-3,true)
#guard oneCheck 1 == some (13420,6,true)

end Check
end Head
end CoconutDecember.PEJ3Installed

namespace CoconutDecember.PEJ3Installed

open Turing PETagFrames PEJ3PhysicalHorner PEJ3FixedTape
open PEJ3FixedStack.Multiply (Slot Control program)
open PEJ3ScoreTape (Cell Cursor encodeWord encodeRows)
open PEJ3ScoreBitInput (SignedWord)
open PEJ3WeightBitCost (hornerProduct hornerStep normalizedStep)
open PEJ3FixedStack.Physical (Represents)
open RewindTM (Runs)

set_option autoImplicit false
set_option maxHeartbeats 1400000

variable {A L : Type} [Fintype A] [DecidableEq A] [Fintype L]
open scoped Multiply Update Horner Scan
open Block (Exec)
open Move (read set)
open Weight (Ready Parked)
open PEJ3ScoreBitInput (decodeSigned)
open PEJ3WeightBitCost (normalizedStep_value)
open PEJ3ScoreTape (encodeWord_length encodeRows_cons)

namespace Head

open PEJ3FramedHeadBitTime PEJ3FramedHeadBitTime.TapeHead
open PEJ3PhysicalWeightStream (frameWeights)
open PEJ3BitSubtract (value)
open Dot.Ports (holds cap cost)
open Scan (rowsFront rowsEnd produced)
variable {n k d b : Nat} {f : FramedInput n k d}

namespace Lanes

open Projection (words factors common marker laneSum laneCost projected)
open Division (Zone answer budget)
open PEJ3BitAccumulation (numeratorOf massOf)

variable {g W : Nat}

open private Output.factorMass_eq from PEJ3FramedHeadBitTime

theorem factor_mass (f : FramedInput n k d) (b : Nat) (lane : Fin d) :
    massOf (factors f b lane) = ((scoreWeightWords f b).map value).sum :=
  Output.factorMass_eq _ _ ((scoreWeightWords_length f b).trans (Projection.length f lane).symm)

def readout (g : Nat) (w : SignedWord) : ℚ := (decodeSigned w : ℚ) / (2:ℚ)^g

def reference (f : FramedInput n k d) (b g : Nat) (lane : Fin d) : ℚ :=
  WeightedDot.referenceLane (List.ofFn f.rows) (scoreWeightWords f b) (common f)
    (List.replicate g ()) lane

theorem exact_answer (f : FramedInput n k d) (b g : Nat) (lane : Fin d) (w : SignedWord)
    (den : List Bool) (num : decodeSigned w = numeratorOf (factors f b lane))
    (mass : value den = ((scoreWeightWords f b).map value).sum) :
    readout g (answer w den g (common f)) = reference f b g lane := by
  have pos : 0 < value den := by rw [mass]; exact scoreWeightWords_mass_pos f b
  have mass' : value den = massOf (factors f b lane) := mass.trans (factor_mass f b lane).symm
  have pos' := mass' ▸ pos
  change _ = PEJ3BitAccumulation.readRows (factors f b lane)
    (List.replicate g ()) (List.replicate (common f) ())
  unfold readout answer
  unfold decodeSigned at num
  rw [PEJ3PhysicalGridDivision.floor_code _ _ _ _ _ pos,
    PEJ3BitAccumulation.readRows_spec _ _ _ pos',num,mass']
  simp only [List.length_replicate]

theorem budget_mono {p d p' d' : Nat} (g S : Nat) (hp : p ≤ p') (hd : d ≤ d') :
    budget p d g S ≤ budget p' d' g S := by
  rw [Division.budget_eq,Division.budget_eq]
  have mul := Nat.mul_le_mul (Nat.mul_le_mul_left 14 (Nat.add_le_add_right hp g))
    (Nat.add_le_add_right hd S)
  omega

def channel (k : Nat) (i : Fin d) : Block (Aux A) :=
  (laneSum k i).thenDo Division.round

def laneClock (f : FramedInput n k d) (W g : Nat) (i : Fin d) :=
  laneCost f i W + budget (cap W (n+1)) (cap W (n+1)) g (common f)

def bank (z : Zone) (a : Bank A) (old : List Cell) : Bank A :=
  z.here (put a .values ⟨[],old⟩)

omit [Fintype A] in
theorem stage (z : Zone) (a : Bank A) (old : List Cell) (c : Cursor) :
    put (bank z a old) .values c = z.here (put a .values c) := by
  funext j
  rcases j with _ | j | _
  · rfl
  · cases j <;> rfl
  · rfl

structure Inputs (f : FramedInput n k d) (b g W : Nat) (a : Bank A) (den : List Bool) where
  mp : List Cell
  mt : List Cell
  gt : List Cell
  st : List Cell
  wt : List Cell
  cache : a (reg .cache) = f.cacheEnd
  grid : a (reg .grid) = marker 0 g gt
  birth : a (reg .common) = marker 0 (common f) st
  mass : a (reg .mass) = Drive.atOrigin (false,den) mp mt
  weightsAt : a weights = rowsFront (frameWeights (scoreWeightWords f b)) [] wt
  eq : value den = ((scoreWeightWords f b).map value).sum
  denWidth : den.length ≤ cap W (n+1)
  wWidth : ∀ w ∈ scoreWeightWords f b, w.length ≤ W
  vWidth : ∀ i, ∀ v ∈ words f i, v.2.length ≤ W

variable {a : Bank A} {den : List Bool} (u : Inputs f b g W a den)
include u

theorem channel_exec (z : Zone) (s : Drive.State) (old : List Cell) (lane : Fin d) (ready : Ready s) :
    ∃ (last : Drive.State) (z' : Zone) (w : SignedWord), Ready last ∧ last.source = s.source ∧ z'.out = Zone.append w z.out ∧
      w.2.length ≤ cap W (n+1)+g+1 ∧ readout g w = reference f b g lane ∧
      (channel k lane).Exec (file (bank z a old) s)
        (file (bank z' a (projected f lane old).right) last) (laneClock f W g lane) := by
  obtain ⟨last,num,held,width,eq,src,run⟩ :=
    Projection.lane_run (bank z a old) s f lane b W u.st old u.wt
      u.cache u.birth rfl u.weightsAt u.wWidth (u.vWidth lane) ready
  rw [stage] at run
  have pos : 0 < value den := by rw [u.eq]; exact scoreWeightWords_mass_pos f b
  obtain ⟨wide,trial,_,_,out,bound,result⟩ := Division.round_exec z (put a .values (projected f lane old))
    last num den g (common f) u.mp u.mt u.gt u.st held u.mass u.grid u.birth pos
  exact ⟨last,_,_,held.1,src,out,bound.trans (by omega),exact_answer f b g lane num den eq u.eq,
    run.thenDo (result.weaken (budget_mono g (common f) width u.denWidth))⟩

def channels (k : Nat) : List (Fin d) → Block (Aux A)
  | [] => Block.atom (.jump ())
  | i::is => (channel k i).thenDo (channels k is)

def channelsClock (f : FramedInput n k d) (W g : Nat) : List (Fin d) → Nat
  | [] => 1
  | i::is => laneClock f W g i + channelsClock f W g is

theorem channels_exec (z : Zone) (s : Drive.State) (old : List Cell) (lanes : List (Fin d))
    (ready : Ready s) :
    ∃ (last : Drive.State) (z' : Zone) (out : List SignedWord) (rest : List Cell),
      Ready last ∧ last.source = s.source ∧
      z'.out = Move.write (encodeRows out) z.out.left z.out.right ∧
      out.length = lanes.length ∧ (∀ w ∈ out, w.2.length ≤ cap W (n+1)+g+1) ∧
      out.map (readout g) = lanes.map (reference f b g) ∧
      (channels k lanes).Exec (file (bank z a old) s)
        (file (bank z' a rest) last) (channelsClock f W g lanes) := by
  induction lanes generalizing z s old with
  | nil =>
    refine ⟨s,z,[],old,ready,rfl,?_,rfl,by simp,rfl,Block.atom_exec _ _⟩
    simp [Move.write,encodeRows]
  | cons i is ih =>
    obtain ⟨mid,t,w,ok,src,one,width,value,run⟩ := channel_exec u z s old i ready
    obtain ⟨last,l,ws,rest,valid,src',more,len,sizes,values,next⟩ :=
      ih t mid (projected f i old).right ok
    refine ⟨last,l,w::ws,rest,valid,src'.trans src,?_,by simp [len],?_,?_,run.thenDo next⟩
    · rw [more,one,Zone.append,Move.join_write,encodeRows_cons]
    · exact List.forall_mem_cons.mpr ⟨width,sizes⟩
    · rw [List.map_cons,List.map_cons,value,values]

#print axioms exact_answer
#print axioms channel_exec
#print axioms channels_exec

omit u

open PEJ3BirthValueTape (encodeBirth)
open Move (write)

def header : Block (Aux A) :=
  (Move.copyTail (loc .grid) (loc .output)).thenDo (Move.home (loc .grid))

def close : Block (Aux A) :=
  (Move.emit (loc .output) .endRows).thenDo (Move.home (loc .output))

def output (z : Zone) (c : Cursor) : Zone := {z with out := c}

omit [Fintype A] in
theorem change_output (z : Zone) (s : Drive.State) (old : List Cell) (c : Cursor) :
    set (file (bank z a old) s) (loc .output) c = file (bank (output z c) a old) s := by
  unfold loc
  rw [Move.set_aux]
  congr 1
  funext j
  rcases j with _ | j | _
  · rfl
  · cases j <;> rfl
  · rfl

theorem header_exec (z : Zone) (s : Drive.State) (old gt : List Cell)
    (grid : a (reg .grid) = marker 0 g gt) :
    let c := write (encodeBirth g) z.out.left z.out.right
    header.Exec (file (bank z a old) s)
      (file (bank (output z c) a old) s) (4*g+5) := by
  let p : Move.Name (Aux A) := loc .grid
  let q : Move.Name (Aux A) := loc .output
  have ne : p ≠ q := by simp [p,q,loc,reg]
  let x := file (bank z a old) s
  have src : read x p = ⟨[],encodeBirth g++gt⟩ := by
    unfold x p loc
    rw [Move.read_aux]
    change a (reg .grid) = _
    simp [grid,marker,Projection.ones,encodeBirth]
  have copy := Move.copyTail_exec ne (List.replicate g true) [] gt z.out.left z.out.right
    (x := x) (by simpa [encodeBirth] using src) rfl
  simp only [List.map_replicate,List.length_replicate,List.append_nil] at copy
  let c := write (encodeBirth g) z.out.left z.out.right
  let y := set (set x p ⟨(encodeBirth g).reverse,gt⟩) q c
  have back := Move.home_exec (x := y) (p := p) (encodeBirth g) gt
    (by unfold y; rw [Move.away _ _ ne,Move.at_set])
  have run := copy.thenDo back
  have reset : set y p ⟨[],encodeBirth g ++ gt⟩ = set x q c := by
    unfold y
    rw [Move.swap _ _ _ ne.symm,Move.reset,Move.current src]
  rw [reset] at run
  unfold q x at run
  rw [change_output] at run
  exact run.weaken (by simp [encodeBirth]; omega)

def closing (z : Zone) (body junk : List Cell) :=
  output z ⟨[],body ++ .endRows::junk.drop (body.length+1)⟩

theorem close_exec (a : Bank A) (z : Zone) (s : Drive.State) (old body junk : List Cell)
    (atEnd : z.out = write body [] junk) :
    close.Exec (file (bank z a old) s) (file (bank (closing z body junk) a old) s)
      (2*body.length+4) := by
  let x := file (bank z a old) s
  have open' := Move.emit_exec (x := x) (p := loc .output)
    .endRows body.reverse (junk.drop body.length) (by
      unfold x loc
      rw [Move.read_aux]
      change z.out = _
      simp [atEnd,write])
  let y := set x (loc .output) ⟨.endRows::body.reverse,(junk.drop body.length).tail⟩
  have back := Move.home_exec (x := y) (p := loc .output) (body++[.endRows])
    (junk.drop (body.length+1)) (by
      unfold y
      rw [Move.at_set]
      simp [← List.drop_one,List.drop_drop])
  have all := open'.thenDo back
  unfold y x at all
  rw [Move.reset,change_output,List.append_assoc,List.singleton_append,
    List.length_append,List.length_singleton] at all
  exact all.weaken (by omega)

def all (k d : Nat) : Block (Aux A) :=
  (header.thenDo (channels k (List.finRange d))).thenDo close

def bodyBound (n d g W : Nat) := g+1+d*(cap W (n+1)+g+1+2)

def clock (f : FramedInput n k d) (W g : Nat) :=
  4*g+5+channelsClock f W g (List.finRange d)+(2*bodyBound n d g W+4)

def body (g : Nat) (out : List SignedWord) := encodeBirth g ++ encodeRows out
def front (g : Nat) (out : List SignedWord) (junk : List Cell) : Cursor :=
  ⟨[],body g out ++ .endRows::junk.drop ((body g out).length+1)⟩

theorem consume (g : Nat) (out : List SignedWord) (junk : List Cell) :
    Output.readFrame out.length (front g out junk) =
      some ⟨g,out,⟨(body g out).reverse,.endRows::junk.drop ((body g out).length+1)⟩,
        (body g out).length⟩ := by
  have spec := Output.readFrame_framed (List.replicate g ()) out []
    (junk.drop ((body g out).length+1))
  simpa [Output.frameCells,front,body] using spec

include u in
theorem all_exec (z : Zone) (s : Drive.State) (old junk : List Cell)
    (free : z.out = ⟨[],junk⟩) (ready : Ready s) :
    ∃ (last : Drive.State) (z' : Zone) (out : List SignedWord) (rest : List Cell),
      Ready last ∧ last.source = s.source ∧ z'.out = front g out junk ∧ out.length = d ∧
      (∀ w ∈ out, w.2.length ≤ cap W (n+1)+g+1) ∧
      out.map (readout g) = List.ofFn (reference f b g) ∧
      (all k d).Exec (file (bank z a old) s)
        (file (bank z' a rest) last) (clock f W g) := by
  let first := output z (write (encodeBirth g) z.out.left z.out.right)
  have open' := header_exec z s old u.gt u.grid
  obtain ⟨last,l,out,rest,ok,src,lastOut,len,sizes,values,run⟩ :=
    channels_exec u first s old (List.finRange d) ready
  change l.out = write (encodeRows out) (write (encodeBirth g) z.out.left z.out.right).left
    (write (encodeBirth g) z.out.left z.out.right).right at lastOut
  rw [Move.join_write,free] at lastOut
  rw [List.length_finRange] at len
  have finish := close_exec a l last rest (body g out) junk lastOut
  have bound : (body g out).length ≤ bodyBound n d g W := by
    have sz := Dot.Ports.words_length out sizes
    rw [len] at sz
    simp [body,bodyBound,encodeBirth]
    omega
  have result := (open'.thenDo run).thenDo finish
  refine ⟨last,closing l (body g out) junk,out,rest,ok,src,rfl,len,sizes,?_,
    result.weaken (by unfold clock; omega)⟩
  rw [List.ofFn_eq_map]
  exact values

#print axioms all_exec
#print axioms consume

end Lanes
end Head
end CoconutDecember.PEJ3Installed

namespace CoconutDecember.PEJ3Installed

open Turing PETagFrames PEJ3PhysicalHorner PEJ3FixedTape
open PEJ3FixedStack.Multiply (Slot Control program)
open PEJ3ScoreTape (Cell Cursor encodeWord encodeRows)
open PEJ3ScoreBitInput (SignedWord)
open PEJ3WeightBitCost (hornerProduct hornerStep normalizedStep)
open PEJ3FixedStack.Physical (Represents)
open RewindTM (Runs)

set_option autoImplicit false
set_option maxHeartbeats 1400000

variable {A L : Type} [Fintype A] [DecidableEq A] [Fintype L]
open scoped Multiply Update Horner Scan
open Block (Exec)
open Move (read set)
open Weight (Ready Parked)
open PEJ3ScoreBitInput (decodeSigned)
open PEJ3WeightBitCost (normalizedStep_value)
open PEJ3ScoreTape (encodeWord_length encodeRows_cons)

namespace Head

open PEJ3FramedHeadBitTime PEJ3FramedHeadBitTime.TapeHead
open PEJ3PhysicalWeightStream (frameWeights)
open PEJ3BitSubtract (value)
open Dot.Ports (holds cap cost)
open Scan (rowsFront rowsEnd produced)
variable {n k d b : Nat} {f : FramedInput n k d}

namespace Prepared

open Projection (words factors common marker laneSum laneCost projected)
open Division (Zone)
open Lanes (bank readout reference front)

variable {W g : Nat}

/-- Start with a completely unrestricted auxiliary file, overlay
the divisor work zone and open a blank left half for value staging. -/
def externalBank (z : Zone) (a : Role ⊕ A → Cursor) (old : List Cell) : Role ⊕ A → Cursor :=
  fun i => bank z (fun | .inr j => a j | _ => ⟨[],[]⟩) old (.inr i)

def block (k d : Nat) : Block (Aux A) := scanMass.thenDo (Lanes.all k d)

def total (u : Scan.Window f b) (W g : Nat) := scanClock u + Lanes.clock f W g

def saved (a : Role ⊕ A → Cursor) (u : Scan.Window f b) (e : Edges)
    (mp mt : List Cell) (den : List Bool) :=
  storeMass (scanned a u e) mp mt (false,den)

omit [Fintype A] in
theorem withZone (z : Zone) (a : Role ⊕ A → Cursor) (old : List Cell)
    (u : Scan.Window f b) (e : Edges) (mp mt : List Cell) (den : List Bool) :
    saved (externalBank z a old) u e mp mt den = bank z (saved a u e mp mt den) old := by
  funext i
  rcases i with j | i | _
  · cases j <;> rfl
  · cases i <;> rfl
  · rfl

structure Base (f : FramedInput n k d) (b g W : Nat) (u : Scan.Window f b)
    (a : Role ⊕ A → Cursor) (s : Drive.State) (z : Zone) where
  tp : List Cell
  tt : List Cell
  mp : List Cell
  mt : List Cell
  gt : List Cell
  st : List Cell
  junk : List Cell
  ready : Ready s
  table : s.source = PEJ3PhysicalCoeffSeek.tableCursor u.coeffs tp tt
  blank : a (.inl .mass) = ⟨mp,.origin::mt⟩
  cache : a (.inl .cache) = f.cacheEnd
  grid : a (.inl .grid) = marker 0 g gt
  birth : a (.inl .common) = marker 0 (common f) st
  free : z.out = ⟨[],junk⟩
  above : u.c*u.B^2 ≤ W
  width : ∀ i, ∀ v ∈ words f i, v.2.length ≤ W

structure Result where
  last : Drive.State
  work : Zone
  out : List SignedWord
  den : List Bool
  rest : List Cell

variable {u : Scan.Window f b} {a : Role ⊕ A → Cursor} {s : Drive.State} {z : Zone}
variable (x : Base f b g W u a s z) (e : Edges) (old : List Cell)

def Base.start (_x : Base f b g W u a s z) (e : Edges) (old : List Cell) :=
  beginScan (externalBank z a old) u e

def Base.finish (x : Base f b g W u a s z) (e : Edges) (r : Result) :=
  bank r.work (saved a u e x.mp x.mt r.den) r.rest

structure Recovered (r : Result) : Prop where
  ready : Ready r.last
  source : r.last.source = s.source
  cache : x.finish e r (reg .cache) = f.cacheEnd
  weightsAt : x.finish e r weights = rowsFront u.weightImage [] (wTail u e)
  grid : x.finish e r (reg .grid) = marker 0 g x.gt
  birth : x.finish e r (reg .common) = marker 0 (common f) x.st
  mass : x.finish e r (reg .mass) = Drive.atOrigin (false,r.den) x.mp (x.mt.drop (r.den.length+2))
  eq : value r.den = ((scoreWeightWords f b).map value).sum
  positive : 0 < value r.den
  denWidth : r.den.length ≤ cap W (n+1)
  output : x.finish e r (reg .output) = front g r.out x.junk
  length : r.out.length = d
  width : ∀ w ∈ r.out, w.2.length ≤ cap W (n+1)+g+1
  outside : ∀ i : A, x.finish e r (.inr (.inr i)) = a (.inr i)

/-- One scan and one mass accumulation, followed by all channels in
order. The cache includes the current row. No prescribed successful
execution, witness clock, sign bit or computed operand enters here. -/
theorem run :
    ∃ r : Result, Recovered x e r ∧ r.out.map (readout g) = List.ofFn (reference f b g) ∧
      (block k d).Exec (file (x.start e old) s) (file (x.finish e r) r.last) (total u W g) := by
  obtain ⟨mid,den,held,width,eq,pos,src,scan⟩ := scan_mass (externalBank z a old) u e s
    x.tp x.tt x.mp x.mt x.ready x.table x.blank
  have size : den.length ≤ cap W (n+1) := by
    have le := x.above
    unfold cap at width ⊢
    omega
  let mem := saved a u e x.mp x.mt den
  let args : Lanes.Inputs f b g W mem den := {
    mp := x.mp, mt := x.mt.drop (den.length+2), gt := x.gt, st := x.st, wt := wTail u e
    cache := x.cache, grid := x.grid, birth := x.birth, mass := rfl, weightsAt := rfl
    eq := eq, denWidth := size, wWidth := fun _ h => (u.word_width _ h).trans x.above
    vWidth := x.width }
  obtain ⟨last,work,out,rest,good,source,output,len,width',values,lanes⟩ :=
    Lanes.all_exec args z mid old x.junk x.free held.1
  change scanMass.Exec (file (x.start e old) s)
    (file (saved (externalBank z a old) u e x.mp x.mt den) mid) (scanClock u) at scan
  rw [withZone] at scan
  let r : Result := ⟨last,work,out,den,rest⟩
  exact ⟨r,⟨good,source.trans src,x.cache,rfl,x.grid,x.birth,rfl,eq,pos,size,output,
    len,width',fun _ => rfl⟩,values,scan.thenDo lanes⟩

#print axioms run

def prescribed (f : FramedInput n k d) (τ V : ℚ) : Fin d → ℚ :=
  J3.rationalHead J2.rationalExp τ V
    (fun j => f.scale * J3.rationalDot f.query (f.stored j).key) (fun j => (f.stored j).value)

theorem represented_grid (f : FramedInput n k d) :
    ∀ i, PEJ3ScoreBits.OnKVGrid (f.birth i) (f.stored i) :=
  fun i => ⟨fun l => ⟨decodeSigned ((f.rows i).keys l),((f.represented i).2.1 l).symm⟩,
    fun l => ⟨decodeSigned ((f.rows i).values l),((f.represented i).2.2 l).symm⟩⟩

theorem reference_eq (f : FramedInput n k d) (τ V : ℚ)
    (hb : b = J3.exponentialBits (n+1) τ V) (hg : g = J5.vectorBits d τ) :
    reference f b g = prescribed f τ V := by
  unfold prescribed
  rw [← PEJ3ScoreInput.replayStored_eq _ _ _ _ _ _ (represented_grid f)]
  subst b
  funext lane
  exact referenceLane_replayStored f τ V (List.replicate g ()) (by simpa using hg) lane

def Result.report (r : Result) (g : Nat) (junk : List Cell) : Output.Read :=
  ⟨g,r.out,⟨(Lanes.body g r.out).reverse,.endRows::junk.drop ((Lanes.body g r.out).length+1)⟩,
    (Lanes.body g r.out).length⟩

/-- The decoder of the physical output tape gets the ordered head,
with exactly one final grid rounding per coordinate. The external
ports and the complete frozen KV are restored. -/
theorem installed_runs (τ V : ℚ)
    (hb : b = J3.exponentialBits (n+1) τ V) (hg : g = J5.vectorBits d τ)
    (t : Table (Aux A) L) (pc : (block (A := A) k d).Label ↪ L) (ret : L)
    (put : (block k d).Installed t pc ret) :
    ∃ (r : Result) (ticks : Nat), Recovered x e r ∧
      Output.readFrame d (x.finish e r (reg .output)) = some (r.report g x.junk) ∧
      r.out.map (readout g) = List.ofFn (prescribed f τ V) ∧ ticks ≤ total u W g ∧
      Runs (machine t).step (atPC t (pc (block k d).entry) (x.start e old) s)
        (atPC t ret (x.finish e r) r.last) ticks := by
  obtain ⟨r,ok,eq,exec⟩ := run x e old
  obtain ⟨ticks,paid,trace⟩ := exec L t pc ret put
  rw [point_file,point_file] at trace
  rw [reference_eq f τ V hb hg] at eq
  refine ⟨r,ticks,ok,?_,eq,paid,trace⟩
  rw [ok.output]
  have read := Lanes.consume g r.out x.junk
  rw [ok.length] at read
  exact read

theorem standalone_runs (τ V : ℚ)
    (hb : b = J3.exponentialBits (n+1) τ V) (hg : g = J5.vectorBits d τ) :
    let t := (block (A := A) k d).standalone
    ∃ (r : Result) (ticks : Nat), Recovered x e r ∧
      Output.readFrame d (x.finish e r (reg .output)) = some (r.report g x.junk) ∧
      r.out.map (readout g) = List.ofFn (prescribed f τ V) ∧ ticks ≤ total u W g ∧
      Runs (machine t).step (atPC t t.start (x.start e old) s)
        (atPC t (.inr ()) (x.finish e r) r.last) ticks :=
  installed_runs x e old τ V hb hg _ _ _ (block k d).standalone_installed

#print axioms reference_eq
#print axioms installed_runs
#print axioms standalone_runs

end Prepared
end Head
end CoconutDecember.PEJ3Installed

namespace CoconutDecember.PEJ3Installed

open Turing PETagFrames PEJ3PhysicalHorner PEJ3FixedTape
open PEJ3FixedStack.Multiply (Slot Control program)
open PEJ3ScoreTape (Cell Cursor encodeWord encodeRows)
open PEJ3ScoreBitInput (SignedWord)
open PEJ3WeightBitCost (hornerProduct hornerStep normalizedStep)
open PEJ3FixedStack.Physical (Represents)
open RewindTM (Runs)

set_option autoImplicit false
set_option maxHeartbeats 1400000

variable {A L : Type} [Fintype A] [DecidableEq A] [Fintype L]
open scoped Multiply Update Horner Scan
open Block (Exec)
open Move (read set)
open Weight (Ready Parked)
open PEJ3ScoreBitInput (decodeSigned)
open PEJ3WeightBitCost (normalizedStep_value)
open PEJ3ScoreTape (encodeWord_length encodeRows_cons)

namespace Head

open PEJ3FramedHeadBitTime PEJ3FramedHeadBitTime.TapeHead
open PEJ3PhysicalWeightStream (frameWeights)
open PEJ3BitSubtract (value)
open Dot.Ports (holds cap cost)
open Scan (rowsFront rowsEnd produced)
variable {n k d b : Nat} {f : FramedInput n k d}

namespace Prepared

open Projection (words factors common marker laneSum laneCost projected)
open Division (Zone)
open Lanes (bank readout reference front)

variable {W g : Nat}

namespace Cost
open Dot.Ports (words_length cost_bound)
open PEJ3CacheValueProjection (CacheRow)

variable {u : Scan.Window f b} {J c : Nat}

def span (J B : Nat) := J*B^2
def quad (J B : Nat) := J^2*B^4

/-- One linear input envelope covers raw cache magnitudes, birth
precision and output-grid length. The Taylor bound is from Window. -/
structure Widths (u : Scan.Window f b) (g J field : Nat) : Prop where
  count : n+1 ≤ J
  grid : g ≤ field*u.B
  birth : ∀ i, f.birth i ≤ field*u.B
  key : ∀ i l, ((f.rows i).keys l).2.length ≤ field*u.B
  val : ∀ i l, ((f.rows i).values l).2.length ≤ field*u.B

def factor (u : Scan.Window f b) (field : Nat) := u.c + 2*field
def width (u : Scan.Window f b) (field : Nat) := factor u field * u.B^2
def record (k d c : Nat) := c+1+k*(c+2)+d*(c+2)
def buf (c : Nat) := 3*c+1
def dot (c : Nat) := 30*c^2+133*c+146
def divide (c : Nat) := 14*(buf c+c)^2+41*(buf c+c)+47
def lane (k d c : Nat) :=
  4*record k d c+(4*c+10)+4*(c+2)+7+dot c+divide c
def scan (u : Scan.Window f b) (c : Nat) :=
  Scan.Inputs.cost u.s u.c u.m + 2 + (2*(c+2)+3) + dot c + (4*buf c+15)
def channels (k d c : Nat) :=
  4*c+5+(d*lane k d c+1)+(2*(c+1+d*(buf c+c+3))+4)
def constant (u : Scan.Window f b) (field : Nat) :=
  scan u (factor u field) + channels k d (factor u field)

variable {field : Nat} (h : Widths u g J field)
namespace Widths
include h

theorem hJ : 1 ≤ J := (show 1 ≤ n+1 by omega).trans h.count

theorem big : 1 ≤ span J u.B :=
  one_le_mul_of_one_le_of_one_le h.hJ (one_le_pow₀ u.positive)

omit h in
theorem j_le (u : Scan.Window f b) (J : Nat) : J ≤ span J u.B := by
  exact Nat.le_mul_of_pos_right _ (by have := u.positive; positivity)

omit h in
theorem square (u : Scan.Window f b) (J : Nat) : span J u.B ≤ quad J u.B := by
  have e : quad J u.B = (span J u.B)^2 := by unfold quad span; ring
  rw [e]
  exact Nat.le_self_pow (by decide) _

theorem one : 1 ≤ quad J u.B := h.big.trans (square u J)

theorem common_le : common f ≤ field*u.B := PEJ3ScoreInput.common_le_of_birth_le f.birth h.birth

omit h in
theorem roomy (u : Scan.Window f b) (field : Nat) : 2*(field*u.B) ≤ width u field := by
  rw [width,factor,← Nat.mul_assoc]
  exact Nat.mul_le_mul (Nat.le_add_left _ _) (Nat.le_self_pow (by decide) _)

omit h in
theorem field_le (u : Scan.Window f b) (field : Nat) : field*u.B ≤ width u field := by have := (roomy u field); omega

omit h in
theorem above (u : Scan.Window f b) (field : Nat) : u.c*u.B^2 ≤ width u field :=
  Nat.mul_le_mul_right _ (Nat.le_add_right _ _)

theorem padded (i : Fin d) : ∀ v ∈ words f i, v.2.length ≤ width u field := by
  have hh : ∀ r ∈ List.ofFn f.rows, (r.values i).2.length ≤ field*u.B := by
    intro r hr
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hr
    exact h.val j i
  intro v hv
  have x := WeightedDot.paddedLane_width i (List.ofFn f.rows) (common f) (field*u.B) hh v hv
  have := h.common_le
  have := (roomy u field)
  omega

theorem size : width u field ≤ factor u field * span J u.B := by
  unfold width span
  exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ h.hJ)

theorem buffer : cap (width u field) (n+1) ≤ buf (factor u field)*span J u.B := by
  have x := h.count.trans (j_le u J)
  have y := h.size
  unfold cap buf
  rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc]
  omega

theorem times (C : Nat) {M : Nat} (le : M ≤ C*u.B^2) : (n+1)*M ≤ C*span J u.B := by
  exact (Nat.mul_le_mul h.count le).trans_eq (by unfold span; ring)

theorem timesPlus (i j : Nat) :
    (n+1)*(i*width u field+j) ≤ (i*factor u field+j)*span J u.B := by
  apply h.times
  rw [Nat.add_mul,Nat.mul_assoc]
  exact Nat.add_le_add le_rfl (Nat.le_mul_of_pos_right _ (by have := u.positive; positivity))

theorem cache : f.cells.length ≤ record k d (factor u field)*span J u.B := by
  let w := width u field
  have keys : ∀ r ∈ List.ofFn f.rows, ∀ i, (r.keys i).2.length ≤ w := by
    intro r hr i
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hr
    exact (h.key j i).trans (field_le u field)
  have vals : ∀ r ∈ List.ofFn f.rows, ∀ i, (r.values i).2.length ≤ w := by
    intro r hr i
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hr
    exact (h.val j i).trans (field_le u field)
  have cells := WeightedDot.cacheWidth_bound (List.ofFn f.rows) (common f) w w
    (Projection.birth_le f) keys vals
  rw [List.length_ofFn] at cells
  refine cells.trans (h.times _ ?_)
  have hh := h.common_le.trans (field_le u field)
  have wide : 1 ≤ u.B^2 := one_le_pow₀ u.positive
  have le : w+2 ≤ (factor u field+2)*u.B^2 := by
    unfold w width
    rw [Nat.add_mul]
    omega
  unfold record
  rw [Nat.add_mul,Nat.add_mul,Nat.add_mul,Nat.one_mul,Nat.mul_assoc k,Nat.mul_assoc d]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hh wide)
    (Nat.mul_le_mul_left k le)) (Nat.mul_le_mul_left d le)

theorem words_len (i : Fin d) :
    (encodeRows (words f i)).length ≤ (factor u field+2)*span J u.B := by
  have e := words_length _ (h.padded i)
  rw [Projection.length] at e
  exact e.trans (by simpa using h.timesPlus 1 2)

theorem weights_len : u.weightImage.length ≤ (factor u field+2)*span J u.B := by
  have hw := Dot.Ports.signed_width (scoreWeightWords f b)
    (W := width u field) (fun w hw => (u.word_width w hw).trans (above u field))
  have e := words_length _ hw
  rw [Dot.Ports.signed,List.length_map,scoreWeightWords_length] at e
  exact e.trans (by simpa using h.timesPlus 1 2)

theorem divide_time :
    Division.budget (cap (width u field) (n+1)) (cap (width u field) (n+1)) g (common f) ≤
      divide (factor u field) * quad J u.B := by
  let c := factor u field
  let C := buf c+c
  have bound : cap (width u field) (n+1) + width u field ≤ C * span J u.B := by
    unfold C
    rw [Nat.add_mul]
    exact Nat.add_le_add h.buffer h.size
  have p := (Nat.add_le_add_left (h.grid.trans (field_le u field)) (cap (width u field) (n+1))).trans bound
  have d' := (Nat.add_le_add_left (h.common_le.trans (field_le u field)) (cap (width u field) (n+1))).trans bound
  have cross := Nat.mul_le_mul (Nat.mul_le_mul_left 14 p) d'
  rw [show 14*(C*span J u.B)*(C*span J u.B) = 14*C^2*quad J u.B by unfold span quad; ring] at cross
  have top := p.trans (Nat.mul_le_mul_left _ (square u J))
  have bot := d'.trans (Nat.mul_le_mul_left _ (square u J))
  have := h.one
  rw [Division.budget_eq]
  change _ ≤ (14*C^2+41*C+47)*quad J u.B
  rw [Nat.add_mul,Nat.add_mul,Nat.mul_assoc 41]
  omega

theorem lane_time (i : Fin d) :
    Lanes.laneClock f (width u field) g i ≤ lane k d (factor u field) * quad J u.B := by
  let c := factor u field
  have e := (h.cache).trans (Nat.mul_le_mul_left _ (square u J))
  have v := (h.words_len i).trans (Nat.mul_le_mul_left _ (square u J))
  have m := (Nat.mul_le_mul_left (n+1) (Nat.add_le_add_right
    (Nat.mul_le_mul_left 4 (h.common_le.trans (field_le u field))) 10)).trans
      ((h.timesPlus 4 10).trans (Nat.mul_le_mul_left _ (square u J)))
  have a : cost (width u field) (n+1) ≤ dot c * quad J u.B :=
    cost_bound u.positive h.hJ le_rfl h.count
  have b' := h.divide_time
  have := h.one
  unfold Lanes.laneClock laneCost Projection.clock Projection.fee lane
  rw [show (4*record k d c + (4*c+10) + 4*(c+2)+7 + dot c + divide c)*quad J u.B =
    4*(record k d c * quad J u.B) + (4*c+10)*quad J u.B + 4*((c+2)*quad J u.B) +
      7*quad J u.B + dot c*quad J u.B + divide c*quad J u.B by ring]
  unfold c at a ⊢
  omega

theorem lanes_time (is : List (Fin d)) :
    Lanes.channelsClock f (width u field) g is ≤
      (is.length*lane k d (factor u field)+1)*quad J u.B := by
  induction is with
  | nil => simpa [Lanes.channelsClock] using h.one
  | cons i is ih =>
    rw [Lanes.channelsClock,List.length_cons,Nat.add_mul is.length 1,one_mul,
      show ∀ a b : Nat, a+b+1 = b+(a+1) by intros; omega,Nat.add_mul]
    exact Nat.add_le_add (h.lane_time i) ih

theorem channels_time :
    Lanes.clock f (width u field) g ≤ channels k d (factor u field)*quad J u.B := by
  let c := factor u field
  let T := quad J u.B
  have grid : g ≤ c*T := (h.grid.trans (field_le u field)).trans
    (h.size.trans (Nat.mul_le_mul_left _ (square u J)))
  have size : cap (width u field) (n+1) ≤ buf c*T :=
    h.buffer.trans (Nat.mul_le_mul_left _ (square u J))
  have inner : cap (width u field) (n+1)+g+1+2 ≤ (buf c+c+3)*T := by
    have one : 1 ≤ T := h.one
    rw [Nat.add_mul,Nat.add_mul]
    omega
  have body : Lanes.bodyBound n d g (width u field) ≤ (c+1+d*(buf c+c+3))*T := by
    unfold Lanes.bodyBound
    rw [Nat.add_mul,Nat.add_mul,one_mul,Nat.mul_assoc d]
    exact Nat.add_le_add (Nat.add_le_add grid h.one) (Nat.mul_le_mul_left _ inner)
  have list := h.lanes_time (List.finRange d)
  rw [List.length_finRange] at list
  have head : 4*g+5 ≤ (4*c+5)*T := by
    rw [Nat.add_mul,Nat.mul_assoc]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ grid) (Nat.le_mul_of_pos_right _ h.one)
  have close : 2*Lanes.bodyBound n d g (width u field)+4 ≤
      (2*(c+1+d*(buf c+c+3))+4)*T := by
    rw [Nat.add_mul,Nat.mul_assoc]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ body) (Nat.le_mul_of_pos_right _ h.one)
  unfold channels
  rw [Nat.add_mul,Nat.add_mul]
  exact Nat.add_le_add (Nat.add_le_add head list) close

theorem scan_time : scanClock u ≤ scan u (factor u field)*quad J u.B := by
  let H := Scan.Inputs.cost u.s u.c u.m
  let T := quad J u.B
  let c := factor u field
  have time : u.clock ≤ (H+2)*T := by
    have small : n+1 ≤ J^2 := h.count.trans (Nat.le_self_pow (by decide) _)
    have top : (n+1)*(H*u.B^4) ≤ H*T :=
      (Nat.mul_le_mul_right _ small).trans_eq (by unfold T quad; ring)
    rw [Nat.add_mul]
    exact Nat.add_le_add top (Nat.le_mul_of_pos_right _ h.one)
  have stream : 2*(u.weightImage.length+1)+1 ≤ (2*(c+2)+3)*T := by
    have e : u.weightImage.length ≤ (c+2)*T :=
      h.weights_len.trans (Nat.mul_le_mul_left _ (square u J))
    have one : 1 ≤ T := h.one
    rw [Nat.add_mul,Nat.mul_assoc]
    omega
  have sums : cost (u.c*u.B^2) (n+1) ≤ dot c*T :=
    cost_bound u.positive h.hJ (above u field) h.count
  have copy : 4*cap (u.c*u.B^2) (n+1)+15 ≤ (4*buf c+15)*T := by
    have bound : cap (u.c*u.B^2) (n+1) ≤ cap (width u field) (n+1) :=
      Nat.add_le_add_right (Nat.mul_le_mul_left _ (above u field)) _
    have size : cap (u.c*u.B^2) (n+1) ≤ buf c*T :=
      (bound.trans h.buffer).trans (Nat.mul_le_mul_left _ (square u J))
    rw [Nat.add_mul,Nat.mul_assoc]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ size) (Nat.le_mul_of_pos_right _ h.one)
  unfold scan scanClock massClock
  rw [← Nat.add_assoc, Nat.add_mul, Nat.add_mul, Nat.add_mul]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add time stream) sums) copy

theorem total_time : total u (width u field) g ≤ constant u field * (J^2*u.B^4) := by
  rw [constant,Nat.add_mul]
  exact Nat.add_le_add h.scan_time h.channels_time

theorem row_time : total u (width u field) g ≤ constant u field * (J*u.B^5+J^3*u.B^4) := by
  have e : J^2 ≤ J^3 := Nat.pow_le_pow_right h.hJ (by decide)
  exact h.total_time.trans (Nat.mul_le_mul_left _ ((Nat.mul_le_mul_right _ e).trans
    (Nat.le_add_left _ _)))

#print axioms scan_time
#print axioms lane_time
#print axioms total_time
#print axioms row_time
end Widths
end Cost

/-- Every non-size input predicate in Base is a port layout. Both
size obligations for the lanes are derived here from per-field
bounds and the window's proven Horner emission bound. -/
def layout (u : Scan.Window f b) (g J field : Nat) (sizes : Cost.Widths u g J field)
    (a : Role ⊕ A → Cursor) (s : Drive.State) (z : Zone)
    (tp tt mp mt gt st junk : List Cell)
    (ready : Ready s) (table : s.source = PEJ3PhysicalCoeffSeek.tableCursor u.coeffs tp tt)
    (blank : a (.inl .mass) = ⟨mp,.origin::mt⟩) (cache : a (.inl .cache) = f.cacheEnd)
    (grid : a (.inl .grid) = marker 0 g gt) (birth : a (.inl .common) = marker 0 (common f) st)
    (free : z.out = ⟨[],junk⟩) :
    Base f b g (Cost.width u field) u a s z :=
  ⟨tp,tt,mp,mt,gt,st,junk,ready,table,blank,cache,grid,birth,free,
    Cost.Widths.above u field,sizes.padded⟩

variable {u : Scan.Window f b} {a : Role ⊕ A → Cursor} {s : Drive.State} {z : Zone}
variable (e : Edges) (old : List Cell)

theorem charged_runs (J field : Nat) (sizes : Cost.Widths u g J field)
    (x : Base f b g (Cost.width u field) u a s z)
    (τ V : ℚ) (hb : b = J3.exponentialBits (n+1) τ V) (hg : g = J5.vectorBits d τ)
    (t : Table (Aux A) L) (pc : (block (A := A) k d).Label ↪ L) (ret : L)
    (put : (block k d).Installed t pc ret) :
    ∃ (r : Result) (ticks : Nat), Recovered x e r ∧
      Output.readFrame d (x.finish e r (reg .output)) = some (r.report g x.junk) ∧
      r.out.map (readout g) = List.ofFn (prescribed f τ V) ∧
      ticks ≤ total u (Cost.width u field) g ∧
      ticks ≤ Cost.constant u field * (J^2*u.B^4) ∧
      ticks ≤ Cost.constant u field * (J*u.B^5+J^3*u.B^4) ∧
      Runs (machine t).step (atPC t (pc (block k d).entry) (x.start e old) s)
        (atPC t ret (x.finish e r) r.last) ticks := by
  obtain ⟨r,ticks,ok,read,eq,time,trace⟩ := installed_runs x e old τ V hb hg t pc ret put
  exact ⟨r,ticks,ok,read,eq,time,time.trans sizes.total_time,time.trans sizes.row_time,trace⟩

#print axioms charged_runs
end Prepared

namespace Check

open Projection (marker)
open PEJ3CacheValueProjection (CacheRow cacheCells)

def allCheck {k d : Nat} (D b g S : Nat) (scores : List SignedWord)
    (rows : List (CacheRow k d)) : Option (Nat × List Int × Int × Bool) := do
  let cache : Cursor := ⟨(cacheCells rows).reverse,.endRows::old⟩
  let a : Role ⊕ Unit → Cursor := fun
    | .inl .cache => cache
    | i => exampleGrid g S i
  let z := {zone with out := (⟨[],scratch.right⟩ : Cursor)}
  let mem := base (Prepared.externalBank z a old) D b scores
  let t := (Prepared.block (A := Unit) k d).standalone
  let (n,cfg) ← observe t (fun | .inr () => true | _ => false) 300000 0
    (atPC t t.start mem (work D b))
  let read := fun r => get (t := t) cfg (loc r)
  let out ← Output.readFrame d (read .output)
  let den ← parkedWord (read .mass)
  let visible := cells D b scores
  let good := decide (read .output = Lanes.front g out.words scratch.right) &&
    decide (out.grid = g) && decide (read .grid = marker 0 g old) &&
    decide (read .common = marker 0 S old) && decide (read .cache = cache) &&
    decide (get (t := t) cfg (.inr weights) =
      rowsFront visible [] ((mem weights).right.drop (visible.length+1))) &&
    decide (get (t := t) cfg (.inl .source) = (work D b).source) &&
    decide (get (t := t) cfg (.inr (.inr (.inr ()))) = mem (.inr (.inr ()))) &&
    PEJ3MultiplyTM.slots.all (fun i => (cfg.stk (.inl i)).isEmpty) &&
    cfg.var.1.isNone && cfg.var.2.isNone
  return (n,out.words.map decodeSigned,decodeSigned den,good)

def singletonRow : CacheRow 0 1 := ⟨0,Fin.elim0,fun _ => (true,[true,false,true])⟩
def noLaneRow : CacheRow 0 0 := ⟨0,Fin.elim0,Fin.elim0⟩

#eval allCheck 2 1 3 1 sampleScores sampleRows
#eval allCheck 1 0 0 0 [(false,[])] [singletonRow]
#eval allCheck 1 0 0 0 [(false,[])] [noLaneRow]

#guard allCheck 2 1 3 1 sampleScores sampleRows == some (20791,[-3,6],26904401,true)
#guard allCheck 1 0 0 0 [(false,[])] [singletonRow] == some (677,[-5],2,true)
#guard allCheck 1 0 0 0 [(false,[])] [noLaneRow] == some (207,[],2,true)

end Check
end Head
end CoconutDecember.PEJ3Installed

namespace CoconutDecember.PEJ3Installed

open Turing PETagFrames PEJ3PhysicalHorner PEJ3FixedTape
open PEJ3FixedStack.Multiply (Slot Control program)
open PEJ3ScoreTape (Cell Cursor encodeWord encodeRows)
open PEJ3ScoreBitInput (SignedWord)
open PEJ3WeightBitCost (hornerProduct hornerStep normalizedStep)
open PEJ3FixedStack.Physical (Represents)
open RewindTM (Runs)

set_option autoImplicit false
set_option maxHeartbeats 1400000

variable {A L : Type} [Fintype A] [DecidableEq A] [Fintype L]
open scoped Multiply Update Horner Scan
open Block (Exec)
open Move (read set)
open Weight (Ready Parked)
open PEJ3ScoreBitInput (decodeSigned)
open PEJ3WeightBitCost (normalizedStep_value)
open PEJ3ScoreTape (encodeWord_length encodeRows_cons)

namespace Head

open PEJ3FramedHeadBitTime PEJ3FramedHeadBitTime.TapeHead
open PEJ3PhysicalWeightStream (frameWeights)
open PEJ3BitSubtract (value)
open Dot.Ports (holds cap cost)
open Scan (rowsFront rowsEnd produced)
variable {n k d b : Nat} {f : FramedInput n k d}

namespace Prepared

open Projection (words factors common marker laneSum laneCost projected)
open Division (Zone)
open Lanes (bank readout reference front)

variable {W g : Nat}

namespace Normal

open PEJ3ScoreBitInput (encodeSigned encodeSigned_value)
open PEJ3PhysicalCoeffSeek (tableCursor)
open PEJ3PhysicalWeightReplay (shifted_iff framedRow_bits)

variable (f : FramedInput n k d)
def canonical (w : SignedWord) := encodeSigned (decodeSigned w)
def words := (QueryHead.shiftedWords f).map canonical
def image := encodeRows (words f)

theorem as_scores :
    words f = List.ofFn (fun i => encodeSigned (PEJ3IntegerShift.shift f.scoreGrid.raw i)) := by
  change (QueryHead.shiftedWords f).map (encodeSigned ∘ decodeSigned) = _
  rw [← List.map_map,QueryHead.shiftedWords_decode,List.map_ofFn]
  rfl

theorem length : (words f).length = n+1 := by rw [as_scores,List.length_ofFn]

variable {f} (u : Scan.Window f b)
theorem valid : ∀ w ∈ words f, u.spec.valid w := by
  intro w hw
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hw
  obtain ⟨sign,width⟩ := u.valid _ hp
  refine ⟨(shifted_iff _).2 ?_, (PEJ3FramedHeadBitTime.Weight.canonical_observation_width _).trans width⟩
  rw [canonical,encodeSigned_value]
  exact (shifted_iff _).1 sign

theorem bit_word (w : SignedWord) :
    u.spec.word w = PEJ3WeightWords.word b (decodeSigned w) (value u.den) (6*b+2) := by
  have cut : decodeSigned u.cut = -(b : Int)*(value u.den : Int) := by
    rw [Scan.Window.cut,PEJ3PhysicalCutoffBuild.cutoffBits_value,u.expEq]
  exact (Weight.referenceBits_built b u.den u.cap u.cut w _ _ u.split_coeffs).trans
    (framedRow_bits b (6*b+2) u.cut w u.cap u.den le_rfl cut rfl)

theorem same : u.spec.frames (words f) = u.weightImage := by
  change _ = frameWeights (scoreWeightWords f b)
  rw [← u.image, words,Scan.Inputs.frames,Scan.Inputs.frames,List.map_map]
  apply congrArg encodeRows
  refine List.map_congr_left fun w _ => ?_
  simp only [Function.comp_apply,bit_word,canonical,encodeSigned_value]

def bankAt (u : Scan.Window f b) (e : Edges) (a : Role ⊕ A → Cursor)
    (scores out : Cursor) : Bank A :=
  Scan.bank a scores (u.atCut e.cp e.ct) (u.atCap e.bp e.bt) out

def start (u : Scan.Window f b) (e : Edges) (a : Role ⊕ A → Cursor) :=
  bankAt u e a (rowsFront (image f) e.sp e.st) ⟨[],e.old⟩

def written (u : Scan.Window f b) (e : Edges) (a : Role ⊕ A → Cursor) :=
  bankAt u e a (rowsEnd (image f) e.sp e.st) (produced u.weightImage [] e.old)

def back (u : Scan.Window f b) (e : Edges) (a : Role ⊕ A → Cursor) :=
  bankAt u e a (rowsEnd (image f) e.sp e.st) (rowsFront u.weightImage [] (wTail u e))

theorem scan (e : Edges) (a : Role ⊕ A → Cursor) (s : Drive.State) (tp tt : List Cell)
    (ready : Ready s) (table : s.source = tableCursor u.coeffs tp tt) :
    ∃ work, Ready work ∧ work.source = s.source ∧
      Block.scan.Exec (file (start u e a) s) (file (written u e a) work) u.clock := by
  have tab : s.source = u.spec.table tp tt := by
    change s.source = tableCursor (u.seed::u.coeffs.tail) tp tt
    rw [← u.split_coeffs,table]
  obtain ⟨receipt,_,read,ready',source,_,_⟩ :=
    Scan.installed.run (fun _ => ⟨[],[]⟩) u.spec _ s tp tt e.sp e.st e.cp e.ct e.bp e.bt [] e.old
      ready tab (valid u)
  refine ⟨receipt.work,ready',source,?_⟩
  intro L _ t pc ret put
  have h : Scan.Installed t pc ret := ⟨put⟩
  obtain ⟨r,j,run,_,_,bound,trace⟩ := h.run a u.spec _ s tp tt e.sp e.st e.cp e.ct e.bp e.bt [] e.old
    ready tab (valid u)
  have eq := Option.some.inj (run.symm.trans read)
  subst r
  rw [same] at trace
  have time := bound.trans (u.spec.budget_le _)
  rw [length] at time
  rw [point_file,point_file]
  exact ⟨j,time,trace⟩

theorem rewind (e : Edges) (a : Role ⊕ A → Cursor) (s : Drive.State) :
    (Move.home (.inr weights)).Exec (file (written u e a) s) (file (back u e a) s)
      (2*(u.weightImage.length+1)+1) := by
  have run := Move.home_exec (x := file (written u e a) s) (p := .inr weights)
    (u.weightImage++[.endRows]) (wTail u e) (by
      rw [Move.read_aux]
      simp [written,bankAt,Scan.bank,produced,List.reverse_append,wTail])
  rw [Move.set_aux,List.append_assoc,List.singleton_append,List.length_append,
    List.length_singleton] at run
  have eq : Function.update (written u e a) weights (rowsFront u.weightImage [] (wTail u e)) =
      back u e a := by
    funext i
    rcases i with i | i
    · cases i <;> rfl
    · rfl
  rw [← eq]
  exact run

def kept (u : Scan.Window f b) (e : Edges) (a : Role ⊕ A → Cursor) (mp mt : List Cell)
    (den : List Bool) := storeMass (back u e a) mp mt (false,den)

theorem scan_with_mass (e : Edges) (a : Role ⊕ A → Cursor) (s : Drive.State)
    (tp tt mp mt : List Cell)
    (ready : Ready s) (table : s.source = tableCursor u.coeffs tp tt)
    (blank : a (.inl .mass) = ⟨mp,.origin::mt⟩) :
    ∃ last bits, holds last (false,bits) ∧ bits.length ≤ cap (u.c*u.B^2) (n+1) ∧
      value bits = ((scoreWeightWords f b).map value).sum ∧ 0 < value bits ∧
      last.source = s.source ∧ scanMass.Exec (file (start u e a) s)
        (file (kept u e a mp mt bits) last) (scanClock u) := by
  obtain ⟨mid,ok,source,first⟩ := scan u e a s tp tt ready table
  have one : 1 ≤ u.c*u.B^2 :=
    one_le_mul_of_one_le_of_one_le (by unfold Scan.Window.c CoefficientHandoff.coefficientConstant; omega)
      (one_le_pow₀ u.positive)
  obtain ⟨last,w,hw,bnd,eq,src,run⟩ := mass_exec (back u e a) mid _ _ (wTail u e) mp mt
    ok one u.word_width rfl blank
  obtain ⟨sign,num⟩ := positive_word w eq (scoreWeightWords_mass_pos f b)
  rw [scoreWeightWords_length] at bnd run
  have ew : (false,w.2) = w := by rw [← sign]
  refine ⟨last,w.2,?_,bnd,num,num.symm ▸ scoreWeightWords_mass_pos f b,src.trans source,?_⟩
  · rwa [ew]
  · unfold kept
    rw [ew]
    exact (first.thenDo (rewind u e a mid)).thenDo run

variable {u} {a : Role ⊕ A → Cursor} {s : Drive.State} {z : Zone}
variable (x : Base f b g W u a s z) (e : Edges) (old : List Cell)

def initial (_x : Base f b g W u a s z) (e : Edges) (old : List Cell) :=
  start u e (externalBank z a old)

def finish (x : Base f b g W u a s z) (e : Edges) (r : Result) :=
  bank r.work (kept u e a x.mp x.mt r.den) r.rest

theorem run :
    ∃ r : Result, Recovered x e r ∧ r.out.map (readout g) = List.ofFn (reference f b g) ∧
      (block k d).Exec (file (initial x e old) s) (file (finish x e r) r.last) (total u W g) := by
  obtain ⟨mid,den,held,width,eq,pos,src,trace⟩ := scan_with_mass u e (externalBank z a old) s
    x.tp x.tt x.mp x.mt x.ready x.table x.blank
  have size : den.length ≤ cap W (n+1) := by
    have le := x.above
    unfold cap at width ⊢
    omega
  let mem := kept u e a x.mp x.mt den
  let args : Lanes.Inputs f b g W mem den := {
    mp := x.mp, mt := x.mt.drop (den.length+2), gt := x.gt, st := x.st, wt := wTail u e
    cache := x.cache, grid := x.grid, birth := x.birth, mass := rfl, weightsAt := rfl
    eq := eq, denWidth := size, wWidth := fun _ h => (u.word_width _ h).trans x.above
    vWidth := x.width }
  obtain ⟨last,work,out,rest,good,source,output,len,width',values,lanes⟩ :=
    Lanes.all_exec args z mid old x.junk x.free held.1
  have memEq : kept u e (externalBank z a old) x.mp x.mt den = bank z mem old := by
    funext i
    rcases i with j | i | _
    · cases j <;> rfl
    · cases i <;> rfl
    · rfl
  rw [memEq] at trace
  let r : Result := ⟨last,work,out,den,rest⟩
  exact ⟨r,⟨good,source.trans src,x.cache,rfl,x.grid,x.birth,rfl,eq,pos,size,output,
    len,width',fun _ => rfl⟩,values,trace.thenDo lanes⟩

#print axioms same
#print axioms run

omit [Fintype A] in
theorem actual_file (r : Result) :
    finish x e r = Function.update (x.finish e r) (.inl .scores) (rowsEnd (image f) e.sp e.st) := by
  funext i
  rcases i with i | i | _
  · cases i <;> rfl
  · cases i <;> rfl
  · rfl

end Normal
end Prepared
end Head
end CoconutDecember.PEJ3Installed

namespace CoconutDecember.PEJ3Installed

open Turing PETagFrames PEJ3PhysicalHorner PEJ3FixedTape
open PEJ3FixedStack.Multiply (Slot Control program)
open PEJ3ScoreTape (Cell Cursor encodeWord encodeRows)
open PEJ3ScoreBitInput (SignedWord)
open PEJ3WeightBitCost (hornerProduct hornerStep normalizedStep)
open PEJ3FixedStack.Physical (Represents)
open RewindTM (Runs)

set_option autoImplicit false
set_option maxHeartbeats 1400000

variable {A L : Type} [Fintype A] [DecidableEq A] [Fintype L]
open scoped Multiply Update Horner Scan
open Block (Exec atom loop branch)

namespace Move

variable {x y : File A} {p q : Name A} {c d : Cursor}

open PEJ3ScoreBitInput (decodeSigned encodeSigned)
open PEJ3BitSubtract (value)
open PEJ3BinaryWidths (Canonical)

/-- A trimmed magnitude may still carry a negative zero. A stop
directly after the sign identifies this case without a word test. -/
def newSign (f : Bool → Bool) (zero : Bool) (w : SignedWord) :=
  if zero && w.2.isEmpty then false else f w.1

def onSign (f : Bool → Bool) : Option Cell → Cell
  | some (.sign b) => .sign (f b)
  | _ => .sign false

def signAtom (p : Name A) (f : Bool → Bool) (zero : Bool) : Block A :=
  atom (.peek (p,true) (.branch (fun i => zero && decide (i = some .stop))
    (.pop (p,false) (.push (p,false) (fun _ => .sign false) (.jump ())))
    (.peek (p,false) (.pop (p,false) (.push (p,false) (onSign f) (.jump ()))))))

theorem signAtom_exec (f : Bool → Bool) (zero : Bool) (w : SignedWord) (a b : List Cell)
    (pos : read x p = ⟨.sign w.1::a,w.2.map Cell.bit ++ .stop::b⟩) :
    (signAtom p f zero).Exec x
      (set x p ⟨.sign (newSign f zero w)::a,w.2.map Cell.bit ++ .stop::b⟩) 1 := by
  have l : x (p,false) = .sign w.1::a := congrArg Cursor.left pos
  have r : x (p,true) = w.2.map Cell.bit ++ .stop::b := congrArg Cursor.right pos
  have test : (zero && decide ((x (p,true)).head? = some .stop)) = (zero && w.2.isEmpty) := by
    rw [r]
    cases w.2 <;> simp
  apply atom_of
  funext ⟨i,j⟩
  simp only [PETaggedPortsTM.Pulse.eval,test,newSign]
  by_cases e : i = p
  · subst i
    cases zero && w.2.isEmpty <;> cases j <;>
      simp [set,half,l,r,onSign]
  · cases zero && w.2.isEmpty <;> simp [set,e]

def signEdit (p : Name A) (f : Bool → Bool) (zero : Bool) :=
  (((mag p).thenDo (signAtom p f zero)).thenDo (shift p false)).thenDo (shift p false)

theorem signEdit_exec (f : Bool → Bool) (zero : Bool) (w : SignedWord) (a b : List Cell)
    (src : read x p = Drive.atOrigin w a b) :
    (signEdit p f zero).Exec x
      (set x p (Drive.atOrigin (newSign f zero w,w.2) a b)) 5 := by
  let rest := w.2.map Cell.bit ++ .stop::b
  let bit := Cell.sign (newSign f zero w)
  have one := mag_exec w a b src
  have edit := signAtom_exec (p := p) (x := set x p ⟨.sign w.1:: .origin::a,rest⟩)
    f zero w (.origin::a) b (at_set ..)
  have first := shift_exec (p := p) (x := set x p ⟨bit:: .origin::a,rest⟩)
    false (.origin::a) rest bit (at_set ..)
  have second := shift_exec (p := p) (x := set x p ⟨.origin::a,bit::rest⟩)
    false a (bit::rest) .origin (at_set ..)
  rw [reset] at edit first second
  have e : Drive.atOrigin (newSign f zero w,w.2) a b = ⟨a,.origin::bit::rest⟩ := by
    simp [Drive.atOrigin,encodeWord,rest,bit]
  rw [e]
  exact ((one.thenDo edit).thenDo first).thenDo second

theorem sign_exact (w : SignedWord) (canon : Canonical w.2) :
    (newSign id true w,w.2) = encodeSigned (decodeSigned w) := by
  have abs : (decodeSigned w).natAbs = value w.2 := by
    unfold decodeSigned PEJ3BitDivision.signedWord
    split <;> simp
  have digits := PEJ3PhysicalTableBuild.encode_value_canonical w.2 canon
  have pos : w.2 ≠ [] → 0 < value w.2 := by
    intro ne
    obtain h|⟨xs,h⟩ := canon
    · exact (ne h).elim
    rw [h,PEJ3BinaryWidths.value_append]
    have : value [true] = 1 := rfl
    rw [this]; positivity
  unfold encodeSigned
  rw [abs,digits]
  by_cases nil : w.2 = []
  · simp [newSign,decodeSigned,PEJ3BitDivision.signedWord,nil,value]
  have hp := pos nil
  cases hb : w.1 <;> simp [newSign,decodeSigned,PEJ3BitDivision.signedWord,hb,nil,hp]

def flipped (w : SignedWord) : SignedWord := (!w.1,w.2)

theorem flipped_value (w : SignedWord) : decodeSigned (flipped w) = -decodeSigned w := by
  cases hb : w.1 <;> simp [flipped,decodeSigned,PEJ3BitDivision.signedWord,hb]

end Move
end CoconutDecember.PEJ3Installed

namespace CoconutDecember.PEJ3Installed

open Turing PETagFrames PEJ3PhysicalHorner PEJ3FixedTape
open PEJ3FixedStack.Multiply (Slot Control program)
open PEJ3ScoreTape (Cell Cursor encodeWord encodeRows)
open PEJ3ScoreBitInput (SignedWord)
open PEJ3WeightBitCost (hornerProduct hornerStep normalizedStep)
open PEJ3FixedStack.Physical (Represents)
open RewindTM (Runs)

set_option autoImplicit false
set_option maxHeartbeats 1400000

variable {A L : Type} [Fintype A] [DecidableEq A] [Fintype L]
open scoped Multiply Update Horner Scan
open Block (Exec)
open Weight (Ready Parked)
open PEJ3ScoreBitInput (encodeSigned decodeSigned encodeSigned_value)
open PEJ3WeightBitCost (normalizedStep_value)
open PEJ3BitSubtract (value)
open PEJ3ScoreTape (encodeWord_length encodeRows_cons)
open Move (read set)
namespace Calc

abbrev Memory (A : Type) := A → Cursor
variable {a b c : Memory A} {i j k : A} {p q : Block A} {m n : Nat}

/-- The compiler uses the same five core pairs for all arithmetic.
Auxiliary input and output pairs are specified exactly. In particular
the as-yet unused coefficient source is untouched by these calls. -/
def Across (p : Block A) (a b : Memory A) (ticks : Nat) : Prop :=
  ∀ s : Drive.State, Ready s → ∃ last, Ready last ∧ last.source = s.source ∧
    p.Exec (file a s) (file b last) ticks

theorem Across.thenDo (h : Across p a b m) (g : Across q b c n) :
    Across (p.thenDo q) a c (m+n) := by
  intro s hs
  obtain ⟨t,ok,src,first⟩ := h s hs
  obtain ⟨last,hl,src',next⟩ := g t ok
  exact ⟨last,hl,src'.trans src,first.thenDo next⟩

theorem Across.weaken (h : Across p a b m) (e : m ≤ n) : Across p a b n := by
  intro s hs
  obtain ⟨t,ok,src,run⟩ := h s hs
  exact ⟨t,ok,src,run.weaken e⟩

def seen (a : Memory A) (i : A) (side : Bool) := (half (a i) side).head?

theorem Across.lift (run : ∀ s, p.Exec (file a s) (file b s) n) : Across p a b n :=
  fun s hs => ⟨s,hs,rfl,run s⟩

theorem Across.modify (i : A) (c : Cursor)
    (run : ∀ s, p.Exec (file a s) (set (file a s) (.inr i) c) n) :
    Across p a (Function.update a i c) n := by
  apply Across.lift
  intro s
  rw [← Move.set_aux]
  exact run s

variable {test : Option Cell → Bool} {side : Bool}

theorem Across.exit (p : Block A) (no : test (seen a i side) = false) :
    Across (Block.loop (.inr i,side) test p) a a 1 :=
  Across.lift fun _ => Block.exit_loop _ no

theorem Across.iterate (step : Across p a b m)
    (tail : Across (Block.loop (.inr i,side) test p) b c n) (yes : test (seen a i side) = true) :
    Across (Block.loop (.inr i,side) test p) a c (1+m+n) := by
  intro s hs
  obtain ⟨t,ok,src,first⟩ := step s hs
  obtain ⟨last,hl,src',next⟩ := tail t ok
  exact ⟨last,hl,src'.trans src,first.iterate next yes⟩

theorem Across.left (h : Across p a b m) (q : Block A) (yes : test (seen a i side) = true) :
    Across (Block.branch (.inr i,side) test p q) a b (1+m) := by
  intro s hs
  obtain ⟨t,ok,src,first⟩ := h s hs
  exact ⟨t,ok,src,first.left q yes⟩

theorem Across.right (h : Across q a b m) (p : Block A) (no : test (seen a i side) = false) :
    Across (Block.branch (.inr i,side) test p q) a b (1+m) := by
  intro s hs
  obtain ⟨t,ok,src,first⟩ := h s hs
  exact ⟨t,ok,src,first.right p no⟩

def skip : Block A := Block.atom (.jump ())
theorem skip_exec (a : Memory A) : Across skip a a 1 :=
  Across.lift fun s => Block.atom_exec _ (file a s)

def Stored (x : Cursor) (w : SignedWord) : Prop := ∃ p t, x = Drive.atOrigin w p t

def overwrite (x : Cursor) (w : SignedWord) :=
  Drive.atOrigin w x.left (x.right.tail.drop (w.2.length+2))

def write (a : Memory A) (i : A) (w : SignedWord) := Function.update a i (overwrite (a i) w)

theorem Stored.parked {x : Cursor} {w : SignedWord} (h : Stored x w) : Parked x := by
  obtain ⟨p,t,rfl⟩ := h
  exact ⟨p,encodeWord w++t,rfl⟩

omit [Fintype A] in
theorem stored (a : Memory A) (i : A) (w : SignedWord) : Stored (write a i w i) w := by
  rw [write,Function.update_self]
  exact ⟨_,_,rfl⟩

omit [Fintype A] in
theorem other (a : Memory A) (w : SignedWord) (ne : j ≠ i) :
    write a i w j = a j := Function.update_of_ne ne _ _

inductive Arg (A : Type) where
  | small (one : Bool)
  | cell (i : A)

namespace Arg
def get (a : Memory A) : Arg A → SignedWord → Prop
  | .small b, w => Move.smallWord b = w
  | .cell i, w => Stored (a i) w

def load (r : Tape) : Arg A → Block A
  | .small b => Move.small (.inl r) b
  | .cell i => Move.duplicate (.inr i) (.inl r) (by simp)

def fee (n : Nat) := 4*n+15

theorem load_exec (s : Drive.State) (r : Tape) (arg : Arg A) (w : SignedWord)
    (h : get a arg w) (free : Parked (onTape s r)) :
    (load r arg).Exec (file a s)
      (file a (Move.coreChange s r (overwrite (onTape s r) w))) (fee w.2.length) := by
  obtain ⟨l,t,pos⟩ := free
  rw [← Move.set_core,pos]
  cases arg with
  | small b =>
    change Move.smallWord b = w at h
    subst w
    exact (Move.small_exec (x := file a s) (p := .inl r) b l t pos).weaken (by unfold fee; omega)
  | cell i =>
    obtain ⟨u,v,src⟩ := h
    exact Move.duplicate_exec (x := file a s) (p := .inr i) (q := .inl r)
      (by simp) w u v l t src pos

end Arg

def prepare (x y c : Arg A) (neg : Bool) :=
  (((Arg.load .acc x).thenDo (Arg.load .score y)).thenDo (Arg.load .coefficient c)).thenDo
    (Move.signEdit (.inl .acc) (Bool.xor neg) false)

def assign (i : A) (x y c : Arg A) (neg : Bool) : Block A :=
  (((prepare x y c neg).thenDo Block.arithmetic).thenDo
    (Move.signEdit (.inl .acc) id true)).thenDo
      (Move.duplicate (.inl .acc) (.inr i) (by simp))

def signed (neg : Bool) (x : SignedWord) : SignedWord := (Bool.xor neg x.1,x.2)

def compute (neg : Bool) (x y c : SignedWord) : SignedWord :=
  encodeSigned ((if neg then -decodeSigned x else decodeSigned x) * decodeSigned y + decodeSigned c)

def charge (U : Nat) := 3*Arg.fee U + 5 + Drive.uniformStageBound U U U + 5 + Arg.fee (3*U+1)

theorem charge_eq (U : Nat) : charge U = 30*U^2 + 133*U + 160 := by
  unfold charge Arg.fee Drive.uniformStageBound Product.ticksBound Drive.updateBound
  rw [max_eq_left (show U ≤ U+2*U by omega)]
  ring

theorem result_eq (neg : Bool) (x y c : SignedWord) :
    let w := normalizedStep (signed neg x) y c
    (Move.newSign id true w,w.2) = compute neg x y c := by
  intro w
  have h : PEJ3BinaryWidths.Canonical w.2 :=
    (PEJ3WeightBitCost.trimBits_spec (hornerStep (signed neg x) y c).2).2.1
  have hx : decodeSigned (signed neg x) = if neg then -decodeSigned x else decodeSigned x := by
    cases neg <;> cases he : x.1 <;> simp [signed,decodeSigned,PEJ3BitDivision.signedWord,he]
  rw [Move.sign_exact w h]
  unfold w compute
  rw [normalizedStep_value,hx,mul_comm]

theorem compute_width (neg : Bool) (x y c : SignedWord) :
    (compute neg x y c).2.length ≤ max (x.2.length+2*y.2.length) c.2.length+1 := by
  have eq := result_eq neg x y c
  dsimp only at eq
  rw [← eq]
  exact Drive.normalizedStep_width (signed neg x) y c

open SignedHornerProductTM (productCursor)

/-- The destination may coincide with any or all sources. It is
written only after the operand copies, trim and signed-zero repair. -/
theorem assign_exec {l r o : Arg A} {x y d : SignedWord} {U : Nat}
    (neg : Bool) (free : Parked (a i))
    (hx : Arg.get a l x) (hy : Arg.get a r y) (hd : Arg.get a o d)
    (wx : x.2.length ≤ U) (wy : y.2.length ≤ U) (wd : d.2.length ≤ U) :
    Across (assign i l r o neg) a (write a i (compute neg x y d)) (charge U) := by
  intro s hs
  obtain ⟨ha,hb,hp,hc,banks⟩ := hs
  let s1 := {s with acc := overwrite s.acc x}
  let s2 := {s1 with score := overwrite s.score y}
  let s3 := {s2 with coefficientScratch := overwrite s.coefficientScratch d}
  let p := s.acc.left
  let t := s.acc.right.tail.drop (x.2.length+2)
  let w := signed neg x
  let s4 := {s3 with acc := Drive.atOrigin w p t}
  have loadX := Arg.load_exec s .acc l x hx ha
  have loadY := Arg.load_exec s1 .score r y hy hb
  have loadD := Arg.load_exec s2 .coefficient o d hd hc
  have sign := Move.signEdit_exec (p := .inl .acc) (x := file a s3) (Bool.xor neg) false x p t rfl
  rw [Move.set_core] at sign
  have setup : (prepare l r o neg).Exec (file a s) (file a s4)
      (Arg.fee x.2.length+Arg.fee y.2.length+Arg.fee d.2.length+5) :=
    ((loadX.thenDo loadY).thenDo loadD).thenDo sign
  obtain ⟨pp,pt,prod⟩ := hp
  let next := Update.updated {s4 with productScratch := productCursor pp pt w y}
    w y d p (encodeWord w++t)
  have mac := Block.mac a s4 w y d p t s.score.left (s.score.right.tail.drop (y.2.length+2))
    pp pt s.coefficientScratch.left (s.coefficientScratch.right.tail.drop (d.2.length+2))
    rfl rfl prod rfl
  let out := compute neg x y d
  let tail := Drive.accumulatorTail w y d (encodeWord w++t)
  let last := {next with acc := Drive.atOrigin out p tail}
  have fix := Move.signEdit_exec (p := .inl .acc) (x := file a next) id true
    (normalizedStep w y d) p tail rfl
  have eq := result_eq neg x y d
  dsimp only at eq
  rw [Move.set_core,eq] at fix
  obtain ⟨left,right,dst⟩ := free
  have emit := Move.duplicate_exec (x := file a last) (p := .inl .acc) (q := .inr i) (by simp)
    out p tail left right rfl dst
  rw [Move.set_aux] at emit
  have target : Drive.atOrigin out left (right.drop (out.2.length+2)) = overwrite (a i) out := by
    rw [dst]; rfl
  rw [target] at emit
  refine ⟨last,⟨⟨p,_,rfl⟩,⟨s.score.left,_,rfl⟩,⟨pp,_,rfl⟩,
    ⟨s.coefficientScratch.left,_,rfl⟩,banks⟩,rfl,
    (((setup.thenDo mac).thenDo fix).thenDo emit).weaken ?_⟩
  have ww : w.2.length ≤ U := wx
  have cost := Block.clock_mono ww wy wd
  have sz : out.2.length ≤ 3*U+1 := (compute_width neg x y d).trans (by omega)
  unfold charge Arg.fee
  omega

#print axioms assign_exec

abbrev Z (i : Int) := encodeSigned i
def size (i : Int) := (Z i).2.length
def atInt (a : Memory A) (i : A) (v : Int) := Stored (a i) (Z v)
def save (a : Memory A) (i : A) (v : Int) := write a i (Z v)

theorem z_nat (m : Nat) : Z (m : Int) = (false,PEJ3WeightEncode.encode m) := by
  simp [Z,encodeSigned]

theorem size_nat (m : Nat) : size m ≤ m+1 := by
  apply PEJ3BinaryWidths.length_le_of_value_le_pow (PEJ3ScoreBitInput.encodeSigned_canonical _)
  rw [show (Z (m : Int)).2 = _ from congrArg Prod.snd (z_nat m)]
  rw [PEJ3WeightEncode.encode_value]
  exact (Nat.lt_two_pow_self).le

omit [Fintype A] in
theorem saved (a : Memory A) (i : A) (v : Int) : atInt (save a i v) i v := stored a i _

omit [Fintype A] in
theorem save_else (a : Memory A) (v : Int) (ne : j ≠ i) : save a i v j = a j := other a _ ne

omit [Fintype A] [DecidableEq A] in
theorem atInt.parked {v : Int} (h : atInt a i v) : Parked (a i) := Stored.parked h

structure Fits (a : Memory A) (l : Arg A) (v : Int) (U : Nat) : Prop where
  existsWord : ∃ w, Arg.get a l w ∧ w.2.length ≤ U ∧ decodeSigned w = v

variable {U V : Nat} {v w r : Int}
omit [Fintype A] [DecidableEq A] in
theorem atInt.fits (h : atInt a i v) (hw : size v ≤ U) : Fits a (.cell i) v U :=
  ⟨Z v,h,hw,encodeSigned_value v⟩

omit [Fintype A] [DecidableEq A] in
theorem Fits.zero (a : Memory A) (U : Nat) : Fits a (.small false) 0 U :=
  ⟨Move.smallWord false,rfl,Nat.zero_le _,rfl⟩

omit [Fintype A] [DecidableEq A] in
theorem Fits.one (a : Memory A) (h : 1 ≤ U) : Fits a (.small true) 1 U :=
  ⟨Move.smallWord true,rfl,h,rfl⟩

variable {l m' o : Arg A}

theorem calc_exec (neg : Bool) (free : Parked (a i))
    (x : Fits a l v U) (y : Fits a m' w U) (old : Fits a o r U) :
    Across (assign i l m' o neg) a (save a i ((if neg then -v else v)*w+r)) (charge U) := by
  obtain ⟨p,hp,wp,rfl⟩ := x.existsWord
  obtain ⟨q,hq,wq,rfl⟩ := y.existsWord
  obtain ⟨d,hd,wd,rfl⟩ := old.existsWord
  exact assign_exec neg free hp hq hd wp wq wd

def mul (i : A) (x y : Arg A) := assign i x y (.small false) false
def add (i : A) (x y : Arg A) := assign i x (.small true) y false
def sub (i : A) (x y : Arg A) := assign i y (.small true) x true
def move (i : A) (x : Arg A) := mul i x (.small true)
def inc (i : A) := add i (.cell i) (.small true)
def dec (i : A) := sub i (.cell i) (.small true)

theorem mul_exec (free : Parked (a i)) (x : Fits a l v U) (y : Fits a m' w U) :
    Across (mul i l m') a (save a i (v*w)) (charge U) := by
  simpa [mul] using calc_exec false free x y (Fits.zero a U)

theorem add_exec (free : Parked (a i)) (x : Fits a l v U) (y : Fits a m' w U) (one : 1 ≤ U) :
    Across (add i l m') a (save a i (v+w)) (charge U) := by
  simpa [add] using calc_exec false free x (Fits.one a one) y

theorem sub_exec (free : Parked (a i)) (x : Fits a l v U) (y : Fits a m' w U) (one : 1 ≤ U) :
    Across (sub i l m') a (save a i (v-w)) (charge U) := by
  simpa [sub,sub_eq_add_neg,add_comm] using calc_exec true free y (Fits.one a one) x

theorem move_exec (free : Parked (a i)) (x : Fits a l v U) (one : 1 ≤ U) :
    Across (move i l) a (save a i v) (charge U) := by
  simpa [move] using mul_exec free x (Fits.one a one)

theorem inc_exec (x : atInt a i v) (hw : size v ≤ U) (one : 1 ≤ U) :
    Across (inc i) a (save a i (v+1)) (charge U) :=
  add_exec x.parked (x.fits hw) (Fits.one a one) one

theorem dec_exec (x : atInt a i v) (hw : size v ≤ U) (one : 1 ≤ U) :
    Across (dec i) a (save a i (v-1)) (charge U) :=
  sub_exec x.parked (x.fits hw) (Fits.one a one) one

def init (i : A) (one : Bool) : Block A := Move.small (.inr i) one

theorem init_exec (b : Bool) (free : Parked (a i)) :
    Across (init i b) a (save a i (if b then 1 else 0)) 1 := by
  obtain ⟨l,t,eq⟩ := free
  unfold save write
  apply Across.modify
  intro s
  have start := Move.small_exec (p := .inr i) (x := file a s) b l t eq
  rw [eq]
  cases b <;> exact start

#print axioms charge_eq
#print axioms calc_exec
#print axioms init_exec
end Calc
end CoconutDecember.PEJ3Installed

namespace CoconutDecember.PEJ3Installed

open Turing PETagFrames PEJ3PhysicalHorner PEJ3FixedTape
open PEJ3FixedStack.Multiply (Slot Control program)
open PEJ3ScoreTape (Cell Cursor encodeWord encodeRows)
open PEJ3ScoreBitInput (SignedWord)
open PEJ3WeightBitCost (hornerProduct hornerStep normalizedStep)
open PEJ3FixedStack.Physical (Represents)
open RewindTM (Runs)

set_option autoImplicit false
set_option maxHeartbeats 1400000

variable {A L : Type} [Fintype A] [DecidableEq A] [Fintype L]
open scoped Multiply Update Horner Scan
open Block (Exec)
open Weight (Ready Parked)
open PEJ3ScoreBitInput (encodeSigned decodeSigned encodeSigned_value)
open PEJ3WeightBitCost (normalizedStep_value)
open PEJ3BitSubtract (value)
open PEJ3ScoreTape (encodeWord_length encodeRows_cons)
open Move (read set)
namespace Calc

variable {a b c : Memory A} {i j k : A} {p q : Block A} {m n : Nat}

/-- A constant-depth pulse can inspect a known prefix of one stack,
put it back, and pass a Boolean to the control. -/
def testLoop (g : PulseAt A Bool) (body : Block A) : Block A where
  Label := Option body.Label
  entry := none
  code := fun pc ret => fun
    | none => g.compile (allPorts (blank ret)) (tag (blank ret))
        (fun x : Bool => if x then pc (some body.entry) else ret)
    | some l => body.code (Block.embedSome.trans pc) (pc none) l

def testIf (g : PulseAt A Bool) (yes no : Block A) : Block A where
  Label := Option (yes.Label ⊕ no.Label)
  entry := none
  code := fun pc ret => fun
    | none => g.compile (allPorts (blank ret)) (tag (blank ret))
        (fun x : Bool => if x then pc (some (.inl yes.entry)) else pc (some (.inr no.entry)))
    | some (.inl l) => yes.code (Function.Embedding.inl.trans (Block.embedSome.trans pc)) ret l
    | some (.inr l) => no.code (Function.Embedding.inr.trans (Block.embedSome.trans pc)) ret l

def Tests (g : PulseAt A Bool) (a : Memory A) (out : Bool) : Prop :=
  ∀ s, g.eval none (file a s) = (out,file a s)

variable {g : PulseAt A Bool}
theorem stop (p : Block A) (h : Tests g a false) :
    Across (testLoop g p) a a 1 := by
  apply Across.lift
  intro s L _ t pc ret put
  have e := cell_step t (blank ret) (pc none) (fun v : Bool => if v then pc (some p.entry) else ret)
    g (file a s) (put none)
  rw [h s] at e
  exact ⟨1,le_rfl,single e⟩

theorem Across.more (step : Across p a b m)
    (tail : Across (testLoop g p) b c n) (h : Tests g a true) :
    Across (testLoop g p) a c (1+m+n) := by
  intro s ready
  obtain ⟨mid,ok,src,first⟩ := step s ready
  obtain ⟨last,ok',src',next⟩ := tail mid ok
  refine ⟨last,ok',src'.trans src,?_⟩
  intro L _ t pc ret put
  have e := cell_step t (blank ret) (pc none) (fun v : Bool => if v then pc (some p.entry) else ret)
    g (file a s) (put none)
  rw [h s] at e
  obtain ⟨i,hi,run⟩ := first L t (Block.embedSome.trans pc) (pc none) (fun l => put (some l))
  obtain ⟨j,hj,run'⟩ := next L t pc ret put
  exact ⟨1+i+j,by omega,seq (seq (single e) run) run'⟩

theorem Across.yes (step : Across p a b m) (q : Block A) (h : Tests g a true) :
    Across (testIf g p q) a b (1+m) := by
  intro s ready
  obtain ⟨last,ok,src,first⟩ := step s ready
  refine ⟨last,ok,src,?_⟩
  intro L _ t pc ret put
  have e := cell_step t (blank ret) (pc none)
    (fun v : Bool => if v then pc (some (.inl p.entry)) else pc (some (.inr q.entry)))
    g (file a s) (put none)
  rw [h s] at e
  obtain ⟨i,hi,run⟩ := first L t (Function.Embedding.inl.trans (Block.embedSome.trans pc))
    ret (fun l => put (some (.inl l)))
  exact ⟨1+i,by omega,seq (single e) run⟩

theorem Across.no (step : Across q a b m) (p : Block A) (h : Tests g a false) :
    Across (testIf g p q) a b (1+m) := by
  intro s ready
  obtain ⟨last,ok,src,first⟩ := step s ready
  refine ⟨last,ok,src,?_⟩
  intro L _ t pc ret put
  have e := cell_step t (blank ret) (pc none)
    (fun v : Bool => if v then pc (some (.inl p.entry)) else pc (some (.inr q.entry)))
    g (file a s) (put none)
  rw [h s] at e
  obtain ⟨i,hi,run⟩ := first L t (Function.Embedding.inr.trans (Block.embedSome.trans pc))
    ret (fun l => put (some (.inr l)))
  exact ⟨1+i,by omega,seq (single e) run⟩

def inspect (i : A) (past : List Cell) (test : Option Cell → Bool) : PulseAt A Bool :=
  let key : Address A := (.inr i,true)
  let restore (v : Bool) := past.foldr (fun x p => PETaggedPortsTM.Pulse.push key (fun _ => x) p)
    (.jump v)
  past.foldr (fun _ p => PETaggedPortsTM.Pulse.pop key p)
    (.peek key (.branch test (restore true) (restore false)))

def nonzero (i : A) := inspect i [.sign false,.origin] Move.digit

def minus (i : A) := inspect i [.origin] Head.Division.negative

omit [Fintype A] in
theorem nonzero_test {k : Nat} (h : atInt a i k) :
    Tests (nonzero i) a (decide (0 < k)) := by
  obtain ⟨l,t,eq⟩ := h
  rw [z_nat] at eq
  intro s
  let key : Address A := (.inr i,true)
  have right : file a s key =
      .origin :: .sign false :: ((PEJ3WeightEncode.encode k).map Cell.bit ++ .stop::t) := by
    change (a i).right = _
    simp [eq,Drive.atOrigin,encodeWord]
  have test : Move.digit (((PEJ3WeightEncode.encode k).map Cell.bit ++ .stop::t).head?) =
      decide (0 < k) := by
    cases k with
    | zero => rfl
    | succ k =>
      cases code : PEJ3WeightEncode.encode (k+1) with
      | nil =>
        have ne := PEJ3WeightEncode.encode_value (k+1)
        rw [code] at ne
        change 0 = k+1 at ne
        omega
      | cons => simp [Move.digit]
  have undo : Function.update (file a s) key
      (.origin :: .sign false :: ((PEJ3WeightEncode.encode k).map Cell.bit ++ .stop::t)) = file a s := by
    rw [← right,Function.update_eq_self]
  simp only [nonzero,inspect,List.foldr_cons,List.foldr_nil,PETaggedPortsTM.Pulse.eval,
    Function.update_self,Function.update_idem,show ((.inr i,true) : Address A) = key from rfl,
    right,List.tail_cons,test]
  cases flag : decide (0 < k) <;> simp [undo]

omit [Fintype A] in
theorem minus_test {v : Int} (h : atInt a i v) :
    Tests (minus i) a (decide (v < 0)) := by
  obtain ⟨l,t,eq⟩ := h
  intro s
  let key : Address A := (.inr i,true)
  let bits := (Z v).2.map Cell.bit ++ .stop::t
  have right : file a s key = .origin :: .sign (decide (v < 0)) :: bits := by
    change (a i).right = _
    simp [eq,Drive.atOrigin,encodeWord,bits,Z,encodeSigned]
  have undo : Function.update (file a s) key
      (.origin :: .sign (decide (v < 0)) :: bits) = file a s := by rw [← right,Function.update_eq_self]
  simp only [minus,inspect,List.foldr_cons,List.foldr_nil,PETaggedPortsTM.Pulse.eval,
    Function.update_self,Function.update_idem,show ((.inr i,true) : Address A) = key from rfl,
    right,List.tail_cons,List.head?_cons]
  cases flag : decide (v < 0) <;> rw [flag] at undo <;>
    simp [Head.Division.negative,undo]

#print axioms nonzero_test
#print axioms minus_test
end Calc
end CoconutDecember.PEJ3Installed

namespace CoconutDecember.PEJ3Installed

open Turing PETagFrames PEJ3PhysicalHorner PEJ3FixedTape
open PEJ3FixedStack.Multiply (Slot Control program)
open PEJ3ScoreTape (Cell Cursor encodeWord encodeRows)
open PEJ3ScoreBitInput (SignedWord)
open PEJ3WeightBitCost (hornerProduct hornerStep normalizedStep)
open PEJ3FixedStack.Physical (Represents)
open RewindTM (Runs)

set_option autoImplicit false
set_option maxHeartbeats 1400000

variable {A L : Type} [Fintype A] [DecidableEq A] [Fintype L]
open scoped Multiply Update Horner Scan
open Block (Exec atom loop branch)

namespace Move

variable {x y : File A} {p q : Name A} {c d : Cursor}

def appendWord (p q : Name A) :=
  (((shift p true).thenDo (send p q id)).thenDo (copyTail p q)).thenDo (back p)

theorem appendWord_exec (ne : p ≠ q) (w : SignedWord) (a b c d : List Cell)
    (src : read x p = Drive.atOrigin w a b) (dst : read x q = ⟨c,d⟩) :
    (appendWord p q).Exec x (set x q (write (encodeWord w) c d)) (4*w.2.length+10) := by
  let sign := Cell.sign w.1
  let rest := w.2.map Cell.bit ++ .stop::b
  let tail := w.2.map Cell.bit ++ [Cell.stop]
  have first := shift_exec (p := p) (x := x) true (sign::rest) a .origin
    (by rw [src]; simp [Drive.atOrigin,orient,sign,rest,encodeWord])
  have one := send_exec (x := set x p ⟨.origin::a,sign::rest⟩) ne id sign (.origin::a) rest c d
    (at_set ..) (by rw [away _ _ ne.symm,dst])
  rw [reset] at one
  let y := set (set x p ⟨sign:: .origin::a,rest⟩) q ⟨sign::c,d.tail⟩
  have digits := copyTail_exec (x := y) ne w.2 (sign:: .origin::a) b (sign::c) d.tail
    (by unfold y; rw [away _ _ ne,at_set]) (at_set ..)
  dsimp only at digits
  unfold y at digits
  rw [swap _ _ _ ne.symm,reset,reset] at digits
  have frame : tail.reverse ++ sign:: .origin::a = (encodeWord w).reverse ++ .origin::a := by
    simp [tail,sign,encodeWord]
  have shape : write tail (sign::c) d.tail = write (encodeWord w) c d := by
    simp [write,tail,sign,encodeWord,← List.drop_one,List.drop_drop,Nat.add_comm 1]
  rw [frame,shape] at digits
  let z := set (set x p ⟨(encodeWord w).reverse++ .origin::a,b⟩) q (write (encodeWord w) c d)
  have close := back_exec (x := z) (p := p) (encodeWord w) a b
    (by unfold z; rw [away _ _ ne,at_set]) (PEJ3ScoreTape.origin_not_mem_encodeWord w)
  have run := ((first.thenDo one).thenDo digits).thenDo close
  have final : set z p ⟨a,.origin::(encodeWord w++b)⟩ = set x q (write (encodeWord w) c d) := by
    unfold z
    rw [swap _ _ _ ne.symm,reset]
    exact congrArg (fun z => set z q (write _ c d)) (current src)
  rw [final,PEJ3ScoreTape.encodeWord_length] at run
  exact run.weaken (by omega)

end Move
end CoconutDecember.PEJ3Installed
namespace CoconutDecember.PEJ3Installed

open Turing PETagFrames PEJ3PhysicalHorner PEJ3FixedTape
open PEJ3FixedStack.Multiply (Slot Control program)
open PEJ3ScoreTape (Cell Cursor encodeWord encodeRows)
open PEJ3ScoreBitInput (SignedWord)
open PEJ3WeightBitCost (hornerProduct hornerStep normalizedStep)
open PEJ3FixedStack.Physical (Represents)
open RewindTM (Runs)

set_option autoImplicit false
set_option maxHeartbeats 1400000

variable {A L : Type} [Fintype A] [DecidableEq A] [Fintype L]
open scoped Multiply Update Horner Scan
open Block (Exec)
open Weight (Ready Parked)
open PEJ3ScoreBitInput (encodeSigned decodeSigned encodeSigned_value)
open PEJ3WeightBitCost (normalizedStep_value)
open PEJ3BitSubtract (value)
open PEJ3ScoreTape (encodeWord_length encodeRows_cons)
open Move (read set)
namespace Calc

variable {a b c : Memory A} {i j k : A} {p q : Block A} {m n : Nat}

def stream (x : Cursor) (cells : List Cell) := Move.write cells x.left x.right

theorem stream_assoc (x : Cursor) (ys zs : List Cell) :
    stream (stream x ys) zs = stream x (ys++zs) := Move.join_write _ _ _ _

@[simp] theorem stream_nil (x : Cursor) : stream x [] = x := by
  simp [stream,Move.write]

def append (i j : A) := Move.appendWord (.inr i) (.inr j)
def emit (i : A) (t : Cell) := Move.emit (.inr i) t

theorem append_exec (ne : i ≠ j) {w : SignedWord} (src : Stored (a i) w) :
    Across (append i j) a
      (Function.update a j (stream (a j) (encodeWord w))) (4*w.2.length+10) := by
  obtain ⟨u,v,h⟩ := src
  apply Across.modify
  intro s
  exact Move.appendWord_exec (x := file a s) (p := .inr i) (q := .inr j) (by simpa)
    w u v (a j).left (a j).right h rfl

theorem emit_exec (a : Memory A) (i : A) (t : Cell) :
    Across (emit i t) a (Function.update a i (stream (a i) [t])) 1 := by
  apply Across.modify
  intro s
  simpa [emit,stream,Move.write] using
    Move.emit_exec (x := file a s) (p := .inr i) t (a i).left (a i).right rfl

def storeWord (i j : A) (ne : i ≠ j) :=
  Move.duplicate (.inr i) (.inr j) (by simpa)

theorem storeWord_exec (ne : i ≠ j) {w : SignedWord} (src : Stored (a i) w)
    (dst : Parked (a j)) : Across (storeWord i j ne) a (write a j w) (Arg.fee w.2.length) := by
  obtain ⟨u,v,h⟩ := src
  obtain ⟨l,t,g⟩ := dst
  unfold write
  apply Across.modify
  intro s
  rw [g]
  exact Move.duplicate_exec (x := file a s) (p := .inr i) (q := .inr j) (by simpa)
    w u v l t h g

theorem copy_marked (a : Memory A) (i j : A) (ne : i ≠ j) (u v : List Cell) (w : SignedWord)
    (src : a i = ⟨u,encodeWord w++v⟩) (free : Parked (a j)) :
    Across (Move.stage (.inr i) (.inr j) (by simpa))
      a (Function.update (write a j w) i ⟨(encodeWord w).reverse++u,v⟩)
        (2*w.2.length+8) := by
  obtain ⟨l,r,dst⟩ := free
  apply Across.lift
  intro s
  have run := Move.stage_exec (x := file a s) (p := .inr i) (q := .inr j) (by simpa)
    w u v l r src dst
  rw [Move.swap _ _ _ (by simpa),Move.set_aux,Move.set_aux] at run
  rw [write,dst]
  exact run.weaken (by unfold CoefficientStageTM.Machine.clock; omega)

#print axioms append_exec
#print axioms storeWord_exec
#print axioms copy_marked
end Calc
end CoconutDecember.PEJ3Installed

namespace CoconutDecember.PEJ3Installed

open Turing PETagFrames PEJ3PhysicalHorner PEJ3FixedTape
open PEJ3FixedStack.Multiply (Slot Control program)
open PEJ3ScoreTape (Cell Cursor encodeWord encodeRows)
open PEJ3ScoreBitInput (SignedWord)
open PEJ3WeightBitCost (hornerProduct hornerStep normalizedStep)
open PEJ3FixedStack.Physical (Represents)
open RewindTM (Runs)

set_option autoImplicit false
set_option maxHeartbeats 1400000

variable {A L : Type} [Fintype A] [DecidableEq A] [Fintype L]
open scoped Multiply Update Horner Scan Head
open Block (Exec)
open Weight (Ready Parked)
open PEJ3ScoreBitInput (encodeSigned decodeSigned encodeSigned_value)
open PEJ3WeightBitCost (normalizedStep_value)
open PEJ3BitSubtract (value)
open PEJ3ScoreTape (encodeWord_length encodeRows_cons)
open PEJ3FramedHeadBitTime PEJ3FramedHeadBitTime.TapeHead
open PEJ3WeightHornerMeter (generateBelow table table_last)
open PEJ3PhysicalCoeffSeek (coefficientWords tableCursor)
open PEJ3WeightEncode (encode)
open Calc

namespace Build

/-- The general arithmetic has private scratch on the core pairs.
These six auxiliary pairs are sufficient for the coefficient pass. -/
inductive Pin where
  | den | prec | index | coeff | factor | tape
  deriving DecidableEq, Repr

scoped instance pins : Fintype Pin :=
  Fintype.ofList [.den,.prec,.index,.coeff,.factor,.tape] (by intro i; cases i <;> decide)

abbrev Aux (A : Type) := Head.Aux (Pin ⊕ A)
abbrev Bank (A : Type) := Memory (Aux A)
abbrev pin (p : Pin) : Aux A := .inr (.inr (.inl p))
abbrev upper : Aux A := .inl .cap
abbrev cut : Aux A := .inl .cutoff

def advance (D k : Nat) (c : Int) : Int := (D : Int) * k * c
def below (D k : Nat) (c : Int) := (generateBelow D c k).1
def entries (D k : Nat) (c : Int) := c::below D k c
def last (D k : Nat) (c : Int) := (entries D k c).getLast (by simp [entries])

theorem below_succ (D k : Nat) (c : Int) :
    below D (k+1) c = entries D k (advance D (k+1) c) := rfl

theorem last_succ (D k : Nat) (c : Int) :
    last D (k+1) c = last D k (advance D (k+1) c) := by
  simp [last,entries,below_succ]

theorem last_eq (D M : Nat) : last D M 1 = PEJ3TaylorBits.commonDen D M := by
  have h : (entries D M 1).getLast? = some (PEJ3TaylorBits.commonDen D M : Int) := table_last D M
  rw [List.getLast?_eq_some_getLast (by simp [entries])] at h
  exact Option.some.inj h

def cells (xs : List Int) := encodeRows (xs.map Z)

theorem cells_cons (x : Int) (xs : List Int) :
    cells (x::xs) = encodeWord (Z x) ++ cells xs := by simp [cells,encodeRows_cons]

variable {a b : Bank A} {U D k : Nat} {c : Int}

structure Sized (U D k : Nat) (c : Int) : Prop where
  digits : k+1 ≤ U
  short : ∀ j : Nat, j ≤ k → size ((D : Int)*j) ≤ U
  coeff : ∀ z ∈ entries D k c, size z ≤ U

structure Current (a : Bank A) (U D k : Nat) (c : Int) : Prop where
  den : Fits a (.cell (pin .den)) D U
  index : atInt a (pin .index) k
  coeff : atInt a (pin .coeff) c
  factor : Parked (a (pin .factor))

structure Keeps (a b : Bank A) : Prop where
  other : ∀ i, i ≠ pin .index → i ≠ pin .factor → i ≠ pin .coeff → i ≠ pin .tape → b i = a i

omit [Fintype A] [DecidableEq A] in
theorem Keeps.refl (a : Bank A) : Keeps a a := ⟨by intros; rfl⟩

omit [Fintype A] [DecidableEq A] in
theorem Keeps.trans {a b d : Bank A} (h : Keeps a b) (g : Keeps b d) :
    Keeps a d := ⟨fun i hi hf hc ht => (g.other i hi hf hc ht).trans (h.other i hi hf hc ht)⟩

def step : Block (Aux A) :=
  (((Calc.mul (pin .factor) (.cell (pin .den)) (.cell (pin .index))).thenDo
    (Calc.mul (pin .coeff) (.cell (pin .factor)) (.cell (pin .coeff)))).thenDo
    (Calc.append (pin .coeff) (pin .tape))).thenDo (Calc.dec (pin .index))

def loop : Block (Aux A) := testLoop (nonzero (pin .index)) step

def stepTime (U : Nat) := 3*charge U + (4*U+10)
def loopTime (U k : Nat) := k*(1+stepTime U)+1

theorem step_exec (sz : Sized U D (k+1) c) (on : Current a U D (k+1) c) :
    let next := advance D (k+1) c
    ∃ b, Current b U D k next ∧ Keeps a b ∧
      b (pin .tape) = stream (a (pin .tape)) (encodeWord (Z next)) ∧
      Across step a b (stepTime U) := by
  intro next
  have wk := (size_nat (k+1)).trans sz.digits
  have wc : size c ≤ U := sz.coeff c List.mem_cons_self
  have wn : size next ≤ U := sz.coeff next (by rw [entries,below_succ]; simp [entries,next])
  have one : 1 ≤ U := by have := sz.digits; omega
  let q : Int := (D : Int)*(k+1 : Nat)
  let y := save a (pin .factor) q
  have first : Across (Calc.mul (pin .factor) (.cell (pin .den)) (.cell (pin .index)))
      a y (charge U) := mul_exec on.factor on.den (on.index.fits wk)
  have old : atInt y (pin .coeff) c := on.coeff
  have prod : atInt y (pin .factor) q := saved ..
  let z := save y (pin .coeff) next
  have second : Across (Calc.mul (pin .coeff) (.cell (pin .factor)) (.cell (pin .coeff)))
      y z (charge U) := mul_exec old.parked (prod.fits (sz.short _ le_rfl)) (old.fits wc)
  have here : atInt z (pin .coeff) next := saved ..
  have write' := append_exec (j := pin .tape) (i := pin .coeff) (by simp [pin])
    (a := z) (w := Z next) here
  let t := Function.update z (pin .tape) (stream (z (pin .tape)) (encodeWord (Z next)))
  have idx : atInt t (pin .index) (k+1 : Nat) := on.index
  have finish := dec_exec idx wk one
  rw [Nat.cast_add,Nat.cast_one,add_sub_cancel_right] at finish
  let b := save t (pin .index) k
  have keep : Keeps a b := by
    constructor
    intro i hi hf hc ht
    unfold b t z y
    rw [save_else _ _ hi,Function.update_of_ne ht,save_else _ _ hc,save_else _ _ hf]
  have den : Fits b (.cell (pin .den)) D U := by
    obtain ⟨w,h,hw,eq⟩ := on.den.existsWord
    exact ⟨w,h,hw,eq⟩
  refine ⟨b,⟨den,saved ..,here,prod.parked⟩,keep,rfl,
    (((first.thenDo second).thenDo write').thenDo finish).weaken ?_⟩
  unfold stepTime
  unfold size at wn
  omega

theorem loop_exec (sz : Sized U D k c) (on : Current a U D k c) :
    ∃ b, Current b U D 0 (last D k c) ∧ Keeps a b ∧
      b (pin .tape) = stream (a (pin .tape)) (cells (below D k c)) ∧
      Across loop a b (loopTime U k) := by
  induction k generalizing c a with
  | zero =>
    refine ⟨a,on,Keeps.refl _,?_,?_⟩
    · change _ = stream _ []
      rw [stream_nil]
    · rw [loopTime,zero_mul,zero_add]
      exact Calc.stop step (nonzero_test on.index)
  | succ k ih =>
    obtain ⟨b,next,keep,out,run⟩ := step_exec sz on
    let j := advance D (k+1) c
    have nextSize : Sized U D k j := by
      refine ⟨by have := sz.digits; omega,fun i hi => sz.short i (by omega),?_⟩
      intro x hx
      apply sz.coeff
      rw [entries,below_succ]
      exact List.mem_cons_of_mem _ hx
    obtain ⟨d,ok,later,written,steps⟩ := ih nextSize next
    rw [last_succ]
    refine ⟨d,ok,keep.trans later,?_,(run.more steps (nonzero_test on.index)).weaken ?_⟩
    · rw [written,out,stream_assoc,below_succ,entries,cells_cons]
    · unfold loopTime
      rw [Nat.succ_mul]
      omega

def generate : Block (Aux A) :=
  ((init (pin .coeff) true).thenDo (Calc.append (pin .coeff) (pin .tape))).thenDo loop

def time (U M : Nat) := 1+14+loopTime U M

theorem generate_exec (sz : Sized U D k 1) (den : Fits a (.cell (pin .den)) D U)
    (idx : atInt a (pin .index) k) (free : Parked (a (pin .coeff)))
    (scratch : Parked (a (pin .factor))) :
    ∃ b, Current b U D 0 (PEJ3TaylorBits.commonDen D k) ∧ Keeps a b ∧
      b (pin .tape) = stream (a (pin .tape)) (encodeRows (coefficientWords D k)) ∧
      Across generate a b (time U k) := by
  let x := save a (pin .coeff) 1
  have seed : Across (init (pin .coeff) true) a x 1 := init_exec true free
  have h : atInt x (pin .coeff) 1 := saved ..
  let y := Function.update x (pin .tape) (stream (x (pin .tape)) (encodeWord (Z 1)))
  have one : Across (Calc.append (pin .coeff) (pin .tape)) x y 14 :=
    append_exec (w := Z 1) (by simp [pin]) h
  have den' : Fits y (.cell (pin .den)) D U := by
    obtain ⟨w,hw,width,eq⟩ := den.existsWord
    exact ⟨w,hw,width,eq⟩
  obtain ⟨b,ok,keep,out,run⟩ := loop_exec (a := y) sz ⟨den',idx,h,scratch⟩
  have early : Keeps a y := by
    constructor
    intro i _ _ hc ht
    unfold y x
    rw [Function.update_of_ne ht,save_else _ _ hc]
  rw [last_eq] at ok
  refine ⟨b,ok,early.trans keep,?_,(seed.thenDo one).thenDo run⟩
  change b (pin .tape) = stream (a (pin .tape)) (cells (1 :: below D k 1))
  have e : y (pin .tape) = stream (a (pin .tape)) (encodeWord (Z 1)) := rfl
  rw [out,e,stream_assoc,cells_cons]

#print axioms step_exec
#print axioms loop_exec
#print axioms generate_exec

end Build
end CoconutDecember.PEJ3Installed
namespace CoconutDecember.PEJ3Installed

open Turing PETagFrames PEJ3PhysicalHorner PEJ3FixedTape
open PEJ3FixedStack.Multiply (Slot Control program)
open PEJ3ScoreTape (Cell Cursor encodeWord encodeRows)
open PEJ3ScoreBitInput (SignedWord)
open PEJ3WeightBitCost (hornerProduct hornerStep normalizedStep)
open PEJ3FixedStack.Physical (Represents)
open RewindTM (Runs)

set_option autoImplicit false
set_option maxHeartbeats 1400000

variable {A L : Type} [Fintype A] [DecidableEq A] [Fintype L]
open scoped Multiply Update Horner Scan Head
open Block (Exec)
open Weight (Ready Parked)
open PEJ3ScoreBitInput (encodeSigned decodeSigned encodeSigned_value)
open PEJ3WeightBitCost (normalizedStep_value)
open PEJ3BitSubtract (value)
open PEJ3ScoreTape (encodeWord_length encodeRows_cons)
open PEJ3FramedHeadBitTime PEJ3FramedHeadBitTime.TapeHead
open PEJ3WeightHornerMeter (generateBelow table table_last)
open PEJ3PhysicalCoeffSeek (coefficientWords tableCursor)
open PEJ3WeightEncode (encode)
open Calc

namespace Build

variable {n kdim d b : Nat} {f : FramedInput n kdim d}

variable (u : Scan.Window f b)

def scale := u.c + u.denFactor + u.precisionFactor + 2*u.m + 4
def width := scale u * u.B^2

theorem sizes :
    Sized (width u) (value u.den) (6*b+2) 1 ∧
    u.den.length ≤ width u ∧ u.precision.length ≤ width u ∧ u.cap.length ≤ width u := by
  have hB := u.positive
  have h2 : u.B ≤ u.B^2 := Nat.le_self_pow (by decide) _
  have hw : 1 ≤ u.B^2 := hB.trans h2
  have hd := u.denWidth.trans (Nat.mul_le_mul_left _ h2)
  have hp := u.precisionWidth.trans (Nat.mul_le_mul_left _ h2)
  have hm := u.degree.trans (Nat.mul_le_mul_left _ h2)
  have hc : u.c*u.B^2 ≤ width u := Nat.mul_le_mul_right _ (by unfold scale; omega)
  have bound : u.den.length+u.precision.length+2*(6*b+2)+4 ≤ width u := by
    unfold width scale
    simp only [Nat.add_mul, Nat.mul_assoc 2]
    omega
  refine ⟨⟨by omega,?_,?_⟩,by omega,by omega,u.bounds.2.trans hc⟩
  · intro j hj
    have mul := Calc.compute_width false (false,u.den) (Z j) (Move.smallWord false)
    have eq : compute false (false,u.den) (Z j) (Move.smallWord false) =
        Z ((value u.den : Int)*(j : Int)) := by
      have x : decodeSigned (false,u.den) = (value u.den : Int) := rfl
      have zero : decodeSigned (Move.smallWord false) = 0 := rfl
      simp only [compute,x,zero,Z,encodeSigned_value,if_false,Bool.false_eq_true,add_zero]
    rw [eq] at mul
    change size _ ≤ max (u.den.length+2*size (j : Int)) 0 + 1 at mul
    have := size_nat j
    omega
  · intro z hz
    exact (u.bounds.1 (Z z) (List.mem_map.mpr ⟨z,hz,rfl⟩)).trans hc

theorem one : 1 ≤ width u := by have := (sizes u).1.digits; omega

def plus (j : Nat) : Block (Aux A) :=
  Nat.rec (Calc.skip (A := Aux A))
    (fun _ p => p.thenDo (Calc.add (pin .index) (.cell (pin .index)) (.cell (pin .prec)))) j

def degree : Block (Aux A) :=
  ((init (pin .index) true).thenDo (inc (pin .index))).thenDo (plus 6)

def chooseCut : Block (Aux A) :=
  assign cut (.cell (pin .prec)) (.cell (pin .den)) (.small false) true

variable {a : Bank A} {U : Nat}

theorem plus_exec (hp : Fits a (.cell (pin .prec)) b U) (idx : atInt a (pin .index) 2)
    (bound : 6*b+2+1 ≤ U) (j : Nat) (hj : j ≤ 6) :
    ∃ y, atInt y (pin .index) (j*b+2 : Nat) ∧
      (∀ i, i ≠ pin .index → y i = a i) ∧ Across (plus j) a y (1+j*charge U) := by
  induction j with
  | zero =>
    simp only [zero_mul,Nat.zero_add,add_zero,Nat.cast_ofNat]
    exact ⟨a,idx,fun _ _ => rfl,skip_exec a⟩
  | succ j ih =>
    obtain ⟨x,hx,same,run⟩ := ih (by omega)
    have px : Fits x (.cell (pin .prec)) b U := by
      obtain ⟨w,h,hw,eq⟩ := hp.existsWord
      refine ⟨w,?_,hw,eq⟩
      change Stored (x (pin .prec)) w
      rw [same _ (by simp [pin])]
      exact h
    have size := (size_nat (j*b+2)).trans (show j*b+2+1 ≤ U by
      have := Nat.mul_le_mul_right b (show j ≤ 6 by omega)
      omega)
    have next := add_exec hx.parked (hx.fits size) px (by omega)
    have e : ((j*b+2 : Nat) : Int)+(b : Int) = ((Nat.succ j*b+2 : Nat) : Int) := by
      rw [Nat.succ_mul]; push_cast; ring
    rw [e] at next
    refine ⟨_,saved ..,?_,(run.thenDo next).weaken (by rw [Nat.succ_mul]; omega)⟩
    intro i hi
    rw [save_else _ _ hi,same i hi]

theorem degree_exec (hp : Fits a (.cell (pin .prec)) b U) (free : Parked (a (pin .index)))
    (bound : 6*b+2+1 ≤ U) :
    ∃ y, atInt y (pin .index) (6*b+2 : Nat) ∧ (∀ i, i ≠ pin .index → y i = a i) ∧
      Across degree a y (2+7*charge U) := by
  have init' := init_exec true free
  have step' := inc_exec (saved a (pin .index) 1) (U := U)
    (by change 1 ≤ U; omega) (by omega)
  let x := save (save a (pin .index) 1) (pin .index) 2
  have px : Fits x (.cell (pin .prec)) b U := by
    obtain ⟨w,h,hw,eq⟩ := hp.existsWord
    exact ⟨w,h,hw,eq⟩
  obtain ⟨y,hy,keep,run⟩ := plus_exec px (saved ..) bound 6 le_rfl
  refine ⟨y,hy,?_,((init'.thenDo step').thenDo run).weaken (by omega)⟩
  intro i hi
  unfold x at keep
  rw [keep i hi,save_else _ _ hi,save_else _ _ hi]

#print axioms degree_exec
#print axioms sizes

end Build
end CoconutDecember.PEJ3Installed

namespace CoconutDecember.PEJ3Installed

open Turing PETagFrames PEJ3PhysicalHorner PEJ3FixedTape
open PEJ3FixedStack.Multiply (Slot Control program)
open PEJ3ScoreTape (Cell Cursor encodeWord encodeRows)
open PEJ3ScoreBitInput (SignedWord)
open PEJ3WeightBitCost (hornerProduct hornerStep normalizedStep)
open PEJ3FixedStack.Physical (Represents)
open RewindTM (Runs)

set_option autoImplicit false
set_option maxHeartbeats 1400000

variable {A L : Type} [Fintype A] [DecidableEq A] [Fintype L]
open scoped Multiply Update Horner Scan
open Block (Exec atom loop branch)

namespace Move

variable {x y : File A} {p q : Name A} {c d : Cursor}

def push (k : Address A) (c : Cell) := atom (A := A) (.push k (fun _ => c) (.jump ()))

theorem push_exec (tag : Cell) (l r : List Cell) (eq : read x p = ⟨l,r⟩) :
    (push (p,true) tag).Exec x (set x p ⟨l,tag::r⟩) 1 := by
  apply atom_of
  have hl : x (p,false) = l := congrArg Cursor.left eq
  have hr : x (p,true) = r := congrArg Cursor.right eq
  funext ⟨i,j⟩
  by_cases h : i = p
  · subst i
    cases j <;> simp [PETaggedPortsTM.Pulse.eval,set,half,hl,hr]
  · simp [PETaggedPortsTM.Pulse.eval,set,h]

def pour (p q : Name A) : Block A :=
  atom (.peek (p,false) (.pop (p,false) (.push (q,true) (fun i => i.getD .stop) (.jump ()))))

theorem pour_exec (ne : p ≠ q) (tag : Cell) (a b c d : List Cell)
    (src : read x p = ⟨tag::a,b⟩) (dst : read x q = ⟨c,d⟩) :
    (pour p q).Exec x (set (set x p ⟨a,b⟩) q ⟨c,tag::d⟩) 1 := by
  have pl : x (p,false) = tag::a := congrArg Cursor.left src
  have pr : x (p,true) = b := congrArg Cursor.right src
  have ql : x (q,false) = c := congrArg Cursor.left dst
  have qr : x (q,true) = d := congrArg Cursor.right dst
  apply atom_of
  funext ⟨i,j⟩
  by_cases e : i = p
  · subst i; cases j <;> simp [PETaggedPortsTM.Pulse.eval,set,half,ne,pl,pr]
  by_cases h : i = q
  · subst i; cases j <;> simp [PETaggedPortsTM.Pulse.eval,set,half,ne.symm,ql,qr,pl]
  · simp [PETaggedPortsTM.Pulse.eval,set,e,h]

def unload (p q : Name A) := loop (p,false) untilOrigin (pour p q)

theorem unload_exec (ne : p ≠ q) (xs a b c d : List Cell)
    (src : read x p = ⟨xs ++ .origin::a,b⟩) (dst : read x q = ⟨c,d⟩)
    (ok : Cell.origin ∉ xs) :
    (unload p q).Exec x (set (set x p ⟨.origin::a,b⟩) q ⟨c,xs.reverse++d⟩)
      (2*xs.length+1) := by
  induction xs generalizing x d with
  | nil =>
    simp only [List.nil_append,List.reverse_nil,List.length_nil] at src ⊢
    rw [current src,current dst]
    exact Block.exit_loop _ (by rw [head_at false src]; rfl)
  | cons tag xs ih =>
    rw [List.cons_append] at src
    have first := pour_exec ne tag (xs++ .origin::a) b c d src dst
    let y := set (set x p ⟨xs++ .origin::a,b⟩) q ⟨c,tag::d⟩
    have tail := ih (x := y) (tag::d)
      (by unfold y; rw [away _ _ ne,at_set]) (at_set ..)
      (fun hi => ok (List.mem_cons_of_mem _ hi))
    have h : untilOrigin (x (p,false)).head? = true := by
      have nz : tag ≠ .origin := by intro eq; subst tag; exact ok List.mem_cons_self
      rw [head_at false src]
      simp [untilOrigin,nz]
    have run := first.iterate tail h
    unfold y at run
    rw [swap _ _ _ ne.symm,reset,reset] at run
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons]
    exact run.weaken (by omega)

/-- Empty the reverse stack onto the coefficient source. The old
source suffix remains strictly behind the new endRows delimiter. -/
def install (p q : Name A) :=
  ((push (q,true) .endRows).thenDo (unload p q)).thenDo (push (q,true) .origin)

theorem install_exec (ne : p ≠ q) (ws : List SignedWord) (a b c d : List Cell)
    (src : read x p = ⟨(encodeRows ws).reverse ++ .origin::a,b⟩) (dst : read x q = ⟨c,d⟩) :
    (install p q).Exec x (set (set x p ⟨.origin::a,b⟩) q
      (PEJ3PhysicalCoeffSeek.tableCursor ws c d)) (2*(encodeRows ws).length+3) := by
  have first := push_exec .endRows c d dst
  have body := unload_exec (x := set x q ⟨c,.endRows::d⟩) ne (encodeRows ws).reverse
    a b c (.endRows::d) (by rw [away _ _ ne,src]) (at_set ..)
    (fun hi => PEJ3ScoreTape.origin_not_mem_encodeRows _ (List.mem_reverse.mp hi))
  rw [swap _ _ _ ne.symm,reset,List.reverse_reverse,List.length_reverse] at body
  let y := set (set x p ⟨.origin::a,b⟩) q ⟨c,encodeRows ws++ .endRows::d⟩
  have end' := push_exec (p := q) (x := y) .origin c (encodeRows ws++ .endRows::d) (at_set ..)
  unfold y at end'
  rw [reset] at end'
  exact ((first.thenDo body).thenDo end').weaken (by omega)

#print axioms install_exec
end Move
end CoconutDecember.PEJ3Installed

namespace CoconutDecember.PEJ3Installed

open Turing PETagFrames PEJ3PhysicalHorner PEJ3FixedTape
open PEJ3FixedStack.Multiply (Slot Control program)
open PEJ3ScoreTape (Cell Cursor encodeWord encodeRows)
open PEJ3ScoreBitInput (SignedWord)
open PEJ3WeightBitCost (hornerProduct hornerStep normalizedStep)
open PEJ3FixedStack.Physical (Represents)
open RewindTM (Runs)

set_option autoImplicit false
set_option maxHeartbeats 1400000

variable {A L : Type} [Fintype A] [DecidableEq A] [Fintype L]
open scoped Multiply Update Horner Scan Head
open Block (Exec)
open Weight (Ready Parked)
open PEJ3ScoreBitInput (encodeSigned decodeSigned encodeSigned_value)
open PEJ3WeightBitCost (normalizedStep_value)
open PEJ3BitSubtract (value)
open PEJ3ScoreTape (encodeWord_length encodeRows_cons)
open PEJ3FramedHeadBitTime PEJ3FramedHeadBitTime.TapeHead
open PEJ3WeightHornerMeter (generateBelow table table_last)
open PEJ3PhysicalCoeffSeek (coefficientWords tableCursor)
open PEJ3WeightEncode (encode)
open Calc

namespace Build

variable {n kdim d b : Nat} {f : FramedInput n kdim d}

variable (u : Scan.Window f b) {a : Bank A} {i : Aux A}

def opened (orig : Cursor) (w : SignedWord) : Cursor :=
  ⟨.origin::orig.left,encodeWord w ++ orig.right.tail.drop (w.2.length+2)⟩

def showWord (i : Aux A) := Move.shift (.inr i) true

theorem showWord_exec (a : Bank A) (i : Aux A) (w : SignedWord) :
    Across (showWord i) (Calc.write a i w)
      (Function.update a i (opened (a i) w)) 1 := by
  apply Across.lift
  intro s
  have run := Move.shift_exec (x := file (Calc.write a i w) s) (p := .inr i)
    true (encodeWord w++(a i).right.tail.drop (w.2.length+2)) (a i).left .origin
    (by rw [Move.read_aux,Calc.write,Function.update_self]; rfl)
  rw [Move.set_aux,Calc.write,Function.update_idem] at run
  exact run

structure Start (u : Scan.Window f b) (a : Bank A) : Prop where
  den : Stored (a (pin .den)) (false,u.den)
  prec : Stored (a (pin .prec)) (false,u.precision)
  index : Parked (a (pin .index))
  coef : Parked (a (pin .coeff))
  fac : Parked (a (pin .factor))
  tape : ∃ tp, (a (pin .tape)).left = .origin::tp
  cut : Parked (a Build.cut)
  cap : Parked (a upper)

structure Fixed (a y : Bank A) : Prop where
  roles : ∀ i, y (Head.reg i) = a (Head.reg i)
  extra : ∀ i : A, y (.inr (.inr (.inr i))) = a (.inr (.inr (.inr i)))
  den : y (pin .den) = a (pin .den)
  prec : y (pin .prec) = a (pin .prec)
  scores : y (.inl .scores) = a (.inl .scores)
  output : y Head.weights = a Head.weights

structure Placed (u : Scan.Window f b) (a y : Bank A) : Prop extends Fixed a y where
  cut : y Build.cut = opened (a Build.cut) u.cut
  cap : y upper = opened (a upper) (false,u.cap)

def cap : Block (Aux A) := (storeWord (pin .coeff) upper (by simp [pin,upper])).thenDo (showWord upper)

def prepare : Block (Aux A) :=
  ((((chooseCut.thenDo (showWord cut)).thenDo degree).thenDo generate).thenDo cap)

def fee (u : Scan.Window f b) :=
  charge (width u) + 1 + (2+7*charge (width u)) + time (width u) (6*b+2) +
    (Arg.fee (width u)+1)

omit [Fintype A] [DecidableEq A] in
theorem Start.denFits (h : Start u a) : Fits a (.cell (pin .den)) (value u.den) (width u) :=
  ⟨_,h.den,(sizes u).2.1,rfl⟩

omit [Fintype A] [DecidableEq A] in
theorem precFits {x : Bank A} (h : Stored (x (pin .prec)) (false,u.precision)) :
    Fits x (.cell (pin .prec)) b (width u) := by
  refine ⟨(false,u.precision),h,(sizes u).2.2.1,?_⟩
  change (value u.precision : Int) = _
  rw [u.expEq]

theorem prepare_exec (h : Start u a) :
    ∃ y : Bank A, Placed u a y ∧
      y (pin .tape) = stream (a (pin .tape)) (encodeRows u.coeffs) ∧
      Across prepare a y (fee u) := by
  have cutoff := calc_exec true h.cut (precFits u (x := a) h.prec) (h.denFits u)
    (Fits.zero a (width u))
  have eq : Z ((if true then -(b : Int) else b)*value u.den+0) = u.cut := by
    simp only [Scan.Window.cut,PEJ3PhysicalCutoffBuild.cutoffBits_eq,u.expEq,if_true,add_zero,Z]
  unfold save at cutoff
  rw [eq] at cutoff
  let x := Function.update a cut (opened (a cut) u.cut)
  have first : Across (chooseCut.thenDo (showWord cut)) a x (charge (width u)+1) :=
    cutoff.thenDo (showWord_exec a cut u.cut)
  have sz := (sizes u).1
  obtain ⟨y,idY,free,deg⟩ := degree_exec (a := x) (precFits u (x := x) h.prec) h.index sz.digits
  have same (i : Aux A) (ne : i ≠ pin .index) : y i = x i := free i ne
  have den : Fits y (.cell (pin .den)) (value u.den) (width u) := by
    obtain ⟨w,hw,bnd,ea⟩ := (h.denFits u).existsWord
    refine ⟨w,?_,bnd,ea⟩
    change Stored (y (pin .den)) w
    rw [same _ (by simp [pin])]
    exact hw
  obtain ⟨m,ok,keep,out,gen⟩ := generate_exec (a := y) sz den idY
    (by rw [same _ (by simp [pin])]; exact h.coef)
    (by rw [same _ (by simp [pin])]; exact h.fac)
  have orig (i : Aux A) (hi : i ≠ pin .index) (hf : i ≠ pin .factor)
      (hc : i ≠ pin .coeff) (ht : i ≠ pin .tape) : m i = x i :=
    (keep.other i hi hf hc ht).trans (free i hi)
  have cm : Stored (m (pin .coeff)) (false,u.cap) := by
    have canonical := ok.coeff
    unfold atInt at canonical
    rw [z_nat] at canonical
    exact canonical
  have sameCap : m upper = a upper :=
    orig _ (by simp [upper,pin]) (by simp [upper,pin]) (by simp [upper,pin]) (by simp [upper,pin])
  have final := (storeWord_exec (i := pin .coeff) (j := upper) (a := m)
    (w := (false,u.cap)) (by simp [pin,upper]) cm (sameCap.symm ▸ h.cap)).thenDo
    (showWord_exec m upper (false,u.cap))
  let z := Function.update m upper (opened (m upper) (false,u.cap))
  have fixed : Placed u a z := by
    have stable (i : Aux A) (h1 : i ≠ upper) (h2 : i ≠ pin .index) (h3 : i ≠ pin .factor)
        (h4 : i ≠ pin .coeff) (h5 : i ≠ pin .tape) : z i = x i :=
      (Function.update_of_ne h1 _ _).trans (orig i h2 h3 h4 h5)
    refine ⟨⟨fun i => ?_,fun i => ?_,?_,?_,?_,?_⟩,?_,?_⟩
    all_goals first
      | apply stable <;> simp [upper,Head.reg,Head.weights,pin,cut]
      | unfold z; rw [Function.update_self,sameCap]
  have tape : z (pin .tape) = stream (a (pin .tape)) (encodeRows u.coeffs) := by
    unfold z
    rw [Function.update_of_ne (by simp [pin,upper]),out,same _ (by simp [pin])]
    rfl
  refine ⟨z,fixed,tape,((first.thenDo deg).thenDo gen).thenDo (final.weaken ?_)⟩
  have := (sizes u).2.2.2
  change Arg.fee u.cap.length + 1 ≤ Arg.fee (width u) + 1
  unfold Arg.fee
  omega

def install : Block (Aux A) := Move.install (.inr (pin .tape)) (.inl .source)
def program : Block (Aux A) := prepare.thenDo install
def budget := fee u + (2*(encodeRows u.coeffs).length+3)
def remainder (a : Bank A) : Cursor :=
  ⟨(a (pin .tape)).left,(a (pin .tape)).right.drop (encodeRows u.coeffs).length⟩

def loadSource (s : Drive.State) : Drive.State :=
  {s with source := tableCursor u.coeffs s.source.left s.source.right}

/-- The old source's right stack becomes the tail of the newly built
table. The working tape is drained down to its original left marker. -/
theorem run (s : Drive.State) (h : Start u a) (ready : Ready s) :
    ∃ (y : Bank A) (last : Drive.State), Placed u a y ∧
      y (pin .tape) = remainder u a ∧ Ready last ∧
      last.source = tableCursor u.coeffs s.source.left s.source.right ∧
      program.Exec (file a s) (file y last) (budget u) := by
  obtain ⟨mid,ok,tape,first⟩ := prepare_exec u h
  obtain ⟨r,hr,src,gen⟩ := first s ready
  obtain ⟨tp,left⟩ := h.tape
  let t := (a (pin .tape)).right.drop (encodeRows u.coeffs).length
  have send := Move.install_exec (x := file mid r)
    (p := .inr (pin .tape)) (q := .inl .source) (by simp) u.coeffs
    tp t r.source.left r.source.right (by
      rw [Move.read_aux,tape]
      simp only [stream,Move.write,left,t]) rfl
  rw [Move.set_aux,Move.set_core] at send
  have e : (⟨.origin::tp,t⟩ : Cursor) = remainder u a := by rw [remainder,left]
  rw [e] at send
  let y := Function.update mid (pin .tape) (remainder u a)
  have fixed : Placed u a y :=
    ⟨⟨fun i => ok.roles i,fun i => ok.extra i,ok.den,ok.prec,ok.scores,ok.output⟩,ok.cut,ok.cap⟩
  refine ⟨y,loadSource u r,fixed,rfl,⟨hr.acc,hr.score,hr.product,hr.coefficient,hr.banks⟩,
    ?_,gen.thenDo send⟩
  simp [loadSource,src]

def arithmeticFactor (h : Nat) := 30*h^2+133*h+160
def coefficientFactor (h m : Nat) :=
  8*arithmeticFactor h+18+m*(3*arithmeticFactor h+4*h+11)+1+(4*h+16)+
    (2*((m+1)*(h+2))+3)

theorem charge_bound {C B n : Nat} (pos : 1 ≤ B) (sz : n ≤ C*B^2) :
    charge n ≤ arithmeticFactor C * B^4 := by
  have sq := Nat.pow_le_pow_left sz 2
  rw [show (C*B^2)^2 = C^2*B^4 by ring] at sq
  have lin := sz.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right pos (by decide : 2 ≤ 4)))
  have one : 1 ≤ B^4 := one_le_pow₀ pos
  rw [charge_eq,arithmeticFactor,Nat.add_mul,Nat.add_mul,Nat.mul_assoc 30,Nat.mul_assoc 133]
  omega

theorem table_cells :
    (encodeRows u.coeffs).length ≤ ((u.m+1)*(scale u+2))*u.B^3 := by
  have e := Dot.Ports.words_length u.coeffs u.bounds.1
  have hB := u.positive
  have h2 : 1 ≤ u.B^2 := one_le_pow₀ hB
  have top : u.coeffs.length ≤ (u.m+1)*u.B := by
    have := u.degree
    rw [Scan.Window.coeffs,PEJ3PhysicalCoeffSeek.coefficientWords_length,Nat.add_mul,one_mul]
    omega
  have digits : u.c*u.B^2+2 ≤ (scale u+2)*u.B^2 := by
    have hh : u.c*u.B^2 ≤ scale u*u.B^2 := Nat.mul_le_mul_right _ (by unfold scale; omega)
    rw [Nat.add_mul]
    omega
  exact e.trans ((Nat.mul_le_mul top digits).trans_eq (by ring))

theorem time_bound : budget u ≤ coefficientFactor (scale u) u.m * u.B^5 := by
  let H := scale u
  let C := arithmeticFactor H
  let F := 3*C+4*H+11
  let T := u.B^5
  have p := u.positive
  have one : 1 ≤ T := one_le_pow₀ p
  have p4 : 1 ≤ u.B^4 := one_le_pow₀ p
  have c4 : charge (width u) ≤ C * u.B^4 := charge_bound p le_rfl
  have w4 : width u ≤ H*u.B^4 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right p (by decide))
  have c5 : charge (width u) ≤ C*T := c4.trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right p (by decide : 4 ≤ 5)))
  have w5 : width u ≤ H*T := w4.trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right p (by decide : 4 ≤ 5)))
  have step : 1+stepTime (width u) ≤ F*u.B^4 := by
    unfold F stepTime
    rw [Nat.add_mul,Nat.add_mul,Nat.mul_assoc 3,Nat.mul_assoc 4]
    omega
  have gen : (6*b+2)*(1+stepTime (width u)) ≤ u.m*F*T :=
    (Nat.mul_le_mul u.degree step).trans_eq (by unfold T; ring)
  have copy : (encodeRows u.coeffs).length ≤ ((u.m+1)*(H+2))*T :=
    (table_cells u).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right p (by decide : 3 ≤ 5)))
  unfold budget fee time loopTime Arg.fee
  rw [show coefficientFactor (scale u) u.m * u.B^5 =
    8*(C*T)+18*T + u.m*F*T + T + (4*(H*T)+16*T)+
      (2*((u.m+1)*(H+2)*T)+3*T) by unfold T F C H coefficientFactor; ring]
  omega

#print axioms prepare_exec
#print axioms run
#print axioms time_bound

open Head (Role reg weights)
open Head.Projection (marker common)
open Head.Division (Zone)
open Head.Prepared (Result Base Recovered prescribed)
open Head.Prepared.Cost (Widths)
open Head.Prepared.Normal (image)

abbrev ext (i : A) : Aux A := .inr (.inr (.inr i))

/-- All still-required ports, with no prepared coefficients, cap,
cutoff, mass, weighted sum, bit width of a computed word or fuel. -/
structure Layout (f : FramedInput n kdim d) (g : Nat) (a : Bank A) where
  z : Zone
  sp : List Cell
  st : List Cell
  junk : List Cell
  old : List Cell
  weightJunk : List Cell
  mp : List Cell
  mt : List Cell
  gt : List Cell
  ct : List Cell
  zone : z.here a = a
  empty : z.out = ⟨[],junk⟩
  cache : a (reg .cache) = f.cacheEnd
  grid : a (reg .grid) = marker 0 g gt
  birth : a (reg .common) = marker 0 (common f) ct
  mass : a (reg .mass) = ⟨mp,.origin::mt⟩
  vals : a (reg .values) = ⟨[],old⟩
  scores : a (.inl .scores) = Scan.rowsFront (image f) sp st
  weights : a Head.weights = ⟨[],weightJunk⟩

variable {g J field : Nat} {u : Scan.Window f b}

def Layout.edges (x : Layout f g a) (u : Scan.Window f b) : Head.Edges :=
  let cw := opened (a cut) u.cut
  let bw := opened (a upper) (false,u.cap)
  ⟨x.sp,x.st,cw.left,(a cut).right.tail.drop (u.cut.2.length+2),
    bw.left,(a upper).right.tail.drop (u.cap.length+2),x.weightJunk⟩

def view (a : Bank A) (i : Role ⊕ (Pin ⊕ A)) := a (.inr i)

def makeBase {y : Bank A} (x : Layout f g a) (h : Widths u g J field)
    (s r : Drive.State) (ok : Placed u a y) (valid : Ready r)
    (tab : r.source = tableCursor u.coeffs s.source.left s.source.right) :
    Base f b g (Head.Prepared.Cost.width u field) u (view y) r x.z :=
  Head.Prepared.layout u g J field h (view y) r x.z s.source.left s.source.right
    x.mp x.mt x.gt x.ct x.junk valid tab ((ok.roles _).trans x.mass) ((ok.roles _).trans x.cache)
    ((ok.roles _).trans x.grid) ((ok.roles _).trans x.birth) x.empty

omit [Fintype A] in
theorem handoff {y : Bank A} (x : Layout f g a)
    (r : Drive.State) {W : Nat} (ok : Placed u a y)
    (base : Base f b g W u (view y) r x.z) :
    Head.Prepared.Normal.initial base (x.edges u) x.old = y := by
  funext i
  rcases i with i | i | _
  · cases i with
    | scores => exact (ok.scores.trans x.scores).symm
    | cutoff => exact ok.cut.symm
    | cap => exact ok.cap.symm
    | output => exact (ok.output.trans x.weights).symm
  · have zone : x.z.here a (reg i) = y (reg i) :=
      (congrFun x.zone _).trans (ok.roles i).symm
    cases i with
    | values => exact (ok.roles _ |>.trans x.vals).symm
    | _ => first | rfl | exact zone
  · rfl

structure Return (x : Layout f g a) (u : Scan.Window f b) (field : Nat)
    (s : Drive.State) (y : Bank A) (r : Result) : Prop where
  valid : Ready r.last
  table : r.last.source = tableCursor u.coeffs s.source.left s.source.right
  cache : y (reg .cache) = f.cacheEnd
  grid : y (reg .grid) = a (reg .grid)
  birth : y (reg .common) = a (reg .common)
  scores : y (.inl .scores) = Scan.rowsEnd (image f) x.sp x.st
  weights : y Head.weights = Scan.rowsFront u.weightImage [] (Head.wTail u (x.edges u))
  mass : y (reg .mass) = Drive.atOrigin (false,r.den) x.mp (x.mt.drop (r.den.length+2))
  eq : value r.den = ((scoreWeightWords f b).map value).sum
  positive : 0 < value r.den
  denWidth : r.den.length ≤ Dot.Ports.cap (Head.Prepared.Cost.width u field) (n+1)
  output : y (reg .output) = Head.Lanes.front g r.out x.junk
  length : r.out.length = d
  width : ∀ w ∈ r.out, w.2.length ≤ Dot.Ports.cap (Head.Prepared.Cost.width u field) (n+1)+g+1
  read : PEJ3FramedHeadBitTime.Output.readFrame d (y (reg .output)) = some (r.report g x.junk)
  den : y (pin .den) = a (pin .den)
  precision : y (pin .prec) = a (pin .prec)
  outside : ∀ i : A, y (ext i) = a (ext i)

def joined (kdim d : Nat) : Block (Aux A) := program.thenDo (Head.Prepared.block kdim d)

def total (u : Scan.Window f b) (g field : Nat) :=
  budget u + Head.Prepared.total u (Head.Prepared.Cost.width u field) g

theorem joined_exec (x : Layout f g a) (h : Widths u g J field) (init : Start u a)
    (s : Drive.State) (ready : Ready s) :
    ∃ (y : Bank A) (r : Result), Return x u field s y r ∧
      r.out.map (Head.Lanes.readout g) = List.ofFn (Head.Lanes.reference f b g) ∧
      (joined kdim d).Exec (file a s) (file y r.last) (total u g field) := by
  obtain ⟨mid,work,placed,_,ok,tab,first⟩ := run u s init ready
  let base := makeBase x h s work placed ok tab
  obtain ⟨r,ret,answer,second⟩ := Head.Prepared.Normal.run base (x.edges u) x.old
  rw [handoff x work placed] at second
  let y := Head.Prepared.Normal.finish base (x.edges u) r
  have output : y (reg .output) = Head.Lanes.front g r.out x.junk := ret.output
  have read := Head.Lanes.consume g r.out x.junk
  rw [ret.length] at read
  refine ⟨y,r,?_,answer,first.thenDo second⟩
  refine ⟨ret.ready,ret.source.trans tab,ret.cache,ret.grid.trans x.grid.symm,
    ret.birth.trans x.birth.symm,rfl,ret.weightsAt,ret.mass,ret.eq,ret.positive,
    ret.denWidth,output,ret.length,ret.width,?_,placed.den,placed.prec,placed.extra⟩
  rw [output]
  exact read

def factor (u : Scan.Window f b) (field : Nat) :=
  coefficientFactor (scale u) u.m + Head.Prepared.Cost.constant u field

theorem row_bound (h : Widths u g J field) :
    total u g field ≤ factor u field*(J*u.B^5+J^3*u.B^4) := by
  rw [factor,Nat.add_mul]
  exact Nat.add_le_add ((time_bound u).trans (Nat.mul_le_mul_left _
    ((Nat.le_mul_of_pos_left _ h.hJ).trans (Nat.le_add_right _ _)))) h.row_time

theorem joined_runs (x : Layout f g a) (h : Widths u g J field) (init : Start u a)
    (s : Drive.State) (ready : Ready s) (τ V : ℚ)
    (hb : b = J3.exponentialBits (n+1) τ V) (hg : g = J5.vectorBits d τ)
    (t : Table (Aux A) L) (pc : (joined (A := A) kdim d).Label ↪ L) (ret : L)
    (put : (joined kdim d).Installed t pc ret) :
    ∃ (y : Bank A) (r : Result) (ticks : Nat), Return x u field s y r ∧
      r.out.map (Head.Lanes.readout g) = List.ofFn (prescribed f τ V) ∧
      ticks ≤ total u g field ∧ ticks ≤ factor u field*(J*u.B^5+J^3*u.B^4) ∧
      Runs (machine t).step (atPC t (pc (joined kdim d).entry) a s) (atPC t ret y r.last) ticks := by
  obtain ⟨y,r,got,answer,e⟩ := joined_exec x h init s ready
  obtain ⟨ticks,paid,trace⟩ := e L t pc ret put
  rw [point_file,point_file] at trace
  rw [Head.Prepared.reference_eq _ τ V hb hg] at answer
  exact ⟨y,r,ticks,got,answer,paid,paid.trans (row_bound h),trace⟩

#print axioms handoff
#print axioms row_bound
#print axioms joined_runs

end Build
end CoconutDecember.PEJ3Installed

namespace CoconutDecember.PEJ3Installed

open Turing PETagFrames PEJ3PhysicalHorner PEJ3FixedTape
open PEJ3FixedStack.Multiply (Slot Control program)
open PEJ3ScoreTape (Cell Cursor encodeWord encodeRows)
open PEJ3ScoreBitInput (SignedWord)
open PEJ3WeightBitCost (hornerProduct hornerStep normalizedStep)
open PEJ3FixedStack.Physical (Represents)
open RewindTM (Runs)

set_option autoImplicit false
set_option maxHeartbeats 1400000

variable {A L : Type} [Fintype A] [DecidableEq A] [Fintype L]
open scoped Multiply Update Horner Scan Head
open Block (Exec)
open Weight (Ready Parked)
open PEJ3ScoreBitInput (encodeSigned decodeSigned encodeSigned_value)
open PEJ3WeightBitCost (normalizedStep_value)
open PEJ3BitSubtract (value)
open PEJ3ScoreTape (encodeWord_length encodeRows_cons)
open PEJ3FramedHeadBitTime PEJ3FramedHeadBitTime.TapeHead
open PEJ3WeightHornerMeter (generateBelow table table_last)
open PEJ3PhysicalCoeffSeek (coefficientWords tableCursor)
open PEJ3WeightEncode (encode)
open Calc

namespace Build

namespace Check
open Head.Check (work old past zone scratch sampleCache exampleGrid get parkedWord cells)
open Head.Projection (marker)
open Head (reg)
open PEJ3CacheValueProjection (CacheRow cacheCells)
open Scan (rowsFront rowsEnd)
open PEJ3PhysicalCutoffBuild (cutoffBits)

/-- All coefficient, clipping and division scratch starts with stale
cells. Only the denominator and precision ports have live input words. -/
def start (D b g S : Nat) (cache : Cursor) (scores : List SignedWord) : Bank Unit :=
  let work : Pin ⊕ Unit → Cursor := fun
    | .inl .den => Drive.atOrigin (false,encode D) past old
    | .inl .prec => Drive.atOrigin (false,encode b) old past
    | .inl .tape => ⟨.origin::past,old⟩
    | _ => ⟨past,.origin::old⟩
  let ext : Head.Role ⊕ (Pin ⊕ Unit) → Cursor := fun
    | .inl .cache => cache
    | .inl r => exampleGrid g S (.inl r)
    | .inr i => work i
  let z := {zone with out := (⟨[],scratch.right⟩ : Cursor)}
  let stale : Cursor := ⟨past,.origin::old⟩
  z.here (Scan.bank ext (rowsFront (encodeRows scores) past old) stale stale ⟨[],old⟩)

def empty : Drive.State := {work 1 0 with source := ⟨past,old⟩}

def check {k d : Nat} (D b g S : Nat) (scores : List SignedWord)
    (rows : List (CacheRow k d)) : Option (Nat × List Int × Int × Bool) := do
  let cache : Cursor := ⟨(cacheCells rows).reverse,.endRows::old⟩
  let mem := start D b g S cache scores
  let t := (joined (A := Unit) k d).standalone
  let (n,cfg) ← observe t (fun | .inr () => true | _ => false) 300000 0
    (atPC t t.start mem empty)
  let atAux := fun i => get (t := t) cfg (.inr i)
  let read := fun r => atAux (reg r)
  let out ← PEJ3FramedHeadBitTime.Output.readFrame d (read .output)
  let den ← parkedWord (read .mass)
  let cap := (false,encode (PEJ3TaylorBits.commonDen D (6*b+2)))
  let coeffs := coefficientWords D (6*b+2)
  let good := decide (read .output = Head.Lanes.front g out.words scratch.right) &&
    decide (out.grid = g) && decide (read .grid = marker 0 g old) &&
    decide (read .common = marker 0 S old) && decide (read .cache = cache) &&
    decide (atAux (.inl .scores) = rowsEnd (encodeRows scores) past old) &&
    decide (atAux cut = opened (mem cut) (cutoffBits (encode D) (encode b))) &&
    decide (atAux upper = opened (mem upper) cap) &&
    decide (atAux Head.weights = rowsFront (Head.Check.cells D b scores) [] (old.drop ((Head.Check.cells D b scores).length+1))) &&
    decide (get (t := t) cfg (.inl .source) = tableCursor coeffs past old) &&
    decide (atAux (pin .tape) = ⟨.origin::past,old.drop (encodeRows coeffs).length⟩) &&
    decide (atAux (pin .den) = mem (pin .den)) && decide (atAux (pin .prec) = mem (pin .prec)) &&
    decide (atAux (ext ()) = mem (ext ())) &&
    PEJ3MultiplyTM.slots.all (fun i => (cfg.stk (.inl i)).isEmpty) &&
    cfg.var.1.isNone && cfg.var.2.isNone
  return (n,out.words.map decodeSigned,decodeSigned den,good)

def canonicalScores := [Z 0,Z (-1),Z 0]
def boundaryScores := [Z (-3),Z (-2),Z 0]

def limitRows : List (CacheRow 1 2) :=
  [⟨1,fun _ => Z (-3), ![Z 1,Z (-1)]⟩,
   ⟨1,fun _ => Z (-2), ![Z (-2),Z 2]⟩,
   ⟨1,fun _ => Z 0, ![Z 0,Z 0]⟩]


def samples :=
  [check 2 1 3 1 canonicalScores Head.Check.sampleRows,
   check 2 1 2 1 boundaryScores limitRows,
   check 1 0 0 0 [Z 0] [Head.Check.singletonRow]]

#eval samples
#guard samples == [some (30800,[-3,6],26904401,true),some (27180,[-2,1],14119168,true),
                   some (3100,[-5],2,true)]

end Check
end Build
end CoconutDecember.PEJ3Installed

namespace CoconutDecember.PEJ3Installed

open Turing PETagFrames PEJ3PhysicalHorner PEJ3FixedTape
open PEJ3FixedStack.Multiply (Slot Control program)
open PEJ3ScoreTape (Cell Cursor encodeWord encodeRows)
open PEJ3ScoreBitInput (SignedWord)
open PEJ3WeightBitCost (hornerProduct hornerStep normalizedStep)
open PEJ3FixedStack.Physical (Represents)
open RewindTM (Runs)

set_option autoImplicit false
set_option maxHeartbeats 1400000

variable {A L : Type} [Fintype A] [DecidableEq A] [Fintype L]
open scoped Multiply Update Horner Scan Head
open Block (Exec)
open Weight (Ready Parked)
open PEJ3ScoreBitInput (encodeSigned decodeSigned encodeSigned_value)
open PEJ3WeightBitCost (normalizedStep_value)
open PEJ3BitSubtract (value)
open PEJ3ScoreTape (encodeWord_length encodeRows_cons)
open PEJ3FramedHeadBitTime PEJ3FramedHeadBitTime.TapeHead
open PEJ3WeightHornerMeter (generateBelow table table_last)
open PEJ3PhysicalCoeffSeek (coefficientWords tableCursor)
open PEJ3WeightEncode (encode)
open Calc

open scoped Build
open Scan (rowsFront rowsEnd)
open Build (cells cells_cons)
open PEJ3IntegerShift (scanMax maxScore)

namespace Calc

variable {a : Memory A} {i : A}

/-- Rewind to the unique empty left edge. No budget depends on the
stale part of the right stack beyond the terminator. -/
theorem rewind (body t : List Cell) (src : a i = ⟨body.reverse,t⟩) :
    Across (Move.home (.inr i)) a (Function.update a i ⟨[],body++t⟩) (2*body.length+1) := by
  apply Across.modify
  intro s
  exact Move.home_exec (p := .inr i) (x := file a s) body t src

def endFrame (i : A) : Block A := (emit i .endRows).thenDo (Move.home (.inr i))

def tailAfter (body old : List Cell) := old.drop (body.length+1)

theorem endFrame_exec (body t : List Cell) (src : a i = stream ⟨[],t⟩ body) :
    Across (endFrame i) a (Function.update a i (rowsFront body [] (tailAfter body t)))
      (2*body.length+4) := by
  have first := emit_exec a i .endRows
  rw [src,stream_assoc] at first
  have next := rewind (i := i) (a := Function.update a i (stream ⟨[],t⟩ (body++[.endRows])))
    (body++[.endRows]) (tailAfter body t)
    (by simp [stream,Move.write,tailAfter])
  rw [Function.update_idem,List.append_assoc,List.singleton_append,List.length_append,
    List.length_singleton] at next
  exact (first.thenDo next).weaken (by omega)

def readWord (i j : A) (ne : i ≠ j) := Move.stage (.inr i) (.inr j) (by simpa)

end Calc
end CoconutDecember.PEJ3Installed

namespace CoconutDecember.PEJ3Installed

open Turing PETagFrames PEJ3PhysicalHorner PEJ3FixedTape
open PEJ3FixedStack.Multiply (Slot Control program)
open PEJ3ScoreTape (Cell Cursor encodeWord encodeRows)
open PEJ3ScoreBitInput (SignedWord)
open PEJ3WeightBitCost (hornerProduct hornerStep normalizedStep)
open PEJ3FixedStack.Physical (Represents)
open RewindTM (Runs)

set_option autoImplicit false
set_option maxHeartbeats 1400000

variable {A L : Type} [Fintype A] [DecidableEq A] [Fintype L]
open scoped Multiply Update Horner Scan Head
open Block (Exec)
open Weight (Ready Parked)
open PEJ3ScoreBitInput (encodeSigned decodeSigned encodeSigned_value)
open PEJ3WeightBitCost (normalizedStep_value)
open PEJ3BitSubtract (value)
open PEJ3ScoreTape (encodeWord_length encodeRows_cons)
open PEJ3FramedHeadBitTime PEJ3FramedHeadBitTime.TapeHead
open PEJ3WeightHornerMeter (generateBelow table table_last)
open PEJ3PhysicalCoeffSeek (coefficientWords tableCursor)
open PEJ3WeightEncode (encode)
open Calc

open scoped Build
open Scan (rowsFront rowsEnd)
open Build (cells cells_cons)
open PEJ3IntegerShift (scanMax maxScore)
namespace Shift


/-- Two left-to-right traversals on the same raw-score tape. The first
seeds from the first actual row, even when every score is negative.
The second subtracts that attained maximum and emits canonical signs. -/
inductive Pin where
  | raw | item | best | diff
  deriving DecidableEq, Repr

scoped instance pins : Fintype Pin :=
  Fintype.ofList [.raw,.item,.best,.diff] (by intro i; cases i <;> decide)

abbrev Aux (A : Type) := Build.Aux (Pin ⊕ A)
abbrev Bank (A : Type) := Memory (Aux A)
abbrev pin (p : Pin) : Aux A := Build.ext (.inl p)
abbrev ext (i : A) : Aux A := Build.ext (.inr i)
abbrev out : Aux A := .inl .scores

variable {a y z : Bank A} {v w : Int} {U : Nat} {xs : List Int} {past tail : List Cell}

structure Keeps (a y : Bank A) : Prop where
  other : ∀ i, i ≠ pin .raw → i ≠ pin .item → i ≠ pin .best → i ≠ pin .diff →
    i ≠ out → y i = a i

omit [Fintype A] [DecidableEq A] in
theorem Keeps.refl (a : Bank A) : Keeps a a := ⟨by intros; rfl⟩

omit [Fintype A] [DecidableEq A] in
theorem Keeps.trans (h : Keeps a y) (e : Keeps y z) : Keeps a z :=
  ⟨fun i r j b d o => (e.other i r j b d o).trans (h.other i r j b d o)⟩

structure Active (a : Bank A) (w : Int) : Prop where
  item : Parked (a (pin .item))
  best : atInt a (pin .best) w
  diff : Parked (a (pin .diff))

def seed : Block (Aux A) :=
  Move.stage (.inr (pin .raw)) (.inr (pin .best)) (by simp [pin,Build.ext])

def takeDiff : Block (Aux A) :=
  (Move.stage (.inr (pin .raw)) (.inr (pin .item)) (by simp [pin,Build.ext])).thenDo
    (Calc.sub (pin .diff) (.cell (pin .item)) (.cell (pin .best)))

def replaceBest : Block (Aux A) :=
  storeWord (pin .item) (pin .best) (by simp [pin,Build.ext])

def choose : Block (Aux A) := testIf (minus (pin .diff)) Calc.skip replaceBest

def step (emit : Bool) : Block (Aux A) :=
  takeDiff.thenDo (if emit then Calc.append (pin .diff) out else choose)

def loop (emit : Bool) : Block (Aux A) :=
  Block.loop (.inr (pin .raw),true) Dot.Ports.hasWord (step emit)

def ret (emit : Bool) (w v : Int) := if emit then w else max w v
def piece (emit : Bool) (w v : Int) := if emit then encodeWord (Z (v-w)) else []

def rowTime (U : Nat) := charge U + 6*U + 40
def loopTime (U m : Nat) := m*(1+rowTime U)+1

theorem take_exec (one : 1 ≤ U) (hw : size w ≤ U) (hv : size v ≤ U)
    (ready : Active a w) (src : a (pin .raw) = ⟨past,encodeWord (Z v)++tail⟩) :
    ∃ y, Keeps a y ∧ y out = a out ∧
      y (pin .raw) = ⟨(encodeWord (Z v)).reverse++past,tail⟩ ∧
      atInt y (pin .best) w ∧ atInt y (pin .item) v ∧ atInt y (pin .diff) (v-w) ∧
      Across takeDiff a y (2*size v+8+charge U) := by
  have take := copy_marked a (pin .raw) (pin .item) (by simp [pin,Build.ext])
    past tail (Z v) src ready.item
  let m := Function.update (save a (pin .item) v) (pin .raw) ⟨(encodeWord (Z v)).reverse++past,tail⟩
  have x : atInt m (pin .item) v := saved a (pin .item) v
  have b : atInt m (pin .best) w := ready.best
  have free : Parked (m (pin .diff)) := ready.diff
  have diff := sub_exec free (x.fits hv) (b.fits hw) one
  refine ⟨save m (pin .diff) (v-w),⟨?_⟩,rfl,?_,b,x,saved ..,take.thenDo diff⟩
  · intro i r j _ d _
    unfold m
    rw [save_else _ _ d,Function.update_of_ne r,save_else _ _ j]
  · simp [m,save,write,pin,Build.ext]

theorem diff_size (hw : size w ≤ U) (hv : size v ≤ U) : size (v-w) ≤ U+3 := by
  have e := compute_width true (Z w) (Z 1) (Z v)
  have h1 : (Z 1).2.length = 1 := by decide
  rw [h1] at e
  have eq : compute true (Z w) (Z 1) (Z v) = Z (v-w) := by
    simp [compute,Z,encodeSigned_value,sub_eq_add_neg,add_comm]
  rw [eq] at e
  unfold size at *
  omega

theorem step_exec (emit : Bool) (one : 1 ≤ U) (hw : size w ≤ U) (hv : size v ≤ U)
    (ready : Active a w) (src : a (pin .raw) = ⟨past,encodeWord (Z v)++tail⟩) :
    ∃ y, Active y (ret emit w v) ∧ Keeps a y ∧ y out = stream (a out) (piece emit w v) ∧
      y (pin .raw) = ⟨(encodeWord (Z v)).reverse++past,tail⟩ ∧
      Across (step emit) a y (rowTime U) := by
  obtain ⟨m,keeps,output,raw,b,x,d,take⟩ := take_exec one hw hv ready src
  cases emit with
  | true =>
    have put := append_exec (a := m) (i := pin .diff) (j := out)
      (by simp [pin,out,Build.ext]) (w := Z (v-w)) d
    let y := Function.update m out (stream (m out) (encodeWord (Z (v-w))))
    refine ⟨y,⟨x.parked,b,d.parked⟩,keeps.trans ⟨?_⟩,?_,raw,(take.thenDo put).weaken ?_⟩
    · intro i _ _ _ _ h
      exact Function.update_of_ne h _ _
    · rw [show y out = _ from Function.update_self ..,output]; rfl
    · have h := diff_size hw hv
      unfold rowTime
      unfold size at *
      omega
  | false =>
    have sign := minus_test d
    by_cases neg : v-w < 0
    · rw [decide_eq_true neg] at sign
      have keep : Across choose m m (1+1) := (skip_exec m).yes replaceBest sign
      rw [show ret false w v = w from max_eq_left (by omega)]
      refine ⟨m,⟨x.parked,b,d.parked⟩,keeps,?_,raw,(take.thenDo keep).weaken ?_⟩
      · simpa [piece] using output
      · unfold rowTime; omega
    · rw [decide_eq_false neg] at sign
      have replace := storeWord_exec (i := pin .item) (j := pin .best)
        (by simp [pin,Build.ext]) (a := m) (w := Z v) x b.parked
      have put : Across choose m (save m (pin .best) v) (1+Arg.fee (size v)) :=
        replace.no Calc.skip sign
      rw [show ret false w v = v from max_eq_right (by omega)]
      refine ⟨save m (pin .best) v,⟨x.parked,saved ..,d.parked⟩,keeps.trans ⟨?_⟩,?_,raw,(take.thenDo put).weaken ?_⟩
      · intro i _ _ ne _ _
        exact save_else _ _ ne
      · rw [show piece false w v = [] from rfl,stream_nil]
        exact output
      · unfold rowTime Arg.fee; omega

def finish (emit : Bool) (w : Int) (xs : List Int) :=
  if emit then w else xs.foldl max w

def pieces (emit : Bool) (w : Int) (xs : List Int) :=
  if emit then cells (xs.map (· - w)) else []

theorem finish_cons (emit : Bool) (w v : Int) (xs : List Int) :
    finish emit w (v::xs) = finish emit (ret emit w v) xs := by cases emit <;> rfl

theorem pieces_cons (emit : Bool) (w v : Int) (xs : List Int) :
    pieces emit w (v::xs) = piece emit w v ++ pieces emit (ret emit w v) xs := by
  cases emit <;> rfl

theorem loop_exec (emit : Bool) (one : 1 ≤ U) (hw : size w ≤ U) (hx : ∀ i ∈ xs, size i ≤ U)
    (ready : Active a w) (src : a (pin .raw) = rowsFront (cells xs) past tail) :
    ∃ y, Active y (finish emit w xs) ∧ Keeps a y ∧
      y out = stream (a out) (pieces emit w xs) ∧ y (pin .raw) = rowsEnd (cells xs) past tail ∧
      Across (loop emit) a y (loopTime U xs.length) := by
  induction xs generalizing w a past with
  | nil =>
    have stop : Dot.Ports.hasWord (seen a (pin .raw) true) = false := by
      rw [seen,src]; rfl
    have done : finish emit w [] = w ∧ pieces emit w [] = [] := by cases emit <;> exact ⟨rfl,rfl⟩
    rw [done.1,done.2,stream_nil]
    exact ⟨a,ready,Keeps.refl _,rfl,src,(Across.exit _ stop).weaken (by simp [loopTime])⟩
  | cons v xs ih =>
    have go : Dot.Ports.hasWord (seen a (pin .raw) true) = true := by rw [seen,src]; rfl
    have hv := hx v List.mem_cons_self
    rw [rowsFront,cells_cons,List.append_assoc] at src
    obtain ⟨m,active,keeps,output,raw,tick⟩ := step_exec emit one hw hv ready src
    have hy : size (ret emit w v) ≤ U := by
      cases emit
      · change size (max w v) ≤ U
        rcases le_total w v with le | le
        · rwa [max_eq_right le]
        · rwa [max_eq_left le]
      · exact hw
    obtain ⟨y,active',keeps',output',raw',rest⟩ :=
      ih hy (fun i hi => hx i (List.mem_cons_of_mem v hi)) active
        (past := (encodeWord (Z v)).reverse++past) raw
    rw [finish_cons]
    refine ⟨y,active',keeps.trans keeps',?_,?_,
      (tick.iterate rest go).weaken ?_⟩
    · rw [output',output,stream_assoc,pieces_cons]
    · rw [raw',rowsEnd,rowsEnd,cells_cons,List.reverse_append,List.append_assoc]
    · simp only [loopTime,List.length_cons,Nat.succ_mul]; omega

theorem max_fold {n : Nat} (r : Fin n → Int) (best : Int) (l : List (Fin n)) :
    (l.map r).foldl max best = (scanMax r best l).1 := by
  induction l generalizing best with
  | nil => rfl
  | cons i is ih => exact ih _

theorem max_ofFn {n : Nat} (r : Fin (n+1) → Int) :
    (List.ofFn (fun i : Fin n => r i.succ)).foldl max (r 0) = maxScore r := by
  have h := max_fold (fun i : Fin n => r i.succ) (r 0) (List.finRange n)
  simp only [List.finRange,List.map_ofFn,Function.comp_def] at h
  exact h

theorem tape_length (hx : ∀ i ∈ xs, size i ≤ U) :
    (cells xs).length ≤ xs.length*(U+2) := by
  induction xs with
  | nil => simp [cells,encodeRows]
  | cons v xs ih =>
    rw [cells_cons,List.length_append,encodeWord_length,List.length_cons,Nat.succ_mul]
    have h := ih (fun i hi => hx i (List.mem_cons_of_mem v hi))
    have hv : (Z v).2.length ≤ U := hx _ List.mem_cons_self
    omega

#print axioms step_exec
#print axioms loop_exec
#print axioms max_ofFn
end Shift
end CoconutDecember.PEJ3Installed

namespace CoconutDecember.PEJ3Installed

open Turing PETagFrames PEJ3PhysicalHorner PEJ3FixedTape
open PEJ3FixedStack.Multiply (Slot Control program)
open PEJ3ScoreTape (Cell Cursor encodeWord encodeRows)
open PEJ3ScoreBitInput (SignedWord)
open PEJ3WeightBitCost (hornerProduct hornerStep normalizedStep)
open PEJ3FixedStack.Physical (Represents)
open RewindTM (Runs)

set_option autoImplicit false
set_option maxHeartbeats 1400000

variable {A L : Type} [Fintype A] [DecidableEq A] [Fintype L]
open scoped Multiply Update Horner Scan Head
open Block (Exec)
open Weight (Ready Parked)
open PEJ3ScoreBitInput (encodeSigned decodeSigned encodeSigned_value)
open PEJ3WeightBitCost (normalizedStep_value)
open PEJ3BitSubtract (value)
open PEJ3ScoreTape (encodeWord_length encodeRows_cons)
open PEJ3FramedHeadBitTime PEJ3FramedHeadBitTime.TapeHead
open PEJ3WeightHornerMeter (generateBelow table table_last)
open PEJ3PhysicalCoeffSeek (coefficientWords tableCursor)
open PEJ3WeightEncode (encode)
open Calc

open scoped Build
open Scan (rowsFront rowsEnd)
open Build (cells cells_cons)
open PEJ3IntegerShift (scanMax maxScore)
namespace Shift

open scoped Shift
variable {a y z : Bank A} {v w : Int} {U : Nat} {xs : List Int} {past tail : List Cell}

structure Start (a : Bank A) (xs : List Int) (t j : List Cell) : Prop where
  raw : a (pin .raw) = rowsFront (cells xs) [] t
  item : Parked (a (pin .item))
  best : Parked (a (pin .best))
  diff : Parked (a (pin .diff))
  scores : a out = ⟨[],j⟩

def first : Block (Aux A) := (seed.thenDo (loop false)).thenDo (Move.home (.inr (pin .raw)))
def second : Block (Aux A) := (loop true).thenDo (endFrame out)
def program : Block (Aux A) := first.thenDo second

def firstTime (U m : Nat) := 2*U+8+loopTime U m+(2*((m+1)*(U+2))+1)
def secondTime (U m : Nat) := loopTime U m+(2*(m*(U+5))+4)
def budget (U n : Nat) := firstTime U n+secondTime U (n+1)

variable {junk : List Cell}

theorem first_exec (one : 1 ≤ U) (hv : size v ≤ U) (hx : ∀ i ∈ xs, size i ≤ U)
    (start : Start a (v::xs) tail junk) :
    ∃ y, Active y (xs.foldl max v) ∧ Keeps a y ∧ y out = ⟨[],junk⟩ ∧
      y (pin .raw) = rowsFront (cells (v::xs)) [] tail ∧
      Across first a y (firstTime U xs.length) := by
  have src := start.raw
  rw [rowsFront,cells_cons,List.append_assoc] at src
  have take := copy_marked a (pin .raw) (pin .best) (by simp [pin,Build.ext]) []
    (cells xs ++ .endRows::tail) (Z v) src start.best
  rw [List.append_nil] at take
  let m := Function.update (save a (pin .best) v) (pin .raw)
    (rowsFront (cells xs) (encodeWord (Z v)).reverse tail)
  have keep : Keeps a m := by
    refine ⟨?_⟩
    intro i r _ b _ _
    unfold m
    rw [Function.update_of_ne r,save_else _ _ b]
  have live : Active m v := ⟨start.item,saved a (pin .best) v,start.diff⟩
  obtain ⟨t,ready,held,output,raw,body⟩ := loop_exec (a := m) false one hv hx live
    (past := (encodeWord (Z v)).reverse) (tail := tail) (by simp [m])
  have endRaw : t (pin .raw) = ⟨(cells (v::xs)).reverse,.endRows::tail⟩ := by
    rw [raw,rowsEnd,cells_cons,List.reverse_append]
  have back := rewind _ _ endRaw
  have endOut : t out = ⟨[],junk⟩ := by
    rw [output,show pieces false v xs = [] by rfl,stream_nil]
    exact start.scores
  let z := Function.update t (pin .raw) (rowsFront (cells (v::xs)) [] tail)
  have last : Keeps t z := ⟨fun _ r _ _ _ _ => Function.update_of_ne r _ _⟩
  refine ⟨z,⟨ready.item,ready.best,ready.diff⟩,(keep.trans held).trans last,endOut,
    Function.update_self ..,((take.thenDo body).thenDo back).weaken ?_⟩
  have length : (cells (v::xs)).length ≤ (xs.length+1)*(U+2) :=
    tape_length (List.forall_mem_cons.mpr ⟨hv,hx⟩)
  unfold firstTime
  unfold size at hv
  omega

theorem second_exec (one : 1 ≤ U) (hw : size w ≤ U) (hx : ∀ i ∈ xs, size i ≤ U)
    (active : Active a w) (src : a (pin .raw) = rowsFront (cells xs) [] tail)
    (out0 : a out = ⟨[],junk⟩) :
    let body := cells (xs.map (· - w))
    ∃ y, Active y w ∧ Keeps a y ∧ y out = rowsFront body [] (tailAfter body junk) ∧
      y (pin .raw) = rowsEnd (cells xs) [] tail ∧ Across second a y (secondTime U xs.length) := by
  intro body
  obtain ⟨t,live,held,output,raw,scan⟩ := loop_exec true one hw hx active src
  rw [out0] at output
  have close := endFrame_exec (a := t) (i := out) body junk output
  let z := Function.update t out (rowsFront body [] (tailAfter body junk))
  have last : Keeps t z := ⟨fun _ _ _ _ _ o => Function.update_of_ne o _ _⟩
  refine ⟨z,⟨live.item,live.best,live.diff⟩,held.trans last,Function.update_self ..,raw,
    (scan.thenDo close).weaken ?_⟩
  have len : body.length ≤ xs.length*(U+5) := by
    have h := tape_length (xs := xs.map (· - w)) (U := U+3) (by
      intro j hj
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hj
      exact diff_size hw (hx i hi))
    rw [List.length_map] at h
    exact h
  unfold secondTime
  omega

variable {n k d b : Nat} {f : FramedInput n k d}

def raw (f : FramedInput n k d) := List.ofFn f.scoreGrid.raw
def width (u : Scan.Window f b) := (u.rawFactor+1)*u.B

theorem raw_image (f : FramedInput n k d) : cells (raw f) = encodeRows (List.ofFn f.raw) := by
  rw [cells,raw,List.map_ofFn]; rfl

theorem result (f : FramedInput n k d) :
    cells ((raw f).map (· - maxScore f.scoreGrid.raw)) = Head.Prepared.Normal.image f := by
  rw [Head.Prepared.Normal.image,Head.Prepared.Normal.as_scores,cells,raw,List.map_ofFn,List.map_ofFn]
  rfl

theorem raw_width (u : Scan.Window f b) (i : Fin (n+1)) :
    size (f.scoreGrid.raw i) ≤ width u :=
  (u.rawWidth i).trans (Nat.mul_le_mul_right _ (Nat.le_succ _))

theorem exec (u : Scan.Window f b) (start : Start a (raw f) tail junk) :
    let body := Head.Prepared.Normal.image f
    ∃ y, Active y (maxScore f.scoreGrid.raw) ∧ Keeps a y ∧
      y out = rowsFront body [] (tailAfter body junk) ∧
      y (pin .raw) = rowsEnd (encodeRows (List.ofFn f.raw)) [] tail ∧
      Across program a y (budget (width u) n) := by
  intro body
  have one : 1 ≤ width u := Nat.mul_pos (Nat.succ_pos _) u.positive
  let rest := List.ofFn (fun i : Fin n => f.scoreGrid.raw i.succ)
  have split : raw f = f.scoreGrid.raw 0 :: rest := List.ofFn_succ
  have all : ∀ i ∈ raw f, size i ≤ width u := by
    intro v hv
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hv
    exact raw_width u i
  have old : ∀ i ∈ rest, size i ≤ width u :=
    fun i hi => all i (by rw [split]; exact List.mem_cons_of_mem _ hi)
  rw [split] at start
  obtain ⟨t,active,keeps,output,src,scan⟩ := first_exec one (raw_width u 0) old start
  rw [← split] at src
  have hm : rest.foldl max (f.scoreGrid.raw 0) = maxScore f.scoreGrid.raw :=
    max_ofFn f.scoreGrid.raw
  rw [hm] at active
  obtain ⟨i,hi⟩ := PEJ3IntegerShift.maxScore_attained f.scoreGrid.raw
  have best : size (maxScore f.scoreGrid.raw) ≤ width u := by rw [← hi]; exact raw_width u i
  obtain ⟨y,live,held,answer,rows,tick⟩ := second_exec one best all active src output
  rw [result] at answer
  rw [raw_image] at rows
  rw [show rest.length = n by simp [rest]] at scan
  rw [show (raw f).length = n+1 by simp [raw]] at tick
  exact ⟨y,live,keeps.trans held,answer,rows,scan.thenDo tick⟩

def factor (r : Nat) := 60*(r+1)^2+284*(r+1)+431

theorem bound (u : Scan.Window f b) {J : Nat} (h : n+1 ≤ J) :
    budget (width u) n ≤ factor u.rawFactor*(J*u.B^2) := by
  have localBound (U : Nat) : budget U n ≤ (n+1)*(60*U^2+284*U+431) := by
    unfold budget firstTime secondTime loopTime rowTime
    rw [charge_eq]
    ring_nf
    omega
  apply (localBound _).trans
  rw [← mul_assoc, Nat.mul_comm (factor _), mul_assoc]
  apply Nat.mul_le_mul h
  rw [width,mul_pow,factor,add_mul _ 431,add_mul (60*_) (284*_),mul_assoc 60 _ _]
  apply Nat.add_le_add (Nat.add_le_add le_rfl _) _
  · rw [← mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide : 2 ≠ 0) _)
  · exact Nat.le_mul_of_pos_right _ (pow_pos u.positive _)

#print axioms first_exec
#print axioms second_exec
#print axioms exec
#print axioms bound

end Shift
end CoconutDecember.PEJ3Installed

namespace CoconutDecember.PEJ3Installed

open Turing PETagFrames PEJ3PhysicalHorner PEJ3FixedTape
open PEJ3FixedStack.Multiply (Slot Control program)
open PEJ3ScoreTape (Cell Cursor encodeWord encodeRows)
open PEJ3ScoreBitInput (SignedWord)
open PEJ3WeightBitCost (hornerProduct hornerStep normalizedStep)
open PEJ3FixedStack.Physical (Represents)
open RewindTM (Runs)

set_option autoImplicit false
set_option maxHeartbeats 1400000

variable {A L : Type} [Fintype A] [DecidableEq A] [Fintype L]
open scoped Multiply Update Horner Scan Head
open Block (Exec)
open Weight (Ready Parked)
open PEJ3ScoreBitInput (encodeSigned decodeSigned encodeSigned_value)
open PEJ3WeightBitCost (normalizedStep_value)
open PEJ3BitSubtract (value)
open PEJ3ScoreTape (encodeWord_length encodeRows_cons)
open PEJ3FramedHeadBitTime PEJ3FramedHeadBitTime.TapeHead
open PEJ3WeightHornerMeter (generateBelow table table_last)
open PEJ3PhysicalCoeffSeek (coefficientWords tableCursor)
open PEJ3WeightEncode (encode)
open Calc

open scoped Build
open Scan (rowsFront rowsEnd)
open Build (cells cells_cons)
open PEJ3IntegerShift (scanMax maxScore)
namespace Shift

open scoped Shift
open Head (reg)
open Head.Projection (marker common)
open Head.Division (Zone)
open Head.Prepared (Result prescribed)
open Head.Prepared.Cost (Widths)
open Head.Prepared.Normal (image)
variable {n k d b g field J : Nat} {f : FramedInput n k d} {u : Scan.Window f b}
variable {a m y : Bank A}

/-- The raw tape has real data. The shifted-score and weight outputs
may contain arbitrary stale symbols at their empty left edges. -/
structure Entry (u : Scan.Window f b) (g : Nat) (a : Bank A) where
  z : Zone
  tail : List Cell
  stale : List Cell
  junk : List Cell
  old : List Cell
  weightJunk : List Cell
  mp : List Cell
  mt : List Cell
  gt : List Cell
  ct : List Cell
  zone : z.here a = a
  empty : z.out = ⟨[],junk⟩
  cache : a (reg .cache) = f.cacheEnd
  grid : a (reg .grid) = marker 0 g gt
  birth : a (reg .common) = marker 0 (common f) ct
  mass : a (reg .mass) = ⟨mp,.origin::mt⟩
  vals : a (reg .values) = ⟨[],old⟩
  weights : a Head.weights = ⟨[],weightJunk⟩
  start : Start a (raw f) tail stale
  build : Build.Start u a

namespace Keeps

omit [Fintype A] [DecidableEq A] in
theorem roles (h : Keeps a m) (i : Head.Role) : m (reg i) = a (reg i) :=
  h.other _ (by intro e; cases e) (by intro e; cases e) (by intro e; cases e)
    (by intro e; cases e) (by intro e; cases e)

omit [Fintype A] [DecidableEq A] in
theorem extra (h : Keeps a m) (i : A) : m (ext i) = a (ext i) :=
  h.other _ (by intro e; cases e) (by intro e; cases e) (by intro e; cases e)
    (by intro e; cases e) (by intro e; cases e)

omit [Fintype A] [DecidableEq A] in
theorem built (h : Keeps a m) (i : Build.Pin) : m (Build.pin i) = a (Build.pin i) :=
  h.other _ (by intro e; cases e) (by intro e; cases e) (by intro e; cases e)
    (by intro e; cases e) (by intro e; cases e)

omit [Fintype A] [DecidableEq A] in
theorem scan (h : Keeps a m) (i : Scan.SlotName) (ne : i ≠ .scores) :
    m (.inl i) = a (.inl i) :=
  h.other _ (by intro e; cases e) (by intro e; cases e) (by intro e; cases e)
    (by intro e; cases e) (by intro e; cases e; exact ne rfl)

omit [Fintype A] [DecidableEq A] in
theorem build (h : Keeps a m) (s : Build.Start u a) : Build.Start u m := by
  obtain ⟨hD,hP,hi,hc,hf,ht,hl,hu⟩ := s
  exact ⟨by rwa [h.built],by rwa [h.built],by rwa [h.built],by rwa [h.built],by rwa [h.built],
    by rwa [h.built],by rwa [Build.cut,h.scan _ (by decide)],by rwa [Build.upper,h.scan _ (by decide)]⟩

omit [Fintype A] [DecidableEq A] in
theorem zone (h : Keeps a m) (z : Zone) (eq : z.here a = a) : z.here m = m := by
  funext i
  rcases i with _ | r | _
  · rfl
  · have e : z.here a (reg r) = m (reg r) := (congrFun eq _).trans (h.roles r).symm
    cases r <;> first | rfl | exact e
  · rfl

end Keeps

def Entry.layout (e : Entry u g a) (h : Keeps a m)
    (scores : m out = rowsFront (image f) [] (tailAfter (image f) e.stale)) :
    Build.Layout f g m :=
  ⟨e.z,[],tailAfter (image f) e.stale,e.junk,e.old,e.weightJunk,e.mp,e.mt,e.gt,e.ct,
    h.zone e.z e.zone,e.empty,(h.roles _).trans e.cache,(h.roles _).trans e.grid,
    (h.roles _).trans e.birth,(h.roles _).trans e.mass,(h.roles _).trans e.vals,
    scores,(h.scan _ (by decide)).trans e.weights⟩

structure Receipt (e : Entry u g a) (field : Nat) (s : Drive.State) (y : Bank A) (r : Result) : Prop where
  valid : Ready r.last
  table : r.last.source = tableCursor u.coeffs s.source.left s.source.right
  cache : y (reg .cache) = f.cacheEnd
  grid : y (reg .grid) = marker 0 g e.gt
  birth : y (reg .common) = marker 0 (common f) e.ct
  raw : y (pin .raw) = rowsEnd (encodeRows (List.ofFn f.raw)) [] e.tail
  maximum : atInt y (pin .best) (maxScore f.scoreGrid.raw)
  scores : y out = rowsEnd (image f) [] (tailAfter (image f) e.stale)
  weights : y Head.weights = rowsFront u.weightImage [] (tailAfter u.weightImage e.weightJunk)
  mass : y (reg .mass) = Drive.atOrigin (false,r.den) e.mp (e.mt.drop (r.den.length+2))
  eq : value r.den = ((scoreWeightWords f b).map value).sum
  positive : 0 < value r.den
  denWidth : r.den.length ≤ Dot.Ports.cap (Head.Prepared.Cost.width u field) (n+1)
  output : y (reg .output) = Head.Lanes.front g r.out e.junk
  length : r.out.length = d
  width : ∀ w ∈ r.out, w.2.length ≤ Dot.Ports.cap (Head.Prepared.Cost.width u field) (n+1)+g+1
  read : PEJ3FramedHeadBitTime.Output.readFrame d (y (reg .output)) = some (r.report g e.junk)
  den : y (Build.pin .den) = a (Build.pin .den)
  precision : y (Build.pin .prec) = a (Build.pin .prec)
  outside : ∀ i : A, y (ext i) = a (ext i)

def joined (k d : Nat) : Block (Aux A) := program.thenDo (Build.joined k d)

def total (u : Scan.Window f b) (g field : Nat) :=
  budget (width u) n + Build.total u g field

theorem joined_exec (e : Entry u g a) (h : Widths u g J field)
    (s : Drive.State) (ready : Ready s) :
    ∃ (y : Bank A) (r : Result), Receipt e field s y r ∧
      r.out.map (Head.Lanes.readout g) = List.ofFn (Head.Lanes.reference f b g) ∧
      (joined k d).Exec (file a s) (file y r.last) (total u g field) := by
  obtain ⟨m,live,keep,scores,raw,passes⟩ := exec u e.start
  obtain ⟨t,ok,src,first⟩ := passes s ready
  obtain ⟨y,r,got,answer,rest⟩ := Build.joined_exec (e.layout keep scores) h
    (keep.build e.build) t ok
  refine ⟨y,r,?_,answer,first.thenDo rest⟩
  refine ⟨got.valid,?_,got.cache,got.grid.trans ((keep.roles _).trans e.grid),
    got.birth.trans ((keep.roles _).trans e.birth),?_,?_,got.scores,?_,got.mass,got.eq,got.positive,
    got.denWidth,got.output,got.length,got.width,got.read,got.den.trans (keep.built _),
    got.precision.trans (keep.built _),fun i => (got.outside (.inr i)).trans (keep.extra i)⟩
  · rw [got.table,src]
  · exact (got.outside (.inl .raw)).trans raw
  · unfold atInt
    rw [show y (pin .best) = m (pin .best) from got.outside (.inl .best)]
    exact live.best
  · exact got.weights

def coefficient (u : Scan.Window f b) (field : Nat) :=
  factor u.rawFactor + Build.factor u field

theorem row_bound (h : Widths u g J field) :
    total u g field ≤ coefficient u field*(J*u.B^5+J^3*u.B^4) := by
  rw [coefficient,Nat.add_mul]
  refine Nat.add_le_add ((bound u h.count).trans (Nat.mul_le_mul_left _ ?_)) (Build.row_bound h)
  exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right u.positive (by decide : 2 ≤ 5))).trans
    (Nat.le_add_right _ _)

theorem joined_runs (e : Entry u g a) (h : Widths u g J field)
    (s : Drive.State) (ready : Ready s) (τ V : ℚ)
    (hb : b = J3.exponentialBits (n+1) τ V) (hg : g = J5.vectorBits d τ)
    (t : Table (Aux A) L) (pc : (joined (A := A) k d).Label ↪ L) (ret : L)
    (put : (joined k d).Installed t pc ret) :
    ∃ (y : Bank A) (r : Result) (ticks : Nat), Receipt e field s y r ∧
      r.out.map (Head.Lanes.readout g) = List.ofFn (prescribed f τ V) ∧
      ticks ≤ total u g field ∧ ticks ≤ coefficient u field*(J*u.B^5+J^3*u.B^4) ∧
      Runs (machine t).step (atPC t (pc (joined k d).entry) a s) (atPC t ret y r.last) ticks := by
  obtain ⟨y,r,got,answer,e⟩ := joined_exec e h s ready
  obtain ⟨ticks,paid,trace⟩ := e L t pc ret put
  rw [point_file,point_file] at trace
  rw [Head.Prepared.reference_eq _ τ V hb hg] at answer
  exact ⟨y,r,ticks,got,answer,paid,paid.trans (row_bound h),trace⟩

#print axioms joined_exec
#print axioms row_bound
#print axioms joined_runs
end Shift
end CoconutDecember.PEJ3Installed

namespace CoconutDecember.PEJ3Installed

open Turing PETagFrames PEJ3PhysicalHorner PEJ3FixedTape
open PEJ3FixedStack.Multiply (Slot Control program)
open PEJ3ScoreTape (Cell Cursor encodeWord encodeRows)
open PEJ3ScoreBitInput (SignedWord)
open PEJ3WeightBitCost (hornerProduct hornerStep normalizedStep)
open PEJ3FixedStack.Physical (Represents)
open RewindTM (Runs)

set_option autoImplicit false
set_option maxHeartbeats 1400000

variable {A L : Type} [Fintype A] [DecidableEq A] [Fintype L]
open scoped Multiply Update Horner Scan Head
open Block (Exec)
open Weight (Ready Parked)
open PEJ3ScoreBitInput (encodeSigned decodeSigned encodeSigned_value)
open PEJ3WeightBitCost (normalizedStep_value)
open PEJ3BitSubtract (value)
open PEJ3ScoreTape (encodeWord_length encodeRows_cons)
open PEJ3FramedHeadBitTime PEJ3FramedHeadBitTime.TapeHead
open PEJ3WeightHornerMeter (generateBelow table table_last)
open PEJ3PhysicalCoeffSeek (coefficientWords tableCursor)
open PEJ3WeightEncode (encode)
open Calc

open scoped Build
open Scan (rowsFront rowsEnd)
open Build (cells cells_cons)
open PEJ3IntegerShift (scanMax maxScore)
namespace Shift

open scoped Shift
open Head (reg)
open Head.Projection (marker common)
open Head.Division (Zone)
open Head.Prepared (Result prescribed)
open Head.Prepared.Cost (Widths)
open Head.Prepared.Normal (image)
variable {n k d b g field J : Nat} {f : FramedInput n k d} {u : Scan.Window f b}
variable {a m y : Bank A}

namespace Check
open Head.Check (old past scratch get parkedWord)
open PEJ3CacheValueProjection (CacheRow cacheCells)
open Build.Check (empty)

def start (D b g S : Nat) (cache : Cursor) (xs : List Int) : Bank Unit :=
  let mem := Build.Check.start D b g S cache []
  fun
    | .inl .scores => ⟨[],old⟩
    | .inl i => mem (.inl i)
    | .inr (.inl i) => mem (.inr (.inl i))
    | .inr (.inr (.inl i)) => mem (Build.pin i)
    | .inr (.inr (.inr (.inl .raw))) => rowsFront (cells xs) [] past
    | .inr (.inr (.inr (.inl _))) => ⟨old,.origin::past⟩
    | .inr (.inr (.inr (.inr _))) => mem (Build.ext ())

/-- Compare the actual cursors and unread tails to a separate list
calculation. All checks are on the final configuration of this one run. -/
def check {k d : Nat} (D b g S : Nat) (xs : List Int) (rows : List (CacheRow k d)) :
    Option (Nat × Int × List Int × Int × Bool) := do
  let cache : Cursor := ⟨(cacheCells rows).reverse,.endRows::old⟩
  let mem := start D b g S cache xs
  let t := (joined (A := Unit) k d).standalone
  let (n,cfg) ← observe t (fun | .inr () => true | _ => false)
    300000 0 (atPC t t.start mem empty)
  let atAux := fun i => get (t := t) cfg (.inr i)
  let read := fun r => atAux (reg r)
  let result ← PEJ3FramedHeadBitTime.Output.readFrame d (read .output)
  let den ← parkedWord (read .mass)
  let best ← parkedWord (atAux (pin .best))
  let leader ← xs.head?
  let peak := xs.tail.foldl max leader
  let shifted := (xs.map (· - peak)).map Z
  let scores := encodeRows shifted
  let visible := Head.Check.cells D b shifted
  let good := decide (read .output = Head.Lanes.front g result.words scratch.right) &&
    decide (result.grid = g) && decide (read .grid = marker 0 g old) &&
    decide (read .common = marker 0 S old) && decide (read .cache = cache) &&
    decide (best = Z peak) && decide (atAux (pin .raw) = rowsEnd (cells xs) [] past) &&
    decide (atAux out = rowsEnd scores [] (tailAfter scores old)) &&
    decide (atAux Head.weights = rowsFront visible [] (tailAfter visible old)) &&
    decide (get (t := t) cfg (.inl .source) =
      tableCursor (coefficientWords D (6*b+2)) past old) &&
    decide (atAux (ext ()) = mem (ext ())) &&
    PEJ3MultiplyTM.slots.all (fun i => (cfg.stk (.inl i)).isEmpty) &&
    cfg.var.1.isNone && cfg.var.2.isNone
  return (n,decodeSigned best,result.words.map decodeSigned,decodeSigned den,good)

def negativeRows : List (CacheRow 1 2) :=
  [⟨0,fun _ => Z (-1), ![Z (-1), Z 3]⟩,
   ⟨1,fun _ => Z (-3), ![Z 1, Z (-3)]⟩,
   ⟨1,fun _ => Z (-2), ![Z 0, Z 0]⟩]

def rising : List (CacheRow 1 1) :=
  [⟨0,fun _ => Z (-4), fun _ => Z 7⟩,⟨0,fun _ => Z 1, fun _ => Z (-3)⟩,
    ⟨0,fun _ => Z 1, fun _ => Z 0⟩]

-- For q = scale = 1 and (τ,V) = (48,4), b = 1 and g = 0.
-- Optional longer diagnostic (30,755 transitions).
-- #eval check 2 1 0 1 [-2,-3,-2] negativeRows
-- some (30755, -2, [-1,0], 26904401, true)
-- (τ,V) = (192,8) gives b = g = 0.
#guard check 1 0 0 0 [-4,1,1] rising == some (4861,1,[-2],4,true)
#guard check 1 0 0 0 [0] [Head.Check.noLaneRow] == some (2811,0,[],2,true)

end Check
end Shift
end CoconutDecember.PEJ3Installed

namespace CoconutDecember.PEJ3Installed

open Turing PETagFrames PEJ3PhysicalHorner PEJ3FixedTape
open PEJ3FixedStack.Multiply (Slot Control program)
open PEJ3ScoreTape (Cell Cursor encodeWord encodeRows)
open PEJ3ScoreBitInput (SignedWord)
open PEJ3WeightBitCost (hornerProduct hornerStep normalizedStep)
open PEJ3FixedStack.Physical (Represents)
open RewindTM (Runs)

set_option autoImplicit false
set_option maxHeartbeats 1400000

variable {A L : Type} [Fintype A] [DecidableEq A] [Fintype L]
open scoped Multiply Update Horner Scan Head
open Block (Exec)
open Weight (Ready Parked)
open PEJ3ScoreBitInput (encodeSigned decodeSigned encodeSigned_value)
open PEJ3WeightBitCost (normalizedStep_value)
open PEJ3BitSubtract (value)
open PEJ3ScoreTape (encodeWord_length encodeRows_cons)
open PEJ3FramedHeadBitTime PEJ3FramedHeadBitTime.TapeHead
open PEJ3WeightHornerMeter (generateBelow table table_last)
open PEJ3PhysicalCoeffSeek (coefficientWords tableCursor)
open PEJ3WeightEncode (encode)
open Calc

open scoped Build Shift
open Scan (rowsFront rowsEnd)
open Build (cells cells_cons)
open PEJ3IntegerShift (scanMax maxScore)

open Head (reg)
open Head.Projection (marker common ones)
open PEJ3CacheValueProjection (CacheRow encodeRecord cacheCells)
open PEJ3BirthValueTape (encodeBirth)
open PEJ3CacheRoundCodes (RationalWord encodeRational)
open PEJ3KeyDotToFirstPass (cache_keyNumerator_of_rep)
open Function (update)

namespace Calc

variable {a : Memory A} {i j : A}

theorem next_exec (p t : List Cell) (c : Cell) (src : a i = ⟨p,c::t⟩) :
    Across (Move.shift (.inr i) true) a (update a i ⟨c::p,t⟩) 1 := by
  apply Across.modify
  intro s
  exact Move.shift_exec (p := .inr i) (x := file a s) true t p c src

theorem skipWords (ws : List SignedWord) (n : Nat) (hn : ws.length = n) (p t : List Cell)
    (src : a i = ⟨p,encodeRows ws++t⟩) :
    Across (Move.skip (.inr i) n) a (update a i ⟨(encodeRows ws).reverse++p,t⟩)
      (2*(encodeRows ws).length+1) := by
  apply Across.modify
  intro s
  exact Move.skip_exec (p := .inr i) (x := file a s) ws n hn p t src

theorem copyBits (ne : i ≠ j) (xs p t r : List Cell)
    (src : a i = ⟨p,xs++ .stop::t⟩) (dst : a j = ⟨[],r⟩)
    (valid : ∀ c ∈ xs, Move.digit (some c) = true) :
    Across (Move.copy (.inr i) (.inr j) id Move.digit) a
      (update (update a i ⟨xs.reverse++p,.stop::t⟩) j ⟨xs.reverse,r.drop xs.length⟩)
        (2*xs.length+1) := by
  apply Across.lift
  intro s
  have h := Move.copy_exec (x := file a s) (p := .inr i) (q := .inr j)
    (by simpa) id Move.digit xs p (.stop::t) [] r src dst valid rfl
  rw [Move.set_aux,Move.set_aux,List.map_id,Move.write,List.append_nil] at h
  exact h

def markEnd (i : A) : Block A :=
  ((Move.sweep (.inr i) true Move.digit).thenDo (emit i .stop)).thenDo (Move.home (.inr i))

theorem mark_exec (u : Nat) (src : a i = ⟨[],ones u⟩) :
    Across (markEnd i) a (update a i (marker 0 u [])) (4*u+5) := by
  have start : Across (Move.sweep (.inr i) true Move.digit)
      a (update a i ⟨(ones u).reverse,[]⟩) (2*(ones u).length+1) := by
    apply Across.modify
    intro s
    have h := Move.sweep_exec (x := file a s) (p := .inr i) true Move.digit (ones u) [] []
      (by rw [List.append_nil]; exact src)
      (by intro c hc; rw [(List.mem_replicate.mp hc).2]; rfl) rfl
    rw [List.append_nil] at h
    exact h
  have stop := emit_exec (update a i ⟨(ones u).reverse,[]⟩) i .stop
  rw [Function.update_self,Function.update_idem] at stop
  have back := rewind (a := update a i (stream ⟨(ones u).reverse,[]⟩ [.stop]))
    (i := i) (ones u++[.stop]) [] (by simp [stream,Move.write])
  rw [Function.update_idem,List.append_nil] at back
  exact ((start.thenDo stop).thenDo back).weaken (by simp [ones]; omega)

theorem size_bound {k B : Nat} (h : k ≤ 2^B) : size k ≤ B+1 := by
  apply PEJ3BinaryWidths.length_le_of_value_le_pow (PEJ3ScoreBitInput.encodeSigned_canonical _)
  rw [show (Z (k : Int)).2 = _ from congrArg Prod.snd (z_nat k)]
  rw [PEJ3WeightEncode.encode_value]
  exact h

theorem charge_mono {U V : Nat} (le : U ≤ V) : charge U ≤ charge V := by
  rw [charge_eq,charge_eq]; gcongr

theorem charge_bound (F B : Nat) (pos : 1 ≤ B) :
    charge (F*B) ≤ charge F*B^2 := by
  rw [charge_eq,charge_eq,mul_pow,add_mul,add_mul,mul_assoc 30 _ _]
  exact Nat.add_le_add (Nat.add_le_add le_rfl (by
    rw [← mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide : 2 ≠ 0) _)))
      (Nat.le_mul_of_pos_right _ (pow_pos pos _))

end Calc
end CoconutDecember.PEJ3Installed

namespace CoconutDecember.PEJ3Installed

open Turing PETagFrames PEJ3PhysicalHorner PEJ3FixedTape
open PEJ3FixedStack.Multiply (Slot Control program)
open PEJ3ScoreTape (Cell Cursor encodeWord encodeRows)
open PEJ3ScoreBitInput (SignedWord)
open PEJ3WeightBitCost (hornerProduct hornerStep normalizedStep)
open PEJ3FixedStack.Physical (Represents)
open RewindTM (Runs)

set_option autoImplicit false
set_option maxHeartbeats 1400000

variable {A L : Type} [Fintype A] [DecidableEq A] [Fintype L]
open scoped Multiply Update Horner Scan Head
open Block (Exec)
open Weight (Ready Parked)
open PEJ3ScoreBitInput (encodeSigned decodeSigned encodeSigned_value)
open PEJ3WeightBitCost (normalizedStep_value)
open PEJ3BitSubtract (value)
open PEJ3ScoreTape (encodeWord_length encodeRows_cons)
open PEJ3FramedHeadBitTime PEJ3FramedHeadBitTime.TapeHead
open PEJ3WeightHornerMeter (generateBelow table table_last)
open PEJ3PhysicalCoeffSeek (coefficientWords tableCursor)
open PEJ3WeightEncode (encode)
open Calc

open scoped Build Shift
open Scan (rowsFront rowsEnd)
open Build (cells cells_cons)
open PEJ3IntegerShift (scanMax maxScore)

open Head (reg)
open Head.Projection (marker common ones)
open PEJ3CacheValueProjection (CacheRow encodeRecord cacheCells)
open PEJ3BirthValueTape (encodeBirth)
open PEJ3CacheRoundCodes (RationalWord encodeRational)
open PEJ3KeyDotToFirstPass (cache_keyNumerator_of_rep)
open Function (update)

namespace Front

/-- The four live input ports are disjoint from the computation
scratch. The type and finite control are independent of the cache
length and of all bit precisions. -/
inductive Pin where
  | query | scale | tol | bound
  | count | num | den | key | acc | product | temp | sn | sd
  | tn | td | vn | vd | lhs | rhs | cmp
  deriving DecidableEq, Repr

scoped instance pins : Fintype Pin :=
  Fintype.ofList [.query,.scale,.tol,.bound,.count,.num,.den,.key,.acc,.product,.temp,.sn,.sd,
    .tn,.td,.vn,.vd,.lhs,.rhs,.cmp] (by intro i; cases i <;> decide)

abbrev Aux (A : Type) := Shift.Aux (Pin ⊕ A)
abbrev Bank (A : Type) := Memory (Aux A)
abbrev pin (i : Pin) : Aux A := Shift.ext (.inl i)
abbrev ext (i : A) : Aux A := Shift.ext (.inr i)
abbrev cache : Aux A := reg .cache
abbrev marks : Aux A := reg .common
abbrev grid : Aux A := reg .grid
abbrev raw : Aux A := Shift.pin .raw
abbrev den : Aux A := Build.pin .den
abbrev precision : Aux A := Build.pin .prec

variable {a m y : Bank A} {n k d b B U : Nat} {f : FramedInput n k d}
variable {past tail : List Cell}

namespace Survey

/-- Copy over the previous unsealed maximum. Each copied digit is
true. A shorter birth leaves the unconsumed suffix and a longer one
extends the word at its empty edge. -/
def grow : Block (Aux A) :=
  ((Move.copy (.inr cache) (.inr marks) id Move.digit).thenDo
    (Move.shift (.inr cache) true)).thenDo (Move.home (.inr marks))

theorem grow_exec (s h : Nat) (src : a cache = ⟨past,encodeBirth h++tail⟩)
    (dst : a marks = ⟨[],ones s⟩) :
    Across grow a (update (update a cache ⟨(encodeBirth h).reverse++past,tail⟩)
      marks ⟨[],ones (max s h)⟩) (4*h+3) := by
  have ne : (cache : Aux A) ≠ marks := by intro e; cases e
  have start := copyBits ne (ones h) past tail (ones s)
    (a := a) (by rw [src]; simp [encodeBirth,ones]) dst
    (by intro c hc; rw [(List.mem_replicate.mp hc).2]; rfl)
  let m := update (update a cache ⟨(ones h).reverse++past,.stop::tail⟩)
    marks ⟨(ones h).reverse,(ones s).drop (ones h).length⟩
  have stop := next_exec (a := m) (i := cache) ((ones h).reverse++past) tail .stop
    (by simp [m,ne])
  have shape : (encodeBirth h).reverse++past = .stop::((ones h).reverse++past) := by
    simp [encodeBirth,ones]
  unfold m at stop
  rw [Function.update_comm ne.symm,Function.update_idem,← shape] at stop
  have both := start.thenDo stop
  have home := rewind (i := marks) (ones h) ((ones s).drop (ones h).length)
    (a := update (update a cache ⟨(encodeBirth h).reverse++past,tail⟩)
      marks ⟨(ones h).reverse,(ones s).drop (ones h).length⟩) (Function.update_self ..)
  have eq : ones h ++ (ones s).drop (ones h).length = ones (max s h) := by
    unfold ones
    rw [List.length_replicate,List.drop_replicate,← List.replicate_add,
      show h+(s-h) = max s h by omega]
  rw [Function.update_idem,eq] at home
  exact (both.thenDo home).weaken (by simp [ones]; omega)

def skipRest (k d : Nat) : Block (Aux A) :=
  (Move.skip (.inr cache) k).thenDo (Move.skip (.inr cache) d)

def rest (r : CacheRow k d) :=
  encodeRows (List.ofFn r.keys) ++ encodeRows (List.ofFn r.values)

theorem skip_exec (r : CacheRow k d) (src : a cache = ⟨past,rest r++tail⟩) :
    Across (skipRest k d) a (update a cache ⟨(rest r).reverse++past,tail⟩)
      (2*(rest r).length+2) := by
  rw [rest,List.append_assoc] at src
  have first := skipWords _ k List.length_ofFn _ _ src
  have last := skipWords (i := cache) (List.ofFn r.values) d List.length_ofFn
    ((encodeRows (List.ofFn r.keys)).reverse++past) tail
    (a := update a cache ⟨(encodeRows (List.ofFn r.keys)).reverse++past,
      encodeRows (List.ofFn r.values)++tail⟩) (Function.update_self ..)
  rw [Function.update_idem] at last
  rw [rest,List.reverse_append,List.append_assoc,List.length_append]
  exact (first.thenDo last).weaken (by omega)

def step (k d : Nat) : Block (Aux A) :=
  (grow.thenDo (skipRest k d)).thenDo (inc (pin .count))

structure Keeps (a y : Bank A) : Prop where
  other : ∀ i, i ≠ cache → i ≠ marks → i ≠ pin .count → y i = a i

omit [Fintype A] [DecidableEq A] in
theorem Keeps.refl (a : Bank A) : Keeps a a := ⟨by intros; rfl⟩

omit [Fintype A] [DecidableEq A] in
theorem Keeps.trans (h : Keeps a m) (e : Keeps m y) : Keeps a y :=
  ⟨fun i c s j => (e.other i c s j).trans (h.other i c s j)⟩

theorem step_exec (r : CacheRow k d) (s j : Nat) (hj : j ≤ 2^B)
    (src : a cache = ⟨past,encodeRecord r++tail⟩)
    (dst : a marks = ⟨[],ones s⟩) (live : atInt a (pin .count) j) :
    ∃ y, Keeps a y ∧ y cache = ⟨(encodeRecord r).reverse++past,tail⟩ ∧
      y marks = ⟨[],ones (max s r.birth)⟩ ∧ atInt y (pin .count) (j+1 : Nat) ∧
      Across (step k d) a y (4*(encodeRecord r).length+5+charge (B+1)) := by
  have eq : encodeRecord r = encodeBirth r.birth ++ rest r := List.append_assoc ..
  rw [eq,List.append_assoc] at src
  have first := grow_exec s r.birth src dst
  have read := skip_exec (a := update (update a cache
    ⟨(encodeBirth r.birth).reverse++past,rest r++tail⟩) marks ⟨[],ones (max s r.birth)⟩)
    r (past := (encodeBirth r.birth).reverse++past) (tail := tail) rfl
  have ne : (marks : Aux A) ≠ cache := by intro e; cases e
  rw [Function.update_comm ne,Function.update_idem,← List.append_assoc,← List.reverse_append,← eq] at read
  let m := update (update a cache ⟨(encodeRecord r).reverse++past,tail⟩)
    marks ⟨[],ones (max s r.birth)⟩
  have count : atInt m (pin .count) j := live
  have tick := inc_exec count (size_bound hj) (Nat.succ_pos _)
  rw [← Nat.cast_one (R := Int),← Nat.cast_add] at tick
  let y := save m (pin .count) (j+1 : Nat)
  refine ⟨y,⟨?_⟩,?_,?_,saved ..,((first.thenDo read).thenDo tick).weaken ?_⟩
  · intro i c u w
    unfold y m
    rw [save_else _ _ w,Function.update_of_ne u,Function.update_of_ne c]
  · simp [y,save,write,m,cache,marks,pin,reg,Shift.ext,Build.ext]
  · simp [y,save,write,m,marks,pin,reg,Shift.ext,Build.ext]
  · rw [eq,List.length_append]
    simp only [encodeBirth,List.length_append,List.length_replicate,List.length_singleton]
    omega

end Survey
end Front
end CoconutDecember.PEJ3Installed

namespace CoconutDecember.PEJ3Installed

open Turing PETagFrames PEJ3PhysicalHorner PEJ3FixedTape
open PEJ3FixedStack.Multiply (Slot Control program)
open PEJ3ScoreTape (Cell Cursor encodeWord encodeRows)
open PEJ3ScoreBitInput (SignedWord)
open PEJ3WeightBitCost (hornerProduct hornerStep normalizedStep)
open PEJ3FixedStack.Physical (Represents)
open RewindTM (Runs)

set_option autoImplicit false
set_option maxHeartbeats 1400000

variable {A L : Type} [Fintype A] [DecidableEq A] [Fintype L]
open scoped Multiply Update Horner Scan Head
open Block (Exec)
open Weight (Ready Parked)
open PEJ3ScoreBitInput (encodeSigned decodeSigned encodeSigned_value)
open PEJ3WeightBitCost (normalizedStep_value)
open PEJ3BitSubtract (value)
open PEJ3ScoreTape (encodeWord_length encodeRows_cons)
open PEJ3FramedHeadBitTime PEJ3FramedHeadBitTime.TapeHead
open PEJ3WeightHornerMeter (generateBelow table table_last)
open PEJ3PhysicalCoeffSeek (coefficientWords tableCursor)
open PEJ3WeightEncode (encode)
open Calc

open scoped Build Shift
open Scan (rowsFront rowsEnd)
open Build (cells cells_cons)
open PEJ3IntegerShift (scanMax maxScore)

open Head (reg)
open Head.Projection (marker common ones)
open PEJ3CacheValueProjection (CacheRow encodeRecord cacheCells)
open PEJ3BirthValueTape (encodeBirth)
open PEJ3CacheRoundCodes (RationalWord encodeRational)
open PEJ3KeyDotToFirstPass (cache_keyNumerator_of_rep)
open Function (update)

namespace Front

open scoped Front
variable {a m y : Bank A} {n k d b B U : Nat} {f : FramedInput n k d}
variable {past tail : List Cell}
namespace Survey

def loop (k d : Nat) : Block (Aux A) :=
  Block.loop (.inr cache,true) Head.Projection.more (step k d)

def largest (s : Nat) (rs : List (CacheRow k d)) := (rs.map CacheRow.birth).foldl max s

theorem largest_le (s u : Nat) (rs : List (CacheRow k d)) :
    largest s rs ≤ u ↔ s ≤ u ∧ ∀ r ∈ rs, r.birth ≤ u := by
  induction rs generalizing s with
  | nil => simp [largest]
  | cons r rs ih =>
    rw [show largest s (r::rs) = largest (max s r.birth) rs from rfl,ih,
      List.forall_mem_cons,max_le_iff,and_assoc]

theorem largest_eq (f : FramedInput n k d) :
    largest 0 (List.ofFn f.rows) = common f := by
  apply Nat.le_antisymm
  · exact (largest_le ..).mpr ⟨Nat.zero_le _,Head.Projection.birth_le f⟩
  · apply PEJ3ScoreInput.common_le_of_birth_le
    intro i
    have h := ((largest_le 0 _ (List.ofFn f.rows)).mp le_rfl).2 (f.rows i)
      (List.mem_ofFn.mpr ⟨i,rfl⟩)
    rwa [(f.represented i).1] at h

def time (B cells m : Nat) := 4*cells+m*(6+charge (B+1))+1

theorem loop_exec (rs : List (CacheRow k d)) (s j : Nat) (hj : j+rs.length ≤ 2^B)
    (src : a cache = rowsFront (cacheCells rs) past tail)
    (dst : a marks = ⟨[],ones s⟩) (live : atInt a (pin .count) j) :
    ∃ y, Keeps a y ∧ y cache = rowsEnd (cacheCells rs) past tail ∧
      y marks = ⟨[],ones (largest s rs)⟩ ∧ atInt y (pin .count) (j+rs.length : Nat) ∧
      Across (loop k d) a y (time B (cacheCells rs).length rs.length) := by
  induction rs generalizing s j a past with
  | nil =>
    have stop : Head.Projection.more (seen a cache true) = false := by rw [seen,src]; rfl
    exact ⟨a,Keeps.refl _,src,dst,live,(Across.exit _ stop).weaken (by simp [time,cacheCells])⟩
  | cons r rs ih =>
    have go : Head.Projection.more (seen a cache true) = true := by
      rw [seen,src]
      change Head.Projection.more (cacheCells (r::rs) ++ .endRows::tail).head? = true
      cases e : r.birth with
      | zero => simp [cacheCells,encodeRecord,encodeBirth,e,Head.Projection.more]
      | succ h => simp [cacheCells,encodeRecord,encodeBirth,e,List.replicate_succ,Head.Projection.more]
    have shape : cacheCells (r::rs) = encodeRecord r ++ cacheCells rs := rfl
    rw [rowsFront,shape,List.append_assoc] at src
    rw [List.length_cons] at hj
    obtain ⟨m,hold,read,digits,count,first⟩ := step_exec r s j (B := B) (by omega) src dst live
    obtain ⟨y,last,read',digits',count',next⟩ :=
      ih (max s r.birth) (j+1) (by omega) (past := (encodeRecord r).reverse++past) read digits count
    rw [List.length_cons,show j+rs.length.succ = j+1+rs.length by omega]
    refine ⟨y,hold.trans last,?_,digits',count',(first.iterate next go).weaken ?_⟩
    · rw [read',rowsEnd,rowsEnd,shape,List.reverse_append,List.append_assoc]
    · rw [shape,List.length_append,time,time,Nat.succ_mul rs.length]; omega

def program (k d : Nat) : Block (Aux A) :=
  (((Calc.init (pin .count) false).thenDo (Move.home (.inr cache))).thenDo
    (loop k d)).thenDo (markEnd marks)

def budget (f : FramedInput n k d) (B : Nat) :=
  1+(2*f.cells.length+1)+time B f.cells.length (n+1)+(4*common f+5)

theorem exec (f : FramedInput n k d) (h : n+1 ≤ 2^B)
    (src : a cache = f.cacheEnd) (blank : a marks = ⟨[],[]⟩)
    (free : Parked (a (pin .count))) :
    ∃ y, Keeps a y ∧ y cache = f.cacheEnd ∧ y marks = marker 0 (common f) [] ∧
      atInt y (pin .count) (n+1 : Nat) ∧ Across (program k d) a y (budget f B) := by
  have zero : Across (Calc.init (pin .count) false) a (save a (pin .count) 0) 1 :=
    init_exec false free
  let v := save a (pin .count) 0
  have back := rewind (i := cache) (a := v) f.cells (.endRows::f.cacheTail) src
  let m := update v cache f.cacheFront
  have hm : m cache = f.cacheFront := Function.update_self ..
  have count : atInt m (pin .count) (0 : Nat) := saved a (pin .count) 0
  obtain ⟨t,kept,read,digits,seen,walk⟩ := loop_exec (List.ofFn f.rows) 0 0
    (B := B) (by simpa) (past := []) (tail := f.cacheTail) hm blank count
  rw [largest_eq] at digits
  rw [List.length_ofFn,zero_add] at seen
  rw [List.length_ofFn] at walk
  have finish := mark_exec _ digits
  have first : Keeps a m := by
    refine ⟨?_⟩
    intro i c _ j
    unfold m v
    rw [Function.update_of_ne c,save_else _ _ j]
  let y := update t marks (marker 0 (common f) [])
  have last : Keeps t y := ⟨fun i _ u _ => Function.update_of_ne u _ _⟩
  rw [rowsEnd,List.append_nil] at read
  exact ⟨y,(first.trans kept).trans last,read,Function.update_self ..,seen,
    ((zero.thenDo back).thenDo walk).thenDo finish⟩

#print axioms grow_exec
#print axioms step_exec
#print axioms loop_exec
#print axioms exec
end Survey
end Front
end CoconutDecember.PEJ3Installed

namespace CoconutDecember.PEJ3Installed

open Turing PETagFrames PEJ3PhysicalHorner PEJ3FixedTape
open PEJ3FixedStack.Multiply (Slot Control program)
open PEJ3ScoreTape (Cell Cursor encodeWord encodeRows)
open PEJ3ScoreBitInput (SignedWord)
open PEJ3WeightBitCost (hornerProduct hornerStep normalizedStep)
open PEJ3FixedStack.Physical (Represents)
open RewindTM (Runs)

set_option autoImplicit false
set_option maxHeartbeats 1400000

variable {A L : Type} [Fintype A] [DecidableEq A] [Fintype L]
open scoped Multiply Update Horner Scan Head
open Block (Exec)
open Weight (Ready Parked)
open PEJ3ScoreBitInput (encodeSigned decodeSigned encodeSigned_value)
open PEJ3WeightBitCost (normalizedStep_value)
open PEJ3BitSubtract (value)
open PEJ3ScoreTape (encodeWord_length encodeRows_cons)
open PEJ3FramedHeadBitTime PEJ3FramedHeadBitTime.TapeHead
open PEJ3WeightHornerMeter (generateBelow table table_last)
open PEJ3PhysicalCoeffSeek (coefficientWords tableCursor)
open PEJ3WeightEncode (encode)
open Calc

open scoped Build Shift
open Scan (rowsFront rowsEnd)
open Build (cells cells_cons)
open PEJ3IntegerShift (scanMax maxScore)

open Head (reg)
open Head.Projection (marker common ones)
open PEJ3CacheValueProjection (CacheRow encodeRecord cacheCells)
open PEJ3BirthValueTape (encodeBirth)
open PEJ3CacheRoundCodes (RationalWord encodeRational)
open PEJ3KeyDotToFirstPass (cache_keyNumerator_of_rep)
open Function (update)

namespace Front

open scoped Front
variable {a m y : Bank A} {n k d b B U : Nat} {f : FramedInput n k d}
variable {past tail : List Cell}
namespace Survey

open Head.Prepared.Cost (Widths span record factor)
variable {u : Scan.Window f b} {g J field : Nat}

def cost (u : Scan.Window f b) (field : Nat) :=
  6*record k d (factor u field)+(6+charge 2)+4*field+8

theorem bound (h : Widths u g J field) :
    budget f u.B ≤ cost u field * span J u.B := by
  have hj := h.hJ
  have b1 := u.positive
  have sq : 1 ≤ u.B^2 := one_le_pow₀ b1
  have power : u.B ≤ span J u.B :=
    (Nat.le_self_pow (by decide : 2 ≠ 0) _).trans (Nat.le_mul_of_pos_left _ hj)
  have commonBound : common f ≤ field * span J u.B :=
    h.common_le.trans (Nat.mul_le_mul_left field power)
  have count : (n+1)*(6+charge (u.B+1)) ≤ (6+charge 2)*span J u.B := by
    apply h.times
    rw [add_mul]
    exact Nat.add_le_add (Nat.le_mul_of_pos_right _ sq)
      ((charge_mono (show u.B+1 ≤ 2*u.B by omega)).trans (charge_bound 2 u.B b1))
  have size := h.cache
  have big := h.big
  unfold budget time cost
  rw [add_mul _ 8,add_mul _ (4*field),add_mul (6*_) (6+_),mul_assoc 6 _ _,mul_assoc 4 _ _]
  omega

#print axioms bound
end Survey
end Front
end CoconutDecember.PEJ3Installed

namespace CoconutDecember.PEJ3Installed

open Turing PETagFrames PEJ3PhysicalHorner PEJ3FixedTape
open PEJ3FixedStack.Multiply (Slot Control program)
open PEJ3ScoreTape (Cell Cursor encodeWord encodeRows)
open PEJ3ScoreBitInput (SignedWord)
open PEJ3WeightBitCost (hornerProduct hornerStep normalizedStep)
open PEJ3FixedStack.Physical (Represents)
open RewindTM (Runs)

set_option autoImplicit false
set_option maxHeartbeats 1400000

variable {A L : Type} [Fintype A] [DecidableEq A] [Fintype L]
open scoped Multiply Update Horner Scan Head
open Block (Exec)
open Weight (Ready Parked)
open PEJ3ScoreBitInput (encodeSigned decodeSigned encodeSigned_value)
open PEJ3WeightBitCost (normalizedStep_value)
open PEJ3BitSubtract (value)
open PEJ3ScoreTape (encodeWord_length encodeRows_cons)
open PEJ3FramedHeadBitTime PEJ3FramedHeadBitTime.TapeHead
open PEJ3WeightHornerMeter (generateBelow table table_last)
open PEJ3PhysicalCoeffSeek (coefficientWords tableCursor)
open PEJ3WeightEncode (encode)
open Calc

open scoped Build Shift
open Scan (rowsFront rowsEnd)
open Build (cells cells_cons)
open PEJ3IntegerShift (scanMax maxScore)

open Head (reg)
open Head.Projection (marker common ones)
open PEJ3CacheValueProjection (CacheRow encodeRecord cacheCells)
open PEJ3BirthValueTape (encodeBirth)
open PEJ3CacheRoundCodes (RationalWord encodeRational)
open PEJ3KeyDotToFirstPass (cache_keyNumerator_of_rep)
open Function (update)

namespace Front

open scoped Front
variable {a m y : Bank A} {n k d b B U : Nat} {f : FramedInput n k d}
variable {past tail : List Cell}

namespace Query

/-- The query frame is read in the handoff order, not as two
pre-separated arrays. No arithmetic is performed on the keys of a
different cache. -/
def words (f : FramedInput n k d) (i : Fin k) : RationalWord :=
  ⟨f.numerators i,f.denominators i⟩

def frame (f : FramedInput n k d) (is : List (Fin k)) :=
  is.flatMap fun i => encodeRational (words f i)

def query (f : FramedInput n k d) := frame f (List.finRange k)
def scale (f : FramedInput n k d) : RationalWord := ⟨f.scaleNum,f.scaleDen⟩

structure Pair where
  p : Int
  q : Nat

def Pair.val (r : Pair) : ℚ := (r.p : ℚ)/(r.q : ℚ)
def zero : Pair := ⟨0,1⟩

/-- P/Q + (num/den)·K, with a common, unreduced positive
product Q·den. The order is also the order in the MAC program. -/
def advance (r : Pair) (x : ℚ) (key : Int) : Pair :=
  ⟨(r.q : Int)*(x.num*key)+r.p*(x.den : Int),r.q*x.den⟩

theorem advance_val (r : Pair) (x : ℚ) (key : Int) (pos : 0 < r.q) :
    (advance r x key).val = r.val + x * (key : ℚ) := by
  have h1 : (r.q : ℚ) ≠ 0 := by exact_mod_cast pos.ne'
  have h2 : (x.den : ℚ) ≠ 0 := by exact_mod_cast x.den_nz
  have hx : (x.num : ℚ) = x * (x.den : ℚ) := (div_eq_iff h2).mp x.num_div_den
  simp only [Pair.val,advance,Int.cast_add,Int.cast_mul,Int.cast_natCast,Nat.cast_mul,hx]
  field_simp
  ring

def consume (f : FramedInput n k d) (r : CacheRow k d) (p : Pair) (i : Fin k) :=
  advance p (f.query i) (decodeSigned (r.keys i))

def atRow (f : FramedInput n k d) (r : CacheRow k d) :=
  (List.finRange k).foldl (consume f r) zero

def dot (f : FramedInput n k d) (r : CacheRow k d) : Int :=
  ∑ i, PEJ3QueryGrid.numerator f.query i * decodeSigned (r.keys i)

theorem processed (f : FramedInput n k d) (r : CacheRow k d)
    (is : List (Fin k)) (p : Pair) (pos : 0 < p.q) :
    let y := is.foldl (consume f r) p
    y.q = p.q*(is.map (fun i => (f.query i).den)).prod ∧
    y.val = p.val + (is.map (fun i => f.query i * (decodeSigned (r.keys i) : ℚ))).sum := by
  induction is generalizing p with
  | nil => simp
  | cons i is ih =>
    have next := ih (consume f r p i) (Nat.mul_pos pos (f.query i).den_pos)
    simp only [List.foldl_cons,List.map_cons,List.prod_cons,List.sum_cons]
    refine ⟨?_,?_⟩
    · rw [next.1]
      exact Nat.mul_assoc _ _ _
    · rw [next.2,consume,advance_val _ _ _ pos,add_assoc]

theorem same (f : FramedInput n k d) (r : CacheRow k d) :
    atRow f r = ⟨dot f r,PEJ3QueryGrid.denominator f.query⟩ := by
  obtain ⟨den,num⟩ := processed f r (List.finRange k) zero (by decide)
  have eq : (atRow f r).q = PEJ3QueryGrid.denominator f.query := by
    simpa only [atRow,List.finRange,List.map_ofFn,Function.comp_def,List.prod_ofFn,
      PEJ3QueryGrid.denominator,zero,one_mul] using den
  have rat : (atRow f r).val = (dot f r : ℚ)/(PEJ3QueryGrid.denominator f.query : ℚ) := by
    change (atRow f r).val = _ at num
    rw [num]
    simp only [List.finRange,List.map_ofFn,Function.comp_def,List.sum_ofFn,
      show zero.val = 0 by simp [Pair.val,zero],zero_add,dot,Int.cast_sum,
      Int.cast_mul,Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    rw [mul_comm (PEJ3QueryGrid.numerator f.query i : ℚ) (decodeSigned _ : ℚ),mul_div_assoc,
      PEJ3QueryGrid.numerator_div,mul_comm]
  rw [Pair.val,eq] at rat
  have hq : (PEJ3QueryGrid.denominator f.query : ℚ) ≠ 0 := by
    exact_mod_cast (PEJ3QueryGrid.denominator_pos f.query).ne'
  have heq : (atRow f r).p = dot f r := Int.cast_inj.mp ((div_left_inj' hq).mp rat)
  rw [← heq,← eq]

def valueAt (f : FramedInput n k d) (r : CacheRow k d) :=
  (f.scale.num * dot f r) * 2^(common f-r.birth)

theorem value_eq (f : FramedInput n k d) (i : Fin (n+1)) :
    valueAt f (f.rows i) = f.scoreGrid.raw i := by
  simp only [valueAt,dot,(f.represented i).1,
    cache_keyNumerator_of_rep _ _ _ f.represented,common,FramedInput.scoreGrid,
    PEJ3ScoreInput.scoreGrid,Vector.getElem_ofFn,PEJ3ScoreInput.alignedDot,
    PEJ3ScoreBits.liftKey,mul_assoc]

theorem scores_eq (f : FramedInput n k d) :
    (List.ofFn f.rows).map (valueAt f) = Shift.raw f := by
  simp [List.map_ofFn,Shift.raw,Function.comp_def,value_eq]

theorem den_eq (f : FramedInput n k d) :
    (f.scale.den*PEJ3QueryGrid.denominator f.query)*2^(common f) =
      f.scoreGrid.denominator := by
  simp only [common,FramedInput.scoreGrid,PEJ3ScoreInput.scoreGrid,mul_assoc]

#print axioms same
#print axioms value_eq
#print axioms scores_eq
end Query
end Front
end CoconutDecember.PEJ3Installed

namespace CoconutDecember.PEJ3Installed

open Turing PETagFrames PEJ3PhysicalHorner PEJ3FixedTape
open PEJ3FixedStack.Multiply (Slot Control program)
open PEJ3ScoreTape (Cell Cursor encodeWord encodeRows)
open PEJ3ScoreBitInput (SignedWord)
open PEJ3WeightBitCost (hornerProduct hornerStep normalizedStep)
open PEJ3FixedStack.Physical (Represents)
open RewindTM (Runs)

set_option autoImplicit false
set_option maxHeartbeats 1400000

variable {A L : Type} [Fintype A] [DecidableEq A] [Fintype L]
open scoped Multiply Update Horner Scan Head
open Block (Exec)
open Weight (Ready Parked)
open PEJ3ScoreBitInput (encodeSigned decodeSigned encodeSigned_value)
open PEJ3WeightBitCost (normalizedStep_value)
open PEJ3BitSubtract (value)
open PEJ3ScoreTape (encodeWord_length encodeRows_cons)
open PEJ3FramedHeadBitTime PEJ3FramedHeadBitTime.TapeHead
open PEJ3WeightHornerMeter (generateBelow table table_last)
open PEJ3PhysicalCoeffSeek (coefficientWords tableCursor)
open PEJ3WeightEncode (encode)
open Calc

open scoped Build Shift
open Scan (rowsFront rowsEnd)
open Build (cells cells_cons)
open PEJ3IntegerShift (scanMax maxScore)

open Head (reg)
open Head.Projection (marker common ones)
open PEJ3CacheValueProjection (CacheRow encodeRecord cacheCells)
open PEJ3BirthValueTape (encodeBirth)
open PEJ3CacheRoundCodes (RationalWord encodeRational)
open PEJ3KeyDotToFirstPass (cache_keyNumerator_of_rep)
open Function (update)

namespace Calc
variable {a y : Memory A} {i : A} {x : Int} {U V : Nat}

theorem observed (w : SignedWord) : size (decodeSigned w) ≤ w.2.length :=
  PEJ3FramedHeadBitTime.Weight.canonical_observation_width w

omit [Fintype A] [DecidableEq A] in
theorem Fits.bound {l : Arg A} (h : Fits a l x U) : size x ≤ U := by
  obtain ⟨w,_,le,rfl⟩ := h.existsWord
  exact (observed w).trans le

omit [Fintype A] [DecidableEq A] in
theorem Fits.extend {l : Arg A} (h : Fits a l x U) (le : U ≤ V) : Fits a l x V := by
  obtain ⟨w,p,hw,rfl⟩ := h.existsWord
  exact ⟨w,p,hw.trans le,rfl⟩

omit [Fintype A] [DecidableEq A] in
theorem Fits.same (h : Fits a (.cell i) x U) (e : y i = a i) : Fits y (.cell i) x U := by
  obtain ⟨w,p,hw,rfl⟩ := h.existsWord
  refine ⟨w,?_,hw,rfl⟩
  change Stored (y i) w
  rw [e]; exact p

omit [Fintype A] [DecidableEq A] in
theorem Fits.parked (h : Fits a (.cell i) x U) : Parked (a i) := by
  obtain ⟨w,p,_⟩ := h.existsWord
  exact Stored.parked (w := w) p

omit [Fintype A] [DecidableEq A] in
theorem atInt.same (h : atInt a i x) (e : y i = a i) : atInt y i x := by
  rw [atInt,e]; exact h

theorem mac_size (x y z : Int) :
    size (x*y+z) ≤ max (size x+2*size y) (size z)+1 := by
  have h := compute_width false (Z x) (Z y) (Z z)
  simpa only [compute,Bool.false_eq_true,if_false,Z,encodeSigned_value,size] using h

theorem mul_size (x y : Int) : size (x*y) ≤ size x+2*size y+1 := by
  simpa [show size 0 = 0 by rfl] using mac_size x y 0

theorem double_size (x : Int) : size (x+x) ≤ size x+3 := by
  have h := mac_size x 1 x
  rw [mul_one,show size 1 = 1 by decide] at h
  omega

omit [Fintype A] [DecidableEq A] in
theorem stored_fits (w : SignedWord) (live : Stored (a i) w) (le : w.2.length ≤ U)
    (val : decodeSigned w = x) : Fits a (.cell i) x U := ⟨w,live,le,val⟩

end Calc
end CoconutDecember.PEJ3Installed

namespace CoconutDecember.PEJ3Installed

open Turing PETagFrames PEJ3PhysicalHorner PEJ3FixedTape
open PEJ3FixedStack.Multiply (Slot Control program)
open PEJ3ScoreTape (Cell Cursor encodeWord encodeRows)
open PEJ3ScoreBitInput (SignedWord)
open PEJ3WeightBitCost (hornerProduct hornerStep normalizedStep)
open PEJ3FixedStack.Physical (Represents)
open RewindTM (Runs)

set_option autoImplicit false
set_option maxHeartbeats 1400000

variable {A L : Type} [Fintype A] [DecidableEq A] [Fintype L]
open scoped Multiply Update Horner Scan Head
open Block (Exec)
open Weight (Ready Parked)
open PEJ3ScoreBitInput (encodeSigned decodeSigned encodeSigned_value)
open PEJ3WeightBitCost (normalizedStep_value)
open PEJ3BitSubtract (value)
open PEJ3ScoreTape (encodeWord_length encodeRows_cons)
open PEJ3FramedHeadBitTime PEJ3FramedHeadBitTime.TapeHead
open PEJ3WeightHornerMeter (generateBelow table table_last)
open PEJ3PhysicalCoeffSeek (coefficientWords tableCursor)
open PEJ3WeightEncode (encode)
open Calc

open scoped Build Shift
open Scan (rowsFront rowsEnd)
open Build (cells cells_cons)
open PEJ3IntegerShift (scanMax maxScore)

open Head (reg)
open Head.Projection (marker common ones)
open PEJ3CacheValueProjection (CacheRow encodeRecord cacheCells)
open PEJ3BirthValueTape (encodeBirth)
open PEJ3CacheRoundCodes (RationalWord encodeRational)
open PEJ3KeyDotToFirstPass (cache_keyNumerator_of_rep)
open Function (update)

namespace Front

open scoped Front
variable {a m y : Bank A} {n k d b B U : Nat} {f : FramedInput n k d}
variable {past tail : List Cell}

namespace Query

structure Fields (f : FramedInput n k d) (U : Nat) : Prop where
  pos : 1 ≤ U
  num : ∀ i, (f.numerators i).2.length ≤ U
  den : ∀ i, (f.denominators i).length ≤ U
  sn : f.scaleNum.2.length ≤ U
  sd : f.scaleDen.length ≤ U

theorem Fields.nwidth (h : Fields f U) (i : Fin k) : size (f.query i).num ≤ U := by
  rw [← f.queryNum_value i]
  exact (observed _).trans (h.num _)

theorem Fields.dwidth (h : Fields f U) (i : Fin k) : size ((f.query i).den : Int) ≤ U := by
  rw [← f.queryDen_value i]
  exact (observed (false,f.denominators i)).trans (h.den _)

theorem Fields.snum (h : Fields f U) : size f.scale.num ≤ U := by
  rw [← f.scaleNum_value]
  exact (observed _).trans h.sn

theorem Fields.sden (h : Fields f U) : size (f.scale.den : Int) ≤ U := by
  rw [← f.scaleDen_value]
  exact (observed (false,f.scaleDen)).trans h.sd

structure Small (p : Pair) (M : Nat) : Prop where
  pwidth : size p.p ≤ M
  qwidth : size p.q ≤ M

theorem small_zero : Small zero 1 := ⟨by decide,by decide⟩

theorem Small.next {p : Pair} {M : Nat} (s : Small p M) (fields : Fields f U)
    {r : CacheRow k d} (i : Fin k) (key : (r.keys i).2.length ≤ U) :
    Small (consume f r p i) (M+9*U) := by
  have one := fields.pos
  have hp := s.pwidth
  have hq := s.qwidth
  have hn := fields.nwidth i
  have hd := fields.dwidth i
  have hk := (observed _).trans key
  have temp := mul_size (f.query i).num (decodeSigned (r.keys i))
  have acc := mul_size p.p (f.query i).den
  constructor
  · apply (mac_size (p.q : Int) ((f.query i).num * decodeSigned (r.keys i))
      (p.p*(f.query i).den)).trans
    omega
  · simp only [consume,advance,Nat.cast_mul]
    apply (mul_size _ _).trans
    omega

theorem Small.fold {p : Pair} {M : Nat} (s : Small p M) (fields : Fields f U)
    {r : CacheRow k d} (keys : ∀ i, (r.keys i).2.length ≤ U) (is : List (Fin k)) :
    Small (is.foldl (consume f r) p) (M+is.length*(9*U)) := by
  induction is generalizing p M with
  | nil => simpa
  | cons i is ih =>
    have next := ih (s.next fields i (keys i))
    rw [List.foldl_cons,List.length_cons,Nat.succ_mul,← add_assoc,add_right_comm]
    exact next

def width (k U : Nat) := (9*k+1)*U

theorem small_row (fields : Fields f U) {r : CacheRow k d} (keys : ∀ i, (r.keys i).2.length ≤ U) :
    Small ⟨dot f r,PEJ3QueryGrid.denominator f.query⟩ (width k U) := by
  have h := small_zero.fold fields keys (List.finRange k)
  rw [List.length_finRange] at h
  change Small (atRow f r) _ at h
  rw [same] at h
  have v : 1+k*(9*U) ≤ width k U := by
    have one := fields.pos
    unfold width
    rw [add_mul,one_mul,mul_comm 9 k,mul_assoc]
    omega
  exact ⟨h.pwidth.trans v,h.qwidth.trans v⟩

#print axioms Small.fold
#print axioms small_row
end Query
end Front
end CoconutDecember.PEJ3Installed

namespace CoconutDecember.PEJ3Installed

open Turing PETagFrames PEJ3PhysicalHorner PEJ3FixedTape
open PEJ3FixedStack.Multiply (Slot Control program)
open PEJ3ScoreTape (Cell Cursor encodeWord encodeRows)
open PEJ3ScoreBitInput (SignedWord)
open PEJ3WeightBitCost (hornerProduct hornerStep normalizedStep)
open PEJ3FixedStack.Physical (Represents)
open RewindTM (Runs)

set_option autoImplicit false
set_option maxHeartbeats 1400000

variable {A L : Type} [Fintype A] [DecidableEq A] [Fintype L]
open scoped Multiply Update Horner Scan Head
open Block (Exec)
open Weight (Ready Parked)
open PEJ3ScoreBitInput (encodeSigned decodeSigned encodeSigned_value)
open PEJ3WeightBitCost (normalizedStep_value)
open PEJ3BitSubtract (value)
open PEJ3ScoreTape (encodeWord_length encodeRows_cons)
open PEJ3FramedHeadBitTime PEJ3FramedHeadBitTime.TapeHead
open PEJ3WeightHornerMeter (generateBelow table table_last)
open PEJ3PhysicalCoeffSeek (coefficientWords tableCursor)
open PEJ3WeightEncode (encode)
open Calc

open scoped Build Shift
open Scan (rowsFront rowsEnd)
open Build (cells cells_cons)
open PEJ3IntegerShift (scanMax maxScore)

open Head (reg)
open Head.Projection (marker common ones)
open PEJ3CacheValueProjection (CacheRow encodeRecord cacheCells)
open PEJ3BirthValueTape (encodeBirth)
open PEJ3CacheRoundCodes (RationalWord encodeRational)
open PEJ3KeyDotToFirstPass (cache_keyNumerator_of_rep)
open Function (update)

namespace Front

open scoped Front
variable {a m y : Bank A} {n k d b B U : Nat} {f : FramedInput n k d}
variable {past tail : List Cell}

namespace Query

variable {p : Pair} {M W : Nat} {r : CacheRow k d} {i : Fin k}
variable {qp qt cp ct : List Cell}

/-- These are the only eight cursor pairs the dot-product loop
may touch. In particular, the scale and the common marker survive. -/
structure Away (i : Aux A) : Prop where
  query : i ≠ pin .query
  cache : i ≠ Front.cache
  num : i ≠ pin .num
  den : i ≠ pin .den
  key : i ≠ pin .key
  temp : i ≠ pin .temp
  acc : i ≠ pin .acc
  product : i ≠ pin .product

structure Keeps (a y : Bank A) : Prop where
  other : ∀ i, Away i → y i = a i

omit [Fintype A] [DecidableEq A] in
theorem Keeps.refl (a : Bank A) : Keeps a a := ⟨by intros; rfl⟩

omit [Fintype A] [DecidableEq A] in
theorem Keeps.trans (h : Keeps a m) (e : Keeps m y) : Keeps a y :=
  ⟨fun i d => (e.other i d).trans (h.other i d)⟩

structure Work (a : Bank A) : Prop where
  num : Parked (a (pin .num))
  den : Parked (a (pin .den))
  key : Parked (a (pin .key))
  temp : Parked (a (pin .temp))

structure Live (a : Bank A) (p : Pair) : Prop extends Work a where
  acc : atInt a (pin .acc) p.p
  prod : atInt a (pin .product) p.q

structure Loaded (a : Bank A) (p : Pair) (q : ℚ) (x : Int) (U : Nat) : Prop where
  num : Fits a (.cell (pin .num)) q.num U
  den : Fits a (.cell (pin .den)) q.den U
  key : Fits a (.cell (pin .key)) x U
  acc : atInt a (pin .acc) p.p
  prod : atInt a (pin .product) p.q
  temp : Parked (a (pin .temp))

def read : Block (Aux A) :=
  ((readWord (pin .query) (pin .num) (by intro e; cases e)).thenDo
    (readWord (pin .query) (pin .den) (by intro e; cases e))).thenDo
    (readWord cache (pin .key) (by intro e; cases e))

def data (f : FramedInput n k d) (i : Fin k) := encodeRational (words f i)

theorem read_exec (h : Fields f U) (key : (r.keys i).2.length ≤ U)
    (live : Live a p) (src : a (pin .query) = ⟨qp,data f i++qt⟩)
    (kv : a cache = ⟨cp,encodeWord (r.keys i)++ct⟩) :
    ∃ y, Keeps a y ∧ y (pin .query) = ⟨(data f i).reverse++qp,qt⟩ ∧
      y cache = ⟨(encodeWord (r.keys i)).reverse++cp,ct⟩ ∧
      Loaded y p (f.query i) (decodeSigned (r.keys i)) U ∧ Across read a y (6*U+24) := by
  let num := f.numerators i
  let den : SignedWord := (false,f.denominators i)
  let w := r.keys i
  have hn := h.num i
  have hd := h.den i
  have eq : data f i = encodeWord num ++ encodeWord den := rfl
  rw [eq,List.append_assoc] at src
  have first := copy_marked a (pin .query) (pin .num) (by intro e; cases e)
    qp (encodeWord den++qt) num src live.num
  let x := update (write a (pin .num) num) (pin .query)
    ⟨(encodeWord num).reverse++qp,encodeWord den++qt⟩
  have second := copy_marked x (pin .query) (pin .den) (by intro e; cases e)
    ((encodeWord num).reverse++qp) qt den (Function.update_self ..) live.den
  let z := update (write x (pin .den) den) (pin .query)
    ⟨(encodeWord den).reverse++((encodeWord num).reverse++qp),qt⟩
  have third := copy_marked z cache (pin .key) (by intro e; cases e) cp ct w kv live.key
  let y := update (write z (pin .key) w) cache ⟨(encodeWord w).reverse++cp,ct⟩
  have ns : Stored (y (pin .num)) num := stored a (pin .num) num
  have ds : Stored (y (pin .den)) den := stored x (pin .den) den
  have ks : Stored (y (pin .key)) w := stored z (pin .key) w
  have ready : Loaded y p (f.query i) (decodeSigned (r.keys i)) U :=
    ⟨stored_fits num ns hn (f.queryNum_value i),
     stored_fits den ds hd (by change (value (f.denominators i) : Int) = _; rw [f.queryDen_value]),
     stored_fits w ks key rfl,live.acc,live.prod,live.temp⟩
  refine ⟨y,⟨?_⟩,?_,Function.update_self ..,ready,((first.thenDo second).thenDo third).weaken ?_⟩
  · intro j sep
    unfold y z x
    rw [Function.update_of_ne sep.cache,Calc.other _ _ sep.key,
      Function.update_of_ne sep.query,Calc.other _ _ sep.den,
      Function.update_of_ne sep.query,Calc.other _ _ sep.num]
  · rw [eq,List.reverse_append,List.append_assoc]
    change z (pin .query) = _
    exact Function.update_self ..
  · change 2*(f.numerators i).2.length+8+(2*(f.denominators i).length+8)+
      (2*(r.keys i).2.length+8) ≤ _
    omega

def updatePair : Block (Aux A) :=
  (((Calc.mul (pin .temp) (.cell (pin .num)) (.cell (pin .key))).thenDo
    (Calc.mul (pin .acc) (.cell (pin .acc)) (.cell (pin .den)))).thenDo
    (assign (pin .acc) (.cell (pin .product)) (.cell (pin .temp)) (.cell (pin .acc)) false)).thenDo
    (Calc.mul (pin .product) (.cell (pin .product)) (.cell (pin .den)))

theorem update_exec {q : ℚ} {x : Int} (h : Loaded a p q x U)
    (small : Small p M) (pos : 1 ≤ U) (room : M+9*U ≤ W) :
    ∃ y, Keeps a y ∧ y (pin .query) = a (pin .query) ∧ y cache = a cache ∧
      Live y (advance p q x) ∧ Across updatePair a y (4*charge W) := by
  have cap : U ≤ W := by omega
  have hn := h.num.bound
  have hk := h.key.bound
  have hd := h.den.bound
  have hp := small.pwidth
  have hq := small.qwidth
  have temp : size (q.num*x) ≤ W := (mul_size _ _).trans (by omega)
  have acc : size (p.p*q.den) ≤ W := (mul_size _ _).trans (by omega)
  have first := mul_exec h.temp (h.num.extend cap) (h.key.extend cap)
  let u := save a (pin .temp) (q.num*x)
  have po : atInt u (pin .acc) p.p := h.acc
  have d1 : Fits u (.cell (pin .den)) q.den W := (h.den.extend cap).same rfl
  have second := mul_exec po.parked (po.fits (by omega : size p.p ≤ W)) d1
  let v := save u (pin .acc) (p.p*q.den)
  have te : atInt v (pin .temp) (q.num*x) := saved a (pin .temp) _
  have ac : atInt v (pin .acc) (p.p*q.den) := saved ..
  have pr : atInt v (pin .product) p.q := h.prod
  have third := calc_exec false ac.parked (pr.fits (by omega : size (p.q : Int) ≤ W))
    (te.fits temp) (ac.fits acc)
  let z := save v (pin .acc) (advance p q x).p
  have q0 : atInt z (pin .product) p.q := h.prod
  have d2 : Fits z (.cell (pin .den)) q.den W := (h.den.extend cap).same rfl
  have fourth := mul_exec q0.parked (q0.fits (by omega : size (p.q : Int) ≤ W)) d2
  rw [← Nat.cast_mul] at fourth
  let y := save z (pin .product) (advance p q x).q
  have live : Live y (advance p q x) :=
    ⟨⟨h.num.parked,h.den.parked,h.key.parked,te.parked⟩,saved v (pin .acc) _,saved ..⟩
  refine ⟨y,⟨?_⟩,rfl,rfl,live,(((first.thenDo second).thenDo third).thenDo fourth).weaken ?_⟩
  · intro j sep
    unfold y z v u
    rw [save_else _ _ sep.product,save_else _ _ sep.acc,save_else _ _ sep.acc,save_else _ _ sep.temp]
  · omega

#print axioms read_exec
#print axioms update_exec
end Query
end Front
end CoconutDecember.PEJ3Installed

namespace CoconutDecember.PEJ3Installed

open Turing PETagFrames PEJ3PhysicalHorner PEJ3FixedTape
open PEJ3FixedStack.Multiply (Slot Control program)
open PEJ3ScoreTape (Cell Cursor encodeWord encodeRows)
open PEJ3ScoreBitInput (SignedWord)
open PEJ3WeightBitCost (hornerProduct hornerStep normalizedStep)
open PEJ3FixedStack.Physical (Represents)
open RewindTM (Runs)

set_option autoImplicit false
set_option maxHeartbeats 1400000

variable {A L : Type} [Fintype A] [DecidableEq A] [Fintype L]
open scoped Multiply Update Horner Scan Head
open Block (Exec)
open Weight (Ready Parked)
open PEJ3ScoreBitInput (encodeSigned decodeSigned encodeSigned_value)
open PEJ3WeightBitCost (normalizedStep_value)
open PEJ3BitSubtract (value)
open PEJ3ScoreTape (encodeWord_length encodeRows_cons)
open PEJ3FramedHeadBitTime PEJ3FramedHeadBitTime.TapeHead
open PEJ3WeightHornerMeter (generateBelow table table_last)
open PEJ3PhysicalCoeffSeek (coefficientWords tableCursor)
open PEJ3WeightEncode (encode)
open Calc

open scoped Build Shift
open Scan (rowsFront rowsEnd)
open Build (cells cells_cons)
open PEJ3IntegerShift (scanMax maxScore)

open Head (reg)
open Head.Projection (marker common ones)
open PEJ3CacheValueProjection (CacheRow encodeRecord cacheCells)
open PEJ3BirthValueTape (encodeBirth)
open PEJ3CacheRoundCodes (RationalWord encodeRational)
open PEJ3KeyDotToFirstPass (cache_keyNumerator_of_rep)
open Function (update)

namespace Front

open scoped Front
variable {a m y : Bank A} {n k d b B U : Nat} {f : FramedInput n k d}
variable {past tail : List Cell}

namespace Query

variable {p : Pair} {M W : Nat} {r : CacheRow k d} {i : Fin k}
variable {qp qt cp ct : List Cell}

def scan : Nat → Block (Aux A)
  | 0 => Calc.skip
  | j+1 => (read.thenDo updatePair).thenDo (scan j)

def cells (r : CacheRow k d) (is : List (Fin k)) := encodeRows (is.map r.keys)
def fee (U W : Nat) := 6*U+24+4*charge W
def cost (k U W : Nat) := k*fee U W+1

theorem scan_exec (h : Fields f U) (keys : ∀ i, (r.keys i).2.length ≤ U)
    (is : List (Fin k)) (live : Live a p) (small : Small p M)
    (room : M+is.length*(9*U) ≤ W)
    (src : a (pin .query) = ⟨qp,frame f is++qt⟩)
    (kv : a cache = ⟨cp,cells r is++ct⟩) :
    ∃ y, Keeps a y ∧ y (pin .query) = ⟨(frame f is).reverse++qp,qt⟩ ∧
      y cache = ⟨(cells r is).reverse++cp,ct⟩ ∧
      Live y (is.foldl (consume f r) p) ∧ Across (scan is.length) a y (cost is.length U W) := by
  induction is generalizing p M a cp qp with
  | nil =>
    exact ⟨a,Keeps.refl _,src,kv,live,(skip_exec a).weaken (by simp [cost])⟩
  | cons i is ih =>
    have q : frame f (i::is) = data f i ++ frame f is := rfl
    have c : cells r (i::is) = encodeWord (r.keys i) ++ cells r is := rfl
    rw [List.length_cons,Nat.succ_mul] at room
    rw [q,List.append_assoc] at src
    rw [c,List.append_assoc] at kv
    obtain ⟨x,hx,sx,cx,ready,first⟩ := read_exec h (keys i) live src kv
    obtain ⟨z,hz,sz,cz,active,mul⟩ := update_exec ready small h.pos (W := W) (by omega)
    obtain ⟨y,hy,sy,cy,last,tail⟩ := ih active (small.next h i (keys i)) (by omega)
      (qp := (data f i).reverse++qp) (cp := (encodeWord (r.keys i)).reverse++cp)
      (sz.trans sx) (cz.trans cx)
    refine ⟨y,(hx.trans hz).trans hy,?_,?_,last,((first.thenDo mul).thenDo tail).weaken ?_⟩
    · rw [sy,q,List.reverse_append,List.append_assoc]
    · rw [cy,c,List.reverse_append,List.append_assoc]
    · rw [List.length_cons,cost,cost,Nat.succ_mul is.length]
      unfold fee
      omega

def program (k : Nat) : Block (Aux A) :=
  (((Calc.init (pin .acc) false).thenDo (Calc.init (pin .product) true)).thenDo
    (scan k)).thenDo (Move.home (.inr (pin .query)))

def budget (k U : Nat) := 2+cost k U (width k U)+(2*(k*(2*U+4))+1)

theorem frame_width (h : Fields f U) (is : List (Fin k)) :
    (frame f is).length ≤ is.length*(2*U+4) := by
  induction is with
  | nil => simp [frame]
  | cons i is ih =>
    rw [show frame f (i::is) = data f i ++ frame f is from rfl,List.length_append,
      List.length_cons,Nat.succ_mul]
    simp only [data,encodeRational,words,List.length_append,encodeWord_length]
    have hn := h.num i
    have hd := h.den i
    omega

theorem scan_keys (r : CacheRow k d) :
    cells r (List.finRange k) = encodeRows (List.ofFn r.keys) := by
  simp [cells,List.finRange,List.map_ofFn,Function.comp_def]

theorem exec (h : Fields f U) (keys : ∀ i, (r.keys i).2.length ≤ U)
    (work : Work a) (acc : Parked (a (pin .acc))) (prod : Parked (a (pin .product)))
    (src : a (pin .query) = rowsFront (query f) [] qt)
    (kv : a cache = ⟨cp,encodeRows (List.ofFn r.keys)++ct⟩) :
    ∃ y, Keeps a y ∧ y (pin .query) = a (pin .query) ∧
      y cache = ⟨(encodeRows (List.ofFn r.keys)).reverse++cp,ct⟩ ∧
      Live y ⟨dot f r,PEJ3QueryGrid.denominator f.query⟩ ∧
      Across (program k) a y (budget k U) := by
  have first := init_exec false acc
  let x := save a (pin .acc) 0
  have second := init_exec (a := x) (i := pin .product) true prod
  let z := save x (pin .product) 1
  have live : Live z zero :=
    ⟨⟨work.num,work.den,work.key,work.temp⟩,saved a (pin .acc) 0,saved x (pin .product) 1⟩
  have room : 1+(List.finRange k).length*(9*U) ≤ width k U := by
    have one := h.pos
    rw [List.length_finRange,width,add_mul,one_mul,mul_comm 9 k,mul_assoc]
    omega
  obtain ⟨m,keep,out,moved,active,body⟩ :=
    scan_exec h keys (List.finRange k) live small_zero room
      (cp := cp) (ct := ct) (qp := []) (qt := .endRows::qt) src
      (by rw [scan_keys]; exact kv)
  rw [List.append_nil] at out
  rw [scan_keys] at moved
  rw [List.length_finRange] at body
  change Live m (atRow f r) at active
  rw [same] at active
  have back := rewind _ _ out
  let y := update m (pin .query) (rowsFront (query f) [] qt)
  have hold : Keeps a z := by
    refine ⟨?_⟩
    intro i sep
    unfold z x
    rw [save_else _ _ sep.product,save_else _ _ sep.acc]
  have last : Keeps m y := ⟨fun _ s => Function.update_of_ne s.query _ _⟩
  have live' : Live y ⟨dot f r,PEJ3QueryGrid.denominator f.query⟩ :=
    ⟨⟨active.num,active.den,active.key,active.temp⟩,active.acc,active.prod⟩
  refine ⟨y,(hold.trans keep).trans last,?_,moved,live',
    (((first.thenDo second).thenDo body).thenDo back).weaken ?_⟩
  · rw [src]; exact Function.update_self ..
  · have limit := frame_width h (List.finRange k)
    rw [List.length_finRange] at limit
    unfold budget
    omega

def factor (k F : Nat) := 2+(k*(6*F+24+4*charge ((9*k+1)*F))+1)+(2*(k*(2*F+4))+1)

theorem bound (k F B : Nat) (pos : 1 ≤ B) :
    budget k (F*B) ≤ factor k F*B^2 := by
  have one : 1 ≤ B^2 := one_le_pow₀ pos
  have sq : B ≤ B^2 := Nat.le_self_pow (by decide) _
  have linear (j c : Nat) : j*(F*B)+c ≤ (j*F+c)*B^2 := by
    rw [add_mul,← mul_assoc]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ sq) (Nat.le_mul_of_pos_right _ one)
  have mac : charge (width k (F*B)) ≤ charge ((9*k+1)*F)*B^2 := by
    rw [width,← mul_assoc]
    exact charge_bound _ _ pos
  have paid : fee (F*B) (width k (F*B)) ≤ (6*F+24+4*charge ((9*k+1)*F))*B^2 := by
    rw [fee,add_mul _ (4*charge _),mul_assoc 4 _ _]
    exact Nat.add_le_add (linear _ _) (Nat.mul_le_mul_left _ mac)
  have line : cost k (F*B) (width k (F*B)) ≤ (k*(6*F+24+4*charge ((9*k+1)*F))+1)*B^2 := by
    rw [cost,add_mul _ 1,mul_assoc k _ _,one_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ paid) one
  have home : 2*(k*(2*(F*B)+4))+1 ≤ (2*(k*(2*F+4))+1)*B^2 := by
    rw [add_mul _ 1,mul_assoc 2 _ _,mul_assoc k _ _,one_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (linear _ _))) one
  rw [budget,factor,add_mul (2+_),add_mul 2]
  exact Nat.add_le_add (Nat.add_le_add (Nat.le_mul_of_pos_right 2 one) line) home

#print axioms scan_exec
#print axioms exec
#print axioms bound

end Query
end Front
end CoconutDecember.PEJ3Installed

namespace CoconutDecember.PEJ3Installed

open Turing PETagFrames PEJ3PhysicalHorner PEJ3FixedTape
open PEJ3FixedStack.Multiply (Slot Control program)
open PEJ3ScoreTape (Cell Cursor encodeWord encodeRows)
open PEJ3ScoreBitInput (SignedWord)
open PEJ3WeightBitCost (hornerProduct hornerStep normalizedStep)
open PEJ3FixedStack.Physical (Represents)
open RewindTM (Runs)

set_option autoImplicit false
set_option maxHeartbeats 1400000

variable {A L : Type} [Fintype A] [DecidableEq A] [Fintype L]
open scoped Multiply Update Horner Scan Head
open Block (Exec)
open Weight (Ready Parked)
open PEJ3ScoreBitInput (encodeSigned decodeSigned encodeSigned_value)
open PEJ3WeightBitCost (normalizedStep_value)
open PEJ3BitSubtract (value)
open PEJ3ScoreTape (encodeWord_length encodeRows_cons)
open PEJ3FramedHeadBitTime PEJ3FramedHeadBitTime.TapeHead
open PEJ3WeightHornerMeter (generateBelow table table_last)
open PEJ3PhysicalCoeffSeek (coefficientWords tableCursor)
open PEJ3WeightEncode (encode)
open Calc

open scoped Build Shift
open Scan (rowsFront rowsEnd)
open Build (cells cells_cons)
open PEJ3IntegerShift (scanMax maxScore)

open Head (reg)
open Head.Projection (marker common ones)
open PEJ3CacheValueProjection (CacheRow encodeRecord cacheCells)
open PEJ3BirthValueTape (encodeBirth)
open PEJ3CacheRoundCodes (RationalWord encodeRational)
open PEJ3KeyDotToFirstPass (cache_keyNumerator_of_rep)
open Function (update)

namespace Front

open scoped Front
namespace Check
open Head.Check (get past old parkedWord)
open Build.Check (empty)

def spare : Bank Unit := fun _ => ⟨past,.origin::old⟩

def survey {k d : Nat} (rs : List (CacheRow k d)) : Option (Nat × Int × Nat × Bool) := do
  let cursor : Cursor := ⟨(cacheCells rs).reverse,.endRows::old⟩
  let a := update (update spare cache cursor) marks ⟨[],[]⟩
  let t := (Survey.program (A := Unit) k d).standalone
  let (n,cfg) ← observe t (fun | .inr () => true | _ => false) 20000 0
    (atPC t t.start a empty)
  let read := fun i => get (t := t) cfg (.inr i)
  let w ← parkedWord (read (pin .count))
  let m := Survey.largest 0 rs
  return (n,decodeSigned w,m,decide (read marks = marker 0 m []) &&
    decide (read cache = cursor) && decide (read (pin .query) = spare (pin .query)) &&
    decide (read (ext ()) = spare (ext ())) && cfg.var.1.isNone && cfg.var.2.isNone)

def dot (qs : List RationalWord) (ks : List SignedWord) : Option (Nat × Int × Int × Bool) := do
  let q := rowsFront (qs.flatMap encodeRational) [] old
  let batch := encodeRows ks
  let a := update (update spare cache ⟨past,batch++old⟩) (pin .query) q
  let t := (Query.program (A := Unit) qs.length).standalone
  let (n,cfg) ← observe t (fun | .inr () => true | _ => false) 40000 0
    (atPC t t.start a empty)
  let read := fun i => get (t := t) cfg (.inr i)
  let p ← parkedWord (read (pin .acc))
  let den ← parkedWord (read (pin .product))
  return (n,decodeSigned p,decodeSigned den,decide (read (pin .query) = q) &&
    decide (read cache = ⟨batch.reverse++past,old⟩) &&
    decide (read marks = spare marks) && decide (read (ext ()) = spare (ext ())) &&
    decide (get (t := t) cfg (.inl .source) = empty.source) &&
    PEJ3MultiplyTM.slots.all (fun i => (cfg.stk (.inl i)).isEmpty) &&
    cfg.var.1.isNone && cfg.var.2.isNone)

def fractions : List RationalWord :=
  [⟨Z (-2),encode 3⟩,⟨Z 5,encode 4⟩]

def mixed : List (CacheRow 0 0) := [0,4,2,4,1].map fun h => ⟨h,Fin.elim0,Fin.elim0⟩

#eval survey mixed
#eval survey [Head.Check.noLaneRow]
#eval dot fractions [Z 3,Z (-2)]
#eval dot [] []

#guard survey mixed == some (929,5,4,true)
#guard survey [Head.Check.noLaneRow] == some (147,1,0,true)
#guard dot fractions [Z 3,Z (-2)] == some (1922,-54,12,true)
#guard dot [] [] == some (4,0,1,true)

end Check
end Front
end CoconutDecember.PEJ3Installed

namespace CoconutDecember.PEJ3Installed

open Turing PETagFrames PEJ3PhysicalHorner PEJ3FixedTape
open PEJ3FixedStack.Multiply (Slot Control program)
open PEJ3ScoreTape (Cell Cursor encodeWord encodeRows)
open PEJ3ScoreBitInput (SignedWord)
open PEJ3WeightBitCost (hornerProduct hornerStep normalizedStep)
open PEJ3FixedStack.Physical (Represents)
open RewindTM (Runs)

set_option autoImplicit false
set_option maxHeartbeats 1400000

variable {A L : Type} [Fintype A] [DecidableEq A] [Fintype L]
open scoped Multiply Update Horner Scan Head
open Block (Exec)
open Weight (Ready Parked)
open PEJ3ScoreBitInput (encodeSigned decodeSigned encodeSigned_value)
open PEJ3WeightBitCost (normalizedStep_value)
open PEJ3BitSubtract (value)
open PEJ3ScoreTape (encodeWord_length encodeRows_cons)
open PEJ3FramedHeadBitTime PEJ3FramedHeadBitTime.TapeHead
open PEJ3WeightHornerMeter (generateBelow table table_last)
open PEJ3PhysicalCoeffSeek (coefficientWords tableCursor)
open PEJ3WeightEncode (encode)
open Calc

open scoped Build Shift
open Scan (rowsFront rowsEnd)
open Build (cells cells_cons)
open PEJ3IntegerShift (scanMax maxScore)

open Head (reg)
open Head.Projection (marker common ones)
open PEJ3CacheValueProjection (CacheRow encodeRecord cacheCells)
open PEJ3BirthValueTape (encodeBirth)
open PEJ3CacheRoundCodes (RationalWord encodeRational)
open PEJ3KeyDotToFirstPass (cache_keyNumerator_of_rep)
open Function (update)

namespace Calc
variable {a : Memory A} {i j : A} {x : Int} {W : Nat}

def boost (i j : A) : Block A :=
  Block.loop (.inr j,true) Move.digit
    ((Calc.add i (.cell i) (.cell i)).thenDo (Move.shift (.inr j) true))

def raiseBy (i j : A) : Block A := (boost i j).thenDo (Move.home (.inr j))

theorem power_size (x : Int) (v : Nat) : size (x*2^v) ≤ size x + 3*v := by
  induction v with
  | zero => simp
  | succ v ih =>
    rw [pow_succ,← mul_assoc,mul_two]
    exact (double_size _).trans (by omega)

theorem boost_exec (ne : i ≠ j) (u v : Nat) (t : List Cell)
    (live : atInt a i x) (src : a j = marker u v t) (pos : 1 ≤ W)
    (room : size x + 3*v ≤ W) :
    ∃ c, Stored c (Z (x*2^v)) ∧
      Across (boost i j) a (update (update a i c) j (marker (u+v) 0 t))
        (v*(charge W+2)+1) := by
  induction v generalizing x u a with
  | zero =>
    have stop : Move.digit (seen a j true) = false := by rw [seen,src]; rfl
    refine ⟨a i,by rw [pow_zero,mul_one]; exact live,?_⟩
    rw [Function.update_eq_self,Nat.add_zero,← src,Function.update_eq_self,Nat.zero_mul]
    exact Across.exit _ stop
  | succ v ih =>
    have go : Move.digit (seen a j true) = true := by
      rw [seen,src]; simp [marker,ones,List.replicate_succ,half,Move.digit]
    have f := live.fits (by omega : size x ≤ W)
    have dbl := add_exec live.parked f f pos
    have next := next_exec (a := save a i (x+x)) (i := j) (ones u)
      (ones v++ .stop::t) (.bit true) (by
        rw [save_else _ _ ne.symm,src]; simp [marker,ones,List.replicate_succ])
    let m := update (save a i (x+x)) j (marker (u+1) v t)
    have moved : Across (Move.shift (.inr j) true) (save a i (x+x)) m 1 := by
      simpa only [m,marker,ones,List.replicate_succ] using next
    have live' : atInt m i (x+x) := (saved a i (x+x)).same (Function.update_of_ne ne _ _)
    obtain ⟨c,ok,tail⟩ := ih (u+1) live' (Function.update_self ..)
      (by have := double_size x; omega)
    have eq : x*2^(v+1) = (x+x)*2^v := by rw [pow_succ]; ring
    rw [eq]
    have restore : update (update m i c) j (marker (u+1+v) 0 t) =
        update (update a i c) j (marker (u+v.succ) 0 t) := by
      unfold m save write
      rw [Function.update_comm ne.symm,Function.update_idem,Function.update_idem,
        show u+1+v = u+v.succ by omega]
    rw [restore] at tail
    refine ⟨c,ok,?_⟩
    have loop := (dbl.thenDo moved).iterate tail go
    rw [Nat.succ_mul]
    exact loop.weaken (by omega)

def raiseTime (W S : Nat) := S*(charge W+2)+1+(2*S+1)

/-- A unary grid gap is consumed by adjacent shifts. Each mark pays
for a full doubling on the signed word. The complete marker is then
available again at its first cell. -/
theorem raise_exec (ne : i ≠ j) {s S : Nat} (le : s ≤ S) (t : List Cell)
    (live : atInt a i x) (src : a j = marker s (S-s) t) (pos : 1 ≤ W)
    (room : size x + 3*(S-s) ≤ W) :
    ∃ c, Stored c (Z (x*2^(S-s))) ∧
      Across (raiseBy i j) a (update (update a i c) j (marker 0 S t)) (raiseTime W S) := by
  obtain ⟨c,ok,tick⟩ := boost_exec ne s (S-s) t live src pos room
  rw [Nat.add_sub_of_le le] at tick
  have home := rewind (a := update (update a i c) j (marker S 0 t)) (i := j)
    (ones S) (.stop::t) (by simp [marker,ones])
  rw [Function.update_idem,show (ones S).length = S by simp [ones]] at home
  refine ⟨c,ok,(tick.thenDo home).weaken ?_⟩
  exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.sub_le S s)) le_rfl) le_rfl

#print axioms boost_exec
#print axioms raise_exec
end Calc
end CoconutDecember.PEJ3Installed

namespace CoconutDecember.PEJ3Installed

open Turing PETagFrames PEJ3PhysicalHorner PEJ3FixedTape
open PEJ3FixedStack.Multiply (Slot Control program)
open PEJ3ScoreTape (Cell Cursor encodeWord encodeRows)
open PEJ3ScoreBitInput (SignedWord)
open PEJ3WeightBitCost (hornerProduct hornerStep normalizedStep)
open PEJ3FixedStack.Physical (Represents)
open RewindTM (Runs)

set_option autoImplicit false
set_option maxHeartbeats 1400000

variable {A L : Type} [Fintype A] [DecidableEq A] [Fintype L]
open scoped Multiply Update Horner Scan Head
open Block (Exec)
open Weight (Ready Parked)
open PEJ3ScoreBitInput (encodeSigned decodeSigned encodeSigned_value)
open PEJ3WeightBitCost (normalizedStep_value)
open PEJ3BitSubtract (value)
open PEJ3ScoreTape (encodeWord_length encodeRows_cons)
open PEJ3FramedHeadBitTime PEJ3FramedHeadBitTime.TapeHead
open PEJ3WeightHornerMeter (generateBelow table table_last)
open PEJ3PhysicalCoeffSeek (coefficientWords tableCursor)
open PEJ3WeightEncode (encode)
open Calc

open scoped Build Shift
open Scan (rowsFront rowsEnd)
open Build (cells cells_cons)
open PEJ3IntegerShift (scanMax maxScore)

open Head (reg)
open Head.Projection (marker common ones)
open PEJ3CacheValueProjection (CacheRow encodeRecord cacheCells)
open PEJ3BirthValueTape (encodeBirth)
open PEJ3CacheRoundCodes (RationalWord encodeRational)
open PEJ3KeyDotToFirstPass (cache_keyNumerator_of_rep)
open Function (update)

namespace Calc

variable {a : Memory A} {i j k : A} {U : Nat}

def getPair (i j k : A) (strong : i ≠ j) (other : i ≠ k) : Block A :=
  ((readWord i j strong).thenDo (readWord i k other)).thenDo (Move.home (.inr i))

def getTime (U : Nat) := 2*(2*U+8)+(2*(2*U+4)+1)

theorem getPair_exec (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (w : RationalWord) (tail : List Cell)
    (src : a i = ⟨[],encodeRational w++tail⟩)
    (left : Parked (a j)) (right : Parked (a k))
    (hn : w.numerator.2.length ≤ U) (hd : w.denominator.length ≤ U) :
    let y := write (write a j w.numerator) k (false,w.denominator)
    Stored (y j) w.numerator ∧ Stored (y k) (false,w.denominator) ∧
      Across (getPair i j k ij ik) a y (getTime U) := by
  intro y
  let n := w.numerator
  let d : SignedWord := (false,w.denominator)
  rw [encodeRational,List.append_assoc] at src
  have first := copy_marked a i j ij [] (encodeWord d++tail) n src left
  rw [List.append_nil] at first
  let m := update (write a j n) i ⟨(encodeWord n).reverse,encodeWord d++tail⟩
  have openK : Parked (m k) := by
    unfold m
    rw [Function.update_of_ne ik.symm,Calc.other _ _ jk.symm]
    exact right
  have second := copy_marked m i k ik (encodeWord n).reverse tail d (Function.update_self ..) openK
  let v := update (write m k d) i ⟨(encodeWord d).reverse++(encodeWord n).reverse,tail⟩
  have back := rewind (a := v) (i := i) (encodeRational w) tail
    (by rw [encodeRational,List.reverse_append]; exact Function.update_self ..)
  have original : update v i ⟨[],encodeRational w++tail⟩ = y := by
    rw [encodeRational,List.append_assoc,← src]
    have eq : m k = write a j n k := Function.update_of_ne ik.symm _ _
    unfold v y
    rw [Function.update_idem]
    funext l
    by_cases h : l = i
    · subst l
      rw [Function.update_self,Calc.other _ _ ik,Calc.other _ _ ij]
    · rw [Function.update_of_ne h,write,eq]
      unfold m
      rw [Function.update_comm ik,Function.update_of_ne h]
      rfl
  rw [original] at back
  refine ⟨?_,stored ..,((first.thenDo second).thenDo back).weaken ?_⟩
  · unfold y
    rw [Calc.other _ _ jk]
    exact stored ..
  · simp only [encodeRational,List.length_append,encodeWord_length,n,d,getTime]
    omega

#print axioms getPair_exec
end Calc
end CoconutDecember.PEJ3Installed

namespace CoconutDecember.PEJ3Installed

open Turing PETagFrames PEJ3PhysicalHorner PEJ3FixedTape
open PEJ3FixedStack.Multiply (Slot Control program)
open PEJ3ScoreTape (Cell Cursor encodeWord encodeRows)
open PEJ3ScoreBitInput (SignedWord)
open PEJ3WeightBitCost (hornerProduct hornerStep normalizedStep)
open PEJ3FixedStack.Physical (Represents)
open RewindTM (Runs)

set_option autoImplicit false
set_option maxHeartbeats 1400000

variable {A L : Type} [Fintype A] [DecidableEq A] [Fintype L]
open scoped Multiply Update Horner Scan Head
open Block (Exec)
open Weight (Ready Parked)
open PEJ3ScoreBitInput (encodeSigned decodeSigned encodeSigned_value)
open PEJ3WeightBitCost (normalizedStep_value)
open PEJ3BitSubtract (value)
open PEJ3ScoreTape (encodeWord_length encodeRows_cons)
open PEJ3FramedHeadBitTime PEJ3FramedHeadBitTime.TapeHead
open PEJ3WeightHornerMeter (generateBelow table table_last)
open PEJ3PhysicalCoeffSeek (coefficientWords tableCursor)
open PEJ3WeightEncode (encode)
open Calc

open scoped Build Shift
open Scan (rowsFront rowsEnd)
open Build (cells cells_cons)
open PEJ3IntegerShift (scanMax maxScore)

open Head (reg)
open Head.Projection (marker common ones)
open PEJ3CacheValueProjection (CacheRow encodeRecord cacheCells)
open PEJ3BirthValueTape (encodeBirth)
open PEJ3CacheRoundCodes (RationalWord encodeRational)
open PEJ3KeyDotToFirstPass (cache_keyNumerator_of_rep)
open Function (update)

namespace Front

open scoped Front
variable {a m y : Bank A} {n k d b B U : Nat} {f : FramedInput n k d}
variable {past tail : List Cell}
namespace Scores
open PEJ3QueryGrid (denominator)
variable {r : CacheRow k d} {qt mt : List Cell}

/-- U bounds the actual input fields. W below covers the intermediate
common numerators as well as the lifted final words. -/
def multiplier (k : Nat) := 9*k+8
def width (k U : Nat) := multiplier k*U

theorem room (k U : Nat) (pos : 1 ≤ U) :
    Query.width k U + 2*U+1+3*U ≤ width k U := by
  unfold Query.width width multiplier
  rw [add_mul,add_mul]
  omega

theorem big (k U : Nat) (pos : 1 ≤ U) : U ≤ width k U := by
  have h := room k U pos
  omega

structure Data (f : FramedInput n k d) (U : Nat) : Prop extends Query.Fields f U where
  key : ∀ i l, ((f.rows i).keys l).2.length ≤ U
  birth : common f ≤ U

structure Row (r : CacheRow k d) (S U : Nat) : Prop where
  key : ∀ i, (r.keys i).2.length ≤ U
  birth : r.birth ≤ S

theorem Data.each (h : Data f U) (z : r ∈ List.ofFn f.rows) : Row r (common f) U := by
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp z
  exact ⟨h.key i,by rw [(f.represented i).1]; exact PEJ3ScoreInput.birth_le_common _ _⟩

theorem Data.product (h : Data f U) : size (denominator f.query : Int) ≤ Query.width k U :=
  (Query.small_row h.toFields (h.key 0)).qwidth

theorem Data.scaled (h : Data f U) (z : Row r (common f) U) :
    size (f.scale.num * Query.dot f r) + 3*(common f-r.birth) ≤ width k U := by
  have t := room k U h.pos
  have s := h.snum
  have l : size (Query.dot f r) ≤ Query.width k U := (Query.small_row h.toFields z.key).pwidth
  have u := h.birth
  rw [mul_comm f.scale.num]
  have := mul_size (Query.dot f r) f.scale.num
  omega

theorem Data.denRoom (h : Data f U) :
    size (↑(f.scale.den*denominator f.query) : Int)+3*common f ≤ width k U := by
  have t := room k U h.pos
  have s := h.sden
  have l := h.product
  have u := h.birth
  rw [Nat.cast_mul,mul_comm]
  have := mul_size (denominator f.query : Int) (f.scale.den : Int)
  omega

theorem Data.rawWidth (h : Data f U) (i : Fin (n+1)) : (f.raw i).2.length ≤ width k U := by
  change size (f.scoreGrid.raw i) ≤ _
  rw [← Query.value_eq,Query.valueAt]
  exact (power_size ..).trans (h.scaled (h.each (List.mem_ofFn.mpr ⟨i,rfl⟩)))

theorem Data.denWidth (h : Data f U) :
    (encode f.scoreGrid.denominator).length ≤ width k U := by
  have d := power_size (↑(f.scale.den*denominator f.query) : Int) (common f)
  have e : (↑(f.scale.den*denominator f.query) : Int) * 2^common f = f.scoreGrid.denominator := by
    rw [← Query.den_eq]
    simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  rw [e,size,z_nat] at d
  exact d.trans h.denRoom

structure Working (a : Bank A) (f : FramedInput n k d) (U : Nat) (qt : List Cell) : Prop
    extends Query.Work a where
  acc : Parked (a (pin .acc))
  product : Parked (a (pin .product))
  query : a (pin .query) = rowsFront (Query.query f) [] qt
  sn : Fits a (.cell (pin .sn)) f.scale.num U
  sd : Fits a (.cell (pin .sd)) f.scale.den U

structure Spare (i : Aux A) : Prop extends Query.Away i where
  raw : i ≠ Front.raw
  marks : i ≠ Front.marks

structure Keeps (a y : Bank A) : Prop where
  other : ∀ i, Spare i → y i = a i

omit [Fintype A] [DecidableEq A] in
theorem Keeps.refl (a : Bank A) : Keeps a a := ⟨by intros; rfl⟩

omit [Fintype A] [DecidableEq A] in
theorem Keeps.trans (h : Keeps a m) (g : Keeps m y) : Keeps a y :=
  ⟨fun i d => (g.other i d).trans (h.other i d)⟩

omit [Fintype A] [DecidableEq A] in
theorem keeps_query (h : Query.Keeps a y) : Keeps a y :=
  ⟨fun i d => h.other i d.toAway⟩

theorem birth_exec {s S : Nat} (le : s ≤ S)
    (src : a cache = ⟨past,encodeBirth s++tail⟩) (dst : a marks = marker 0 S mt) :
    Across Head.Projection.birth a
      (update (update a cache ⟨(encodeBirth s).reverse++past,tail⟩)
        marks (marker s (S-s) mt)) (2*s+2) := by
  apply Across.lift
  intro state
  have h := Head.Projection.birth_run a state le past tail mt (a (reg .values))
  have ini : Head.Projection.pins a ⟨past,encodeBirth s++tail⟩ (marker 0 S mt)
      (a (reg .values)) = a := by
    funext i
    rcases i with _ | r | _
    · rfl
    · cases r <;> first | rfl | exact src.symm | exact dst.symm
    · rfl
  have fin : Head.Projection.pins a ⟨(encodeBirth s).reverse++past,tail⟩
      (marker s (S-s) mt) (a (reg .values)) =
      update (update a cache ⟨(encodeBirth s).reverse++past,tail⟩) marks (marker s (S-s) mt) := by
    funext i
    rcases i with _ | r | _
    · rfl
    · cases r <;> simp [Head.Projection.pins,cache,marks,reg]
    · rfl
  rw [Head.Projection.view,Head.Projection.view,ini,fin] at h
  exact h

def readKeys (k : Nat) : Block (Aux A) := Head.Projection.birth.thenDo (Query.program k)

theorem readKeys_exec (data : Data f U) (row : Row r (common f) U)
    (work : Working a f U qt) (ms : a marks = marker 0 (common f) mt)
    (src : a cache = ⟨past,encodeRecord r++tail⟩) :
    let kbody := encodeBirth r.birth ++ encodeRows (List.ofFn r.keys)
    let vbody := encodeRows (List.ofFn r.values)
    ∃ y, Keeps a y ∧ Working y f U qt ∧ y raw = a raw ∧
      y cache = ⟨kbody.reverse++past,vbody++tail⟩ ∧
      y marks = marker r.birth (common f-r.birth) mt ∧
      atInt y (pin .acc) (Query.dot f r) ∧ atInt y (pin .product) (denominator f.query) ∧
      Across (readKeys k) a y (2*r.birth+2+Query.budget k U) := by
  intro kbody vbody
  rw [encodeRecord,List.append_assoc,List.append_assoc] at src
  have first := birth_exec row.birth src ms
  let m := update (update a cache ⟨(encodeBirth r.birth).reverse++past,
    encodeRows (List.ofFn r.keys)++(vbody++tail)⟩) marks (marker r.birth (common f-r.birth) mt)
  have active : Query.Work m := ⟨work.num,work.den,work.key,work.temp⟩
  obtain ⟨y,keep,q,src',live,tick⟩ := Query.exec data.toFields row.key active work.acc work.product
    (qt := qt) (cp := (encodeBirth r.birth).reverse++past) (ct := vbody++tail) work.query rfl
  have h : Keeps a m := by
    refine ⟨?_⟩
    intro i d
    unfold m
    rw [Function.update_of_ne d.marks,Function.update_of_ne d.cache]
  have full := h.trans (keeps_query keep)
  have sn : y (pin .sn) = a (pin .sn) := full.other _
    ⟨(by constructor <;> intro e <;> cases e),(by intro e; cases e),(by intro e; cases e)⟩
  have sd : y (pin .sd) = a (pin .sd) := full.other _
    ⟨(by constructor <;> intro e <;> cases e),(by intro e; cases e),(by intro e; cases e)⟩
  refine ⟨y,full,⟨live.toWork,live.acc.parked,live.prod.parked,q.trans work.query,
    work.sn.same sn,work.sd.same sd⟩,?_,?_,?_,live.acc,live.prod,first.thenDo tick⟩
  · exact keep.other raw (by constructor <;> intro e <;> cases e)
  · rw [src']; simp [kbody]
  · exact (keep.other marks (by constructor <;> intro e <;> cases e)).trans (Function.update_self ..)

def scaleRow : Block (Aux A) :=
  (Calc.mul (pin .acc) (.cell (pin .acc)) (.cell (pin .sn))).thenDo (raiseBy (pin .acc) marks)

theorem scaleRow_exec (data : Data f U) (row : Row r (common f) U)
    (work : Working a f U qt) (ms : a marks = marker r.birth (common f-r.birth) mt)
    (acc : atInt a (pin .acc) (Query.dot f r)) :
    ∃ y, Keeps a y ∧ Working y f U qt ∧ y raw = a raw ∧ y cache = a cache ∧
      y marks = marker 0 (common f) mt ∧ y (pin .product) = a (pin .product) ∧
      atInt y (pin .acc) (Query.valueAt f r) ∧
      Across scaleRow a y (charge (width k U)+raiseTime (width k U) (common f)) := by
  have cap := big k U data.pos
  have large : Query.width k U ≤ width k U := by have := room k U data.pos; omega
  have hp := (Query.small_row data.toFields row.key).pwidth.trans large
  have mul := mul_exec work.acc (acc.fits hp) (work.sn.extend cap)
  rw [mul_comm (Query.dot f r)] at mul
  let z := save a (pin .acc) (f.scale.num*Query.dot f r)
  obtain ⟨c,v,up⟩ := raise_exec (i := pin .acc) (j := marks)
    (by intro e; cases e) row.birth mt (saved a (pin .acc) (f.scale.num*Query.dot f r)) ms (data.pos.trans cap) (data.scaled row)
  let y := update (update z (pin .acc) c) marks (marker 0 (common f) mt)
  have active : atInt y (pin .acc) (Query.valueAt f r) := by
    unfold atInt y
    rw [Function.update_of_ne (show (pin .acc : Aux A) ≠ marks by intro e; cases e),
      Function.update_self]
    exact v
  have ready : Working y f U qt :=
    ⟨⟨work.num,work.den,work.key,work.temp⟩,active.parked,work.product,work.query,
      work.sn.same rfl,work.sd.same rfl⟩
  refine ⟨y,⟨?_⟩,ready,rfl,rfl,Function.update_self ..,rfl,active,mul.thenDo up⟩
  intro i d
  unfold y z
  rw [Function.update_of_ne d.marks,Function.update_of_ne d.acc,save_else _ _ d.acc]

def row (k d : Nat) : Block (Aux A) :=
  (((readKeys k).thenDo scaleRow).thenDo (Calc.append (pin .acc) raw)).thenDo
    (Move.skip (.inr cache) d)

def fixedFee (k U S : Nat) :=
  2+Query.budget k U+(charge (width k U)+raiseTime (width k U) S)+(4*width k U+10)+1

theorem row_exec (data : Data f U) (spec : Row r (common f) U)
    (work : Working a f U qt) (ms : a marks = marker 0 (common f) mt)
    (src : a cache = ⟨past,encodeRecord r++tail⟩) :
    ∃ y, Keeps a y ∧ Working y f U qt ∧
      y raw = stream (a raw) (encodeWord (Z (Query.valueAt f r))) ∧
      y cache = ⟨(encodeRecord r).reverse++past,tail⟩ ∧ y marks = marker 0 (common f) mt ∧
      atInt y (pin .product) (denominator f.query) ∧
      Across (row k d) a y (2*(encodeRecord r).length + fixedFee k U (common f)) := by
  obtain ⟨m,read,work',raw',cache',ms',acc,prod,first⟩ := readKeys_exec data spec work ms src
  obtain ⟨z,scaled,ready,out,kv,marks',old,value,tick⟩ := scaleRow_exec data spec work' ms' acc
  let w := Z (Query.valueAt f r)
  have append := append_exec (a := z) (i := pin .acc) (j := raw) (by intro e; cases e) (w := w) value
  let v := update z raw (stream (z raw) (encodeWord w))
  let seen := encodeBirth r.birth ++ encodeRows (List.ofFn r.keys)
  let vs := encodeRows (List.ofFn r.values)
  have skip := skipWords (a := v) (i := cache) (List.ofFn r.values) d List.length_ofFn
    (seen.reverse++past) tail (kv.trans cache')
  let y := update v cache ⟨vs.reverse++(seen.reverse++past),tail⟩
  have done' : Working y f U qt :=
    ⟨⟨ready.num,ready.den,ready.key,ready.temp⟩,ready.acc,ready.product,
      ready.query,ready.sn.same rfl,ready.sd.same rfl⟩
  have keep : Keeps z y := by
    refine ⟨?_⟩
    intro i h
    unfold y v
    rw [Function.update_of_ne h.cache,Function.update_of_ne h.raw]
  refine ⟨y,(read.trans scaled).trans keep,done',?_,?_,marks',prod.same (y := y) old,
    (((first.thenDo tick).thenDo append).thenDo skip).weaken ?_⟩
  · change v raw = _
    rw [show v raw = _ from Function.update_self ..,out,raw']
  · rw [encodeRecord,List.reverse_append,List.append_assoc]
    exact Function.update_self ..
  · have hw : w.2.length ≤ width k U := (power_size ..).trans (data.scaled spec)
    simp only [fixedFee,encodeRecord,List.length_append,encodeBirth,
      List.length_replicate,List.length_singleton]
    omega

#print axioms Data.rawWidth
#print axioms Data.denWidth
#print axioms readKeys_exec
#print axioms scaleRow_exec
#print axioms row_exec
end Scores
end Front
end CoconutDecember.PEJ3Installed

namespace CoconutDecember.PEJ3Installed

open Turing PETagFrames PEJ3PhysicalHorner PEJ3FixedTape
open PEJ3FixedStack.Multiply (Slot Control program)
open PEJ3ScoreTape (Cell Cursor encodeWord encodeRows)
open PEJ3ScoreBitInput (SignedWord)
open PEJ3WeightBitCost (hornerProduct hornerStep normalizedStep)
open PEJ3FixedStack.Physical (Represents)
open RewindTM (Runs)

set_option autoImplicit false
set_option maxHeartbeats 1400000

variable {A L : Type} [Fintype A] [DecidableEq A] [Fintype L]
open scoped Multiply Update Horner Scan Head
open Block (Exec)
open Weight (Ready Parked)
open PEJ3ScoreBitInput (encodeSigned decodeSigned encodeSigned_value)
open PEJ3WeightBitCost (normalizedStep_value)
open PEJ3BitSubtract (value)
open PEJ3ScoreTape (encodeWord_length encodeRows_cons)
open PEJ3FramedHeadBitTime PEJ3FramedHeadBitTime.TapeHead
open PEJ3WeightHornerMeter (generateBelow table table_last)
open PEJ3PhysicalCoeffSeek (coefficientWords tableCursor)
open PEJ3WeightEncode (encode)
open Calc

open scoped Build Shift
open Scan (rowsFront rowsEnd)
open Build (cells cells_cons)
open PEJ3IntegerShift (scanMax maxScore)

open Head (reg)
open Head.Projection (marker common ones)
open PEJ3CacheValueProjection (CacheRow encodeRecord cacheCells)
open PEJ3BirthValueTape (encodeBirth)
open PEJ3CacheRoundCodes (RationalWord encodeRational)
open PEJ3KeyDotToFirstPass (cache_keyNumerator_of_rep)
open Function (update)

namespace Front

open scoped Front
variable {a m y : Bank A} {n k d b B U : Nat} {f : FramedInput n k d}
variable {past tail : List Cell}
namespace Scores
open PEJ3QueryGrid (denominator)
variable {r : CacheRow k d} {qt mt : List Cell}

def loop (k d : Nat) : Block (Aux A) :=
  Block.loop (.inr cache,true) Head.Projection.more (row k d)

def emitted (f : FramedInput n k d) (rs : List (CacheRow k d)) :=
  cells (rs.map (Query.valueAt f))

/-- The final product comes from the last real record. At the entry
to an empty suffix it must already have been established. -/
theorem loop_exec (data : Data f U) (rs : List (CacheRow k d))
    (spec : ∀ r ∈ rs, Row r (common f) U)
    (work : Working a f U qt) (ms : a marks = marker 0 (common f) mt)
    (src : a cache = rowsFront (cacheCells rs) past tail)
    (live : rs ≠ [] ∨ atInt a (pin .product) (denominator f.query)) :
    ∃ y, Keeps a y ∧ Working y f U qt ∧ y raw = stream (a raw) (emitted f rs) ∧
      y cache = rowsEnd (cacheCells rs) past tail ∧ y marks = marker 0 (common f) mt ∧
      atInt y (pin .product) (denominator f.query) ∧
      Across (loop k d) a y (2*(cacheCells rs).length+rs.length*(1+fixedFee k U (common f))+1) := by
  induction rs generalizing a past with
  | nil =>
    have stop : Head.Projection.more (seen a cache true) = false := by rw [seen,src]; rfl
    refine ⟨a,Keeps.refl _,work,?_,src,ms,live.resolve_left (not_not.mpr rfl),
      (Across.exit _ stop).weaken ?_⟩
    · simp [emitted,cells,encodeRows]
    · simp [cacheCells]
  | cons r rs ih =>
    have go : Head.Projection.more (seen a cache true) = true := by
      rw [seen,src]
      change Head.Projection.more (cacheCells (r::rs) ++ .endRows::tail).head? = true
      cases e : r.birth <;> simp [cacheCells,encodeRecord,encodeBirth,e,
        List.replicate_succ,Head.Projection.more]
    have shape : cacheCells (r::rs) = encodeRecord r ++ cacheCells rs := rfl
    rw [rowsFront,shape,List.append_assoc] at src
    obtain ⟨m,hm,w,x,v,g,q,first⟩ := row_exec data (spec r List.mem_cons_self) work ms src
    obtain ⟨y,hy,w',x',v',g',q',next⟩ := ih (fun z hz => spec z (List.mem_cons_of_mem _ hz))
      w g (past := (encodeRecord r).reverse++past) v (Or.inr q)
    refine ⟨y,hm.trans hy,w',?_,?_,g',q',(first.iterate next go).weaken ?_⟩
    · rw [x',x,stream_assoc,emitted,emitted,List.map_cons,cells_cons]
    · rw [v',rowsEnd,rowsEnd,shape,List.reverse_append,List.append_assoc]
    · rw [shape,List.length_append,List.length_cons,Nat.succ_mul rs.length]
      omega

def generate (k d : Nat) : Block (Aux A) :=
  ((Move.home (.inr cache)).thenDo (loop k d)).thenDo (endFrame raw)

def generateTime (f : FramedInput n k d) (U : Nat) :=
  2*f.cells.length+1+
    (2*f.cells.length+(n+1)*(1+fixedFee k U (common f))+1)+
    (2*((n+1)*(width k U+2))+4)

theorem generate_exec (data : Data f U) (work : Working a f U qt)
    (ms : a marks = marker 0 (common f) mt) (src : a cache = f.cacheEnd)
    (free : a raw = ⟨[],tail⟩) :
    let body := cells (Shift.raw f)
    ∃ y, Keeps a y ∧ Working y f U qt ∧ y raw = rowsFront body [] (tailAfter body tail) ∧
      y cache = f.cacheEnd ∧ y marks = marker 0 (common f) mt ∧
      atInt y (pin .product) (denominator f.query) ∧
      Across (generate k d) a y (generateTime f U) := by
  intro body
  have first := rewind (i := cache) (a := a) f.cells (.endRows::f.cacheTail) src
  let x := update a cache f.cacheFront
  have ok : Working x f U qt :=
    ⟨⟨work.num,work.den,work.key,work.temp⟩,work.acc,work.product,work.query,
      work.sn.same rfl,work.sd.same rfl⟩
  have nonempty : List.ofFn f.rows ≠ [] := by simp
  obtain ⟨t,keep,active,out,read,digits,prod,walk⟩ := loop_exec data (List.ofFn f.rows)
    (fun r h => data.each h) ok ms (past := []) (tail := f.cacheTail)
    (Function.update_self ..) (Or.inl nonempty)
  rw [emitted,Query.scores_eq,show x raw = _ from free] at out
  rw [rowsEnd,List.append_nil] at read
  rw [List.length_ofFn] at walk
  have close := endFrame_exec _ _ out
  let y := update t raw (rowsFront body [] (tailAfter body tail))
  have h : Keeps a x := ⟨fun _ d => Function.update_of_ne d.cache _ _⟩
  have last : Keeps t y := ⟨fun _ d => Function.update_of_ne d.raw _ _⟩
  have ok' : Working y f U qt :=
    ⟨⟨active.num,active.den,active.key,active.temp⟩,active.acc,active.product,active.query,
      active.sn.same rfl,active.sd.same rfl⟩
  refine ⟨y,(h.trans keep).trans last,ok',Function.update_self ..,read,digits,prod,
    ((first.thenDo walk).thenDo close).weaken ?_⟩
  have len := Shift.tape_length (xs := Shift.raw f) (U := width k U) (by
    intro w hw
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hw
    exact data.rawWidth i)
  rw [show (Shift.raw f).length = n+1 by simp [Shift.raw]] at len
  unfold generateTime FramedInput.cells
  omega

#print axioms loop_exec
#print axioms generate_exec
end Scores
end Front
end CoconutDecember.PEJ3Installed

namespace CoconutDecember.PEJ3Installed

open Turing PETagFrames PEJ3PhysicalHorner PEJ3FixedTape
open PEJ3FixedStack.Multiply (Slot Control program)
open PEJ3ScoreTape (Cell Cursor encodeWord encodeRows)
open PEJ3ScoreBitInput (SignedWord)
open PEJ3WeightBitCost (hornerProduct hornerStep normalizedStep)
open PEJ3FixedStack.Physical (Represents)
open RewindTM (Runs)

set_option autoImplicit false
set_option maxHeartbeats 1400000

variable {A L : Type} [Fintype A] [DecidableEq A] [Fintype L]
open scoped Multiply Update Horner Scan Head
open Block (Exec)
open Weight (Ready Parked)
open PEJ3ScoreBitInput (encodeSigned decodeSigned encodeSigned_value)
open PEJ3WeightBitCost (normalizedStep_value)
open PEJ3BitSubtract (value)
open PEJ3ScoreTape (encodeWord_length encodeRows_cons)
open PEJ3FramedHeadBitTime PEJ3FramedHeadBitTime.TapeHead
open PEJ3WeightHornerMeter (generateBelow table table_last)
open PEJ3PhysicalCoeffSeek (coefficientWords tableCursor)
open PEJ3WeightEncode (encode)
open Calc

open scoped Build Shift
open Scan (rowsFront rowsEnd)
open Build (cells cells_cons)
open PEJ3IntegerShift (scanMax maxScore)

open Head (reg)
open Head.Projection (marker common ones)
open PEJ3CacheValueProjection (CacheRow encodeRecord cacheCells)
open PEJ3BirthValueTape (encodeBirth)
open PEJ3CacheRoundCodes (RationalWord encodeRational)
open PEJ3KeyDotToFirstPass (cache_keyNumerator_of_rep)
open Function (update)

namespace Front

open scoped Front
variable {a m y : Bank A} {n k d b B U : Nat} {f : FramedInput n k d}
variable {past tail : List Cell}
namespace Scores
open PEJ3QueryGrid (denominator)
variable {r : CacheRow k d} {qt mt : List Cell}

/-- Multiply the retained Q by the scale denominator, then consume
all S bits to form D. No canonical denominator is assumed on entry. -/
def denominatorBlock : Block (Aux A) :=
  (Calc.mul den (.cell (pin .product)) (.cell (pin .sd))).thenDo (raiseBy den marks)

theorem denominator_exec (data : Data f U) (ms : a marks = marker 0 (common f) mt)
    (sd : Fits a (.cell (pin .sd)) f.scale.den U)
    (prod : atInt a (pin .product) (denominator f.query)) (free : Parked (a den)) :
    ∃ c, Stored c (false,encode f.scoreGrid.denominator) ∧
      Across denominatorBlock a (update a den c) (charge (width k U)+raiseTime (width k U) (common f)) := by
  have cap := big k U data.pos
  have large : Query.width k U ≤ width k U := by have := room k U data.pos; omega
  have mul := mul_exec free (prod.fits (data.product.trans large)) (sd.extend cap)
  rw [← Nat.cast_mul,Nat.mul_comm (denominator _)] at mul
  obtain ⟨c,ready,up⟩ := raise_exec (i := den) (j := marks) (by intro e; cases e)
    (Nat.zero_le (common f)) mt (saved a den (↑(f.scale.den*denominator f.query) : Int))
    ms (data.pos.trans cap) (by simpa using data.denRoom)
  have eq : (↑(f.scale.den*denominator f.query) : Int)*2^(common f-0) =
      f.scoreGrid.denominator := by
    rw [← Query.den_eq]
    simp
  rw [eq,z_nat] at ready
  have last : update (update (save a den (↑(f.scale.den*denominator f.query) : Int))
      den c) marks (marker 0 (common f) mt) = update a den c := by
    rw [← ms,save,write,Function.update_idem,
      Function.update_comm (show (den : Aux A) ≠ marks by intro e; cases e),Function.update_eq_self]
  rw [last] at up
  exact ⟨c,ready,mul.thenDo up⟩

#print axioms denominator_exec

end Scores
end Front
end CoconutDecember.PEJ3Installed

namespace CoconutDecember.PEJ3Installed

open Turing PETagFrames PEJ3PhysicalHorner PEJ3FixedTape
open PEJ3FixedStack.Multiply (Slot Control program)
open PEJ3ScoreTape (Cell Cursor encodeWord encodeRows)
open PEJ3ScoreBitInput (SignedWord)
open PEJ3WeightBitCost (hornerProduct hornerStep normalizedStep)
open PEJ3FixedStack.Physical (Represents)
open RewindTM (Runs)

set_option autoImplicit false
set_option maxHeartbeats 1400000

variable {A L : Type} [Fintype A] [DecidableEq A] [Fintype L]
open scoped Multiply Update Horner Scan Head
open Block (Exec)
open Weight (Ready Parked)
open PEJ3ScoreBitInput (encodeSigned decodeSigned encodeSigned_value)
open PEJ3WeightBitCost (normalizedStep_value)
open PEJ3BitSubtract (value)
open PEJ3ScoreTape (encodeWord_length encodeRows_cons)
open PEJ3FramedHeadBitTime PEJ3FramedHeadBitTime.TapeHead
open PEJ3WeightHornerMeter (generateBelow table table_last)
open PEJ3PhysicalCoeffSeek (coefficientWords tableCursor)
open PEJ3WeightEncode (encode)
open Calc

open scoped Build Shift
open Scan (rowsFront rowsEnd)
open Build (cells cells_cons)
open PEJ3IntegerShift (scanMax maxScore)

open Head (reg)
open Head.Projection (marker common ones)
open PEJ3CacheValueProjection (CacheRow encodeRecord cacheCells)
open PEJ3BirthValueTape (encodeBirth)
open PEJ3CacheRoundCodes (RationalWord encodeRational)
open PEJ3KeyDotToFirstPass (cache_keyNumerator_of_rep)
open Function (update)

namespace Front

open scoped Front
variable {a m y : Bank A} {n k d b B U : Nat} {f : FramedInput n k d}
variable {past tail : List Cell}
namespace Scores
open PEJ3QueryGrid (denominator)
variable {r : CacheRow k d} {qt mt : List Cell}

open Head.Prepared.Cost (Widths span record factor)
variable {F J g : Nat} {u : Scan.Window f b}

def rate (k F : Nat) := multiplier k*F
def rateRow (k F : Nat) :=
  2+Query.factor k F+(charge (rate k F)+raiseTime (rate k F) F)+(4*rate k F+10)+1

theorem rescale (k F B : Nat) : width k (F*B) = rate k F*B := (Nat.mul_assoc _ _ _).symm

theorem raise_bound (R F : Nat) {S : Nat} (b1 : 1 ≤ B) (h : S ≤ F*B) :
    raiseTime (R*B) S ≤ raiseTime R F*B^3 := by
  have sq : 1 ≤ B^2 := one_le_pow₀ b1
  have big : 1 ≤ B^3 := one_le_pow₀ b1
  have le : B ≤ B^3 := Nat.le_self_pow (by decide) _
  have grow : S*(charge (R*B)+2) ≤ (F*(charge R+2))*B^3 := by
    have c : charge (R*B)+2 ≤ (charge R+2)*B^2 := by
      rw [add_mul]
      exact Nat.add_le_add (charge_bound R B b1) (Nat.le_mul_of_pos_right _ sq)
    exact (Nat.mul_le_mul h c).trans_eq (by ring)
  have last : 2*S+1 ≤ (2*F+1)*B^3 := by
    rw [add_mul,one_mul,mul_assoc]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (h.trans (Nat.mul_le_mul_left _ le))) big
  rw [raiseTime,raiseTime,add_mul _ (2*F+1),add_mul _ 1,one_mul]
  exact Nat.add_le_add (Nat.add_le_add grow big) last

theorem final_bound (k F : Nat) {S : Nat} (b1 : 1 ≤ B) (h : S ≤ F*B) :
    charge (width k (F*B))+raiseTime (width k (F*B)) S ≤
    (charge (rate k F)+raiseTime (rate k F) F)*B^3 := by
  rw [rescale,add_mul]
  exact Nat.add_le_add ((charge_bound _ _ b1).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right b1 (by decide : 2 ≤ 3)))) (raise_bound _ _ b1 h)

theorem row_bound (k F : Nat) {S : Nat} (b1 : 1 ≤ B) (h : S ≤ F*B) :
    fixedFee k (F*B) S ≤ rateRow k F*B^3 := by
  have big : 1 ≤ B^3 := one_le_pow₀ b1
  have power : B ≤ B^3 := Nat.le_self_pow (by decide) _
  have qr := (Query.bound k F B b1).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right b1 (by decide : 2 ≤ 3)))
  have scale : 4*width k (F*B)+10 ≤ (4*rate k F+10)*B^3 := by
    rw [rescale,add_mul,← mul_assoc]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ power) (Nat.le_mul_of_pos_right _ big)
  rw [fixedFee,rateRow,add_mul _ 1,add_mul _ (4*rate k F+10),add_mul _ (charge _+_),add_mul 2,one_mul]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add (Nat.le_mul_of_pos_right _ big) qr) (final_bound k F b1 h)) scale) big

def generateFactor (u : Scan.Window f b) (F : Nat) :=
  4*record k d (factor u F)+(1+rateRow k F)+2*(rate k F+2)+6

theorem generate_bound (h : Widths u g J F) :
    generateTime f (F*u.B) ≤ generateFactor u F*(J*u.B^3) := by
  have s : 1 ≤ u.B^3 := one_le_pow₀ u.positive
  have big : 1 ≤ J*u.B^3 := Nat.mul_pos h.hJ s
  have wide : span J u.B ≤ J*u.B^3 :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right u.positive (by decide : 2 ≤ 3))
  have cache := h.cache.trans (Nat.mul_le_mul_left _ wide)
  have scale : width k (F*u.B)+2 ≤ (rate k F+2)*u.B^3 := by
    rw [rescale,add_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide) _))
      (Nat.le_mul_of_pos_right _ s)
  have words : (n+1)*(width k (F*u.B)+2) ≤ (rate k F+2)*(J*u.B^3) :=
    (Nat.mul_le_mul h.count scale).trans_eq (by ring)
  have step : 1+fixedFee k (F*u.B) (common f) ≤ (1+rateRow k F)*u.B^3 := by
    rw [add_mul,one_mul]; exact Nat.add_le_add s (row_bound _ _ u.positive h.common_le)
  have rows : (n+1)*(1+fixedFee k (F*u.B) (common f)) ≤ (1+rateRow k F)*(J*u.B^3) :=
    (Nat.mul_le_mul h.count step).trans_eq (by ring)
  unfold generateTime generateFactor
  rw [add_mul _ 6,add_mul _ (2*(rate k F+2)),add_mul (4*record _ _ _) (1+_),
    mul_assoc 4 (record _ _ _) _,mul_assoc 2 (rate k F+2) _]
  omega

#print axioms generate_bound
end Scores
end Front
end CoconutDecember.PEJ3Installed

namespace CoconutDecember.PEJ3Installed

open Turing PETagFrames PEJ3PhysicalHorner PEJ3FixedTape
open PEJ3FixedStack.Multiply (Slot Control program)
open PEJ3ScoreTape (Cell Cursor encodeWord encodeRows)
open PEJ3ScoreBitInput (SignedWord)
open PEJ3WeightBitCost (hornerProduct hornerStep normalizedStep)
open PEJ3FixedStack.Physical (Represents)
open RewindTM (Runs)

set_option autoImplicit false
set_option maxHeartbeats 1400000

variable {A L : Type} [Fintype A] [DecidableEq A] [Fintype L]
open scoped Multiply Update Horner Scan Head
open Block (Exec)
open Weight (Ready Parked)
open PEJ3ScoreBitInput (encodeSigned decodeSigned encodeSigned_value)
open PEJ3WeightBitCost (normalizedStep_value)
open PEJ3BitSubtract (value)
open PEJ3ScoreTape (encodeWord_length encodeRows_cons)
open PEJ3FramedHeadBitTime PEJ3FramedHeadBitTime.TapeHead
open PEJ3WeightHornerMeter (generateBelow table table_last)
open PEJ3PhysicalCoeffSeek (coefficientWords tableCursor)
open PEJ3WeightEncode (encode)
open Calc

open scoped Build Shift
open Scan (rowsFront rowsEnd)
open Build (cells cells_cons)
open PEJ3IntegerShift (scanMax maxScore)

open Head (reg)
open Head.Projection (marker common ones)
open PEJ3CacheValueProjection (CacheRow encodeRecord cacheCells)
open PEJ3BirthValueTape (encodeBirth)
open PEJ3CacheRoundCodes (RationalWord encodeRational)
open PEJ3KeyDotToFirstPass (cache_keyNumerator_of_rep)
open Function (update)

namespace Front

open scoped Front
variable {a m y : Bank A} {n k d b B U : Nat} {f : FramedInput n k d}
variable {past tail : List Cell}
namespace Scores
open PEJ3QueryGrid (denominator)
variable {r : CacheRow k d} {qt mt : List Cell}

/-- Start with the four actual source fields and stale arithmetic
work cells. The query has one closing endRows. A scale is a single
rational, so only its two word stops are consumed. -/
structure Start (a : Bank A) (f : FramedInput n k d) (qt st mt tail : List Cell) : Prop
    extends Query.Work a where
  acc : Parked (a (pin .acc))
  product : Parked (a (pin .product))
  sn : Parked (a (pin .sn))
  sd : Parked (a (pin .sd))
  denSlot : Parked (a Front.den)
  query : a (pin .query) = rowsFront (Query.query f) [] qt
  scale : a (pin .scale) = ⟨[],encodeRational (Query.scale f)++st⟩
  cache : a Front.cache = f.cacheEnd
  marks : a Front.marks = marker 0 (common f) mt
  raw : a Front.raw = ⟨[],tail⟩

/-- Internal ports actually touched in the score pass. The query,
cache, scale and common marker get stronger return equalities. -/
def touched : Aux A → Bool
  | .inr (.inl .cache) | .inr (.inl .common) | .inr (.inr (.inl .den))
  | .inr (.inr (.inr (.inl .raw))) => true
  | .inr (.inr (.inr (.inr (.inl p)))) =>
    match p with
    | .query | .num | .den | .key | .temp | .acc | .product | .sn | .sd => true
    | _ => false
  | _ => false

structure Done (a y : Bank A) (f : FramedInput n k d) (tail : List Cell) : Prop where
  raw : y Front.raw = rowsFront (cells (Shift.raw f)) [] (tailAfter (cells (Shift.raw f)) tail)
  den : Stored (y Front.den) (false,encode f.scoreGrid.denominator)
  cache : y Front.cache = f.cacheEnd
  query : y (pin .query) = a (pin .query)
  scale : y (pin .scale) = a (pin .scale)
  marks : y Front.marks = a Front.marks
  other : ∀ i, touched i = false → y i = a i

def fetch : Block (Aux A) :=
  getPair (pin .scale) (pin .sn) (pin .sd) (by intro e; cases e) (by intro e; cases e)

def program (k d : Nat) : Block (Aux A) :=
  (fetch.thenDo (generate k d)).thenDo denominatorBlock

def budget (f : FramedInput n k d) (U : Nat) :=
  getTime U+generateTime f U+(charge (width k U)+raiseTime (width k U) (common f))

variable {st : List Cell}

theorem exec (data : Data f U) (s : Start a f qt st mt tail) :
    ∃ y, Done a y f tail ∧ Across (program k d) a y (budget f U) := by
  let x := write (write a (pin .sn) f.scaleNum) (pin .sd) (false,f.scaleDen)
  have pair := getPair_exec (a := a) (i := pin .scale) (j := pin .sn) (k := pin .sd)
    (by intro e; cases e) (by intro e; cases e) (by intro e; cases e) (Query.scale f)
    st s.scale s.sn s.sd data.sn data.sd
  have valid : Working x f U qt := by
    refine ⟨⟨s.num,s.den,s.key,s.temp⟩,s.acc,s.product,s.query,?_,?_⟩
    · exact stored_fits _ pair.1 data.sn f.scaleNum_value
    · exact stored_fits (false,f.scaleDen) pair.2.1 data.sd
        (by change (value f.scaleDen : Int) = _; rw [f.scaleDen_value])
  obtain ⟨m,keep,w,frame,readback,marker',prod,body⟩ :=
    generate_exec data valid (mt := mt) (tail := tail) s.marks s.cache s.raw
  have free : Parked (m den) := by
    rw [keep.other den (by
      refine ⟨?_,?_,?_⟩
      · constructor <;> intro e <;> cases e
      · intro e; cases e
      · intro e; cases e)]
    exact s.denSlot
  obtain ⟨c,dval,last⟩ := denominator_exec data marker' w.sd prod free
  let y := update m den c
  have preserved : ∀ i, touched i = false → y i = a i := by
    intro i h
    have away : Spare i := by
      refine ⟨⟨?_,?_,?_,?_,?_,?_,?_,?_⟩,?_,?_⟩ <;> intro e <;> subst i <;> cases h
    have ns : i ≠ pin .sn := by intro e; subst i; cases h
    have ds : i ≠ pin .sd := by intro e; subst i; cases h
    have dn : i ≠ den := by intro e; subst i; cases h
    unfold y
    rw [Function.update_of_ne dn,keep.other i away]
    unfold x
    rw [Calc.other _ _ ds,Calc.other _ _ ns]
  refine ⟨y,⟨frame,?_,readback,w.query.trans s.query.symm,preserved _ rfl,
    marker'.trans s.marks.symm,preserved⟩,(pair.2.2.thenDo body).thenDo last⟩
  rw [show y den = c from Function.update_self ..]
  exact dval

open Head.Prepared.Cost (Widths)
variable {F J g : Nat} {u : Scan.Window f b}

def totalFactor (u : Scan.Window f b) (F : Nat) :=
  getTime F+generateFactor u F+(charge (rate k F)+raiseTime (rate k F) F)

theorem bound (h : Widths u g J F) : budget f (F*u.B) ≤ totalFactor u F*(J*u.B^3) := by
  have hJ : u.B^3 ≤ J*u.B^3 := Nat.le_mul_of_pos_left _ h.hJ
  have le : u.B ≤ J*u.B^3 := (Nat.le_self_pow (by decide) _).trans hJ
  have load : getTime (F*u.B) ≤ getTime F*(J*u.B^3) := by
    have h₁ := u.positive
    have h₂ := Nat.mul_le_mul_left F le
    have eq (x : Nat) : getTime x = 8*x+25 := by unfold getTime; omega
    rw [eq,eq,add_mul,mul_assoc]
    omega
  have end' := (final_bound k F u.positive h.common_le).trans (Nat.mul_le_mul_left _ hJ)
  rw [budget,totalFactor,add_mul _ (charge _+_),add_mul (getTime _) _]
  exact Nat.add_le_add (Nat.add_le_add load (generate_bound h)) end'

#print axioms exec
#print axioms bound

end Scores
end Front
end CoconutDecember.PEJ3Installed

namespace CoconutDecember.PEJ3Installed

open Turing PETagFrames PEJ3PhysicalHorner PEJ3FixedTape
open PEJ3FixedStack.Multiply (Slot Control program)
open PEJ3ScoreTape (Cell Cursor encodeWord encodeRows)
open PEJ3ScoreBitInput (SignedWord)
open PEJ3WeightBitCost (hornerProduct hornerStep normalizedStep)
open PEJ3FixedStack.Physical (Represents)
open RewindTM (Runs)

set_option autoImplicit false
set_option maxHeartbeats 1400000

variable {A L : Type} [Fintype A] [DecidableEq A] [Fintype L]
open scoped Multiply Update Horner Scan Head
open Block (Exec)
open Weight (Ready Parked)
open PEJ3ScoreBitInput (encodeSigned decodeSigned encodeSigned_value)
open PEJ3WeightBitCost (normalizedStep_value)
open PEJ3BitSubtract (value)
open PEJ3ScoreTape (encodeWord_length encodeRows_cons)
open PEJ3FramedHeadBitTime PEJ3FramedHeadBitTime.TapeHead
open PEJ3WeightHornerMeter (generateBelow table table_last)
open PEJ3PhysicalCoeffSeek (coefficientWords tableCursor)
open PEJ3WeightEncode (encode)
open Calc

open scoped Build Shift
open Scan (rowsFront rowsEnd)
open Build (cells cells_cons)
open PEJ3IntegerShift (scanMax maxScore)

open Head (reg)
open Head.Projection (marker common ones)
open PEJ3CacheValueProjection (CacheRow encodeRecord cacheCells)
open PEJ3BirthValueTape (encodeBirth)
open PEJ3CacheRoundCodes (RationalWord encodeRational)
open PEJ3KeyDotToFirstPass (cache_keyNumerator_of_rep)
open Function (update)

namespace Front

open scoped Front
variable {a m y : Bank A} {n k d b B U : Nat} {f : FramedInput n k d}
variable {past tail : List Cell}
variable {qt st : List Cell}

/-- Entry for the two cache traversals. No word encoding the number
of sources, a common grid, an integer score, or a denominator occurs
on the right of any of the three live input equalities. -/
structure Input (a : Bank A) (f : FramedInput n k d) (qt st tail : List Cell) : Prop
    extends Query.Work a where
  acc : Parked (a (pin .acc))
  product : Parked (a (pin .product))
  sn : Parked (a (pin .sn))
  sd : Parked (a (pin .sd))
  denominator : Parked (a Front.den)
  count : Parked (a (pin .count))
  query : a (pin .query) = rowsFront (Query.query f) [] qt
  scale : a (pin .scale) = ⟨[],encodeRational (Query.scale f)++st⟩
  cache : a Front.cache = f.cacheEnd
  marks : a Front.marks = ⟨[],[]⟩
  raw : a Front.raw = ⟨[],tail⟩

structure Found (a y : Bank A) (f : FramedInput n k d) (tail : List Cell) : Prop where
  query : y (pin .query) = a (pin .query)
  scale : y (pin .scale) = a (pin .scale)
  cache : y Front.cache = f.cacheEnd
  raw : y Front.raw = rowsFront (cells (Shift.raw f)) [] (tailAfter (cells (Shift.raw f)) tail)
  denominator : Stored (y den) (false,encode f.scoreGrid.denominator)
  marks : y Front.marks = marker 0 (common f) []
  count : atInt y (pin .count) (n+1 : Nat)
  other : ∀ i, Scores.touched i = false → i ≠ pin .count → y i = a i

def history (k d : Nat) : Block (Aux A) := (Survey.program k d).thenDo (Scores.program k d)

def historyTime (f : FramedInput n k d) (B U : Nat) := Survey.budget f B + Scores.budget f U

omit [Fintype A] [DecidableEq A] in
theorem Survey.Keeps.front (h : Survey.Keeps a y) (i : Pin) (ne : i ≠ .count) :
    y (pin i) = a (pin i) :=
  h.other _ (by intro e; cases e) (by intro e; cases e)
    (by simp [pin,Shift.ext,Build.ext,ne])

omit [Fintype A] [DecidableEq A] in
theorem Survey.Keeps.pass (h : Survey.Keeps a y) (i : Aux A)
    (same : Scores.touched i = false) (ct : i ≠ pin .count) : y i = a i :=
  h.other i (by intro e; subst i; cases same) (by intro e; subst i; cases same) ct

theorem history_exec (h : n+1 ≤ 2^B) (data : Scores.Data f U) (s : Input a f qt st tail) :
    ∃ y, Found a y f tail ∧ Across (history k d) a y (historyTime f B U) := by
  obtain ⟨m,keep,c,ms,count,survey⟩ := Survey.exec f h s.cache s.marks s.count
  have start : Scores.Start m f qt st [] tail := by
    refine ⟨⟨?_,?_,?_,?_⟩,?_,?_,?_,?_,?_,?_,?_,c,ms,?_⟩
    · rw [keep.front _ (by decide)]; exact s.num
    · rw [keep.front _ (by decide)]; exact s.den
    · rw [keep.front _ (by decide)]; exact s.key
    · rw [keep.front _ (by decide)]; exact s.temp
    · rw [keep.front _ (by decide)]; exact s.acc
    · rw [keep.front _ (by decide)]; exact s.product
    · rw [keep.front _ (by decide)]; exact s.sn
    · rw [keep.front _ (by decide)]; exact s.sd
    · rw [keep.other den (by intro e; cases e) (by intro e; cases e) (by intro e; cases e)]
      exact s.denominator
    · exact (keep.front _ (by decide)).trans s.query
    · exact (keep.front _ (by decide)).trans s.scale
    · rw [keep.other raw (by intro e; cases e) (by intro e; cases e) (by intro e; cases e)]
      exact s.raw
  obtain ⟨y,got,score⟩ := Scores.exec data start
  refine ⟨y,⟨got.query.trans (keep.front _ (by decide)),got.scale.trans (keep.front _ (by decide)),
    got.cache,got.raw,got.den,got.marks.trans ms,count.same (got.other _ rfl),?_⟩,
    survey.thenDo score⟩
  exact fun i eq ne => (got.other i eq).trans (keep.pass i eq ne)

open Head.Prepared.Cost (Widths)
variable {F J g : Nat} {u : Scan.Window f b}

def historyFactor (u : Scan.Window f b) (F : Nat) := Survey.cost u F + Scores.totalFactor u F

theorem history_bound (h : Widths u g J F) :
    historyTime f u.B (F*u.B) ≤ historyFactor u F*(J*u.B^3) := by
  rw [historyFactor,add_mul]
  exact Nat.add_le_add ((Survey.bound h).trans (Nat.mul_le_mul_left _
    (Nat.mul_le_mul_left J (Nat.pow_le_pow_right u.positive (by decide : 2 ≤ 3))))) (Scores.bound h)

#print axioms history_exec
#print axioms history_bound
end Front
end CoconutDecember.PEJ3Installed

namespace CoconutDecember.PEJ3Installed

open Turing PETagFrames PEJ3PhysicalHorner PEJ3FixedTape
open PEJ3FixedStack.Multiply (Slot Control program)
open PEJ3ScoreTape (Cell Cursor encodeWord encodeRows)
open PEJ3ScoreBitInput (SignedWord)
open PEJ3WeightBitCost (hornerProduct hornerStep normalizedStep)
open PEJ3FixedStack.Physical (Represents)
open RewindTM (Runs)

set_option autoImplicit false
set_option maxHeartbeats 1400000

variable {A L : Type} [Fintype A] [DecidableEq A] [Fintype L]
open scoped Multiply Update Horner Scan Head
open Block (Exec)
open Weight (Ready Parked)
open PEJ3ScoreBitInput (encodeSigned decodeSigned encodeSigned_value)
open PEJ3WeightBitCost (normalizedStep_value)
open PEJ3BitSubtract (value)
open PEJ3ScoreTape (encodeWord_length encodeRows_cons)
open PEJ3FramedHeadBitTime PEJ3FramedHeadBitTime.TapeHead
open PEJ3WeightHornerMeter (generateBelow table table_last)
open PEJ3PhysicalCoeffSeek (coefficientWords tableCursor)
open PEJ3WeightEncode (encode)
open Calc

open scoped Build Shift
open Scan (rowsFront rowsEnd)
open Build (cells cells_cons)
open PEJ3IntegerShift (scanMax maxScore)

open Head (reg)
open Head.Projection (marker common ones)
open PEJ3CacheValueProjection (CacheRow encodeRecord cacheCells)
open PEJ3BirthValueTape (encodeBirth)
open PEJ3CacheRoundCodes (RationalWord encodeRational)
open PEJ3KeyDotToFirstPass (cache_keyNumerator_of_rep)
open Function (update)

namespace Front

open scoped Front
variable {a m y : Bank A} {n k d b B U : Nat} {f : FramedInput n k d}
variable {past tail : List Cell}
variable {qt st : List Cell}

namespace Check
open Head.Check (get past old parkedWord)
open Build.Check (empty)
open PEJ3ScoreTape (readWord)

def historyStart {k d : Nat} (q : List RationalWord) (s : RationalWord)
    (rs : List (CacheRow k d)) : Bank Unit :=
  let kv : Cursor := ⟨(cacheCells rs).reverse,.endRows::old⟩
  let pair : Cursor := ⟨[],encodeRational s++Head.Check.past⟩
  let src := rowsFront (q.flatMap encodeRational) [] old
  update (update (update (update (update spare cache kv)
    (pin .query) src) (pin .scale) pair) marks ⟨[],[]⟩) raw ⟨[],old⟩

def readMany : Nat → Cursor → Option (List Int)
  | 0, c => if c.right.head? = some .endRows then some [] else none
  | n+1, c => do
    let (w,t,_) ← readWord c
    return decodeSigned w :: (← readMany n t)

def score {k d : Nat} (q : List RationalWord) (s : RationalWord) (rs : List (CacheRow k d)) :
    Option (Nat × List Int × Int × Bool) := do
  let a := historyStart q s rs
  let t := (history (A := Unit) k d).standalone
  let (n,cfg) ← observe t (fun | .inr () => true | _ => false) 60000 0
    (atPC t t.start a empty)
  let read := fun i => get (t := t) cfg (.inr i)
  let w ← readMany rs.length (read raw)
  let D ← parkedWord (read den)
  let m ← parkedWord (read (pin .count))
  let S := Survey.largest 0 rs
  let eq := decide (read cache = a cache) && decide (read marks = marker 0 S []) &&
    decide (read (pin .query) = a (pin .query)) && decide (read (pin .scale) = a (pin .scale)) &&
    decide (read raw = rowsFront (cells w) [] (tailAfter (cells w) old)) &&
    decide (m = Z rs.length) && decide (read precision = a precision) &&
    decide (read (ext ()) = a (ext ())) &&
    decide (get (t := t) cfg (.inl .source) = empty.source) &&
    PEJ3MultiplyTM.slots.all (fun i => (cfg.stk (.inl i)).isEmpty) &&
    cfg.var.1.isNone && cfg.var.2.isNone
  return (n,w,decodeSigned D,eq)

def records : List (CacheRow 2 1) :=
  [⟨0,![Z 3,Z (-2)],fun _ => Z 2⟩,
   ⟨3,![Z (-8),Z (-4)],fun _ => Z (-3)⟩,
   ⟨1,![Z (-2),Z (-1)],fun _ => (true,[false,false])⟩]

def scale35 : RationalWord := ⟨Z 3,encode 5⟩
def unit : RationalWord := ⟨Z 1,encode 1⟩

#eval score fractions scale35 records
#eval score [] unit [Head.Check.noLaneRow]

#guard score fractions scale35 records == some (10617,[-1296,12,12],480,true)
#guard score [] unit [Head.Check.noLaneRow] == some (512,[0],1,true)

end Check
end Front
end CoconutDecember.PEJ3Installed

namespace CoconutDecember.PEJ3Installed

open Turing PETagFrames PEJ3PhysicalHorner PEJ3FixedTape
open PEJ3FixedStack.Multiply (Slot Control program)
open PEJ3ScoreTape (Cell Cursor encodeWord encodeRows)
open PEJ3ScoreBitInput (SignedWord)
open PEJ3WeightBitCost (hornerProduct hornerStep normalizedStep)
open PEJ3FixedStack.Physical (Represents)
open RewindTM (Runs)

set_option autoImplicit false
set_option maxHeartbeats 1400000

variable {A L : Type} [Fintype A] [DecidableEq A] [Fintype L]
open scoped Multiply Update Horner Scan Head
open Block (Exec)
open Weight (Ready Parked)
open PEJ3ScoreBitInput (encodeSigned decodeSigned encodeSigned_value)
open PEJ3WeightBitCost (normalizedStep_value)
open PEJ3BitSubtract (value)
open PEJ3ScoreTape (encodeWord_length encodeRows_cons)
open PEJ3FramedHeadBitTime PEJ3FramedHeadBitTime.TapeHead
open PEJ3WeightHornerMeter (generateBelow table table_last)
open PEJ3PhysicalCoeffSeek (coefficientWords tableCursor)
open PEJ3WeightEncode (encode)
open Calc

open scoped Build Shift
open Scan (rowsFront rowsEnd)
open Build (cells cells_cons)
open PEJ3IntegerShift (scanMax maxScore)

open Head (reg)
open Head.Projection (marker common ones)
open PEJ3CacheValueProjection (CacheRow encodeRecord cacheCells)
open PEJ3BirthValueTape (encodeBirth)
open PEJ3CacheRoundCodes (RationalWord encodeRational)
open PEJ3KeyDotToFirstPass (cache_keyNumerator_of_rep)
open Function (update)

namespace Front

open scoped Front
variable {a m y : Bank A} {n k d b B U : Nat} {f : FramedInput n k d}
variable {past tail : List Cell}
variable {qt st : List Cell}

variable {t v : RationalWord} {C J j : Nat}
open PEJ3WeightEncode (encode_value)
namespace Threshold

open private Precision.exp_cross Precision.grid_cross from PEJ3FramedHeadBitTime

abbrev expBits (j : Nat) (t v : RationalWord) :=
  J3.exponentialBits j t.getValue v.getValue

abbrev gridBits (d : Nat) (t : RationalWord) := J5.vectorBits d t.getValue

def top (v : RationalWord) := value (Precision.rangeTop v)
def expGoal (j : Nat) (t v : RationalWord) := 8*j*top v*value t.denominator
def expStart (t v : RationalWord) := value t.numerator.2*value v.denominator
def gridGoal (d : Nat) (t : RationalWord) := 4*d*(value t.denominator)^2
def gridStart (t : RationalWord) := (value t.numerator.2)^2

/-- Bounds on physical words. Tolerance and range can have leading zeros,
a non-reduced representation, and different denominators. -/
structure Request (j d : Nat) (t v : RationalWord) (U : Nat) : Prop where
  rows : 0 < j
  tau : 0 < t.getValue
  td : 0 < value t.denominator
  vd : 0 < value v.denominator
  pos : 1 ≤ U
  count : size j ≤ U
  dim : size d ≤ U
  tnSize : t.numerator.2.length ≤ U
  tdSize : t.denominator.length ≤ U
  vnSize : v.numerator.2.length ≤ U
  vdSize : v.denominator.length ≤ U

theorem top_eq (v : RationalWord) (h : 0 < value v.denominator) :
    (top v : Int) = max (value v.denominator : Int) (decodeSigned v.numerator) := by
  have hd : (0 : ℚ) < (value v.denominator : ℚ) := by exact_mod_cast h
  have e := Precision.rangeTop_value v h
  change max 1 ((decodeSigned v.numerator : ℚ)/(value v.denominator : ℚ)) =
    (top v : ℚ)/(value v.denominator : ℚ) at e
  have a := congrArg (· * (value v.denominator : ℚ)) e
  rw [max_mul_of_nonneg _ _ hd.le,one_mul,div_mul_cancel₀ _ hd.ne',div_mul_cancel₀ _ hd.ne'] at a
  exact_mod_cast a.symm

theorem Request.sign (h : Request j d t v U) :
    t.numerator.1 = false ∧ 0 < value t.numerator.2 :=
  Precision.positiveNumerator t h.td h.tau

theorem Request.tau_eq (h : Request j d t v U) :
    t.getValue = (value t.numerator.2 : ℚ)/(value t.denominator : ℚ) := by
  simp [RationalWord.getValue,PEJ3BirthValueTape.decodeSigned,PEJ3BitDivision.signedWord,h.sign.1]

theorem Request.exp_iff (h : Request j d t v U) (i : Nat) :
    expBits j t v ≤ i ↔ expGoal j t v ≤ expStart t v*2^i := by
  have ht : 0 < top v := by
    have hs := top_eq _ h.vd
    have hw := h.vd
    omega
  rw [expBits,h.tau_eq]
  exact Precision.exp_cross _ _ _ _ _ _ h.rows h.sign.2 h.td h.vd ht _ (Precision.rangeTop_value _ h.vd)

theorem Request.grid_iff (h : Request j d t v U) (i : Nat) :
    gridBits d t ≤ i ↔ gridGoal d t ≤ gridStart t*2^(2*i) := by
  rw [gridBits,h.tau_eq]
  exact Precision.grid_cross _ _ _ _ h.sign.2 h.td

/-- Only the width estimates of the reference search are needed.
The actual control flow below is an installed sign-test loop. -/
theorem Request.widths (h : Request j d t v U) :
    expBits j t v ≤ 10*U ∧ gridBits d t ≤ 10*U ∧
    (encode (expBits j t v)).length ≤ expBits j t v := by
  have jm : (encode j).length ≤ U := by simpa [size,z_nat] using h.count
  have dm : (encode d).length ≤ U := by simpa [size,z_nat] using h.dim
  have hj : 0 < value (encode j) := by rw [encode_value]; exact h.rows
  obtain ⟨r,_,eb,eg,bb,_,hb,hg,lb,_⟩ := Precision.select_spec (encode j) (encode d) t v
    hj h.sign.1 h.sign.2 h.td h.vd
  rw [encode_value] at eb eg
  obtain ⟨w,_,z,_⟩ := Precision.operands_width (encode j) (encode d) t v
  rw [bb] at lb
  rw [expBits,gridBits,← eb,← eg]
  have ht := h.tdSize
  have hv := max_le h.vnSize h.vdSize
  have hu := h.pos
  exact ⟨hb.trans (w.trans (by omega)),hg.trans (z.trans (by omega)),lb⟩

#print axioms top_eq
#print axioms Request.exp_iff
#print axioms Request.grid_iff
#print axioms Request.widths
end Threshold

open Threshold (Request expBits gridBits)
open Head.Prepared.Cost (Widths)

/-- Only the incoming frames and the window parameters occur in the
contract. In particular, no score, maximum, precision or clock is supplied. -/
structure Fields (f : FramedInput n k d) (t v : RationalWord) (B J C : Nat) : Prop where
  pos : 1 ≤ B
  rows : n+1 ≤ J
  log : J ≤ 2^B
  tau : 0 < t.getValue
  td : 0 < value t.denominator
  vd : 0 < value v.denominator
  tnSize : t.numerator.2.length ≤ C*B
  tdSize : t.denominator.length ≤ C*B
  vnSize : v.numerator.2.length ≤ C*B
  vdSize : v.denominator.length ≤ C*B
  num : ∀ i, (f.numerators i).2.length ≤ C*B
  den : ∀ i, (f.denominators i).length ≤ C*B
  sn : f.scaleNum.2.length ≤ C*B
  sd : f.scaleDen.length ≤ C*B
  birth : ∀ i, f.birth i ≤ C*B
  key : ∀ i l, ((f.rows i).keys l).2.length ≤ C*B
  val : ∀ i l, ((f.rows i).values l).2.length ≤ C*B

def base (d C : Nat) := C+d+2
def field (d C : Nat) := 10*base d C

namespace Fields

variable (h : Fields f t v B J C)

include h in
theorem bounds :
    C*B ≤ base d C*B ∧ B+1 ≤ base d C*B ∧ d+1 ≤ base d C*B ∧
    base d C*B ≤ field d C*B := by
  have u := h.pos
  have e := Nat.le_mul_of_pos_right d u
  simp only [field,base,add_mul,mul_assoc]
  omega

theorem request (h : Fields f t v B J C) : Request (n+1) d t v (base d C*B) := by
  obtain ⟨big,num,dim,_⟩ := h.bounds
  exact ⟨Nat.succ_pos _,h.tau,h.td,h.vd,by omega,
    (size_bound (h.rows.trans h.log)).trans num,(size_nat d).trans dim,
    h.tnSize.trans big,h.tdSize.trans big,h.vnSize.trans big,h.vdSize.trans big⟩

include h in
theorem wide : C*B ≤ field d C*B := h.bounds.1.trans h.bounds.2.2.2

theorem data (h : Fields f t v B J C) : Scores.Data f (field d C*B) := by
  have a := h.wide
  exact ⟨⟨h.request.pos.trans h.bounds.2.2.2,fun i => (h.num i).trans a,
    fun i => (h.den i).trans a,h.sn.trans a,h.sd.trans a⟩,
    fun i l => (h.key i l).trans a,PEJ3ScoreInput.common_le_of_birth_le f.birth (fun i => (h.birth i).trans a)⟩

def window (h : Fields f t v B J C) : Scan.Window f (expBits (n+1) t v) where
  B := B
  rawFactor := Scores.multiplier k * field d C
  denFactor := Scores.multiplier k * field d C
  precisionFactor := field d C
  den := encode f.scoreGrid.denominator
  precision := encode (expBits (n+1) t v)
  positive := h.pos
  rawWidth i := by rw [mul_assoc]; exact h.data.rawWidth i
  denWidth := by rw [mul_assoc]; exact h.data.denWidth
  precisionWidth := by rw [field,mul_assoc]; exact h.request.widths.2.2.trans h.request.widths.1
  expBound := by rw [field,mul_assoc]; exact h.request.widths.1
  denEq := encode_value _
  expEq := encode_value _

theorem widths (h : Fields f t v B J C) :
    Widths h.window (gridBits d t) J (field d C) := by
  refine ⟨h.rows,?_,fun i => (h.birth i).trans h.wide,fun i l => (h.key i l).trans h.wide,
    fun i l => (h.val i l).trans h.wide⟩
  change _ ≤ field d C*B
  rw [field,mul_assoc]
  exact h.request.widths.2.1

#print axioms request
#print axioms data
#print axioms window
#print axioms widths

end Fields
end Front
end CoconutDecember.PEJ3Installed

namespace CoconutDecember.PEJ3Installed

open Turing PETagFrames PEJ3PhysicalHorner PEJ3FixedTape
open PEJ3FixedStack.Multiply (Slot Control program)
open PEJ3ScoreTape (Cell Cursor encodeWord encodeRows)
open PEJ3ScoreBitInput (SignedWord)
open PEJ3WeightBitCost (hornerProduct hornerStep normalizedStep)
open PEJ3FixedStack.Physical (Represents)
open RewindTM (Runs)

set_option autoImplicit false
set_option maxHeartbeats 1400000

variable {A L : Type} [Fintype A] [DecidableEq A] [Fintype L]
open scoped Multiply Update Horner Scan Head
open Block (Exec)
open Weight (Ready Parked)
open PEJ3ScoreBitInput (encodeSigned decodeSigned encodeSigned_value)
open PEJ3WeightBitCost (normalizedStep_value)
open PEJ3BitSubtract (value)
open PEJ3ScoreTape (encodeWord_length encodeRows_cons)
open PEJ3FramedHeadBitTime PEJ3FramedHeadBitTime.TapeHead
open PEJ3WeightHornerMeter (generateBelow table table_last)
open PEJ3PhysicalCoeffSeek (coefficientWords tableCursor)
open PEJ3WeightEncode (encode)
open Calc

open scoped Build Shift
open Scan (rowsFront rowsEnd)
open Build (cells cells_cons)
open PEJ3IntegerShift (scanMax maxScore)

open Head (reg)
open Head.Projection (marker common ones)
open PEJ3CacheValueProjection (CacheRow encodeRecord cacheCells)
open PEJ3BirthValueTape (encodeBirth)
open PEJ3CacheRoundCodes (RationalWord encodeRational)
open PEJ3KeyDotToFirstPass (cache_keyNumerator_of_rep)
open Function (update)


namespace Calc

variable {a : Memory A} {i : A} {x : Int} {W : Nat}

/-- Constants in program text only. Dynamic counts use sign tests below. -/
def amplify (i : A) (s : Nat) : Block A :=
  Nat.rec (Calc.skip (A := A))
    (fun _ p => p.thenDo (Calc.add i (.cell i) (.cell i))) s

theorem amplify_exec (s : Nat) (live : atInt a i x) (pos : 1 ≤ W)
    (room : size x + 3*s ≤ W) :
    ∃ y, atInt y i (x*2^s) ∧ (∀ q, q ≠ i → y q = a q) ∧
      Across (amplify i s) a y (1+s*charge W) := by
  induction s with
  | zero =>
    simp only [zero_mul,add_zero,pow_zero,mul_one]
    exact ⟨a,live,fun _ _ => rfl,skip_exec a⟩
  | succ s ih =>
    obtain ⟨y,h,keep,run⟩ := ih (by omega)
    have u := h.fits ((power_size x s).trans (by omega : size x + 3*s ≤ W))
    have dbl := add_exec h.parked u u pos
    rw [pow_succ,← mul_assoc,mul_two]
    refine ⟨_,saved ..,?_,(run.thenDo dbl).weaken (by rw [Nat.succ_mul]; omega)⟩
    intro q ne
    rw [save_else _ _ ne,keep _ ne]

def literal (i : A) (n : Nat) : Block A :=
  Nat.rec (init i false) (fun _ p => p.thenDo (inc i)) n

theorem literal_exec (n : Nat) (free : Parked (a i)) (room : n+1 ≤ W) :
    ∃ y, atInt y i n ∧ (∀ q, q ≠ i → y q = a q) ∧
      Across (literal i n) a y (1+n*charge W) := by
  induction n with
  | zero =>
    simp only [zero_mul,add_zero,Nat.cast_zero]
    exact ⟨_,saved _ i 0,fun _ ne => save_else _ _ ne,init_exec false free⟩
  | succ n ih =>
    obtain ⟨y,h,keep,run⟩ := ih (by omega)
    have plus := inc_exec h ((size_nat _).trans (by omega : n+1 ≤ W)) (by omega)
    rw [Nat.cast_succ]
    refine ⟨_,saved ..,?_,(run.thenDo plus).weaken (by rw [Nat.succ_mul]; omega)⟩
    intro q ne
    rw [save_else _ _ ne,keep _ ne]

end Calc

namespace Front.Threshold
open scoped Front
variable {a m y : Bank A} {W R N i d j U : Nat} {t v : RationalWord}
variable {g : Bool}

def stride (g : Bool) := if g then 2 else 1

abbrev pointer (g : Bool) : Aux A := if g then grid else precision

def output (g : Bool) (x : Cursor) (i : Nat) : Prop :=
  if g then x = ⟨(ones i).reverse,[]⟩ else Stored x (Z i)

def advance (g : Bool) : Block (Aux A) :=
  if g then emit grid (.bit true) else inc precision

theorem advance_exec (mark : output g (a (pointer g)) i) (room : i+1 ≤ W) :
    ∃ y, output g (y (pointer g)) (i+1) ∧ (∀ q, q ≠ pointer g → y q = a q) ∧
      Across (advance g) a y (1+charge W) := by
  cases g
  · have live : atInt a precision i := mark
    have step := inc_exec live ((size_nat i).trans room) (by omega)
    refine ⟨_,?_,fun _ ne => save_else _ _ ne,step.weaken (by omega)⟩
    change atInt _ precision (↑(i+1) : Int)
    rw [Nat.cast_succ]; exact saved ..
  · change a grid = ⟨(ones i).reverse,[]⟩ at mark
    have step := emit_exec a grid (.bit true)
    refine ⟨_,?_,fun _ ne => Function.update_of_ne ne _ _,step.weaken (by omega)⟩
    simp [pointer,output,mark,stream,Move.write,ones]
    rfl

structure Test (g : Bool) (x y N W : Nat) : Prop where
  hit : ∀ i, N ≤ i ↔ y ≤ x*2^(stride g*i)
  lhs : size x + 3*(stride g*N) ≤ W
  rhs : size y ≤ W
  room : N+1 ≤ W

variable {x z : Nat}

def powered (g : Bool) (x i : Nat) : Int := (x : Int)*2^(stride g*i)

theorem Test.le (h : Test g x z N W) (hi : i ≤ N) : size (powered g x i) ≤ W := by
  have hm := Nat.mul_le_mul_left (stride g) hi
  have sz := h.lhs
  exact (power_size ..).trans (by omega)

theorem Test.sign (h : Test g x z N W) (i : Nat) :
    powered g x i - (z : Int) < 0 ↔ i < N := by
  rw [sub_neg,← not_le,← not_le (a := N),h.hit,powered]
  norm_cast

def compare : Block (Aux A) := Calc.sub (pin .cmp) (.cell (pin .lhs)) (.cell (pin .rhs))

def grow (g : Bool) : Block (Aux A) :=
  ((amplify (pin .lhs) (stride g)).thenDo compare).thenDo (advance g)

def search (g : Bool) : Block (Aux A) := testLoop (minus (pin .cmp)) (grow g)

structure Stage (g : Bool) (x z i : Nat) (a : Bank A) : Prop where
  lhs : atInt a (pin .lhs) (powered g x i)
  rhs : atInt a (pin .rhs) z
  cmp : atInt a (pin .cmp) (powered g x i - (z : Int))
  mark : output g (a (pointer g)) i

structure Keeps (g : Bool) (a y : Bank A) : Prop where
  other : ∀ q, q ≠ pin .lhs → q ≠ pin .cmp → q ≠ pointer g → y q = a q

omit [Fintype A] [DecidableEq A] in
theorem Keeps.trans (h : Keeps g a m) (r : Keeps g m y) : Keeps g a y :=
  ⟨fun q l c p => (r.other q l c p).trans (h.other q l c p)⟩

theorem Test.step (h : Test g x z N W) (s : Stage g x z i a) (hi : i < N) :
    ∃ y, Stage g x z (i+1) y ∧ Keeps g a y ∧ Across (grow g) a y (2+4*charge W) := by
  have pos : 1 ≤ W := (Nat.succ_le_succ (Nat.zero_le N)).trans h.room
  have room : size (powered g x i) + 3*stride g ≤ W := by
    have le := Nat.mul_le_mul_left (stride g) (show i+1 ≤ N from hi)
    rw [Nat.mul_add,mul_one] at le
    have sz := power_size (x : Int) (stride g*i)
    have hs := h.lhs
    unfold powered
    omega
  obtain ⟨m,lhs,keep,dbl⟩ := amplify_exec (stride g) s.lhs pos room
  have eq : powered g x i * 2^stride g = powered g x (i+1) := by
    rw [powered,powered,Nat.mul_add,mul_one,pow_add,mul_assoc]
  rw [eq] at lhs
  have c : Parked (m (pin .cmp)) := by rw [keep _ (by intro e; cases e)]; exact s.cmp.parked
  have r := s.rhs.same (y := m) (keep _ (by intro e; cases e))
  have sub := sub_exec c (lhs.fits (h.le hi)) (r.fits h.rhs) pos
  let b := save m (pin .cmp) (powered g x (i+1) - (z : Int))
  have mark : output g (b (pointer g)) i := by
    rw [show b (pointer g) = m (pointer g) from save_else _ _
      (by cases g <;> intro e <;> cases e),keep _ (by cases g <;> intro e <;> cases e)]
    exact s.mark
  obtain ⟨y,out,fix,step⟩ := advance_exec mark ((show i+1 ≤ N from hi).trans ((Nat.le_succ _).trans h.room))
  refine ⟨y,⟨?_,?_,?_,out⟩,⟨?_⟩,((dbl.thenDo sub).thenDo step).weaken ?_⟩
  · exact (lhs.same (y := b) rfl).same (fix _ (by cases g <;> intro e <;> cases e))
  · exact (r.same (y := b) rfl).same (fix _ (by cases g <;> intro e <;> cases e))
  · exact (saved m (pin .cmp) _).same (fix _ (by cases g <;> intro e <;> cases e))
  · intro q hl hc hp
    exact (fix _ hp).trans ((save_else _ _ hc).trans (keep _ hl))
  · cases g <;> simp [stride] <;> omega

def runTime (W n : Nat) := n*(3+4*charge W)+1

theorem Test.run (h : Test g x z N W) (s : Stage g x z i a) (r : Nat) (left : i+r = N) :
    ∃ y, Stage g x z N y ∧ Keeps g a y ∧ Across (search g) a y (runTime W r) := by
  induction r generalizing a i with
  | zero =>
    have e : i = N := left
    subst i
    have sign := minus_test s.cmp
    rw [decide_eq_false (by rw [h.sign]; exact lt_irrefl _)] at sign
    refine ⟨a,s,⟨by intros; rfl⟩,?_⟩
    simpa [runTime,search] using stop (grow g) sign
  | succ r ih =>
    have go : i < N := by omega
    have sign := minus_test s.cmp
    rw [decide_eq_true ((h.sign i).2 go)] at sign
    obtain ⟨m,next,fix,step⟩ := h.step s go
    obtain ⟨y,out,keep,tail⟩ := ih next (by omega)
    refine ⟨y,out,fix.trans keep,(step.more tail sign).weaken ?_⟩
    rw [runTime,runTime,Nat.succ_mul r]
    omega

def find (g : Bool) : Block (Aux A) := compare.thenDo (search g)

theorem Test.find_exec (h : Test g x z N W)
    (l : atInt a (pin .lhs) x) (r : atInt a (pin .rhs) z)
    (free : Parked (a (pin .cmp))) (mark : output g (a (pointer g)) 0) :
    ∃ y, Stage g x z N y ∧ Keeps g a y ∧
      Across (find g) a y (charge W+runTime W N) := by
  have pos := (Nat.succ_le_succ (Nat.zero_le N)).trans h.room
  have w := h.lhs
  have sub := sub_exec free (l.fits (by omega : size x ≤ W)) (r.fits h.rhs) pos
  let b := save a (pin .cmp) ((x : Int)-z)
  have keep : Keeps g a b := ⟨fun _ _ ne _ => save_else _ _ ne⟩
  have start : Stage g x z 0 b := by
    have e : powered g x 0 = x := by simp [powered]
    refine ⟨?_,r.same rfl,?_,?_⟩
    · rw [e]; exact l.same rfl
    · rw [e]; exact saved ..
    · rw [show b (pointer g) = a (pointer g) from save_else _ _
        (by cases g <;> intro e <;> cases e)]
      exact mark
  obtain ⟨y,got,away,run⟩ := h.run start N (zero_add _)
  exact ⟨y,got,keep.trans away,sub.thenDo run⟩

def sealGrid : Block (Aux A) := (emit grid .stop).thenDo (Move.home (.inr grid))

theorem sealGrid_exec (mark : output true (a (pointer true)) N) :
    Across sealGrid a (update a grid (marker 0 N [])) (2*N+4) := by
  change a grid = ⟨(ones N).reverse,[]⟩ at mark
  have e := emit_exec a grid .stop
  have back := rewind (a := update a grid (stream (a grid) [.stop])) (i := grid)
    (ones N++[.stop]) [] (by simp [mark,stream,Move.write])
  rw [Function.update_idem,List.append_nil] at back
  exact (e.thenDo back).weaken (by simp [ones]; omega)

#print axioms Test.step
#print axioms Test.run
#print axioms Test.find_exec
#print axioms sealGrid_exec

def width (U : Nat) := 80*U

theorem big (U : Nat) : U ≤ width U := by unfold width; omega

theorem Request.wide (h : Request j d t v U) : 1 ≤ width U := h.pos.trans (big U)

theorem Request.tn (h : Request j d t v U) : size (value t.numerator.2 : Int) ≤ U :=
  (observed (false,t.numerator.2)).trans h.tnSize

theorem Request.tr (h : Request j d t v U) : size (value t.denominator : Int) ≤ U :=
  (observed (false,t.denominator)).trans h.tdSize

theorem Request.vr (h : Request j d t v U) : size (value v.denominator : Int) ≤ U :=
  (observed (false,v.denominator)).trans h.vdSize

theorem Request.clamped (h : Request j d t v U) : size (top v : Int) ≤ U :=
  (observed (false,Precision.rangeTop v)).trans
    ((Precision.rangeTop_width _).trans (max_le h.vnSize h.vdSize))

theorem room_mul {x y : Int} (pos : 1 ≤ U) (l : size x ≤ U) (r : size y ≤ U) :
    size (x*y) ≤ 4*U := (mul_size x y).trans (by omega)

theorem Request.expProduct (h : Request j d t v U) :
    size ((j : Int)*top v) ≤ 4*U := room_mul h.pos h.count h.clamped

theorem Request.expRoom (h : Request j d t v U) :
    size ((j : Int)*top v*value t.denominator)+3*3 ≤ width U := by
  have b := h.expProduct
  have s := h.tr
  have p := h.pos
  have e := mul_size ((j : Int)*top v) (value t.denominator)
  unfold width
  omega

theorem Request.gridProduct (h : Request j d t v U) :
    size ((d : Int)*value t.denominator) ≤ 4*U := room_mul h.pos h.dim h.tr

theorem Request.gridRoom (h : Request j d t v U) :
    size ((d : Int)*value t.denominator*value t.denominator)+3*2 ≤ width U := by
  have b := h.gridProduct
  have s := h.tr
  have p := h.pos
  have e := mul_size ((d : Int)*value t.denominator) (value t.denominator)
  unfold width
  omega

theorem expGoal_eq (j : Nat) (t v : RationalWord) :
    ((j : Int)*top v*value t.denominator)*2^3 = (expGoal j t v : Int) := by
  unfold expGoal
  push_cast
  ring

theorem gridGoal_eq (d : Nat) (t : RationalWord) :
    ((d : Int)*value t.denominator*value t.denominator)*2^2 = (gridGoal d t : Int) := by
  unfold gridGoal
  push_cast
  ring

theorem Request.expTest (h : Request j d t v U) :
    Test false (expStart t v) (expGoal j t v) (expBits j t v) (width U) := by
  have hu := h.pos
  have count := h.widths.1
  refine ⟨fun i => by simpa [stride] using h.exp_iff i,?_,?_,by unfold width; omega⟩
  · have le := room_mul h.pos h.tn h.vr
    simp only [expStart,Nat.cast_mul,stride,Bool.false_eq_true,if_false,one_mul,width]
    omega
  · rw [← expGoal_eq]; exact (power_size ..).trans h.expRoom

theorem Request.gridTest (h : Request j d t v U) :
    Test true (gridStart t) (gridGoal d t) (gridBits d t) (width U) := by
  have hu := h.pos
  have count := h.widths.2.1
  refine ⟨fun i => h.grid_iff i,?_,?_,by unfold width; omega⟩
  · have le := room_mul h.pos h.tn h.tn
    simp only [gridStart,sq,Nat.cast_mul,stride,if_true,width]
    omega
  · rw [← gridGoal_eq]; exact (power_size ..).trans h.gridRoom

#print axioms Request.expTest
#print axioms Request.gridTest


variable {tt vt : List Cell}

/-- The private slots left after the history pass are separate from
both the tolerance and range frames and the counter that was just built. -/
structure Start (a : Bank A) (j : Nat) (t v : RationalWord) (tt vt : List Cell) : Prop where
  tol : a (pin .tol) = ⟨[],encodeRational t++tt⟩
  range : a (pin .bound) = ⟨[],encodeRational v++vt⟩
  rows : atInt a (pin .count) j
  tn : Parked (a (pin .tn))
  td : Parked (a (pin .td))
  vn : Parked (a (pin .vn))
  vd : Parked (a (pin .vd))
  lhs : Parked (a (pin .lhs))
  rhs : Parked (a (pin .rhs))
  cmp : Parked (a (pin .cmp))
  exp : Parked (a precision)
  grid : a Front.grid = ⟨[],[]⟩

structure Loaded (a : Bank A) (j : Nat) (t v : RationalWord) (U : Nat) : Prop where
  tn : Fits a (.cell (pin .tn)) (value t.numerator.2) U
  td : Fits a (.cell (pin .td)) (value t.denominator) U
  vn : Fits a (.cell (pin .vn)) (decodeSigned v.numerator) U
  vd : Fits a (.cell (pin .vd)) (value v.denominator) U
  count : Fits a (.cell (pin .count)) j U
  lhs : Parked (a (pin .lhs))
  rhs : Parked (a (pin .rhs))
  cmp : Parked (a (pin .cmp))

def fetch : Block (Aux A) :=
  (getPair (pin .tol) (pin .tn) (pin .td) (by intro e; cases e) (by intro e; cases e)).thenDo
  (getPair (pin .bound) (pin .vn) (pin .vd) (by intro e; cases e) (by intro e; cases e))

def used : Aux A → Bool
  | .inr (.inr (.inr (.inr (.inl p)))) =>
    match p with
    | .tn | .td | .vn | .vd | .lhs | .rhs | .cmp => true
    | _ => false
  | _ => false

def Same (a y : Bank A) := ∀ q, used q = false → y q = a q

theorem fetch_exec (h : Request j d t v U) (s : Start a j t v tt vt) :
    ∃ y, Loaded y j t v U ∧ Same a y ∧ Across fetch a y (getTime U+getTime U) := by
  let m := write (write a (pin .tn) t.numerator) (pin .td) (false,t.denominator)
  let y := write (write m (pin .vn) v.numerator) (pin .vd) (false,v.denominator)
  have first := getPair_exec (a := a) (i := pin .tol) (j := pin .tn) (k := pin .td)
    (by intro e; cases e) (by intro e; cases e) (by intro e; cases e)
    t tt s.tol s.tn s.td h.tnSize h.tdSize
  have second := getPair_exec (a := m) (i := pin .bound) (j := pin .vn) (k := pin .vd)
    (by intro e; cases e) (by intro e; cases e) (by intro e; cases e)
    v vt s.range s.vn s.vd h.vnSize h.vdSize
  refine ⟨y,⟨?_,?_,?_,?_,(s.rows.same (y := y) rfl).fits h.count,s.lhs,s.rhs,s.cmp⟩,?_,
    first.2.2.thenDo second.2.2⟩
  · exact stored_fits t.numerator first.1 h.tnSize (by
      simp [decodeSigned,PEJ3BitDivision.signedWord,h.sign.1])
  · exact stored_fits (false,t.denominator) first.2.1 h.tdSize rfl
  · exact stored_fits v.numerator second.1 h.vnSize rfl
  · exact stored_fits (false,v.denominator) second.2.1 h.vdSize rfl
  · intro q ne
    dsimp only [y,m]
    rw [other _ _ (by intro e; subst q; cases ne),other _ _ (by intro e; subst q; cases ne),
      other _ _ (by intro e; subst q; cases ne),other _ _ (by intro e; subst q; cases ne)]

def clamp : Block (Aux A) :=
  (Calc.sub (pin .cmp) (.cell (pin .vn)) (.cell (pin .vd))).thenDo
  (testIf (minus (pin .cmp)) (Calc.move (pin .rhs) (.cell (pin .vd)))
    (Calc.move (pin .rhs) (.cell (pin .vn))))

theorem clamp_exec (h : Request j d t v U) (s : Loaded a j t v U) :
    let m := save a (pin .cmp) (decodeSigned v.numerator-value v.denominator)
    Across clamp a (save m (pin .rhs) (top v)) (charge U+(1+charge U)) := by
  intro m
  have diff := sub_exec s.cmp s.vn s.vd h.pos
  have mark := minus_test (saved a (pin .cmp) (decodeSigned v.numerator-value v.denominator))
  rw [top_eq v h.vd]
  by_cases neg : decodeSigned v.numerator - (value v.denominator : Int) < 0
  · rw [decide_eq_true neg] at mark
    rw [max_eq_left (by omega)]
    exact diff.thenDo ((move_exec (a := m) (i := pin .rhs) s.rhs (s.vd.same rfl) h.pos).yes _ mark)
  · rw [decide_eq_false neg] at mark
    rw [max_eq_right (by omega)]
    exact diff.thenDo ((move_exec (a := m) (i := pin .rhs) s.rhs (s.vn.same rfl) h.pos).no _ mark)

def setupExp : Block (Aux A) :=
  (((clamp.thenDo (Calc.mul (pin .rhs) (.cell (pin .count)) (.cell (pin .rhs)))).thenDo
    (Calc.mul (pin .rhs) (.cell (pin .rhs)) (.cell (pin .td)))).thenDo
    (amplify (pin .rhs) 3)).thenDo
    (Calc.mul (pin .lhs) (.cell (pin .tn)) (.cell (pin .vd)))

def setupGrid (d : Nat) : Block (Aux A) :=
  ((((literal (pin .rhs) d).thenDo
    (Calc.mul (pin .rhs) (.cell (pin .rhs)) (.cell (pin .td)))).thenDo
    (Calc.mul (pin .rhs) (.cell (pin .rhs)) (.cell (pin .td)))).thenDo
    (amplify (pin .rhs) 2)).thenDo
    (Calc.mul (pin .lhs) (.cell (pin .tn)) (.cell (pin .tn)))

structure Seed (a y : Bank A) (x z : Nat) : Prop where
  lhs : atInt y (pin .lhs) x
  rhs : atInt y (pin .rhs) z
  cmp : Parked (y (pin .cmp))
  away : ∀ q, q ≠ pin .lhs → q ≠ pin .rhs → q ≠ pin .cmp → y q = a q


def expTime (U : Nat) := charge U+(1+charge U)+charge U+charge (width U)+
  (1+3*charge (width U))+charge U

theorem setupExp_exec (h : Request j d t v U) (s : Loaded a j t v U) :
    ∃ y, Seed a y (expStart t v) (expGoal j t v) ∧ Across setupExp a y (expTime U) := by
  let p := save a (pin .cmp) (decodeSigned v.numerator-value v.denominator)
  let c := save p (pin .rhs) (top v)
  let m := save c (pin .rhs) ((j : Int)*top v)
  let b := save m (pin .rhs) ((j : Int)*top v*value t.denominator)
  have cap := clamp_exec h s
  have r := saved p (pin .rhs) (top v)
  have first := mul_exec r.parked (s.count.same (y := c) rfl) (r.fits h.clamped)
  have q := saved c (pin .rhs) ((j : Int)*top v)
  have mul := mul_exec q.parked (q.fits (h.expProduct.trans (show 4*U ≤ width U by unfold width; omega)))
    ((s.td.same (y := m) rfl).extend (big U))
  obtain ⟨x,goal,keep,dbl⟩ := amplify_exec 3
    (saved m (pin .rhs) ((j : Int)*top v*value t.denominator)) h.wide h.expRoom
  rw [expGoal_eq] at goal
  have asBefore (i : Aux A) (d : i ≠ pin .rhs) : x i = b i := keep i d
  have l : Parked (x (pin .lhs)) := by
    rw [asBefore _ (by intro e; cases e)]; exact s.lhs
  have left := mul_exec l (s.tn.same (y := x) (asBefore _ (by intro e; cases e)))
    (s.vd.same (y := x) (asBefore _ (by intro e; cases e)))
  rw [← Nat.cast_mul] at left
  refine ⟨_,⟨saved ..,goal.same rfl,?_,?_⟩,(((cap.thenDo first).thenDo mul).thenDo dbl).thenDo left⟩
  · rw [save_else _ _ (by intro e; cases e),asBefore _ (by intro e; cases e)]
    exact (saved a (pin .cmp) (decodeSigned v.numerator-value v.denominator)).parked
  · intro i il ir ic
    rw [save_else _ _ il,keep _ ir]
    simp only [m,c,p,save_else _ _ ir,save_else _ _ ic]

def gridTime (d U : Nat) := 1+d*charge (width U)+charge U+charge (width U)+
  (1+2*charge (width U))+charge U

theorem setupGrid_exec (h : Request j d t v U) (s : Loaded a j t v U) (hd : d+1 ≤ U) :
    ∃ y, Seed a y (gridStart t) (gridGoal d t) ∧
      Across (setupGrid d) a y (gridTime d U) := by
  obtain ⟨c,r,away,lit⟩ := literal_exec d s.rhs (hd.trans (big U))
  let m := save c (pin .rhs) ((d : Int)*value t.denominator)
  let b := save m (pin .rhs) ((d : Int)*value t.denominator*value t.denominator)
  have den := s.td.same (y := c) (away _ (by intro e; cases e))
  have first := mul_exec r.parked (r.fits h.dim) den
  have q := saved c (pin .rhs) ((d : Int)*value t.denominator)
  have mul := mul_exec q.parked (q.fits (h.gridProduct.trans (show 4*U ≤ width U by unfold width; omega)))
    ((den.same (y := m) rfl).extend (big U))
  obtain ⟨x,goal,keep,dbl⟩ := amplify_exec 2
    (saved m (pin .rhs) ((d : Int)*value t.denominator*value t.denominator)) h.wide h.gridRoom
  rw [gridGoal_eq] at goal
  have same (i : Aux A) (ne : i ≠ pin .rhs) : x i = a i := by
    rw [keep _ ne]
    simp only [m,save_else _ _ ne,away _ ne]
  have l : Parked (x (pin .lhs)) := by rw [same _ (by intro e; cases e)]; exact s.lhs
  have num := s.tn.same (y := x) (same _ (by intro e; cases e))
  have left := mul_exec l num num
  rw [← Nat.cast_mul,← sq] at left
  refine ⟨_,⟨saved ..,goal.same rfl,?_,?_⟩,(((lit.thenDo first).thenDo mul).thenDo dbl).thenDo left⟩
  · rw [save_else _ _ (by intro e; cases e),same _ (by intro e; cases e)]; exact s.cmp
  · intro i il ir _
    rw [save_else _ _ il,same _ ir]

#print axioms fetch_exec
#print axioms clamp_exec
#print axioms setupExp_exec
#print axioms setupGrid_exec


/-- On exit the tolerance and range frames, the inclusive count,
and every slot of the score computation are where they started. -/
structure Selected (a y : Bank A) (b r : Nat) : Prop where
  bits : atInt y precision b
  markers : y grid = marker 0 r []
  other : ∀ q, used q = false → q ≠ precision → q ≠ grid → y q = a q

structure Stable (g : Bool) (a y : Bank A) : Prop where
  other : ∀ q, q ≠ pin .lhs → q ≠ pin .rhs → q ≠ pin .cmp → q ≠ pointer g → y q = a q

omit [Fintype A] [DecidableEq A] in
theorem Seed.stable (s : Seed a m x z) (h : Keeps g m y) : Stable g a y :=
  ⟨fun q hl hr hc hp => (h.other q hl hc hp).trans (s.away _ hl hr hc)⟩

omit [Fintype A] [DecidableEq A] in
theorem Stable.restore (h : Stable false a y) (s : Loaded a j t v U)
    (q : Stage false x z N y) : Loaded y j t v U := by
  refine ⟨s.tn.same ?_,s.td.same ?_,s.vn.same ?_,s.vd.same ?_,s.count.same ?_,
    q.lhs.parked,q.rhs.parked,q.cmp.parked⟩ <;> apply h.other <;> intro e <;> cases e

omit [Fintype A] [DecidableEq A] in
theorem Stable.back (h : Stable g a y) (q : Aux A)
    (safe : used q = false) (ne : q ≠ pointer g) : y q = a q :=
  h.other q (by intro e; subst q; cases safe) (by intro e; subst q; cases safe)
    (by intro e; subst q; cases safe) ne

def program (d : Nat) : Block (Aux A) :=
  (((((fetch.thenDo (init precision false)).thenDo setupExp).thenDo (find false)).thenDo
    (setupGrid d)).thenDo (find true)).thenDo sealGrid

def time (d U b r : Nat) := getTime U+getTime U+1+expTime U+
  (charge (width U)+runTime (width U) b)+gridTime d U+
  (charge (width U)+runTime (width U) r)+(2*r+4)

theorem exec (h : Request j d t v U) (hd : d+1 ≤ U) (s : Start a j t v tt vt) :
    ∃ y, Selected a y (expBits j t v) (gridBits d t) ∧
      Across (program d) a y (time d U (expBits j t v) (gridBits d t)) := by
  obtain ⟨m,live,keep,read⟩ := fetch_exec h s
  have free : Parked (m precision) := by rw [keep _ rfl]; exact s.exp
  have ini := init_exec false free
  let c := save m precision 0
  have data : Loaded c j t v U :=
    ⟨live.tn.same rfl,live.td.same rfl,live.vn.same rfl,live.vd.same rfl,live.count.same rfl,
      live.lhs,live.rhs,live.cmp⟩
  obtain ⟨b,exp,build⟩ := setupExp_exec h data
  have start : output false (b (pointer false)) 0 := by
    rw [exp.away _ (by intro e; cases e) (by intro e; cases e) (by intro e; cases e)]
    exact saved m precision 0
  obtain ⟨p,out,fix,loop⟩ := h.expTest.find_exec exp.lhs exp.rhs exp.cmp start
  have pass := exp.stable fix
  obtain ⟨r,gr,built⟩ := setupGrid_exec h (pass.restore data out) hd
  have start' : output true (r (pointer true)) 0 := by
    rw [gr.away _ (by intro e; cases e) (by intro e; cases e) (by intro e; cases e),
      pass.back _ rfl (by intro e; cases e)]
    change c grid = ⟨[],[]⟩
    exact (keep _ rfl).trans s.grid
  obtain ⟨y,arrived,same,run⟩ := h.gridTest.find_exec gr.lhs gr.rhs gr.cmp start'
  have back := gr.stable same
  have done := sealGrid_exec arrived.mark
  refine ⟨_,⟨?_,Function.update_self ..,?_⟩,
    (((((read.thenDo ini).thenDo build).thenDo loop).thenDo built).thenDo run).thenDo done⟩
  · have e : atInt p precision (expBits j t v) := out.mark
    exact e.same ((Function.update_of_ne (by intro e; cases e) _ _).trans
      (back.back _ rfl (by intro e; cases e)))
  · intro q hu hp hg
    rw [Function.update_of_ne hg,back.back _ hu hg,pass.back _ hu hp]
    exact (save_else m 0 hp).trans (keep _ hu)

#print axioms exec


variable {F B b r : Nat}

theorem runTime_bound (pos : 1 ≤ B) (count : b ≤ F*B) :
    runTime (W*B) b ≤ runTime W F*B^3 := by
  have sq : 1 ≤ B^2 := one_le_pow₀ pos
  have w : 3+4*charge (W*B) ≤ (3+4*charge W)*B^2 := by
    rw [add_mul,mul_assoc 4]
    exact Nat.add_le_add (Nat.le_mul_of_pos_right _ sq) (Nat.mul_le_mul_left _ (charge_bound W _ pos))
  rw [runTime,runTime,add_mul _ 1]
  refine Nat.add_le_add ((Nat.mul_le_mul count w).trans (le_of_eq ?_)) (Nat.le_mul_of_pos_right _ (pow_pos pos _))
  ring

/-- The constants include the literal dimension, multiplication,
all sign tests, counter writes, the stop marker and grid rewind. -/
def factor (d F : Nat) := time d F (10*F) (10*F)

theorem time_bound (d : Nat) (pos : 1 ≤ B) (hb : b ≤ 10*(F*B)) (hr : r ≤ 10*(F*B)) :
    time d (F*B) b r ≤ factor d F*B^3 := by
  rw [← mul_assoc] at hb hr
  have cub : 1 ≤ B^3 := one_le_pow₀ pos
  have grow : B ≤ B^3 := Nat.le_self_pow (by decide : 3 ≠ 0) _
  have one : 1 ≤ 1*B^3 := Nat.le_mul_of_pos_right _ cub
  have two : 2*r+4 ≤ (2*(10*F)+4)*B^3 := by
    rw [add_mul,mul_assoc 2]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (hr.trans (Nat.mul_le_mul_left _ grow)))
      (Nat.le_mul_of_pos_right _ cub)
  have get : getTime (F*B) ≤ getTime F*B^3 := by
    have aux := Nat.mul_le_mul_left F grow
    unfold getTime
    simp only [add_mul,mul_assoc _ _ (B^3)]
    omega
  have mul (c : Nat) : charge (c*B) ≤ charge c*B^3 :=
    (charge_bound c B pos).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right pos (by decide : 2 ≤ 3)))
  have wide : width (F*B) = width F*B := (mul_assoc ..).symm
  have exp : expTime (F*B) ≤ expTime F*B^3 := by
    unfold expTime
    rw [wide]
    simp only [add_mul,mul_assoc _ _ (B^3)]
    have := mul F
    have := mul (width F)
    omega
  have grid : gridTime d (F*B) ≤ gridTime d F*B^3 := by
    unfold gridTime
    rw [wide]
    simp only [add_mul,mul_assoc _ _ (B^3)]
    have := mul F
    have := mul (width F)
    have := Nat.mul_le_mul_left d (mul (width F))
    omega
  have runB := runTime_bound (W := width F) pos hb
  have runG := runTime_bound (W := width F) pos hr
  have cost := mul (width F)
  unfold factor time
  rw [wide]
  simp only [add_mul] at two ⊢
  omega

theorem bound (h : Request j d t v (F*B)) (pos : 1 ≤ B) :
    time d (F*B) (expBits j t v) (gridBits d t) ≤ factor d F*B^3 :=
  time_bound d pos h.widths.1 h.widths.2.1

#print axioms bound
end Front.Threshold
end CoconutDecember.PEJ3Installed

namespace CoconutDecember.PEJ3Installed

open Turing PETagFrames PEJ3PhysicalHorner PEJ3FixedTape
open PEJ3FixedStack.Multiply (Slot Control program)
open PEJ3ScoreTape (Cell Cursor encodeWord encodeRows)
open PEJ3ScoreBitInput (SignedWord)
open PEJ3WeightBitCost (hornerProduct hornerStep normalizedStep)
open PEJ3FixedStack.Physical (Represents)
open RewindTM (Runs)

set_option autoImplicit false
set_option maxHeartbeats 1400000

variable {A L : Type} [Fintype A] [DecidableEq A] [Fintype L]
open scoped Multiply Update Horner Scan Head
open Block (Exec)
open Weight (Ready Parked)
open PEJ3ScoreBitInput (encodeSigned decodeSigned encodeSigned_value)
open PEJ3WeightBitCost (normalizedStep_value)
open PEJ3BitSubtract (value)
open PEJ3ScoreTape (encodeWord_length encodeRows_cons)
open PEJ3FramedHeadBitTime PEJ3FramedHeadBitTime.TapeHead
open PEJ3WeightHornerMeter (generateBelow table table_last)
open PEJ3PhysicalCoeffSeek (coefficientWords tableCursor)
open PEJ3WeightEncode (encode)
open Calc

open scoped Build Shift
open Scan (rowsFront rowsEnd)
open Build (cells cells_cons)
open PEJ3IntegerShift (scanMax maxScore)

open Head (reg)
open Head.Projection (marker common ones)
open PEJ3CacheValueProjection (CacheRow encodeRecord cacheCells)
open PEJ3BirthValueTape (encodeBirth)
open PEJ3CacheRoundCodes (RationalWord encodeRational)
open PEJ3KeyDotToFirstPass (cache_keyNumerator_of_rep)
open Function (update)

namespace Front

open scoped Front
variable {a m y : Bank A} {n k d b B U : Nat} {f : FramedInput n k d}
variable {past tail : List Cell}
variable {qt st : List Cell}

namespace Check
open Head.Check (get past old parkedWord)
open Build.Check (empty)

def choose (j d : Nat) (t v : RationalWord) : Option (Nat × Int × Nat × Bool) := do
  let src := fun (w : RationalWord) z => (⟨[],encodeRational w++z⟩ : Cursor)
  let a := update (update (update (update spare (pin .tol) (src t old))
    (pin .bound) (src v Head.Check.past)) (pin .count)
    (Drive.atOrigin (Z j) Head.Check.past old)) grid ⟨[],[]⟩
  let prog := (Threshold.program (A := Unit) d).standalone
  let (n,cfg) ← observe prog (fun | .inr () => true | _ => false) 80000 0
    (atPC prog prog.start a empty)
  let read := fun i => get (t := prog) cfg (.inr i)
  let b ← parkedWord (read precision)
  let g := (read grid).right.length-1
  let ok := decide (read grid = marker 0 g []) &&
    decide (read (pin .tol) = a (pin .tol)) && decide (read (pin .bound) = a (pin .bound)) &&
    decide (read (pin .count) = a (pin .count)) && decide (read raw = a raw) &&
    decide (read cache = a cache) && decide (read den = a den) && decide (read marks = a marks) &&
    decide (read (ext ()) = a (ext ())) &&
    decide (get (t := prog) cfg (.inl .source) = empty.source) &&
    PEJ3MultiplyTM.slots.all (fun i => (cfg.stk (.inl i)).isEmpty) &&
    cfg.var.1.isNone && cfg.var.2.isNone
  return (n,decodeSigned b,g,ok)

def above := choose 3 2 ⟨Z 1,encode 2⟩ ⟨Z 3,encode 2⟩
def equality := choose 2 1 ⟨(false,[false,true,false]),[false,true,false]⟩ ⟨Z (-1),encode 2⟩
def immediate := choose 1 0 ⟨Z 8,encode 1⟩ unit

#eval [above,equality,immediate]
#guard above == some (12044,7,3,true)
#guard equality == some (7499,4,1,true)
#guard immediate == some (2834,0,0,true)

end Check
end Front
end CoconutDecember.PEJ3Installed

namespace CoconutDecember.PEJ3Installed

open Turing PETagFrames PEJ3PhysicalHorner PEJ3FixedTape
open PEJ3FixedStack.Multiply (Slot Control program)
open PEJ3ScoreTape (Cell Cursor encodeWord encodeRows)
open PEJ3ScoreBitInput (SignedWord)
open PEJ3WeightBitCost (hornerProduct hornerStep normalizedStep)
open PEJ3FixedStack.Physical (Represents)
open RewindTM (Runs)

set_option autoImplicit false
set_option maxHeartbeats 1400000

variable {A L : Type} [Fintype A] [DecidableEq A] [Fintype L]
open scoped Multiply Update Horner Scan Head
open Block (Exec)
open Weight (Ready Parked)
open PEJ3ScoreBitInput (encodeSigned decodeSigned encodeSigned_value)
open PEJ3WeightBitCost (normalizedStep_value)
open PEJ3BitSubtract (value)
open PEJ3ScoreTape (encodeWord_length encodeRows_cons)
open PEJ3FramedHeadBitTime PEJ3FramedHeadBitTime.TapeHead
open PEJ3WeightHornerMeter (generateBelow table table_last)
open PEJ3PhysicalCoeffSeek (coefficientWords tableCursor)
open PEJ3WeightEncode (encode)
open Calc

open scoped Build Shift
open Scan (rowsFront rowsEnd)
open Build (cells cells_cons)
open PEJ3IntegerShift (scanMax maxScore)

open Head (reg)
open Head.Projection (marker common ones)
open PEJ3CacheValueProjection (CacheRow encodeRecord cacheCells)
open PEJ3BirthValueTape (encodeBirth)
open PEJ3CacheRoundCodes (RationalWord encodeRational)
open PEJ3KeyDotToFirstPass (cache_keyNumerator_of_rep)
open Function (update)

namespace Front

open scoped Front
variable {a m y : Bank A} {n k d b B U : Nat} {f : FramedInput n k d}
variable {past tail : List Cell}
variable {qt st : List Cell}

open Threshold (expBits gridBits)
open Head.Division (Zone)
open Head.Prepared (Result prescribed)
open Head.Prepared.Cost (Widths)
variable {t v : RationalWord} {C J : Nat}

namespace Whole


/-- Read-only cursors and the output port, prior to every internal
initialization step. An arbitrary surrounding bank is threaded through. -/
structure Ports (A : Type) where
  query : Cursor
  scale : Cursor
  tol : Cursor
  range : Cursor
  cache : Cursor
  outside : A → Cursor
  tail : List Cell

/-- The cache is at its append boundary, with the current row present.
None of the four rational inputs has to lose its following frame. -/
def receive (f : FramedInput n k d) (t v : RationalWord)
    (qt st tt vt junk : List Cell) (outside : A → Cursor) : Ports A where
  query := rowsFront (Query.query f) [] qt
  scale := ⟨[],encodeRational (Query.scale f)++st⟩
  tol := ⟨[],encodeRational t++tt⟩
  range := ⟨[],encodeRational v++vt⟩
  cache := f.cacheEnd
  outside := outside
  tail := junk

def zero : Cursor := ⟨[],[]⟩
def left (on : Bool) : Cursor := if on then ⟨[.origin],[]⟩ else zero
def right (on : Bool) : Cursor := if on then ⟨[],[.origin]⟩ else zero

def work (on : Bool) : Drive.State :=
  ⟨right on,right on,right on,right on,zero,emptyBanks⟩

def Ports.bank (p : Ports A) (on : Bool) : Bank A
  | .inl .scores | .inl .output => zero
  | .inl .cutoff | .inl .cap => right on
  | .inr (.inl r) => match r with
    | .cache => p.cache
    | .common | .grid | .values => zero
    | .mass => right on
    | .output => ⟨[],p.tail⟩
    | _ => left on
  | .inr (.inr (.inl .tape)) => left on
  | .inr (.inr (.inl _)) => right on
  | .inr (.inr (.inr (.inl .raw))) => zero
  | .inr (.inr (.inr (.inl _))) => right on
  | .inr (.inr (.inr (.inr (.inl i)))) => match i with
    | .query => p.query
    | .scale => p.scale
    | .tol => p.tol
    | .bound => p.range
    | _ => right on
  | .inr (.inr (.inr (.inr (.inr i)))) => p.outside i

def zone (junk : List Cell) : Zone :=
  ⟨zero,zero,zero,zero,zero,zero,zero,⟨[],junk⟩⟩

theorem right_parked : Parked (right true) := ⟨[],[],rfl⟩

theorem ready : Ready (work true) :=
  ⟨right_parked,right_parked,right_parked,right_parked,emptyBanks_clean⟩

def origins : List (Address (Aux A)) :=
  [(.inl .acc,true),(.inl .score,true),(.inl .product,true),(.inl .coefficient,true),
   (.inr Build.cut,true),(.inr Build.upper,true),(.inr (reg .mass),true),
   (.inr (reg .dividend),false),(.inr (reg .divisor),false),(.inr (reg .den),false),
   (.inr (reg .wide),false),(.inr (reg .trial),false),(.inr (reg .remainder),false),
   (.inr (reg .quotient),false),(.inr (Build.pin .tape),false),(.inr den,true),
   (.inr precision,true),(.inr (Build.pin .index),true),(.inr (Build.pin .coeff),true),
   (.inr (Build.pin .factor),true),(.inr (Shift.pin .item),true),(.inr (Shift.pin .best),true),
   (.inr (Shift.pin .diff),true),(.inr (pin .count),true),(.inr (pin .num),true),
   (.inr (pin .den),true),(.inr (pin .key),true),(.inr (pin .acc),true),
   (.inr (pin .product),true),(.inr (pin .temp),true),(.inr (pin .sn),true),
   (.inr (pin .sd),true),(.inr (pin .tn),true),(.inr (pin .td),true),(.inr (pin .vn),true),
   (.inr (pin .vd),true),(.inr (pin .lhs),true),(.inr (pin .rhs),true),(.inr (pin .cmp),true)]

/-- Each origin costs a separate machine transition, followed by
a jump. The list is fixed and independent of every input field. -/
def markAll : List (Address A) → Block A
  | [] => Calc.skip
  | i::js => (markAll js).thenDo (Block.atom (.push i (fun _ => .origin) (.jump ())))

def marked (x : File A) : List (Address A) → File A
  | [] => x
  | i::js => update (marked x js) i (.origin::marked x js i)

theorem markAll_exec (x : File A) (xs : List (Address A)) :
    (markAll xs).Exec x (marked x xs) (1+xs.length) := by
  induction xs with
  | nil => exact Block.atom_exec (.jump ()) x
  | cons i js ih =>
    rw [List.length_cons,← add_assoc]
    exact ih.thenDo (Block.atom_exec (.push i (fun _ => .origin) (.jump ())) _)

def mount : Block (Aux A) := markAll origins

set_option maxRecDepth 5000 in
set_option maxHeartbeats 5000000 in
omit [Fintype A] in
theorem mounted (p : Ports A) :
    marked (file (p.bank false) (work false)) origins = file (p.bank true) (work true) := by
  funext ⟨q,b⟩
  rcases q with i | s | r | c | w | t | z
  · cases i <;> cases b <;> rfl
  · cases s <;> cases b <;> rfl
  · cases r <;> cases b <;> rfl
  · cases c <;> cases b <;> rfl
  · cases w <;> cases b <;> rfl
  · cases t <;> cases b <;> rfl
  · cases b <;> rfl

theorem mount_exec (p : Ports A) :
    mount.Exec (file (p.bank false) (work false)) (file (p.bank true) (work true)) 40 := by
  rw [← mounted]
  exact markAll_exec _ _

#print axioms mount_exec


variable {p : Ports A}

/-- The exposed read parts are precisely the four input cursors and
the one frozen-cache cursor. No preselected output, score or scratch data. -/
structure Reads (p : Ports A) (f : FramedInput n k d) (t v : RationalWord) : Prop where
  query : ∃ qt, p.query = rowsFront (Query.query f) [] qt
  scale : ∃ st, p.scale = ⟨[],encodeRational (Query.scale f)++st⟩
  tol : ∃ tt, p.tol = ⟨[],encodeRational t++tt⟩
  range : ∃ vt, p.range = ⟨[],encodeRational v++vt⟩
  cache : p.cache = f.cacheEnd

omit [Fintype A] [DecidableEq A] in
theorem receive_reads (f : FramedInput n k d) (t v : RationalWord)
    (qt st tt vt junk : List Cell) (outside : A → Cursor) :
    Reads (receive f t v qt st tt vt junk outside) f t v :=
  ⟨⟨qt,rfl⟩,⟨st,rfl⟩,⟨tt,rfl⟩,⟨vt,rfl⟩,rfl⟩

omit [Fintype A] [DecidableEq A] in
theorem Reads.start (s : Reads p f t v) :
    ∃ qt st, Input (p.bank true) f qt st [] := by
  obtain ⟨qt,q⟩ := s.query
  obtain ⟨st,c⟩ := s.scale
  exact ⟨qt,st,⟨right_parked,right_parked,right_parked,right_parked⟩,
    right_parked,right_parked,right_parked,right_parked,right_parked,right_parked,q,c,s.cache,rfl,rfl⟩

omit [Fintype A] [DecidableEq A] in
theorem Reads.startThreshold (s : Reads p f t v) (z : Found (p.bank true) m f []) :
    ∃ tt vt, Threshold.Start m (n+1) t v tt vt := by
  obtain ⟨tt,q⟩ := s.tol
  obtain ⟨vt,r⟩ := s.range
  refine ⟨tt,vt,?_,?_,z.count,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact (z.other _ rfl (by intro e; cases e)).trans q
  · exact (z.other _ rfl (by intro e; cases e)).trans r
  all_goals rw [z.other _ rfl (by intro e; cases e)]
  all_goals first | rfl | exact right_parked

structure Made (p : Ports A) (f : FramedInput n k d) (t v : RationalWord)
    (m a : Bank A) : Prop where
  history : Found (p.bank true) m f []
  selected : Threshold.Selected m a (expBits (n+1) t v) (gridBits d t)

omit [Fintype A] [DecidableEq A] in
theorem Made.last (s : Made p f t v m a) (i : Aux A) (h : Threshold.used i = false)
    (prec : i ≠ precision) (g : i ≠ grid) : a i = m i := s.selected.other i h prec g

omit [Fintype A] [DecidableEq A] in
theorem Made.same (s : Made p f t v m a) (i : Aux A) (h : Threshold.used i = false)
    (sc : Scores.touched i = false) (count : i ≠ pin .count)
    (prec : i ≠ precision) (g : i ≠ grid) : a i = p.bank true i :=
  (s.last i h prec g).trans (s.history.other _ sc count)

omit [Fintype A] [DecidableEq A] in
theorem Made.zone (s : Made p f t v m a) : (zone p.tail).here a = a := by
  funext i
  rcases i with _ | r | _
  · rfl
  · cases r <;> first | rfl |
      (symm; apply s.same <;> first | rfl | (intro e; cases e))
  · rfl

omit [Fintype A] [DecidableEq A] in
theorem Made.build (s : Made p f t v m a) (h : Fields f t v B J C) : Build.Start h.window a := by
  constructor
  · rw [s.last _ rfl (by intro e; cases e) (by intro e; cases e)]
    exact s.history.denominator
  · have e := s.selected.bits
    rw [atInt,z_nat] at e
    exact e
  all_goals
    rw [s.same _ rfl rfl (by intro e; cases e) (by intro e; cases e) (by intro e; cases e)]
    first | exact right_parked | exact ⟨[],rfl⟩

omit [Fintype A] [DecidableEq A] in
theorem Made.shift (s : Made p f t v m a) :
    Shift.Start a (Shift.raw f) [] [] := by
  constructor
  · rw [s.last _ rfl (by intro e; cases e) (by intro e; cases e),s.history.raw]
    simp [tailAfter]
  all_goals
    rw [s.same _ rfl rfl (by intro e; cases e) (by intro e; cases e) (by intro e; cases e)]
    first | rfl | exact right_parked

def Made.entry (s : Made p f t v m a) (h : Fields f t v B J C) :
    Shift.Entry h.window (gridBits d t) a where
  z := Whole.zone p.tail
  tail := []
  stale := []
  junk := p.tail
  old := []
  weightJunk := []
  mp := []
  mt := []
  gt := []
  ct := []
  zone := s.zone
  empty := rfl
  cache := (s.last _ rfl (by intro e; cases e) (by intro e; cases e)).trans s.history.cache
  grid := s.selected.markers
  birth := (s.last _ rfl (by intro e; cases e) (by intro e; cases e)).trans s.history.marks
  mass := s.same _ rfl rfl (by intro e; cases e) (by intro e; cases e) (by intro e; cases e)
  vals := s.same _ rfl rfl (by intro e; cases e) (by intro e; cases e) (by intro e; cases e)
  weights := s.same _ rfl rfl (by intro e; cases e) (by intro e; cases e) (by intro e; cases e)
  start := s.shift
  build := s.build h

def front (k d : Nat) : Block (Aux A) := (history k d).thenDo (Threshold.program d)

def frontTime (f : FramedInput n k d) (t v : RationalWord) (B C : Nat) :=
  historyTime f B (field d C*B) +
    Threshold.time d (base d C*B) (expBits (n+1) t v) (gridBits d t)

theorem front_exec (h : Fields f t v B J C) (s : Reads p f t v) :
    ∃ m a, Made p f t v m a ∧ Across (front k d) (p.bank true) a (frontTime f t v B C) := by
  obtain ⟨_,_,beginning⟩ := s.start
  obtain ⟨m,r,run⟩ := history_exec (h.rows.trans h.log) h.data beginning
  obtain ⟨_,_,words⟩ := s.startThreshold r
  obtain ⟨a,u,go⟩ := Threshold.exec h.request h.bounds.2.2.1 words
  exact ⟨m,a,⟨r,u⟩,run.thenDo go⟩

#print axioms Made.entry
#print axioms front_exec


/-- The program is compiled from the two fixed dimensions. Neither
a tape length nor the horizon occurs in the code. -/
def program (k d : Nat) : Block (Aux A) :=
  (mount.thenDo (front k d)).thenDo (Shift.joined k d)

variable (h : Fields f t v B J C)

def total (h : Fields f t v B J C) :=
  40 + frontTime f t v B C + Shift.total h.window (gridBits d t) (field d C)

/-- Projections needed by the calling layer, independent of the two
intermediate memories and of the proof that the suffix was ready. -/
structure Receipt (h : Fields f t v B J C) (p : Ports A) (y : Bank A) (r : Result) : Prop where
  valid : Ready r.last
  table : r.last.source = tableCursor h.window.coeffs [] []
  query : y (pin .query) = p.query
  scale : y (pin .scale) = p.scale
  tol : y (pin .tol) = p.tol
  range : y (pin .bound) = p.range
  cache : y Front.cache = f.cacheEnd
  count : atInt y (pin .count) (n+1 : Nat)
  raw : y Front.raw = rowsEnd (encodeRows (List.ofFn f.raw)) [] []
  maximum : atInt y (Shift.pin .best) (maxScore f.scoreGrid.raw)
  den : Stored (y Front.den) (false,encode f.scoreGrid.denominator)
  precision : atInt y Front.precision (expBits (n+1) t v)
  grid : y Front.grid = marker 0 (gridBits d t) []
  birth : y marks = marker 0 (common f) []
  scores : y Shift.out = rowsEnd (Head.Prepared.Normal.image f) [] []
  weights : y Head.weights = rowsFront h.window.weightImage [] []
  mass : y (reg .mass) = Drive.atOrigin (false,r.den) [] []
  eq : value r.den = ((scoreWeightWords f (expBits (n+1) t v)).map value).sum
  positive : 0 < value r.den
  denWidth : r.den.length ≤ Dot.Ports.cap (Head.Prepared.Cost.width h.window (field d C)) (n+1)
  output : y (reg .output) = Head.Lanes.front (gridBits d t) r.out p.tail
  length : r.out.length = d
  width : ∀ w ∈ r.out, w.2.length ≤
    3*((h.window.c+2*field d C)*B^2)+(n+1)+gridBits d t+1
  read : PEJ3FramedHeadBitTime.Output.readFrame d (y (reg .output)) =
    some (r.report (gridBits d t) p.tail)
  value : r.out.map (Head.Lanes.readout (gridBits d t)) =
    List.ofFn (prescribed f t.getValue v.getValue)
  outside : ∀ i : A, y (ext i) = p.outside i

omit [Fintype A] [DecidableEq A] in
theorem Made.receipt {r : Result} {s : Drive.State}
    (z : Made p f t v m a) (src : s.source = zero)
    (e : Shift.Receipt (z.entry h) (field d C) s y r)
    (answer : r.out.map (Head.Lanes.readout (gridBits d t)) =
      List.ofFn (Head.Lanes.reference f (expBits (n+1) t v) (gridBits d t))) :
    Receipt h p y r := by
  rw [Head.Prepared.reference_eq _ t.getValue v.getValue rfl rfl] at answer
  have keep (i : Pin) : y (pin i) = a (pin i) := e.outside (.inl i)
  refine ⟨e.valid,?_,?_,?_,?_,?_,e.cache,?_,e.raw,e.maximum,?_,?_,e.grid,e.birth,?_,?_,?_,
    e.eq,e.positive,e.denWidth,e.output,e.length,e.width,e.read,answer,?_⟩
  · rw [e.table,src]; rfl
  · rw [keep,z.last _ rfl (by intro d; cases d) (by intro d; cases d)]
    exact z.history.query
  · rw [keep,z.last _ rfl (by intro d; cases d) (by intro d; cases d)]
    exact z.history.scale
  · rw [keep,z.same _ rfl rfl (by intro d; cases d) (by intro d; cases d) (by intro d; cases d)]
    rfl
  · rw [keep,z.same _ rfl rfl (by intro d; cases d) (by intro d; cases d) (by intro d; cases d)]
    rfl
  · exact z.history.count.same ((keep _).trans
      (z.last _ rfl (by intro d; cases d) (by intro d; cases d)))
  · rw [Front.den,e.den,z.last _ rfl (by intro d; cases d) (by intro d; cases d)]
    exact z.history.denominator
  · exact z.selected.bits.same e.precision
  · rw [e.scores]; simp [Made.entry,tailAfter]
  · rw [e.weights]; simp [Made.entry,tailAfter]
  · rw [e.mass]; simp [Made.entry]
  · intro i
    rw [show y (ext i) = a (ext i) from e.outside (.inr i),
      z.same _ rfl rfl (by intro d; cases d) (by intro d; cases d) (by intro d; cases d)]
    rfl

theorem exec (h : Fields f t v B J C) (s : Reads p f t v) :
    ∃ (y : Bank A) (r : Result), Receipt h p y r ∧
      (program k d).Exec (file (p.bank false) (work false)) (file y r.last) (total h) := by
  obtain ⟨m,a,made,first⟩ := front_exec h s
  obtain ⟨u,ok,src,run⟩ := first (work true) ready
  obtain ⟨y,r,e,answer,rest⟩ := Shift.joined_exec (made.entry h) h.widths u ok
  exact ⟨y,r,made.receipt h src e answer,((mount_exec p).thenDo run).thenDo rest⟩

#print axioms Made.receipt
#print axioms exec


open CoefficientHandoff (cutoffConstant coefficientConstant)
open Head.Prepared.Cost (record channels dot buf)

namespace Rates

/-- Model constants, displayed separately to expose which inputs
can affect each part of the clock. F is the derived field factor. -/
def order (F : Nat) := 6*F+2
def coeff (k F : Nat) := coefficientConstant (Scores.rate k F) (order F)
def laneWidth (k F : Nat) := coeff k F+2*F
def shiftWidth (k F : Nat) := max (Scores.rate k F+1) (cutoffConstant (Scores.rate k F) F)
def buildWidth (k F : Nat) := coeff k F+Scores.rate k F+F+2*order F+4

def survey (k d F : Nat) :=
  6*record k d (laneWidth k F)+(6+charge 2)+4*F+8

def scores (k d F : Nat) :=
  getTime F+(4*record k d (laneWidth k F)+(1+Scores.rateRow k F)+2*(Scores.rate k F+2)+6)
    +(charge (Scores.rate k F)+raiseTime (Scores.rate k F) F)

def coefficientBuild (k F : Nat) :=
  Build.coefficientFactor (buildWidth k F) (order F)

def weightScan (k F : Nat) :=
  let w := laneWidth k F
  Scan.Inputs.cost (shiftWidth k F) (coeff k F) (order F)+2+(2*(w+2)+3)+dot w+(4*buf w+15)

def shifted (k d F : Nat) :=
  Shift.factor (Scores.rate k F) + (coefficientBuild k F +
    (weightScan k F+channels k d (laneWidth k F)))

theorem before_eq (h : Fields f t v B J C) :
    historyFactor h.window (field d C) =
      survey k d (field d C)+scores k d (field d C) := rfl

theorem after_eq (h : Fields f t v B J C) :
    Shift.coefficient h.window (field d C) = shifted k d (field d C) := rfl

end Rates

def rate (k d C : Nat) :=
  let F := field d C
  40 + (Rates.survey k d F+Rates.scores k d F+Threshold.factor d (base d C)) +
    Rates.shifted k d F

def localTime (J B : Nat) := J*B^5 + J^3*B^4

/-- The window and horizon occur only in the two displayed monomials.
Multiplications performed by the source program are already paid for
with their physical input scans, products and cursor transport. -/
theorem row_bound (h : Fields f t v B J C) : total h ≤ rate k d C*localTime J B := by
  have historyCost := history_bound h.widths
  rw [Rates.before_eq] at historyCost
  have precisionCost := Threshold.bound h.request h.pos
  have suffix := Shift.row_bound h.widths
  rw [Rates.after_eq] at suffix
  have positive : 1 ≤ B^3 := one_le_pow₀ h.pos
  have linear : B^3 ≤ J*B^3 := Nat.le_mul_of_pos_left _ h.widths.hJ
  have within : J*B^3 ≤ localTime J B :=
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right h.pos (show 3 ≤ 5 by decide))).trans
      (Nat.le_add_right _ _)
  have full := linear.trans within
  unfold total frontTime rate
  dsimp only
  rw [add_mul _ (Rates.shifted ..),add_mul 40,add_mul _ (Threshold.factor ..)]
  exact Nat.add_le_add (Nat.add_le_add (Nat.le_mul_of_pos_right _ (positive.trans full))
    (Nat.add_le_add (historyCost.trans (Nat.mul_le_mul_left _ within))
      (precisionCost.trans (Nat.mul_le_mul_left _ full)))) suffix

/-- On any installation, enter with completely empty private scratch
and return to the caller with the register and native slots cleared.
The output is at its header, ready for a single read of all d coordinates. -/
theorem runs (h : Fields f t v B J C) (s : Reads p f t v)
    (tab : Table (Aux A) L) (pc : (program (A := A) k d).Label ↪ L) (ret : L)
    (put : (program k d).Installed tab pc ret) :
    ∃ (y : Bank A) (r : Result) (ticks : Nat), Receipt h p y r ∧
      ticks ≤ total h ∧ ticks ≤ rate k d C*(J*B^5+J^3*B^4) ∧
      Runs (machine tab).step
        (atPC tab (pc (program k d).entry) (p.bank false) (work false))
        (atPC tab ret y r.last) ticks := by
  obtain ⟨y,r,ok,all⟩ := exec h s
  obtain ⟨ticks,paid,run⟩ := all L tab pc ret put
  rw [point_file,point_file] at run
  exact ⟨y,r,ticks,ok,paid,paid.trans (row_bound h),run⟩

/-- A concrete witness for the installation condition. Its table,
label type, number of stacks and transition function are fixed before
the query, the cache, the tolerances and the simulation horizon. -/
theorem standalone_runs (k d : Nat) (p : Ports A)
    {f : FramedInput n k d} (h : Fields f t v B J C) (s : Reads p f t v) :
    let tab := (program (A := A) k d).standalone
    ∃ (y : Bank A) (r : Result) (ticks : Nat), Receipt h p y r ∧
      ticks ≤ total h ∧ ticks ≤ rate k d C*(J*B^5+J^3*B^4) ∧
      Runs (machine tab).step
        (atPC tab tab.start (p.bank false) (work false))
        (atPC tab (.inr ()) y r.last) ticks :=
  runs h s _ _ _ (Block.standalone_installed _)

#print axioms Rates.before_eq
#print axioms Rates.after_eq
#print axioms row_bound
#print axioms runs
#print axioms standalone_runs


/-- The accounting is by input index, including ties and any current
or historical row whose value vector happens to vanish. -/
def maxima (f : FramedInput n k d) : Finset (Fin (n+1)) :=
  Finset.univ.filter (fun i => f.scoreGrid.raw i = maxScore f.scoreGrid.raw)

def unitMass (f : FramedInput n k d) (b : Nat) :=
  PEJ3TaylorBits.commonDen f.scoreGrid.denominator (6*b+2)

def weight (f : FramedInput n k d) (b : Nat) (i : Fin (n+1)) :=
  PEJ3WeightWords.word b (f.scoreGrid.shifted i) f.scoreGrid.denominator (6*b+2)

theorem maxima_nonempty (f : FramedInput n k d) : (maxima f).Nonempty := by
  obtain ⟨i,hi⟩ := PEJ3IntegerShift.maxScore_attained f.scoreGrid.raw
  exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ i,hi⟩⟩

theorem weight_max (f : FramedInput n k d) (b : Nat) (i : Fin (n+1))
    (hi : i ∈ maxima f) : weight f b i = encode (unitMass f b) := by
  have eq : f.scoreGrid.shifted i = 0 :=
    (PEJ3IntegerShift.shift_eq_zero_iff _ _).mpr (Finset.mem_filter.mp hi).2
  rw [weight,eq]
  exact PEJ3WeightWords.word_zero ..

omit [Fintype A] [DecidableEq A] in
theorem Receipt.count_maxima {h : Fields f t v B J C} {r : Result}
    (e : Receipt h p y r) :
    let b := expBits (n+1) t v
    0 < unitMass f b ∧ (maxima f).card*unitMass f b ≤ PEJ3BitSubtract.value r.den := by
  intro b
  refine ⟨PEJ3TaylorBits.commonDen_pos
    (PEJ3ScoreInput.scoreGrid_den_pos f.query f.scale f.stored f.birth) _,?_⟩
  rw [e.eq,scoreWeightWords,PEJ3WeightWords.weightList_eq,List.map_ofFn,List.sum_ofFn]
  calc
    _ = ∑ _i ∈ maxima f, unitMass f b := by rw [Finset.sum_const,smul_eq_mul]
    _ = ∑ i ∈ maxima f, PEJ3BitSubtract.value (weight f b i) := Finset.sum_congr rfl (fun i hi => by
      rw [weight_max _ _ _ hi,PEJ3WeightEncode.encode_value])
    _ ≤ ∑ i, PEJ3BitSubtract.value (weight f b i) :=
      Finset.sum_le_sum_of_subset (Finset.subset_univ _)

#print axioms weight_max
#print axioms Receipt.count_maxima

/-- The logarithmic entry conditions are automatic at the paper's
window size. This form reduces to GeometricClock.bits downstream. -/
theorem geometric (J Q : Nat) :
    1 ≤ 2+Q+Nat.clog 2 (J+1) ∧ J ≤ 2^(2+Q+Nat.clog 2 (J+1)) :=
  ⟨by omega,(Nat.le_succ J).trans ((Nat.le_pow_clog (by decide : 1 < 2) (J+1)).trans
    (Nat.pow_le_pow_right (by decide) (Nat.le_add_left _ _)))⟩

theorem rescale {S R : Nat} (le : B ≤ R*S) :
    localTime J B ≤ (R^5+R^4)*localTime J S := by
  have a : J*B^5 ≤ R^5*(J*S^5) :=
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left le 5)).trans_eq (by ring)
  have b : J^3*B^4 ≤ R^4*(J^3*S^4) :=
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left le 4)).trans_eq (by ring)
  rw [localTime,localTime,add_mul]
  exact Nat.add_le_add (a.trans (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)))
    (b.trans (Nat.mul_le_mul_left _ (Nat.le_add_left _ _)))

theorem local_bound (h : Fields f t v B J C) {S R : Nat} (le : B ≤ R*S) :
    total h ≤ (rate k d C*(R^5+R^4))*(J*S^5+J^3*S^4) := by
  rw [mul_assoc]
  exact (row_bound h).trans (Nat.mul_le_mul_left _ (rescale le))

#print axioms geometric
#print axioms local_bound


namespace Check
open Head.Check (get past old parkedWord)

def rawPorts {k d : Nat} (q : List RationalWord) (s t v : RationalWord)
    (xs : List (CacheRow k d)) : Ports Unit where
  query := rowsFront (q.flatMap encodeRational) [] old
  scale := ⟨[],encodeRational s++Head.Check.past⟩
  tol := ⟨[],encodeRational t++old⟩
  range := ⟨[],encodeRational v++Head.Check.past⟩
  cache := ⟨(cacheCells xs).reverse,.endRows::old⟩
  outside := fun _ => ⟨Head.Check.past,old⟩
  tail := old++old++old

def test (k d S : Nat) (ports : Ports Unit) :
    Option (Nat × Int × Int × Nat × List Int × Nat × Bool) := do
  let tab := (program (A := Unit) k d).standalone
  let (ticks,cfg) ← observe tab (fun | .inr () => true | _ => false) 70000 0
    (atPC tab tab.start (ports.bank false) (work false))
  let atAux := fun i => get (t := tab) cfg (.inr i)
  let read := fun r => atAux (reg r)
  let out ← PEJ3FramedHeadBitTime.Output.readFrame d (read .output)
  let mass ← parkedWord (read .mass)
  let bits ← parkedWord (atAux precision)
  let den ← parkedWord (atAux Front.den)
  let good := decide (read .output = Head.Lanes.front out.grid out.words ports.tail) &&
    decide (read .grid = marker 0 out.grid []) && decide (read .common = marker 0 S []) &&
    decide (read .cache = ports.cache) && decide (atAux (pin .query) = ports.query) &&
    decide (atAux (pin .scale) = ports.scale) && decide (atAux (pin .tol) = ports.tol) &&
    decide (atAux (pin .bound) = ports.range) && decide (atAux (ext ()) = ports.outside ()) &&
    decide (0 < decodeSigned mass) &&
    PEJ3MultiplyTM.slots.all (fun i => (cfg.stk (.inl i)).isEmpty) &&
    cfg.var.1.isNone && cfg.var.2.isNone
  return (ticks,decodeSigned den,decodeSigned bits,out.grid,out.words.map decodeSigned,
    value mass.2,good)

def emptyHistory := test 0 0 0 (rawPorts [] Front.Check.unit ⟨Z 8,encode 1⟩
    ⟨Z (-1),encode 2⟩ [Head.Check.noLaneRow])

def tiedRows : List (CacheRow 1 2) :=
  [⟨0,![Z (-1)],![Z (-1),Z 3]⟩,
   ⟨1,![Z (-2)],![(true,[false,false]),Z 0]⟩]

def tied := test 1 2 1 (rawPorts [Front.Check.unit] Front.Check.unit
    ⟨Z 48,encode 1⟩ ⟨Z 3,encode 1⟩ tiedRows)

def boundaryRows : List (CacheRow 1 1) :=
  [⟨0,![Z (-1)],![Z (-1)]⟩,⟨0,![Z 0],![Z 0]⟩]

def cutoff := test 1 1 0 (rawPorts [Front.Check.unit] Front.Check.unit
    ⟨Z 8,encode 1⟩ Front.Check.unit boundaryRows)

#eval emptyHistory
#eval tied

#guard emptyHistory == some (6441,1,0,0,[],2,true)
#guard tied == some (12621,2,0,0,[-1,1],16,true)

/-
Extra high-memory diagnostic in a fresh process after import
#eval CoconutDecember.PEJ3Installed.Front.Whole.Check.cutoff
For D=1, b=1, one score is exactly at -b and uses the degree-eight
Taylor branch. The maximum has zero value. Expect the transition count
21663, D=1, b=1, g=0, output [-1], mass 14833+40320, and true.
-/

end Check
end Whole
end Front
end CoconutDecember.PEJ3Installed

namespace CoconutDecember.PEJ3Installed

open Turing PETagFrames PEJ3PhysicalHorner PEJ3FixedTape
open PEJ3FixedStack.Multiply (Slot Control program)
open PEJ3ScoreTape (Cell Cursor encodeWord encodeRows)
open PEJ3ScoreBitInput (SignedWord)
open PEJ3WeightBitCost (hornerProduct hornerStep normalizedStep)
open PEJ3FixedStack.Physical (Represents)
open RewindTM (Runs)

set_option autoImplicit false
set_option maxHeartbeats 1400000

variable {A L : Type} [Fintype A] [DecidableEq A] [Fintype L]
open scoped Multiply Update Horner Scan Head
open Block (Exec)
open Weight (Ready Parked)
open PEJ3ScoreBitInput (encodeSigned decodeSigned encodeSigned_value)
open PEJ3WeightBitCost (normalizedStep_value)
open PEJ3BitSubtract (value)
open PEJ3ScoreTape (encodeWord_length encodeRows_cons)
open PEJ3FramedHeadBitTime PEJ3FramedHeadBitTime.TapeHead
open PEJ3WeightHornerMeter (generateBelow table table_last)
open PEJ3PhysicalCoeffSeek (coefficientWords tableCursor)
open PEJ3WeightEncode (encode)
open Calc

open scoped Build Shift
open Scan (rowsFront rowsEnd)
open Build (cells cells_cons)
open PEJ3IntegerShift (scanMax maxScore)

open Head (reg)
open Head.Projection (marker common ones)
open PEJ3CacheValueProjection (CacheRow encodeRecord cacheCells)
open PEJ3BirthValueTape (encodeBirth)
open PEJ3CacheRoundCodes (RationalWord encodeRational)
open PEJ3KeyDotToFirstPass (cache_keyNumerator_of_rep)
open Function (update)

namespace Meter

/-- Charge the branch actually taken, one unit for each primitive
(including a peek, a register update, a jump or a halt). A finite
label can contain several primitives. -/
def ops (q : Instruction A L) (v : Register) (s : ∀ j : Key A, List (Sym j)) : Nat :=
  match q with
  | .push j f r => 1+ops r v (update s j (f v::s j))
  | .pop j f r => 1+ops r (f v (s j).head?) (update s j (s j).tail)
  | .peek j f r => 1+ops r (f v (s j).head?) s
  | .load f r => 1+ops r (f v) s
  | .branch f u w => 1+(if f v then ops u v s else ops w v s)
  | .goto _ | .halt => 1

def depth : Instruction A L → Nat
  | .push _ _ r | .pop _ _ r | .peek _ _ r | .load _ r => 1+depth r
  | .branch _ u w => 1+max (depth u) (depth w)
  | .goto _ | .halt => 1

omit [Fintype A] [Fintype L] in
theorem charged (q : Instruction A L) (v : Register) (s : ∀ j : Key A, List (Sym j)) :
    1 ≤ ops q v s ∧ ops q v s ≤ depth q := by
  induction q generalizing v s with
  | goto | halt => exact ⟨le_rfl,le_rfl⟩
  | push j f r ih | pop j f r ih | peek j f r ih | load f r ih =>
    rw [ops,depth]
    exact ⟨Nat.le_add_right ..,Nat.add_le_add_left (ih _ _).2 _⟩
  | branch f u w ih ik =>
    rw [ops,depth]
    refine ⟨Nat.le_add_right ..,Nat.add_le_add_left ?_ _⟩
    split
    · exact (ih _ _).2.trans (le_max_left _ _)
    · exact (ik _ _).2.trans (le_max_right _ _)

omit [Fintype A] [Fintype L] in
theorem growth (q : Instruction A L) (v : Register) (s : ∀ j : Key A, List (Sym j)) (j : Key A) :
    ((TM2.stepAux q v s).stk j).length ≤ (s j).length + ops q v s := by
  induction q generalizing v s with
  | goto | halt => exact Nat.le_add_right _ _
  | push i f r ih =>
    rw [ops,TM2.stepAux,← add_assoc]
    refine (ih _ _).trans (Nat.add_le_add_right ?_ _)
    by_cases h : j = i
    · subst j; rw [Function.update_self,List.length_cons]
    · rw [Function.update_of_ne h]; exact Nat.le_succ _
  | pop i f r ih =>
    rw [ops,TM2.stepAux,← add_assoc]
    refine (ih _ _).trans (Nat.add_le_add_right ?_ _)
    by_cases h : j = i
    · subst j; rw [Function.update_self,List.length_tail]; omega
    · rw [Function.update_of_ne h]; exact Nat.le_succ _
  | peek i f r ih | load f r ih =>
    rw [ops,TM2.stepAux,← add_assoc]
    exact (ih _ _).trans (Nat.add_le_add_right (Nat.le_succ _) _)
  | branch f u w ih ik =>
    rw [ops,TM2.stepAux,← add_assoc]
    cases flag : f v
    · exact (ik _ _).trans (Nat.add_le_add_right (Nat.le_succ _) _)
    · exact (ih _ _).trans (Nat.add_le_add_right (Nat.le_succ _) _)

def longest (t : Table A L) : Nat := Finset.univ.sup (fun l => depth (t.code l))

def here (t : Table A L) (s : (machine t).Cfg) :=
  match s.l with
  | none => 0
  | some i => ops (t.code i) s.var s.stk

def cost (t : Table A L) : Nat → (machine t).Cfg → Nat
  | 0,_ => 0
  | n+1,s =>
    match (machine t).step s with
    | none => 0
    | some m => here t s+cost t n m

variable {t : Table A L} {x m y : (machine t).Cfg} {i : Nat}

theorem tick (h : (machine t).step x = some m) :
    1 ≤ here t x ∧ here t x ≤ longest t ∧
    ∀ j : Key A, (m.stk j).length ≤ (x.stk j).length + here t x := by
  obtain ⟨(_ | l),v,s⟩ := x
  · cases h
  · change some (TM2.stepAux (t.code l) v s) = some m at h
    cases Option.some.inj h
    have z := charged (t.code l) v s
    exact ⟨z.1,z.2.trans (Finset.le_sup (f := fun j => depth (t.code j)) (Finset.mem_univ _)),
      growth (t.code l) v s⟩

theorem trace (h : Runs (machine t).step x y i) :
    i ≤ cost t i x ∧ cost t i x ≤ i*longest t ∧
    ∀ j : Key A, (y.stk j).length ≤ (x.stk j).length + cost t i x := by
  induction i generalizing x with
  | zero =>
    change some x = some y at h
    cases Option.some.inj h
    simp [cost]
  | succ i ih =>
    let next := fun z : Option (machine t).Cfg => z.bind (machine t).step
    change next^[i+1] (some x) = _ at h
    rw [Function.iterate_succ_apply] at h
    change next^[i] ((machine t).step x) = _ at h
    cases e : (machine t).step x with
    | none =>
      rw [e,Function.iterate_fixed (show next none = none from rfl)] at h
      contradiction
    | some m =>
      rw [e] at h
      obtain ⟨low,hi,g⟩ := tick e
      obtain ⟨left,right,w⟩ := ih h
      simp only [cost,e,Nat.succ_mul]
      exact ⟨by omega,by omega,fun j => (w j).trans (by have := g j; omega)⟩

theorem stack {p : Block A} {a b : File A} (e : p.Exec a b i) (j : Address A) :
    (b j).length ≤ (a j).length + i*longest p.standalone := by
  obtain ⟨n,pay,h⟩ := e.standalone
  obtain ⟨_,hi,size⟩ := trace h
  exact (size (.inr j)).trans (Nat.add_le_add_left (hi.trans (Nat.mul_le_mul_right _ pay)) _)

#print axioms trace
#print axioms stack
end Meter


namespace Wipe
open Block (atom loop)
variable {x : File A} {i : Address A} {n : Nat}

def pop (i : Address A) : Block A := atom (.pop i (.jump ()))
def clearOne (i : Address A) : Block A := loop i Option.isSome (pop i)

theorem clearOne_exec (xs : List Cell) (s : x i = xs) :
    (clearOne i).Exec x (update x i []) (2*xs.length+1) := by
  induction xs generalizing x with
  | nil =>
    rw [List.length_nil,← s,Function.update_eq_self]
    exact Block.exit_loop (x := x) (key := i) (test := Option.isSome) _ (by rw [s]; rfl)
  | cons c cs ih =>
    have one : (pop i).Exec x (update x i cs) 1 := by
      apply Move.atom_of
      simp only [PETaggedPortsTM.Pulse.eval,s,List.tail_cons]
    have tail := ih (x := update x i cs) (Function.update_self ..)
    rw [Function.update_idem] at tail
    exact (one.iterate tail (by rw [s]; rfl)).weaken (by simp; omega)

def all : List (Address A) → Block A
  | [] => Calc.skip
  | i::xs => (clearOne i).thenDo (all xs)

def present (i : Address A) (xs : List (Address A)) : Bool :=
  xs.any (fun q => decide (i = q))

omit [Fintype A] in
theorem present_iff (i : Address A) (xs : List (Address A)) : present i xs = true ↔ i ∈ xs := by
  simp [present]

def cleared (x : File A) (xs : List (Address A)) : File A :=
  fun i => if present i xs then [] else x i

omit [Fintype A] in
theorem clear_tail (x : File A) (i : Address A) (xs : List (Address A)) :
    cleared (update x i []) xs = cleared x (i::xs) := by
  funext j
  by_cases eq : j = i
  · subst j
    have yes := (present_iff i (i::xs)).2 (List.mem_cons_self ..)
    rw [cleared,cleared,Function.update_self,if_pos yes]
    cases present i xs <;> rfl
  · simp only [cleared,present,List.any_cons,decide_eq_false eq,Bool.false_or,Function.update_of_ne eq]

def charge (count size : Nat) := count*(2*size+1)+1

theorem all_exec (xs : List (Address A)) (h : ∀ i ∈ xs, (x i).length ≤ n) :
    (all xs).Exec x (cleared x xs) (charge xs.length n) := by
  induction xs generalizing x with
  | nil =>
    rw [show cleared x [] = x from by funext j; simp [cleared,present]]
    rw [charge,List.length_nil,zero_mul,zero_add]
    exact Block.atom_exec (.jump ()) x
  | cons i xs ih =>
    have first := clearOne_exec (i := i) (x i) (x := x) rfl
    have tail := ih (x := update x i []) (by
      intro j hj
      by_cases eq : j = i
      · subst j; simp
      · rw [Function.update_of_ne eq]
        exact h _ (List.mem_cons_of_mem _ hj))
    rw [clear_tail] at tail
    refine (first.thenDo tail).weaken ?_
    have head := h i (List.mem_cons_self ..)
    rw [charge,charge,List.length_cons,Nat.succ_mul xs.length]
    omega

#print axioms all_exec
end Wipe

namespace Front.Whole.Reuse

open scoped Front
open Head.Prepared (Result)
open Threshold (expBits gridBits)
variable {n k d B C J : Nat} {f : FramedInput n k d} {t v : RationalWord}
variable {p : Ports A} {h : Fields f t v B J C} {y : Bank A} {r : Result}

def both (q : Tape ⊕ Aux A) : List (Address (Aux A)) := [(q,false),(q,true)]

def scratch : List (Address (Aux A)) :=
  ((origins (A := A)).map Prod.fst ++ ([.inl .source,.inr marks,.inr grid,.inr (reg .values),
    .inr Shift.out,.inr Head.weights,.inr raw] : List (Tape ⊕ Aux A))).flatMap both

def owned : Tape ⊕ Aux A → Bool
  | .inr (.inr (.inl .cache)) | .inr (.inr (.inl .output)) => false
  | .inr (.inr (.inr (.inr (.inr (.inl i))))) =>
    match i with
    | .query | .scale | .tol | .bound => false
    | _ => true
  | .inr (.inr (.inr (.inr (.inr (.inr _))))) => false
  | _ => true

set_option maxRecDepth 5000 in
set_option maxHeartbeats 5000000 in
omit [Fintype A] in
theorem listed (q : Tape ⊕ Aux A) (b : Bool) : (q,b) ∈ scratch ↔ owned q = true := by
  rw [← Wipe.present_iff]
  suffices e : Wipe.present (q,b) scratch = owned q by rw [e]
  rcases q with i | s | r | c | w | t | z
  · cases i <;> cases b <;> rfl
  · cases s <;> cases b <;> rfl
  · cases r <;> cases b <;> rfl
  · cases c <;> cases b <;> rfl
  · cases w <;> cases b <;> rfl
  · cases t <;> cases b <;> rfl
  · cases b <;> rfl

omit [Fintype A] [DecidableEq A] in
theorem clean (p : Ports A) (q : Tape ⊕ Aux A) (b : Bool) (e : owned q = true) :
    file (p.bank false) (work false) (q,b) = [] := by
  rcases q with i | s | r | c | w | t | z
  · cases i <;> cases b <;> rfl
  · cases s <;> cases b <;> rfl
  · cases r <;> cases b <;> first | rfl | cases e
  · cases c <;> cases b <;> rfl
  · cases w <;> cases b <;> rfl
  · cases t <;> cases b <;> first | rfl | cases e
  · cases e

def back (p : Ports A) (g : Nat) (words : List SignedWord) : Bank A :=
  update (p.bank false) (reg .output) (Head.Lanes.front g words p.tail)

omit [Fintype A] in
theorem clean_back (p : Ports A) (g : Nat) (words : List SignedWord)
    (q : Tape ⊕ Aux A) (b : Bool) (e : owned q = true) :
    file (back p g words) (work false) (q,b) = [] := by
  have eq := clean p q b e
  cases q with
  | inl => exact eq
  | inr i =>
    have ne : i ≠ reg .output := by intro a; subst i; cases e
    rw [file,back,Function.update_of_ne ne]
    exact eq

omit [Fintype A] in
theorem kept (s : Reads p f t v) (e : Receipt h p y r) (i : Aux A)
    (ne : owned (.inr i) = false) :
    y i = back p (gridBits d t) r.out i := by
  rcases i with i | i | i | i | i | i
  · cases ne
  · cases i <;> first | exact e.output | exact e.cache.trans s.cache.symm | cases ne
  · cases ne
  · cases ne
  · cases i <;> first | exact e.query | exact e.scale | exact e.tol | exact e.range | cases ne
  · exact e.outside i

omit [Fintype A] in
theorem restored (s : Reads p f t v) (e : Receipt h p y r) :
    Wipe.cleared (file y r.last) scratch = file (back p (gridBits d t) r.out) (work false) := by
  funext ⟨q,b⟩
  simp only [Wipe.cleared,Wipe.present_iff,listed]
  cases eq : owned q
  · rw [if_neg (by decide)]
    cases q with
    | inl _ => cases eq
    | inr i => rw [file,kept s e _ eq]; rfl
  · rw [if_pos rfl]
    exact (clean_back _ _ _ _ _ eq).symm

#print axioms restored


def wipe : Block (Aux A) := Wipe.all scratch

def program (k d : Nat) : Block (Aux A) := (Whole.program k d).thenDo wipe

/-- The bound is read from the fixed isolated code, even on a larger
installation. It is independent of the caller's other labels. -/
def speed (A : Type) [Fintype A] [DecidableEq A] (k d : Nat) :=
  Meter.longest (Whole.program (A := A) k d).standalone

def time (A : Type) [Fintype A] [DecidableEq A] (h : Fields f t v B J C) :=
  Wipe.charge 92 (total h*speed A k d)

def coefficient (A : Type) [Fintype A] [DecidableEq A] (k d C : Nat) :=
  let H := rate k d C
  H + Wipe.charge 92 (H*speed A k d)

theorem wipe_exec (s : Reads p f t v) (e : Receipt h p y r)
    (first : (Whole.program k d).Exec (file (p.bank false) (work false)) (file y r.last) (total h)) :
    wipe.Exec (file y r.last) (file (back p (gridBits d t) r.out) (work false)) (time A h) := by
  rw [← restored s e]
  apply Wipe.all_exec scratch
  rintro ⟨q,b⟩ pos
  have u := Meter.stack first (q,b)
  rw [clean p q b ((listed q b).mp pos),List.length_nil,zero_add] at u
  exact u

theorem bound (A : Type) [Fintype A] [DecidableEq A] (h : Fields f t v B J C) :
    total h + time A h ≤ coefficient A k d C * localTime J B := by
  have le := row_bound h
  have l : 1 ≤ localTime J B :=
    (one_le_mul_of_one_le_of_one_le h.widths.hJ (one_le_pow₀ h.pos)).trans
      (Nat.le_add_right _ _)
  have cap := Nat.mul_le_mul_right (speed A k d) le
  rw [mul_right_comm _ (localTime J B) _] at cap
  unfold time coefficient Wipe.charge
  dsimp only
  simp only [add_mul,mul_assoc 92,mul_assoc 2,one_mul]
  omega

/-- A total-call certificate with the real boundary between result
production and scratch reclamation. The caller gets the same four
rational ports and cache, an output at its header, empty native slots,
empty internal working cursors and the exact outside bank. -/
theorem runs (h : Fields f t v B J C) (s : Reads p f t v)
    (tab : Table (Aux A) L) (pc : (program (A := A) k d).Label ↪ L) (ret : L)
    (put : (program k d).Installed tab pc ret) :
    let src := atPC tab (pc (program k d).entry) (p.bank false) (work false)
    ∃ (y : Bank A) (r : Result) (i j : Nat),
      let mid := atPC tab (pc (.inr wipe.entry)) y r.last
      let dst := atPC tab ret (back p (gridBits d t) r.out) (work false)
      Receipt h p y r ∧ i ≤ total h ∧ j ≤ time A h ∧
      Runs (machine tab).step src mid i ∧ Runs (machine tab).step mid dst j ∧
      Runs (machine tab).step src dst (i+j) ∧
      i+j ≤ coefficient A k d C * (J*B^5+J^3*B^4) ∧
      i+j ≤ Meter.cost tab (i+j) src ∧
      Meter.cost tab (i+j) src ≤
        coefficient A k d C * Meter.longest tab * (J*B^5+J^3*B^4) := by
  obtain ⟨y,r,e,first⟩ := Whole.exec h s
  have clean := wipe_exec s e first
  obtain ⟨i,hi,run⟩ := first L tab (Function.Embedding.inl.trans pc) (pc (.inr wipe.entry))
    (fun l => put (.inl l))
  obtain ⟨j,hj,fin⟩ := clean L tab (Function.Embedding.inr.trans pc) ret (fun l => put (.inr l))
  rw [point_file,point_file] at run fin
  have whole := seq run fin
  have paid := (Nat.add_le_add hi hj).trans (bound A h)
  obtain ⟨low,up,_⟩ := Meter.trace whole
  refine ⟨y,r,i,j,e,hi,hj,run,fin,whole,paid,low,up.trans ?_⟩
  rw [mul_right_comm]
  exact Nat.mul_le_mul_right _ paid

#print axioms wipe_exec
#print axioms bound
#print axioms runs


/-- Local frame size, defined even when no PE-wide bit estimate
has yet been established for the input-producing subroutines. The
count uses the inclusive cardinality. Frame suffixes are never scanned. -/
def measure (f : FramedInput n k d) (t v : RationalWord) :=
  let fixed := max (max 1 (Nat.clog 2 (n+1)))
    (max (max t.numerator.2.length t.denominator.length)
      (max v.numerator.2.length v.denominator.length))
  let query := max (max f.scaleNum.2.length f.scaleDen.length)
    (Finset.univ.sup (fun i => max (f.numerators i).2.length (f.denominators i).length))
  let rows := Finset.univ.sup (fun i => max (f.birth i)
    (max (Finset.univ.sup (fun l => ((f.rows i).keys l).2.length))
      (Finset.univ.sup (fun l => ((f.rows i).values l).2.length))))
  max fixed (max query rows)

theorem measure_le (f : FramedInput n k d) (t v : RationalWord) (B : Nat) :
    measure f t v ≤ B ↔
      ((1 ≤ B ∧ n+1 ≤ 2^B) ∧
        (t.numerator.2.length ≤ B ∧ t.denominator.length ≤ B) ∧
        v.numerator.2.length ≤ B ∧ v.denominator.length ≤ B) ∧
      ((f.scaleNum.2.length ≤ B ∧ f.scaleDen.length ≤ B) ∧
        ∀ i, (f.numerators i).2.length ≤ B ∧ (f.denominators i).length ≤ B) ∧
      ∀ i, f.birth i ≤ B ∧ (∀ l, ((f.rows i).keys l).2.length ≤ B) ∧
        ∀ l, ((f.rows i).values l).2.length ≤ B := by
  simp only [measure,max_le_iff,Nat.clog_le_iff_le_pow (by decide : 1 < 2),
    Finset.sup_le_iff,Finset.mem_univ,forall_const]

theorem measure_bound (h : Fields f t v B J C) : measure f t v ≤ (1+C)*B := by
  have le : C*B ≤ (1+C)*B := Nat.mul_le_mul_right _ (Nat.le_add_left ..)
  have pos : B ≤ (1+C)*B := Nat.le_mul_of_pos_left _ (by omega)
  exact (measure_le ..).mpr
    ⟨⟨⟨h.pos.trans pos,h.rows.trans (h.log.trans (Nat.pow_le_pow_right (by decide) pos))⟩,
      ⟨h.tnSize.trans le,h.tdSize.trans le⟩,h.vnSize.trans le,h.vdSize.trans le⟩,
     ⟨⟨h.sn.trans le,h.sd.trans le⟩,fun i => ⟨(h.num i).trans le,(h.den i).trans le⟩⟩,
     fun i => ⟨(h.birth i).trans le,fun l => (h.key i l).trans le,fun l => (h.val i l).trans le⟩⟩

/-- The two positive denominators and the positive tolerance suffice.
The width parameters are consequences of the given finite words. -/
structure Valid (t v : RationalWord) : Prop where
  pos : 0 < t.getValue
  td : 0 < value t.denominator
  vd : 0 < value v.denominator

theorem Valid.fields (vld : Valid t v) (f : FramedInput n k d) :
    Fields f t v (measure f t v) (n+1) 1 := by
  obtain ⟨⟨⟨u,l⟩,⟨tn,td⟩,vn,vd⟩,⟨⟨sn,sd⟩,q⟩,rows⟩ := (measure_le f t v _).mp le_rfl
  refine ⟨u,le_rfl,l,vld.pos,vld.td,vld.vd,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> rw [one_mul]
  · exact tn
  · exact td
  · exact vn
  · exact vd
  · exact fun i => (q i).1
  · exact fun i => (q i).2
  · exact sn
  · exact sd
  · exact fun i => (rows i).1
  · exact fun i => (rows i).2.1
  · exact fun i => (rows i).2.2

#print axioms measure_bound
#print axioms Valid.fields


def stopped (tab : Table (Aux A) L) (a : Bank A) : (machine tab).Cfg :=
  ⟨none,(none,none),memory tab a (work false)⟩

theorem halt (code : Block (Aux A)) (a : Bank A) :
    Runs (machine code.standalone).step
      (atPC code.standalone (.inr ()) a (work false)) (stopped code.standalone a) 1 ∧
    (machine code.standalone).step (stopped code.standalone a) = none := ⟨rfl,rfl⟩

/-- Isolated use. After the last scratch pop the actual return label
executes halt, separately charged. The intermediate configuration in
the first Runs is the one whose mass and frame are in the receipt. -/
theorem standalone (h : Fields f t v B J C) (s : Reads p f t v) :
    let code := program (A := A) k d
    let tab := code.standalone
    let src := atPC tab tab.start (p.bank false) (work false)
    ∃ (y : Bank A) (r : Result) (i j : Nat),
      let mid := atPC tab (code.liftPC (.inr wipe.entry)) y r.last
      let dst := stopped tab (back p (gridBits d t) r.out)
      Receipt h p y r ∧ Runs (machine tab).step src mid i ∧
      Runs (machine tab).step mid dst (j+1) ∧ Runs (machine tab).step src dst (i+j+1) ∧
      (machine tab).step dst = none ∧
      i+j+1 ≤ (coefficient A k d C+1)*localTime J B ∧
      i+j+1 ≤ Meter.cost tab (i+j+1) src ∧
      Meter.cost tab (i+j+1) src ≤
        ((coefficient A k d C+1)*Meter.longest tab)*localTime J B := by
  let code := program (A := A) k d
  obtain ⟨y,r,i,j,e,_,_,first,second,all,cost,_⟩ :=
    runs h s _ _ _ code.standalone_installed
  obtain ⟨stop,dead⟩ := halt code (back p (gridBits d t) r.out)
  have last := seq all stop
  have one : 1 ≤ localTime J B :=
    (one_le_mul_of_one_le_of_one_le h.widths.hJ (one_le_pow₀ h.pos)).trans (Nat.le_add_right _ _)
  have paid : i+j+1 ≤ (coefficient A k d C+1)*localTime J B := by
    rw [add_mul,one_mul]
    exact Nat.add_le_add cost one
  obtain ⟨lo,hi,_⟩ := Meter.trace last
  refine ⟨y,r,i,j,e,first,seq second stop,last,dead,paid,lo,hi.trans ?_⟩
  rw [mul_right_comm]
  exact Nat.mul_le_mul_right _ paid

/-- Totality from the represented input itself. The same finite
program works for every number of cache rows and every positive
rational tolerance. No bound, fuel or success condition is an input. -/
theorem from_frames (k d : Nat) (p : Ports A) {f : FramedInput n k d}
    (s : Reads p f t v) (valid : Valid t v) :
    let tab := (program (A := A) k d).standalone
    let src := atPC tab tab.start (p.bank false) (work false)
    ∃ (out : List SignedWord) (ticks : Nat),
      let dst := stopped tab (back p (gridBits d t) out)
      out.length = d ∧ out.map (Head.Lanes.readout (gridBits d t)) =
        List.ofFn (Head.Prepared.prescribed f t.getValue v.getValue) ∧
      Runs (machine tab).step src dst ticks ∧ (machine tab).step dst = none ∧
      ticks ≤ (coefficient A k d 1+1)*localTime (n+1) (measure f t v) ∧
      ticks ≤ Meter.cost tab ticks src ∧
      Meter.cost tab ticks src ≤ ((coefficient A k d 1+1)*Meter.longest tab)*
        localTime (n+1) (measure f t v) := by
  obtain ⟨_,r,i,j,e,_,_,run,dead,paid,lo,hi⟩ := standalone (valid.fields f) s
  exact ⟨r.out,i+j+1,e.length,e.value,run,dead,paid,lo,hi⟩

#print axioms halt
#print axioms standalone
#print axioms from_frames


/-- Caller form. The five arguments for the layer packet are
returned in order. No intermediate state needs to be guessed or
passed on by the caller. S can be the actual window bit parameter. -/
theorem installed (h : Fields f t v B J C) (s : Reads p f t v)
    {R S : Nat} (le : B ≤ R*S) (tab : Table (Aux A) L)
    (pc : (program (A := A) k d).Label ↪ L) (ret : L)
    (put : (program k d).Installed tab pc ret) :
    ∃ (words : List SignedWord) (ticks : Nat),
      let g := gridBits d t
      let a := back p g words
      words.length = d ∧
      a (reg .output) = ⟨[],(encodeBirth g++encodeRows words)++
        .endRows::p.tail.drop ((encodeBirth g++encodeRows words).length+1)⟩ ∧
      (∀ w ∈ words, w.2.length ≤ 3*((h.window.c+2*field d C)*B^2)+(n+1)+g+1) ∧
      words.map (fun w => (decodeSigned w : ℚ)/2^g) =
        List.ofFn (J3.rationalHead J2.rationalExp t.getValue v.getValue
          (fun j => f.scale * J3.rationalDot f.query (f.stored j).key)
          (fun j => (f.stored j).value)) ∧
      g ≤ field d C*B ∧
      ticks ≤ (coefficient A k d C*(R^5+R^4))*(J*S^5+J^3*S^4) ∧
      Runs (machine tab).step
        (atPC tab (pc (program k d).entry) (p.bank false) (work false))
        (atPC tab ret a (work false)) ticks := by
  obtain ⟨_,r,i,j,e,_,_,_,_,run,paid,_⟩ := runs h s tab pc ret put
  refine ⟨r.out,i+j,e.length,?_,e.width,e.value,h.widths.grid,?_,run⟩
  · rw [back,Function.update_self]; rfl
  · rw [mul_assoc]
    exact paid.trans (Nat.mul_le_mul_left _ (rescale le))

#print axioms installed


namespace Check
open Head.Check (get parkedWord old)
open Whole.Check (rawPorts tiedRows)

def stopAtWipe (k d : Nat) : (program (A := Unit) k d).Label ⊕ Unit → Bool
  | .inl (.inr _) => true
  | _ => false

/-- Check both parts on one installed table. Inspect the intermediate
configuration for the actual cumulative mass, then resume it directly.
The second counter also checks the pop, test and jump accounting. -/
def cleanRun (k d : Nat) (p : Ports Unit) :
    Option (Nat × Nat × Nat × List Int × Nat × Bool) := do
  let tab := (program (A := Unit) k d).standalone
  let (i,mid) ← observe tab (stopAtWipe k d) 70000 0
    (atPC tab tab.start (p.bank false) (work false))
  let (j,done) ← observe tab (fun | .inr () => true | _ => false) 70000 0 mid
  let off ← (machine tab).step done
  let mass ← parkedWord (get (t := tab) mid (.inr (reg .mass)))
  let read := fun w => get (t := tab) off (.inr w)
  let out ← PEJ3FramedHeadBitTime.Output.readFrame d (read (reg .output))
  let n := (scratch (A := Unit)).foldl (fun n q => n+(mid.stk (.inr q)).length) 0
  let eq := off.l.isNone && ((machine tab).step off).isNone &&
    scratch.all (fun q => (off.stk (.inr q)).isEmpty) && decide (j = 2*n+93) &&
    decide (get (t := tab) mid (.inr (reg .output)) = read (reg .output)) &&
    decide (read (reg .output) = Head.Lanes.front out.grid out.words p.tail) &&
    decide (read cache = p.cache) && decide (read (pin .query) = p.query) &&
    decide (read (pin .scale) = p.scale) && decide (read (pin .tol) = p.tol) &&
    decide (read (pin .bound) = p.range) && decide (read (ext ()) = p.outside ()) &&
    PEJ3MultiplyTM.slots.all (fun s => (off.stk (.inl s)).isEmpty) &&
    off.var.1.isNone && off.var.2.isNone
  return (i,j,n,out.words.map decodeSigned,value mass.2,eq)

def examplePorts := rawPorts [Front.Check.unit] Front.Check.unit
  ⟨Z 48,encode 1⟩ ⟨Z 3,encode 1⟩ tiedRows

def checked := cleanRun 1 2 examplePorts

#eval checked

#guard checked == some (12621,743,325,[-1,1],16,true)

open PEJ3CacheBirthWrite (decodeAt)

/-- The same two mixed-grid rows as in the interpreter test, now
bound to their exact rational meanings for a kernel-level instance.
This tests evaluation of the supplied range parameter, not whether
that parameter was chosen as an upper norm bound. -/
def history : Fin 2 → CacheRow 1 2 :=
  ![⟨0,![Z (-1)],![Z (-1),Z 3]⟩,⟨1,![Z (-2)],![(true,[false,false]),Z 0]⟩]

def framePair (rows : Fin 2 → CacheRow 1 d) : FramedInput 1 1 d where
  query := fun _ => 1
  scale := 1
  stored := fun i => ⟨fun l => decodeAt (rows i).birth ((rows i).keys l),
    fun l => decodeAt (rows i).birth ((rows i).values l)⟩
  birth := fun i => (rows i).birth
  rows := rows
  numerators := fun _ => Z 1
  denominators := fun _ => encode 1
  scaleNum := Z 1
  scaleDen := encode 1
  cacheTail := old
  numPast := []
  numTail := []
  factorPast := []
  factorTail := []
  scalePast := []
  scaleTail := []
  represented := fun _ => ⟨rfl,fun _ => rfl,fun _ => rfl⟩
  queryNum_value := fun _ => rfl
  queryDen_value := fun _ => rfl
  scaleNum_value := rfl
  scaleDen_value := rfl

def instanceInput := framePair history

def tolerance : RationalWord := ⟨Z 48,encode 1⟩
def rangeWord : RationalWord := ⟨Z 3,encode 1⟩

theorem input_ok : Reads examplePorts instanceInput tolerance rangeWord :=
  ⟨⟨old,rfl⟩,⟨Head.Check.past,rfl⟩,⟨old,rfl⟩,⟨Head.Check.past,rfl⟩,rfl⟩

theorem valid : Valid tolerance rangeWord := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem index : gridBits 2 tolerance = 0 ∧ expBits 2 tolerance rangeWord = 0 := by decide +kernel

theorem mass : ((scoreWeightWords instanceInput 0).map value).sum = 16 := by decide +kernel

theorem answer : List.ofFn (Head.Prepared.prescribed instanceInput
    tolerance.getValue rangeWord.getValue) = [(-1 : ℚ),1] := by decide +kernel


/-- No interpreter premise. The displayed mass actually occurs
on the intermediate tape of this same run. The literal tick counts
are checked separately by the diagnostic above. -/
theorem certified :
    let code := program (A := Unit) 1 2
    let tab := code.standalone
    let src := atPC tab tab.start (examplePorts.bank false) (work false)
    ∃ (y : Bank Unit) (r : Result) (i j : Nat),
      let mid := atPC tab (code.liftPC (.inr wipe.entry)) y r.last
      let dst := stopped tab (back examplePorts 0 r.out)
      y (reg .mass) = Drive.atOrigin (false,r.den) [] [] ∧
      value r.den = 16 ∧
      y (reg .output) = Head.Lanes.front 0 r.out examplePorts.tail ∧
      r.out.map (Head.Lanes.readout 0) = [(-1 : ℚ),1] ∧
      Runs (machine tab).step src mid i ∧ Runs (machine tab).step mid dst (j+1) ∧
      Runs (machine tab).step src dst (i+j+1) ∧ (machine tab).step dst = none := by
  obtain ⟨y,r,i,j,e,first,last,run,dead,_⟩ := standalone (valid.fields instanceInput) input_ok
  have eq := e.eq
  have vals := e.value
  have loc := e.output
  rw [index.2] at eq
  rw [index.1] at vals loc last run dead
  exact ⟨y,r,i,j,e.mass,eq.trans mass,loc,vals.trans answer,first,last,run,dead⟩

#print axioms input_ok
#print axioms valid
#print axioms index
#print axioms mass
#print axioms answer
#print axioms certified

/-- At exactly -b the Taylor branch is included. Its numerator
and the maximum row's unit numerator are different and both nonzero. -/
def edgeRows : Fin 2 → CacheRow 1 1 :=
  ![⟨0,![Z (-1)],![Z (-1)]⟩,⟨0,![Z 0],![Z 0]⟩]

def edge := framePair edgeRows

def eight : RationalWord := ⟨Z 8,encode 1⟩

def edgePorts := rawPorts [Front.Check.unit] Front.Check.unit eight
  Front.Check.unit Whole.Check.boundaryRows

theorem edge_ok : Reads edgePorts edge eight Front.Check.unit :=
  ⟨⟨old,rfl⟩,⟨Head.Check.past,rfl⟩,⟨old,rfl⟩,⟨Head.Check.past,rfl⟩,rfl⟩

theorem edge_valid : Valid eight Front.Check.unit := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem edge_index :
    gridBits 1 eight = 0 ∧ expBits 2 eight Front.Check.unit = 1 ∧
    edge.scoreGrid.denominator = 1 ∧ edge.scoreGrid.shifted 0 = -1 ∧
    edge.scoreGrid.shifted 1 = 0 := by decide +kernel

theorem edge_mass : (scoreWeightWords edge 1).map value = [14833,40320] := by decide +kernel

theorem edge_answer : List.ofFn (Head.Prepared.prescribed edge
    eight.getValue Front.Check.unit.getValue) = [(-1 : ℚ)] := by decide +kernel

theorem edge_certified :
    let code := program (A := Unit) 1 1
    let tab := code.standalone
    let src := atPC tab tab.start (edgePorts.bank false) (work false)
    ∃ (y : Bank Unit) (r : Result) (i j : Nat),
      let mid := atPC tab (code.liftPC (.inr wipe.entry)) y r.last
      let dst := stopped tab (back edgePorts 0 r.out)
      y (reg .mass) = Drive.atOrigin (false,r.den) [] [] ∧
      value r.den = 55153 ∧
      y (reg .output) = Head.Lanes.front 0 r.out edgePorts.tail ∧
      r.out.map (Head.Lanes.readout 0) = [(-1 : ℚ)] ∧
      Runs (machine tab).step src mid i ∧ Runs (machine tab).step mid dst (j+1) ∧
      Runs (machine tab).step src dst (i+j+1) ∧ (machine tab).step dst = none := by
  obtain ⟨y,r,i,j,e,first,last,run,dead,_⟩ := standalone (edge_valid.fields edge) edge_ok
  have eq := e.eq
  have vals := e.value
  have loc := e.output
  rw [edge_index.2.1,edge_mass] at eq
  rw [edge_index.1] at vals loc last run dead
  exact ⟨y,r,i,j,e.mass,eq,loc,vals.trans edge_answer,first,last,run,dead⟩

#print axioms edge_index
#print axioms edge_mass
#print axioms edge_answer
#print axioms edge_certified

end Check
end Front.Whole.Reuse
end CoconutDecember.PEJ3Installed
