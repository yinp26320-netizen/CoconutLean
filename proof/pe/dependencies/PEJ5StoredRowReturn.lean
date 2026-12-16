import PEJ5WindowMachineTime

/-! J.5(4), J.6 and the inclusive observation rule (2.5), 145-page text.

The installed row-return block starts with the current hidden frame on
the right stack. Its input event is the prompt token, with EOS retained
for feedback. It restores the source and places a fresh, complete frame
on the feedback stack. On observed rows the two selected fields flow into
the existing in-table threshold comparator. No selected rational is an
argument to `storedRowReturn_runs`.

Work ports 0–3 are source, backup, field scratch and feedback. The six
comparison ports are separate. The caller allocates the labels and work
ports once and supplies the actual layer result and a stored-width bound.
The countdown gate and next precision dispatch belong to the window loop. -/

namespace CoconutDecember.PEJ5StoredRowReturn

open PEJ5WindowMachineTime Schedule145 EntryMachine StoredFrames
open PEJ3CacheRoundCodes (RationalWord wordCells)
open Turing MachineCost RowPrecisionMachine
open Function (update)

section sign
open PEJ5WindowMachineTime Schedule145 EntryMachine PEJ3CacheRoundCodes Turing MachineCost

variable {A L S : Type} [DecidableEq A]

def staged (p : Fin 6 ↪ Ports A) (bank : Ports A → List Symbol) (word : RationalWord) :=
  Function.update (Function.update bank (p 4) (some word.numerator.1 :: word.numerator.2.map some))
    (p 3) (some false :: word.denominator.map some)

/-- Transfer the numerator sign to port 2 and strip the fixed denominator
tag. The remaining two stacks are already in comparison order. -/
def splitSigns (p : Fin 6 ↪ Ports A) (resume : Labels L) : EntryMachine.Stmt A L S :=
  .pop (p 4) (fun s c => (c,s.2)) <|
    .push (p 2) (fun s => s.1.getD none) <|
      .pop (p 3) (fun s _ => (none,s.2)) (.goto (fun _ => resume))

theorem splitSigns_runs (p : Fin 6 ↪ Ports A) (entry resume : Labels L)
    (table : Labels L → EntryMachine.Stmt A L S) (code : table entry = splitSigns p resume)
    (v : S) (bank : Ports A → List Symbol) (word : RationalWord) :
    Runs (TM2.step table) ⟨some entry,(none,v),staged p bank word⟩
      ⟨some resume,(none,v),Comparison.operands p bank word⟩ 1 := by
  simp only [Runs, Function.iterate_one, Option.bind_some, TM2.step, code, splitSigns,
    TM2.stepAux, staged, Comparison.operands]
  apply congrArg some
  congr 1
  funext k
  by_cases h₃ : k = p 3 <;> by_cases h₄ : k = p 4 <;> by_cases h₂ : k = p 2 <;>
    simp [Function.update_apply, h₃, h₄, h₂, p.injective.eq_iff]

end sign

section event
open PEJ5WindowMachineTime EntryMachine Turing MachineCost

variable {A L S : Type} [DecidableEq A]

/-- Test the two tagged bits of the current event and restore the low bit
before branching. Only the EOS code selects observation. -/
def eventBranch (ev : Ports A) (observe skip : Labels L) : EntryMachine.Stmt A L S :=
  let jump (pc : Labels L) : EntryMachine.Stmt A L S :=
    .load (fun v => (none, v.2)) (.goto (fun _ => pc))
  let high (lo : Bool) : EntryMachine.Stmt A L S :=
    .peek ev (fun v c => (c, v.2))
      (.push ev (fun _ => some lo)
        (.branch (fun v => lo && v.1.join.getD false) (jump observe) (jump skip)))
  .pop ev (fun v c => (c, v.2))
    (.branch (fun v => v.1.join.getD false) (high true) (high false))

theorem eventBranch_runs (ev : Ports A) (entry observe skip : Labels L)
    (table : Labels L → EntryMachine.Stmt A L S) (code : table entry = eventBranch ev observe skip)
    (v : S) (bank : Ports A → List Symbol) (tok : Fin 4) (tail : List Symbol)
    (h : bank ev = RawEvent.tokenCode tok ++ tail) :
    Runs (TM2.step table) ⟨some entry, (none, v), bank⟩
      ⟨some (if tok = 3 then observe else skip), (none, v), bank⟩ 1 := by
  have bits (lo hi : Bool) (tag : bank ev = some lo :: some hi :: tail) :
      TM2.step table ⟨some entry, (none, v), bank⟩ =
        some ⟨some (if lo && hi then observe else skip), (none, v), bank⟩ := by
    cases lo <;> cases hi <;> simp [TM2.step, code, eventBranch, TM2.stepAux, tag]
  have eq : (tok.val.testBit 0 && tok.val.testBit 1) = true ↔ tok = 3 := by
    fin_cases tok <;> decide
  change TM2.step table ⟨some entry, (none, v), bank⟩ = some _
  simpa only [eq] using bits (tok.val.testBit 0) (tok.val.testBit 1) h

end event

/-- The same finite table scans the entire row once for feedback, then
only on observed rows scans for the selected signed numerator and denominator.
In the left summand, the first tag selects the scan and the second selects
a field boundary or the final transfer. The two right labels are the event
test and the one-step split of the two sign cells. -/
abbrev ReturnPC (d : ℕ) := (Option Bool × Option (Fin (2*d+1))) ⊕ Bool

section Code

variable {A L S : Type} {d : ℕ} [DecidableEq A]
variable (u : Fin 4 ↪ Ports A) (p : Fin 6 ↪ Ports A)
  (lab : ReturnPC d ↪ Labels L) (ev : Ports A) (skip cmp : Labels L)

def field (tag : Option Bool) (j : ℕ) : Labels L :=
  lab (.inl (tag,some ⟨min j (2*d),by omega⟩))

def drain (tag : Option Bool) : Labels L := lab (.inl (tag,none))

def target (den : Bool) : Ports A := if den then p 3 else p 4

def afterScan (den : Bool) : Labels L :=
  if den then lab (.inr true) else field lab (some true) 0

/-- The four work ports are the stored right stack, backup, field scratch,
and feedback destination. The source left stack and all cache ports are
outside this work area. -/
def instructions (lane : Fin d) : ReturnPC d → EntryMachine.Stmt A L S
  | .inl (none,some j) =>
    if j.val < 2*d then
      fieldInstruction (u 0) (u 1) (u 3) (field lab none j.val) (field lab none (j.val+1)) false
    else FeedbackCopy.seed (u 0) (u 3) (drain lab none)
  | .inl (none,none) =>
    FeedbackCopy.replay (u 0) (u 1) (u 3) (drain lab none) (lab (.inr false))
  | .inl (some den,some j) =>
    if j.val < 2*d then
      fieldInstruction (u 0) (u 1) (u 2) (field lab (some den) j.val)
        (field lab (some den) (j.val+1)) (decide (j.val = 2*lane.val + if den then 1 else 0))
    else reverseInstruction (u 1) (u 0) (field lab (some den) (2*d)) (drain lab (some den))
  | .inl (some den,none) =>
    reverseInstruction (u 2) (target p den) (drain lab (some den)) (afterScan lab den)
  | .inr false => eventBranch ev (field lab (some false) 0) skip
  | .inr true => splitSigns p cmp

def Installed (lane : Fin d) (table : Labels L → EntryMachine.Stmt A L S) : Prop :=
  ∀ j, table (lab j) = instructions u p lab ev skip cmp lane j

theorem fieldCount (w : Fin d → RationalWord) :
    ((List.ofFn w).flatMap rationalFields).length = 2*d := by
  have aux (l : List RationalWord) : (l.flatMap rationalFields).length = 2*l.length := by
    induction l with
    | nil => rfl
    | cons a l ih => simp [rationalFields,ih]; omega
  simpa using aux (List.ofFn w)

theorem copy_run (lane : Fin d) (table : Labels L → EntryMachine.Stmt A L S)
    (code : Installed u p lab ev skip cmp lane table)
    (v : S) (bank : Ports A → List Symbol) (words : Fin d → RationalWord)
    (tail : List Symbol) (hsrc : bank (u 0) = storage words ++ tail)
    (hb : bank (u 1) = []) :
    let dst := update bank (u 3) (storage words ++ bank (u 3))
    Runs (TM2.step table) ⟨some (field lab none 0),(none,v),bank⟩
      ⟨some (lab (.inr false)),(none,v),dst⟩ (2*(storage words).length) := by
  have h := FeedbackCopy.feedbackCopy_exact (u 0) (u 1) (u 3)
    (u.injective.ne (by decide)) (u.injective.ne (by decide)) (u.injective.ne (by decide))
    table bank v (field lab none) (drain lab none) (lab (.inr false)) words
    (by
      intro j hj
      rw [field,code]
      simp only [instructions,field,Nat.min_eq_left hj.le,if_pos hj])
    (by rw [field,code]; simp [instructions])
    (by rw [drain,code]; rfl) tail (bank (u 3))
  simpa only [atField,tapes,← hsrc,← hb,Function.update_eq_self] using h

def bodyOf (word : RationalWord) (den : Bool) :=
  if den then signedBody (false,word.denominator) else signedBody word.numerator

theorem lane_run (lane : Fin d) (table : Labels L → EntryMachine.Stmt A L S)
    (code : Installed u p lab ev skip cmp lane table) (apart : ∀ j k, u j ≠ p k)
    (v : S) (bank : Ports A → List Symbol) (words : Fin d → RationalWord)
    (tail : List Symbol) (hsrc : bank (u 0) = storage words ++ tail)
    (hb : bank (u 1) = []) (ht : bank (u 2) = []) (den : Bool) :
    let body := bodyOf (words lane) den
    let dst := update bank (target p den) (body.map some ++ bank (target p den))
    Runs (TM2.step table) ⟨some (field lab (some den) 0),(none,v),bank⟩
      ⟨some (afterScan lab den),(none,v),dst⟩
      (2*(fieldsCells ((List.ofFn words).flatMap rationalFields)).length + body.length + 2) := by
  have ne (j : Fin 4) : u j ≠ target p den := by unfold target; split <;> apply apart
  have h := readLane_exact (u 0) (u 1) (u 2) (target p den)
    (u.injective.ne (by decide)) (u.injective.ne (by decide)) (u.injective.ne (by decide))
    (ne 0) (ne 1) (ne 2) (field lab (some den)) (drain lab (some den)) (afterScan lab den)
    table v bank words lane den tail
    (by
      intro j hj
      rw [fieldCount] at hj
      rw [field,code]
      simp only [instructions,field,Nat.min_eq_left hj.le,if_pos hj])
    (by dsimp only; rw [fieldCount,field,code]; simp [instructions,field])
    (by rw [drain,code]; rfl)
  let dst := update bank (target p den) ((bodyOf (words lane) den).map some ++ bank (target p den))
  have h0 : dst (u 0) = storage words ++ tail := by simp [dst,ne,hsrc]
  have h1 : dst (u 1) = [] := by simp [dst,ne,hb]
  have h2 : dst (u 2) = [] := by simp [dst,ne,ht]
  have clean {b : Ports A → List Symbol} (a : b (u 0) = storage words ++ tail)
      (f : b (u 1) = []) (g : b (u 2) = []) :
      tapes (u 0) (u 1) (u 2) b (storage words ++ tail) [] [] = b := by
    unfold tapes
    rw [← a,Function.update_eq_self]
    have e : update b (u 1) [] = b := by rw [← f,Function.update_eq_self]
    rw [e,← g,Function.update_eq_self]
  dsimp only [atField] at h
  have hd := clean h0 h1 h2
  unfold dst bodyOf at hd
  rw [clean hsrc hb ht,hd] at h
  exact h

end Code

section watch
open PEJ5WindowMachineTime

theorem watch_iff (w : List Bool) (i : ℕ) :
    (rawAt w i).getD 3 = 3 ↔ eosRow w ≤ i+1 := by
  unfold rawAt eosRow
  cases i with
  | zero => simp [prompt]
  | succ i =>
    rcases lt_trichotomy i w.length with lt | eq | gt
    · rw [prompt, List.getElem?_cons_succ,
        List.getElem?_append_left (by simpa using lt), List.getElem?_map,
        List.getElem?_eq_getElem lt]
      cases h : w[i] <;> simp <;> omega
    · subst i
      simp [prompt]
    · rw [List.getElem?_eq_none (by rw [prompt_length,eosRow]; omega)]
      simp only [Option.getD_none, true_iff]
      omega

theorem before_sticky {d D : ℕ} {net : Fin D → I4.LayerWeights d} (cfg : Recognizer net)
    (w : List Bool) {i : ℕ} (prev : Prefix net i) (next : Prefix net (i+1))
    (row : Schedule145.step cfg w prev = some next) (early : ¬ eosRow w ≤ i+1) :
    next.accepted = prev.accepted := by
  simp only [Schedule145.step,bind,if_neg early,pure,Option.bind_eq_some_iff,
    Option.some.injEq] at row
  obtain ⟨_,_,rfl⟩ := row
  rfl

end watch

section cost
open PEJ5WindowMachineTime StoredFrames PEJ3CacheRoundCodes GeometricClock

theorem storage_le {d : ℕ} (words : Fin d → RationalWord) (u : ℕ)
    (hn : ∀ j, (words j).numerator.2.length ≤ u)
    (hd : ∀ j, (words j).denominator.length ≤ u) :
    (storage words).length ≤ d * (2*u+4)+1 := by
  have flat (xs : List RationalWord)
      (bound : ∀ x ∈ xs, (encodeRational x).length ≤ 2*u+4) :
      (xs.flatMap encodeRational).length ≤ xs.length * (2*u+4) := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul, Nat.add_comm]
      exact Nat.add_le_add (ih (fun y hy => bound y (List.mem_cons_of_mem x hy)))
        (bound x List.mem_cons_self)
  have sizes : ∀ x ∈ List.ofFn words, (encodeRational x).length ≤ 2*u+4 := by
    intro x hx
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hx
    have size := congrArg List.length (wire_rational (words j))
    simp [wire,signedBody] at size
    rw [size]
    have := hn j
    have := hd j
    omega
  simpa [storage,wire,wordCells] using Nat.add_le_add_right (flat _ sizes) 1

def costFactor (d K C : ℕ) := 6*(d*(2*K+4)+1) + 7*K + 3*C + 30

theorem return_cost {d : ℕ} (words : Fin d → RationalWord) (u J Q K C : ℕ)
    (hn : ∀ j, (words j).numerator.2.length ≤ u)
    (hd : ∀ j, (words j).denominator.length ≤ u)
    (hj : 1 ≤ J) (hu : u ≤ K * GeometricClock.bits J Q) :
    6*(storage words).length + 7*u + 3*C + 30 ≤
      costFactor d K C * GeometricClock.localWork J Q := by
  let W := GeometricClock.localWork J Q
  have bits_work : GeometricClock.bits J Q ≤ W := by
    calc
      _ ≤ GeometricClock.bits J Q ^ 5 := Nat.le_pow (by decide)
      _ ≤ J * GeometricClock.bits J Q ^ 5 := Nat.le_mul_of_pos_left _ hj
      _ ≤ _ := Nat.le_add_right _ _
  have one : 1 ≤ W := le_trans (by unfold GeometricClock.bits; omega) bits_work
  have payload := hu.trans (Nat.mul_le_mul_left K bits_work)
  have lane : 2*u+4 ≤ (2*K+4)*W := by rw [Nat.add_mul,Nat.mul_assoc]; omega
  have frame : (storage words).length ≤ (d*(2*K+4)+1)*W := by
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc]
    exact (storage_le words u hn hd).trans (Nat.add_le_add (Nat.mul_le_mul_left d lane) one)
  change _ ≤ costFactor d K C * W
  unfold costFactor
  rw [Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.mul_assoc 6, Nat.mul_assoc 7]
  exact Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add (Nat.mul_le_mul_left 6 frame) (Nat.mul_le_mul_left 7 payload))
    (Nat.le_mul_of_pos_right _ one)) (Nat.le_mul_of_pos_right _ one)

end cost

section ready
open PEJ5WindowMachineTime Schedule145 EntryMachine RowPrecisionMachine GeometricClock

variable {A L S : Type} [DecidableEq A]

/-- Scheduler and deadline stacks at row entry, independent of control and registers. -/
def preparedTape (slots : Fin 7 ↪ A) (w : List Bool) (H i : ℕ) (counter : A)
    (bank : Ports A → List Symbol) (b a q : ℕ) : Ports A → List Symbol :=
  let p := payloadPorts slots
  let t := masked w H i counter bank
  let t := Function.update t (p 4) (FeedbackSchedule.markers a)
  let t := Function.update t (p 5) []
  let t := Function.update t (p 6) ((PEJ3WeightEncode.encode i).map some)
  let t := Function.update t (p 0) []
  let t := Function.update t (p 1) (FeedbackSchedule.markers b)
  let t := Function.update t (p 2) []
  let t := Function.update t (p 3) []
  Function.update t (p 5) ((PEJ3WeightEncode.encode q).map some)

theorem ready_eq (slots : Fin 7 ↪ A) (w : List Bool) (H i : ℕ) (counter : A)
    (bank : Ports A → List Symbol) (b a q : ℕ) (pc : Labels L) (v : S) :
    readyBank (payloadPorts slots) pc v (masked w H i counter bank) b a i q =
      ⟨some pc, (none, v), preparedTape slots w H i counter bank b a q⟩ := rfl

theorem prepared_other (slots : Fin 7 ↪ A) (w : List Bool) (H i : ℕ) (counter : A)
    (bank : Ports A → List Symbol) (b a q : ℕ) (k : Ports A)
    (hc : k ≠ .inr counter) (hs : ∀ j, k ≠ payloadPorts slots j) :
    preparedTape slots w H i counter bank b a q k = bank k := by
  simp [preparedTape, masked, hc, hs]

theorem prepared_update (slots : Fin 7 ↪ A) (w : List Bool) (H i : ℕ) (counter : A)
    (bank : Ports A → List Symbol) (b a q : ℕ) (k : Ports A)
    (hc : k ≠ .inr counter) (hs : ∀ j, k ≠ payloadPorts slots j) (xs : List Symbol) :
    preparedTape slots w H i counter (Function.update bank k xs) b a q =
      Function.update (preparedTape slots w H i counter bank b a q) k xs := by
  funext j
  by_cases h : j = k
  · subst j
    rw [prepared_other slots w H i counter _ b a q k hc hs, Function.update_self,
      Function.update_self]
  · simp only [preparedTape, masked, Function.update_apply, if_neg h]

end ready

section Transport

variable {A L S : Type} {d : ℕ} [DecidableEq A]
variable (u : Fin 4 ↪ Ports A) (p : Fin 6 ↪ Ports A)
  (lab : ReturnPC d ↪ Labels L) (ev : Ports A) (skip cmp : Labels L)

/-- Two scans of the same restored right stack. The first transfer
puts a signed numerator at p4, the second puts the nonnegative signed
denominator at p3. One final transition isolates the sign at p2. -/
theorem operands_runs (lane : Fin d) (table : Labels L → EntryMachine.Stmt A L S)
    (code : Installed u p lab ev skip cmp lane table) (apart : ∀ j k, u j ≠ p k)
    (v : S) (bank : Ports A → List Symbol) (words : Fin d → RationalWord)
    (tail : List Symbol) (hsrc : bank (u 0) = storage words ++ tail)
    (hb : bank (u 1) = []) (ht : bank (u 2) = []) (empty : ∀ k, bank (p k) = [])
    (width : ℕ) (hn : (words lane).numerator.2.length ≤ width)
    (hd : (words lane).denominator.length ≤ width) :
    ∃ t ≤ 4*(storage words).length + 2*width + 7,
    Runs (TM2.step table) ⟨some (field lab (some false) 0),(none,v),bank⟩
      ⟨some cmp,(none,v),Comparison.operands p bank (words lane)⟩ t := by
  let digit := words lane
  let mid := update bank (p 4) (some digit.numerator.1 :: digit.numerator.2.map some)
  have a := lane_run u p lab ev skip cmp lane table code apart v bank words tail hsrc hb ht false
  simp only [target, Bool.false_eq_true, if_false, afterScan, empty, List.append_nil] at a
  have src' : mid (u 0) = storage words ++ tail := by simp [mid,apart,hsrc]
  have b' : mid (u 1) = [] := by simp [mid,apart,hb]
  have t' : mid (u 2) = [] := by simp [mid,apart,ht]
  have e' : mid (p 3) = [] := by simp [mid,p.injective.eq_iff,empty]
  have b := lane_run u p lab ev skip cmp lane table code apart v mid words tail src' b' t' true
  simp only [target, if_true, afterScan, e', List.append_nil] at b
  have c := splitSigns_runs p (lab (.inr true)) cmp table (code (.inr true)) v bank digit
  refine ⟨_,?_,thenRun _ (thenRun _ a b) c⟩
  have size := storage_fields words
  rw [size,List.length_append,List.length_singleton]
  simp [bodyOf,signedBody]
  omega

/-- An observation is enabled exactly on EOS and feedback rows. The event
port retains EOS after the last raw token. Its suffix is untouched. -/
theorem copy_and_route (lane : Fin d) (table : Labels L → EntryMachine.Stmt A L S)
    (code : Installed u p lab ev skip cmp lane table) (sep : ev ≠ u 3)
    (v : S) (bank : Ports A → List Symbol) (words : Fin d → RationalWord)
    (tail : List Symbol) (hsrc : bank (u 0) = storage words ++ tail)
    (hb : bank (u 1) = []) (w : List Bool) (i : ℕ) (rest : List Symbol)
    (event : bank ev = RawEvent.tokenCode ((rawAt w i).getD 3) ++ rest) :
    let dst := update bank (u 3) (storage words ++ bank (u 3))
    Runs (TM2.step table) ⟨some (field lab none 0),(none,v),bank⟩
      ⟨some (if eosRow w ≤ i+1 then field lab (some false) 0 else skip),(none,v),dst⟩
      (2*(storage words).length+1) := by
  intro dst
  have he : dst ev = RawEvent.tokenCode ((rawAt w i).getD 3) ++ rest := by
    simp [dst,sep,event]
  have route := eventBranch_runs ev (lab (.inr false)) (field lab (some false) 0) skip
    table (code (.inr false)) v dst _ rest he
  simp only [watch_iff] at route
  exact thenRun _ (copy_run u p lab ev skip cmp lane table code v bank words tail hsrc hb) route

end Transport

section Width
open PEJ5WindowMachineTime StoredFrames PEJ3CacheRoundCodes PEJ3ScoreTape

/-- Number of cells through the last delimiter, excluding the row marker. -/
def frameWidth (src : Cursor) : ℕ :=
  (src.right.takeWhile (fun c => c != Cell.endRows)).length

theorem frameWidth_eq {d : ℕ} (words : Fin d → RationalWord) (past tail : List Cell) :
    frameWidth ⟨past,wordCells words ++ Cell.endRows :: tail⟩ = (wordCells words).length := by
  have clean : Cell.endRows ∉ wordCells words := by
    simp [wordCells,List.mem_flatMap,encodeRational,encodeWord]
  have good : ∀ c ∈ wordCells words, (c != Cell.endRows) = true := by
    intro c hc
    exact bne_iff_ne.mpr (fun h => clean (h ▸ hc))
  unfold frameWidth
  rw [List.takeWhile_append_of_pos good]
  simp

theorem lane_width {d : ℕ} (words : Fin d → RationalWord) (past tail : List Cell) (j : Fin d) :
    let u := frameWidth ⟨past,wordCells words ++ Cell.endRows :: tail⟩
    (words j).numerator.2.length ≤ u ∧ (words j).denominator.length ≤ u := by
  have mem : words j ∈ List.ofFn words := List.mem_ofFn.mpr ⟨j,rfl⟩
  obtain ⟨xs,ys,split⟩ := List.mem_iff_append.mp mem
  rw [frameWidth_eq,wordCells,split,List.flatMap_append,List.flatMap_cons]
  simp only [List.length_append,encodeRational,encodeWord,List.length_cons,List.length_map,
    List.length_nil]
  omega
end Width

open PEJ3ScoreTape (Cell Cursor)
open PEJ3BitSubtract (value)
open PEJ5FramedRowAndCache (HiddenAt)
open Driver (Loop Addr ctl)
open Comparison (c₁ c₂ Labels₃ firstMul)

variable {A X Y : Type} [DecidableEq A] [Fintype A] [Fintype X] [Fintype Y]
  {d D : ℕ} {net : Fin D → I4.LayerWeights d}

def saved (θ : ℚ) (v : Y) (old : Bool) : Comparison.Store θ Y :=
  Comparison.state (0,0,v) old none

variable (cfg : Recognizer net)
  (r : Driver.Layout A X (Comparison.Core (Comparison.Scratch (c₁ cfg.threshold) (c₂ cfg.threshold) Y)))
  (u : Fin 4 ↪ Ports A) (p : Fin 6 ↪ Ports A)
  (lab : ReturnPC d ↪ Addr (Loop X)) (atPC : Labels₃ ↪ Addr (Loop X))

local notation "Mach" => Driver.machine cfg r
local notation "θ" => cfg.threshold

/-- From the last stored row, physically copy the complete feedback
frame, inspect the event and, if observed, read the actual coordinate.
The only permanent stack change is the feedback frame before its old tail.
In particular all six comparison stacks are clean on return. -/
theorem storedWords_runs (code : Installed u p lab (.inr r.event) (ctl 2) (firstMul atPC none)
      cfg.coordinate (Mach).m)
    (compare : ∀ j, (Mach).m (atPC j) = Comparison.instructions θ p atPC j)
    (apart : ∀ j k, u j ≠ p k) (sep : (.inr r.event : Ports A) ≠ u 3)
    (w : List Bool) {i : ℕ} (prev : Prefix net i) (next : Prefix net (i+1))
    (row : Schedule145.step cfg w prev = some next)
    (words : Fin d → RationalWord) (past tail : List Cell)
    (hden : ∀ j, 0 < value (words j).denominator)
    (hidden : next.live.hidden = some ⟨past,wordCells words ++ Cell.endRows :: tail⟩)
    (v : Y) (bank : Ports A → List Symbol)
    (hsrc : bank (u 0) = storage words ++ wire tail)
    (hb : bank (u 1) = []) (ht : bank (u 2) = []) (empty : ∀ k, bank (p k) = [])
    (rest : List Symbol)
    (event : bank (.inr r.event) = RawEvent.tokenCode ((rawAt w i).getD 3) ++ rest)
    (width : ℕ) (hn : (words cfg.coordinate).numerator.2.length ≤ width)
    (hd : (words cfg.coordinate).denominator.length ≤ width) :
    ∃ t ≤ 6*(storage words).length + 7*width + 3*(c₁ θ+c₂ θ) + 30,
      Runs (Mach).step
        ⟨some (field lab none 0),(none,saved θ v prev.accepted),bank⟩
        ⟨some (if eosRow w ≤ i+1 then ctl 1 else ctl 2 : Addr (Loop X)),(none,saved θ v next.accepted),
          update bank (u 3) (storage words ++ bank (u 3))⟩ t := by
  let dst := update bank (u 3) (storage words ++ bank (u 3))
  have route := copy_and_route u p lab (.inr r.event) (ctl 2) (firstMul atPC none)
    cfg.coordinate (Mach).m code sep (saved θ v prev.accepted) bank words (wire tail) hsrc hb
      w i rest event
  dsimp only at route
  by_cases watch : eosRow w ≤ i+1
  · simp only [if_pos watch] at route ⊢
    have src' : dst (u 0) = storage words ++ wire tail := by
      simp [dst,u.injective.eq_iff,hsrc]
    have b' : dst (u 1) = [] := by simp [dst,u.injective.eq_iff,hb]
    have t' : dst (u 2) = [] := by simp [dst,u.injective.eq_iff,ht]
    have clean (j) : dst (p j) = [] := by
      simp only [dst,Function.update_of_ne (apart 3 j).symm,empty]
    obtain ⟨m,hm,read⟩ := operands_runs u p lab (.inr r.event) (ctl 2) (firstMul atPC none)
      cfg.coordinate (Mach).m code apart (saved θ v prev.accepted) dst words (wire tail)
      src' b' t' clean width hn hd
    obtain ⟨n,hg,gate⟩ := Comparison.observed_step cfg r p atPC compare w prev next row watch
      words past tail hden hidden v dst clean width hn hd
    refine ⟨_,?_,thenRun (Mach).step route (thenRun (Mach).step read gate)⟩
    omega
  · simp only [if_neg watch] at route ⊢
    simp only [before_sticky cfg w prev next row watch]
    refine ⟨_,?_,route⟩
    omega

/-- The length of the actual frame, not the unbounded tail after it,
controls both scans. The terminating cell participates in the copy. -/
def feedbackFrame (src : Cursor) := wire (src.right.take (frameWidth src + 1))

theorem feedbackFrame_eq (words : Fin d → RationalWord) (past tail : List Cell) :
    feedbackFrame ⟨past,wordCells words ++ Cell.endRows :: tail⟩ = storage words := by
  rw [feedbackFrame,frameWidth_eq]
  simp [List.take_append,storage,List.take_of_length_le (Nat.le_succ _)]

def installFeedback (dest : Ports A) (src : Cursor) (bank : Ports A → List Symbol) :=
  update bank dest (feedbackFrame src ++ bank dest)

omit [Fintype A] in
theorem feedback_read (dest : Ports A) (src : Cursor) (bank : Ports A → List Symbol)
    {x : Fin d → ℚ} (hx : HiddenAt src x) :
    ∃ fresh, HiddenAt fresh x ∧ fresh.left = [] ∧
      installFeedback dest src bank dest = wire fresh.right ++ bank dest := by
  obtain ⟨words,past,tail,rfl,den,values⟩ := hx
  refine ⟨⟨[],wordCells words ++ [Cell.endRows]⟩,⟨words,[],[],rfl,den,values⟩,rfl,?_⟩
  simp [installFeedback,feedbackFrame_eq,storage]

omit [Fintype A] in
theorem untouched (dest : Ports A) (src : Cursor) (bank : Ports A → List Symbol)
    (k : Ports A) (h : k ≠ dest) : installFeedback dest src bank k = bank k :=
  Function.update_of_ne h _ _

/-- A physical cursor uses separate left and right stacks. This applies to
both a restored hidden cursor and every birth-specific cache cursor. -/
def OnStacks (bank : Ports A → List Symbol) (left right : Ports A) (src : Cursor) : Prop :=
  bank left = wire src.left ∧ bank right = wire src.right

omit [Fintype A] in
theorem OnStacks.keep {bank : Ports A → List Symbol} {left right : Ports A}
    {t : Cursor} (h : OnStacks bank left right t) (dest : Ports A) (src : Cursor)
    (hl : left ≠ dest) (hr : right ≠ dest) :
    OnStacks (installFeedback dest src bank) left right t :=
  ⟨(untouched dest src bank left hl).trans h.1,(untouched dest src bank right hr).trans h.2⟩

/-- The word witness comes from the actual reachable step. Neither the
observed rational nor an independently chosen encoding is an argument. -/
theorem hidden_of_step (valid : cfg.Valid) (w : List Bool) {i : ℕ}
    (prev : Prefix net i) (next : Prefix net (i+1))
    (live : Schedule145.prefixRun cfg w i = some prev)
    (row : Schedule145.step cfg w prev = some next)
    (src : Cursor) (hidden : next.live.hidden = some src) :
    ∃ x : Fin d → ℚ, HiddenAt src x := by
  obtain ⟨out,ref,hout,_,_,rep,_⟩ := prefix_spec cfg w valid (i+1)
  rw [Schedule145.prefixRun,live,Option.bind_some,row] at hout
  cases Option.some.inj hout
  have hv := rep.1
  rw [hidden] at hv
  generalize ref.hidden = h at hv
  cases hv with
  | some hx => exact ⟨_,hx⟩

/-- The full return on a literal bank, including the raw-token skip and
the inclusive observation path on the same table. The caller supplies
the actual stored cursor, the event code and clean private tapes. -/
theorem storedFrame_runs (code : Installed u p lab (.inr r.event) (ctl 2) (firstMul atPC none)
      cfg.coordinate (Mach).m)
    (compare : ∀ j, (Mach).m (atPC j) = Comparison.instructions θ p atPC j)
    (apart : ∀ j k, u j ≠ p k) (sep : (.inr r.event : Ports A) ≠ u 3)
    (w : List Bool) {i : ℕ} (prev : Prefix net i) (next : Prefix net (i+1))
    (row : Schedule145.step cfg w prev = some next)
    (valid : cfg.Valid) (live : Schedule145.prefixRun cfg w i = some prev)
    (src : Cursor) (hidden : next.live.hidden = some src)
    (v : Y) (bank : Ports A → List Symbol) (hsrc : bank (u 0) = wire src.right)
    (hb : bank (u 1) = []) (ht : bank (u 2) = []) (empty : ∀ k, bank (p k) = [])
    (rest : List Symbol)
    (event : bank (.inr r.event) = RawEvent.tokenCode ((rawAt w i).getD 3) ++ rest) :
    ∃ t ≤ 6*(frameWidth src + 1) + 7*frameWidth src + 3*(c₁ θ+c₂ θ) + 30,
      Runs (Mach).step
        ⟨some (field lab none 0),(none,saved θ v prev.accepted),bank⟩
        ⟨some (if eosRow w ≤ i+1 then ctl 1 else ctl 2 : Addr (Loop X)),
          (none,saved θ v next.accepted),installFeedback (u 3) src bank⟩ t := by
  obtain ⟨_,words,past,tail,rfl,hden,_⟩ := hidden_of_step cfg valid w prev next live row src hidden
  have source : bank (u 0) = storage words ++ wire tail := by
    simpa [storage,wire,List.append_assoc] using hsrc
  have lane := lane_width words past tail cfg.coordinate
  obtain ⟨t,htime,hr⟩ := storedWords_runs cfg r u p lab atPC code compare apart sep w prev next row
    words past tail hden hidden v bank source hb ht empty rest event
    _ lane.1 lane.2
  refine ⟨t,?_,?_⟩
  · simpa only [storage,wire,List.length_map,List.length_append,List.length_singleton,frameWidth_eq]
      using htime
  · rw [installFeedback,feedbackFrame_eq]
    exact hr

/-- The per-row certificate uses the length of the current hidden frame.
It neither counts nor bounds any suffix after the terminator. -/
theorem clock_of_hidden {src : Cursor} {x : Fin d → ℚ} (hx : HiddenAt src x)
    {J Q K : ℕ} (hj : 1 ≤ J) (hu : frameWidth src ≤ K * GeometricClock.bits J Q) (C : ℕ) :
    6*(frameWidth src+1) + 7*frameWidth src + 3*C + 30 ≤
      costFactor d K C * GeometricClock.localWork J Q := by
  obtain ⟨words,past,tail,rfl,_⟩ := hx
  have cost := return_cost words _ J Q K C (fun j => (lane_width words past tail j).1)
    (fun j => (lane_width words past tail j).2) hj hu
  simpa only [storage,wire,List.length_map,List.length_append,List.length_singleton,frameWidth_eq]
    using cost

/-- The concrete input stack for the caller contains all seven scheduler
fields and the actual deadline counter. A caller with `Bank.work` ports
can discharge the two separation conditions by disjoint sum tags. -/
def rowBank (w : List Bool) (H i : ℕ) (bank : Ports A → List Symbol) :=
  preparedTape r.slots w H i r.counter bank (lengthArg cfg.encoding w+i+3) cfg.a
    (precision cfg.encoding w cfg.a (i+1))

/-- Directly usable suffix of `Schedule145.Driver.computes`. The hypothesis
on the event cells is the literal current token code, with EOS retained
during feedback. The only bound requested of the emitter is on its own
frame, including any leading zeroes. No operand value or hit is supplied. -/
theorem storedRowReturn_runs (code : Installed u p lab (.inr r.event) (ctl 2) (firstMul atPC none)
      cfg.coordinate (Mach).m)
    (compare : ∀ j, (Mach).m (atPC j) = Comparison.instructions θ p atPC j)
    (apart : ∀ j k, u j ≠ p k) (sep : (.inr r.event : Ports A) ≠ u 3)
    (w : List Bool) {i : ℕ} (prev : Prefix net i) (next : Prefix net (i+1))
    (row : Schedule145.step cfg w prev = some next)
    (valid : cfg.Valid) (live : prefixRun cfg w i = some prev)
    (src : Cursor) (hidden : next.live.hidden = some src)
    (H K : ℕ) (hi : i < windowLength w H)
    (hu : frameWidth src ≤ K * GeometricClock.bits (windowLength w H) (peak cfg.encoding w cfg.a H))
    (v : Y) (bank : Ports A → List Symbol)
    (hc : u 3 ≠ .inr r.counter) (hs : ∀ j, u 3 ≠ payloadPorts r.slots j)
    (source : rowBank cfg r w H i bank (u 0) = wire src.right)
    (backup : rowBank cfg r w H i bank (u 1) = [])
    (tmp : rowBank cfg r w H i bank (u 2) = [])
    (clean : ∀ k, rowBank cfg r w H i bank (p k) = [])
    (rest : List Symbol)
    (event : rowBank cfg r w H i bank (.inr r.event) =
      RawEvent.tokenCode ((rawAt w i).getD 3) ++ rest) :
    let b := lengthArg cfg.encoding w+i+3
    let q := precision cfg.encoding w cfg.a (i+1)
    let P := payloadPorts r.slots
    let out := installFeedback (u 3) src bank
    ∃ t ≤ costFactor d K (c₁ θ+c₂ θ) *
        GeometricClock.localWork (windowLength w H) (peak cfg.encoding w cfg.a H),
      Runs (Mach).step
        (readyBank P (field lab none 0) (saved θ v prev.accepted)
          (GeometricClock.masked w H i r.counter bank) b cfg.a i q)
        (readyBank P (if eosRow w ≤ i+1 then ctl 1 else ctl 2) (saved θ v next.accepted)
          (GeometricClock.masked w H i r.counter out) b cfg.a i q) t := by
  intro b q P out
  obtain ⟨_,hx⟩ := hidden_of_step cfg valid w prev next live row src hidden
  obtain ⟨t,ht,run⟩ := storedFrame_runs cfg r u p lab atPC code compare apart sep w prev next
    row valid live src hidden v (rowBank cfg r w H i bank) source backup tmp clean rest event
  refine ⟨t,ht.trans (clock_of_hidden hx (by omega) hu _),?_⟩
  have eq : rowBank cfg r w H i out = installFeedback (u 3) src (rowBank cfg r w H i bank) := by
    unfold rowBank out installFeedback
    rw [prepared_update _ _ _ _ _ _ _ _ _ _ hc hs, prepared_other _ _ _ _ _ _ _ _ _ _ hc hs]
  rw [← eq] at run
  exact run

/-- A gate consumes the saved counter only on an observed row. In
particular at the last permitted row, including H=0, it exits with
the newly updated sticky bit. This tick is charged by the caller. -/
theorem gate_after_return (free : r.Free) (test : r.test = Comparison.test)
    (w : List Bool) (H i : ℕ) (hi : i < windowLength w H)
    (v : Y) (hit : Bool) (out : Ports A → List Symbol) (b q : ℕ) :
    let P := payloadPorts r.slots
    Runs (Mach).step
      (readyBank P (if eosRow w ≤ i+1 then ctl 1 else ctl 2) (saved θ v hit)
        (GeometricClock.masked w H i r.counter out) b cfg.a i q)
      (readyBank P (if i+1 < windowLength w H then ctl 2 else FixedWindow.exitLabel hit)
        (saved θ v hit) (GeometricClock.masked w H (i+1) r.counter out) b cfg.a i q)
      (if eosRow w ≤ i+1 then 1 else 0) := by
  have ne (j : Fin 7) : (Sum.inr r.counter : Ports A) ≠ payloadPorts r.slots j :=
    Sum.inr_injective.ne (free.2.1 j)
  have hg := GeometricClock.gate_run (payloadPorts r.slots) (.inr r.counter) ne (Mach).m
    (ctl 1) (ctl 2) (FixedWindow.exitLabel false) FixedWindow.exitLabel r.test rfl
    (saved θ v hit) out b cfg.a i q w H hi
  simp only [decide_eq_true_eq,test] at hg
  exact hg

omit [Fintype A] in
/-- Both sides of every resident cache are unchanged. The equality of
the previously born KV values and birth grids follows from persistence
on the same prefix. The left and right stacks may contain arbitrary tails. -/
theorem returned_cache (valid : cfg.Valid) (w : List Bool) {i : ℕ}
    (prev : Prefix net i) (next : Prefix net (i+1))
    (live : prefixRun cfg w i = some prev) (row : Schedule145.step cfg w prev = some next)
    (src : Cursor) (hidden : next.live.hidden = some src)
    (bank : Ports A → List Symbol) (dest left right : Ports A)
    (hl : left ≠ dest) (hr : right ≠ dest) (j : Fin D) (h : Fin (net j).headCount)
    (cache : OnStacks bank left right (next.live.caches j h)) :
    let new := installFeedback dest src bank
    OnStacks new left right (next.live.caches j h) ∧
    (∃ x : Fin d → ℚ, ∃ fresh, HiddenAt src x ∧ HiddenAt fresh x ∧ fresh.left = [] ∧
      new dest = wire fresh.right ++ bank dest) ∧
    ∃ before after,
      Schedule145.reference cfg w i = some before ∧
      Schedule145.reference cfg w (i+1) = some after ∧
      PEJ5FramedRowAndCache.CacheAt (next.live.caches j h) (after.cache j h) (after.birth j h) ∧
      PEJ5FramedRowAndCache.ExtendsCache (prev.live.caches j h) (next.live.caches j h) ∧
      ∀ k : Fin i, after.cache j h k.castSucc = before.cache j h k ∧
        after.birth j h k.castSucc = before.birth j h k := by
  have nextRun : prefixRun cfg w (i+1) = some next := by
    rw [prefixRun,live,Option.bind_some,row]
  obtain ⟨x,hx⟩ := hidden_of_step cfg valid w prev next live row src hidden
  obtain ⟨fresh,ok,start,eq⟩ := feedback_read dest src bank hx
  obtain ⟨before,after,old,new,kept⟩ := persists cfg w valid (Nat.le_succ i) live nextRun
  obtain ⟨out,ref,hout,_,href,rep,_⟩ := prefix_spec cfg w valid (i+1)
  rw [nextRun] at hout
  rw [new] at href
  cases Option.some.inj hout
  cases Option.some.inj href
  exact ⟨cache.keep dest src hl hr,⟨x,fresh,hx,ok,start,eq⟩,
    before,after,old,new,rep.2 j h,(kept j h).1,(kept j h).2⟩

/-- Install the scans and the two constant products in a single finite
label range. A caller can inject this range into `Bank.layer`. -/
abbrev Block (d : ℕ) := ReturnPC d ⊕ Labels₃

def scans (loc : Block d ↪ Addr (Loop X)) : ReturnPC d ↪ Addr (Loop X) :=
  ⟨fun j => loc (.inl j),fun _ _ e => Sum.inl.inj (loc.injective e)⟩

def products (loc : Block d ↪ Addr (Loop X)) : Labels₃ ↪ Addr (Loop X) :=
  ⟨fun j => loc (.inr j),fun _ _ e => Sum.inr.inj (loc.injective e)⟩

def blockCode (ev : A) (loc : Block d ↪ Addr (Loop X)) :
    Block d → Driver.Code A (Loop X) (Comparison.Store θ Y) :=
  Sum.elim (instructions u p (scans loc) (.inr ev) (ctl 2) (firstMul (products loc) none)
    cfg.coordinate) (Comparison.instructions θ p (products loc))

theorem block_installed (loc : Block d ↪ Addr (Loop X))
    (link : ∀ j, (Mach).m (loc j) = blockCode cfg u p r.event loc j) :
    Installed u p (scans loc) (.inr r.event) (ctl 2) (firstMul (products loc) none)
      cfg.coordinate (Mach).m ∧
    ∀ j, (Mach).m (products loc j) = Comparison.instructions θ p (products loc) j :=
  ⟨fun j => link (.inl j),fun j => link (.inr j)⟩

end CoconutDecember.PEJ5StoredRowReturn

namespace CoconutDecember.PEJ5StoredRowReturn.Checks

open PEJ5WindowMachineTime Schedule145 EntryMachine RowPrecisionMachine Driver
open Comparison (c₁ c₂ Store Scratch state test)
open PEJ3CacheRoundCodes (RationalWord)
open StoredFrames (storage)

private abbrev A := Fin 7 ⊕ Fin 6 ⊕ Fin 4 ⊕ Fin 4
private abbrev X := Block 2
private def other (i : Fin 4) : A := .inr (.inr (.inr i))

/-- Exercise a complete row return up to the gate, with a real deadline
counter, nonempty tails on both hidden stacks and a cache on a disjoint port. -/
private def runCase (θ : ℚ) (x : RationalWord) (w : List Bool) (H i : ℕ)
    (old expected : Bool) : Bool := Id.run do
  let cfg : Recognizer (Fin.elim0 : Fin 0 → I4.LayerWeights 2) :=
    ⟨fun _ _ => 0,fun j => Fin.elim0 j,1,1,1,2,.none,1,θ⟩
  let p : Fin 6 ↪ Ports A := ⟨fun j => .inr (.inr (.inl j)), by intro a b e; simpa using e⟩
  let u : Fin 4 ↪ Ports A := ⟨fun j => .inr (.inr (.inr (.inl j))), by intro a b e; simpa using e⟩
  let slots : Fin 7 ↪ A := ⟨Sum.inl,Sum.inl_injective⟩
  let loc : X ↪ Addr (Loop X) :=
    ⟨jumpX,by intro a b e; simpa [jumpX,reach,FixedWindow.rowLabel,
      FixedWindow.row,RowPrecisionMachine.Installed.resume,here] using e⟩
  let lab := scans loc
  let reg := fun b => state (0,0,true) b none (C := Scratch (c₁ θ) (c₂ θ) Bool)
  let tab : X → Code A (Loop X) (Store θ Bool) := blockCode cfg u p (other 0) loc
  let layout : Layout A X (Comparison.Core (Scratch (c₁ θ) (c₂ θ) Bool)) :=
    ⟨slots,other 0,other 1,other 2,reg false,[other 3],[],.inl (.inl (none,some 0)),test,tab⟩
  let machine := Driver.machine cfg layout
  let words := fun j : Fin 2 => if j = 1 then x else (⟨(true,[true]),[true]⟩ : RationalWord)
  let frame := storage words
  let raw : Ports A → List Symbol := fun k =>
    if k = u 0 then frame ++ [some true,none] else if k = u 3 then [some false,none] else
    if k = .inr (other 0) then RawEvent.tokenCode ((rawAt w i).getD 3) ++ [none,some true] else
    if k = .inr (other 3) then [some false,none,none,some true] else []
  let n := base .none w + i + 1
  let bank := preparedTape slots w H i (other 2) raw n 1 n
  let mut st : Config A (FixedWindow.Control (Driver.PC (Loop X))) (Store θ Bool) :=
    ⟨some (field lab none 0),(none,reg old),bank⟩
  let width := max x.numerator.2.length x.denominator.length
  let cap := 6*frame.length + 7*width + 3*(c₁ θ+c₂ θ) + 30
  for _ in [:cap+1] do
    if st.l == some (if eosRow w ≤ i+1 then ctl 1 else ctl 2) then
      let out := Function.update bank (u 3) (frame ++ bank (u 3))
      if !(decide (st.var = (none,reg expected)) && decide (∀ k, st.stk k = out k)) then
        return false
      if i+1 < eosRow w then return true
      let some gated := machine.step st | return false
      st := gated
      let dest : Addr (Loop X) := if i+1 < windowLength w H then ctl 2 else FixedWindow.exitLabel expected
      let count := FeedbackSchedule.markers (GeometricClock.remaining w H (i+1))
      let after := Function.update out (.inr (other 2)) count
      return st.l == some dest && decide (st.var = (none,reg expected)) &&
        decide (∀ k, st.stk k = after k)
    let some next := machine.step st | return false
    st := next
  return false

#guard runCase 0 ⟨(true,[false,false]),[true,false]⟩ [] 0 1 false true
#guard runCase (1/2) ⟨(false,[false,true,false]),[false,false,true,false]⟩ [] 0 1 false true
#guard runCase (-1/2) ⟨(true,[true]),[true]⟩ [] 1 2 true true
#guard runCase (-1/2) ⟨(true,[true]),[true]⟩ [] 1 2 false false
#guard runCase 0 ⟨(false,[true]),[true]⟩ [true] 0 1 false false
#guard runCase 0 ⟨(false,[true]),[true]⟩ [] 0 0 false false
#guard runCase 0 ⟨(false,[]),[true]⟩ [] 1 1 false true
#guard runCase 1 ⟨(false,[true]),[true]⟩ [true,true,false] 0 4 false true

end CoconutDecember.PEJ5StoredRowReturn.Checks
