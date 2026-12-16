import PET1EffectiveWindow

/-!
# Recognition of raw binary languages with fixed geometric PE

For each positive rational LayerNorm constant, `language_iff` identifies the
geometric decoder class with `REPred` on the same binary-word predicate.
The forward construction compiles a Mathlib recognizer onto the raw source
tape. A high sentinel in the natural-number code leaves the input digits in
their original order after the TM2-to-TM1 initialization. The two preceding
symbols are written in blank cells to the left before simulation begins.
-/

namespace CoconutDecember.PET1RawREEquivalence.Encoding

open Turing PET1NoDeadlineRE

private def positive : List Bool → PosNum
  | [] => .one
  | b :: bs => if b then .bit1 (positive bs) else .bit0 (positive bs)

/-- Reading the word left to right after a leading one preserves all zeros. -/
def wordCode (w : Word) : ℕ := (positive w.reverse : ℕ)

private def appendDigit (n : ℕ) (b : Bool) : ℕ := if b then n+n+1 else n+n

private theorem value_fold (bs : Word) :
    (positive bs : ℕ) = bs.foldr (fun b n => appendDigit n b) 1 := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    cases b <;> simp [positive, appendDigit, ih, PosNum.cast_bit0, PosNum.cast_bit1]

theorem wordCode_primrec : Primrec wordCode := by
  have hn : Primrec (fun x : Word × Bool × ℕ => x.2.2) := Primrec.snd.comp Primrec.snd
  have hb : Primrec (fun x : Word × Bool × ℕ => x.2.1) := Primrec.fst.comp Primrec.snd
  have hs : Primrec₂ (fun (_ : Word) (x : Bool × ℕ) => appendDigit x.2 x.1) :=
    Primrec.ite (Primrec.eq.comp hb (Primrec.const true))
      (Primrec.nat_add.comp (Primrec.nat_add.comp hn hn) (Primrec.const 1))
      (Primrec.nat_add.comp hn hn)
  exact (Primrec.list_foldr Primrec.list_reverse (Primrec.const 1) hs).of_eq
    fun w => (value_fold w.reverse).symm

private def scanStep (s : ℕ × Word) : ℕ × Word :=
  if s.1 ≤ 1 then s else (s.1/2, decide (s.1%2=1) :: s.2)

private theorem scanStep_primrec : Primrec scanStep :=
  Primrec.ite (Primrec.nat_le.comp Primrec.fst (Primrec.const 1)) Primrec.id
    ((Primrec.nat_div.comp Primrec.fst (Primrec.const 2)).pair
      (Primrec.list_cons.comp ((Primrec.eq.comp
        (Primrec.nat_mod.comp Primrec.fst (Primrec.const 2)) (Primrec.const 1)).decide) Primrec.snd))

private def scan (s : ℕ × Word) (fuel : ℕ) : ℕ × Word := fuel.rec s (fun _ => scanStep)

private theorem scan_primrec : Primrec₂ scan := by
  have hs : Primrec₂ (fun (_ : ℕ × Word) (z : ℕ × (ℕ × Word)) => scanStep z.2) :=
    scanStep_primrec.comp (Primrec.snd.comp Primrec.snd)
  exact Primrec.nat_rec Primrec.id hs

private theorem scan_succ (s : ℕ × Word) (k : ℕ) : scan s (k+1) = scan (scanStep s) k := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg scanStep ih

private theorem scan_one (w : Word) (n : ℕ) : scan (1,w) n = (1,w) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [scan_succ]; exact ih

private theorem digit_step (b : Bool) (w : Word) (n : ℕ) (hn : 0 < n) :
    scanStep (appendDigit n b, w) = (n,b::w) := by
  cases b <;> simp [scanStep, appendDigit, show ¬ n+n ≤ 1 by omega,
    show ¬ n+n+1 ≤ 1 by omega, show (n+n)/2 = n by omega,
    show (n+n+1)/2=n by omega, show (n+n)%2=0 by omega,
    show (n+n+1)%2=1 by omega]

private theorem scan_positive (bs w : Word) (fuel : ℕ) (h : bs.length ≤ fuel) :
    scan ((positive bs : ℕ), w) fuel = (1,bs.reverse ++ w) := by
  induction bs generalizing w fuel with
  | nil => simp [positive, scan_one]
  | cons b bs ih =>
    cases fuel with
    | zero => simp at h
    | succ fuel =>
      rw [scan_succ]
      have hv : (positive (b::bs) : ℕ) = appendDigit (positive bs) b := by
        cases b <;> simp [positive,appendDigit,PosNum.cast_bit0,PosNum.cast_bit1]
      rw [hv, digit_step _ _ _ (PosNum.cast_pos _), ih _ fuel (by simpa using h)]
      simp

private theorem length_le_value (bs : Word) : bs.length + 1 ≤ (positive bs : ℕ) := by
  induction bs with
  | nil => rfl
  | cons b bs ih => cases b <;> simp [positive,PosNum.cast_bit0,PosNum.cast_bit1] <;> omega

def decodeWord (n : ℕ) : Word := (scan (n,[]) n).2

theorem decodeWord_primrec : Primrec decodeWord :=
  Primrec.snd.comp (scan_primrec.comp (Primrec.id.pair (Primrec.const [])) Primrec.id)

@[simp] theorem decodeWord_code (w : Word) : decodeWord (wordCode w) = w := by
  unfold decodeWord wordCode
  rw [scan_positive _ _ _ (by have := length_le_value w.reverse; omega)]
  simp

abbrev TapeSymbol := TM2to1.Γ' PartrecToTM2.K' (fun _ => PartrecToTM2.Γ')

private def binaryDigit (b : Bool) : PartrecToTM2.Γ' := if b then .bit1 else .bit0

def lane (bottom : Bool) (s : PartrecToTM2.Γ') : TapeSymbol :=
  (bottom, Function.update (fun _ => none) .main (some s))

def marker : TapeSymbol := lane true .cons
def sentinel : TapeSymbol := lane false .bit1
def bit (b : Bool) : TapeSymbol := lane false (binaryDigit b)

theorem bits_ne : bit false ≠ bit true := by
  intro h
  have := congrArg (fun (x : TapeSymbol) => x.2 .main) h
  simp [bit, lane, binaryDigit] at this

theorem bit_ne_blank (b : Bool) : bit b ≠ (default : TapeSymbol) := by
  intro h
  have := congrArg (fun (x : TapeSymbol) => x.2 .main) h
  simp [bit, lane] at this

private theorem positiveDigits (bs : Word) :
    PartrecToTM2.trPosNum (positive bs) = bs.map binaryDigit ++ [.bit1] := by
  induction bs with
  | nil => rfl
  | cons b bs ih => cases b <;> simp [positive, PartrecToTM2.trPosNum, binaryDigit, ih]

private theorem trNat_positive (bs : Word) :
    PartrecToTM2.trNat (positive bs : ℕ) = bs.map binaryDigit ++ [.bit1] := by
  unfold PartrecToTM2.trNat
  rw [PosNum.of_to_nat]
  exact positiveDigits bs

/-- The translated halt recognizer starts with two fixed tape cells followed
by the unmodified input order. The leading one preserves leading zeros. -/
theorem initial_tape (w : Word) :
    TM2to1.trInit PartrecToTM2.K'.main (PartrecToTM2.trList [wordCode w]) =
      marker :: sentinel :: w.map bit := by
  simp only [wordCode, PartrecToTM2.trList, trNat_positive, TM2to1.trInit,
    List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.map_reverse, List.reverse_reverse, List.cons_append]
  change marker :: sentinel :: ((w.map binaryDigit).map (lane false)) = _
  rw [List.map_map]
  rfl

/-- Fixed finite support for all raw words, in the single-tape machine
obtained from the partial recursive program for the decoded language. -/
theorem tape_machine_of_re {L : Word → Prop} (hL : REPred L) :
    ∃ c : ToPartrec.Code,
      let _ : Inhabited PartrecToTM2.Λ' := ⟨PartrecToTM2.trNormal c .halt⟩
      let M := TM2to1.tr PartrecToTM2.tr
      (∃ S : Finset (TM1to0.Λ' M), TM0.Supports (TM1to0.tr M) ↑S) ∧
      ∀ w : Word, (TM0.eval (TM1to0.tr M) (marker :: sentinel :: w.map bit)).Dom ↔ L w := by
  have hd : REPred (fun n : ℕ => L (decodeWord n)) :=
    (show Partrec (fun w => Part.assert (L w) fun _ => Part.some ()) from hL).comp
      decodeWord_primrec.to_comp
  obtain ⟨c, hc⟩ := encodedMachine_dom hd
  refine ⟨c,?_⟩
  let _ : Inhabited PartrecToTM2.Λ' := ⟨PartrecToTM2.trNormal c .halt⟩
  have hs := PartrecToTM2.tr_supports c .halt
  refine ⟨⟨_, TM1to0.tr_supports _ (TM2to1.tr_supports _ hs)⟩, ?_⟩
  intro w
  rw [← initial_tape, TM1to0.tr_eval]
  refine (TM2to1.tr_eval_dom PartrecToTM2.tr PartrecToTM2.K'.main
    (PartrecToTM2.trList [wordCode w])).trans ?_
  have he : TM2.init PartrecToTM2.K'.main (PartrecToTM2.trList [wordCode w]) =
      PartrecToTM2.init c [wordCode w] := by
    unfold TM2.init PartrecToTM2.init
    congr 1
    funext k
    cases k <;> rfl
  simpa only [TM2.eval, he, Part.map, Encodable.encode_nat, Part.assert, decodeWord_code]
    using (hc (wordCode w)).trans (by simp [Part.assert])

def tapePrefix : List TapeSymbol := [marker, sentinel]

/-- A finitely supported single-tape recognizer on a fixed prefix and
one symbol per bit, uniformly in the raw input word. -/
theorem prefixedTM_of_re {L : Word → Prop} (hL : REPred L) :
    ∃ (Λ : Type) (start : Inhabited Λ) (T : @TM0.Machine TapeSymbol Λ start) (S : Finset Λ),
      @TM0.Supports TapeSymbol Λ start T ↑S ∧
      ∀ w : Word, (@TM0.eval TapeSymbol Λ start inferInstance T (tapePrefix ++ w.map bit)).Dom ↔ L w := by
  obtain ⟨c,h⟩ := tape_machine_of_re hL
  let _ : Inhabited PartrecToTM2.Λ' := ⟨PartrecToTM2.trNormal c .halt⟩
  obtain ⟨⟨S,hs⟩,hdom⟩ := h
  exact ⟨_,inferInstance,_,S,hs,hdom⟩

#guard wordCode [] == 1
#guard wordCode [false, false, true, false] == 18
#guard decodeWord 18 == [false, false, true, false]

end CoconutDecember.PET1RawREEquivalence.Encoding

namespace CoconutDecember.PET1RawREEquivalence
open Turing

/-- Restrict the labels of a supported TM0 to the actual finite support.
This keeps the alphabet, the input word, and the halting convention. -/
theorem finite_control {Γ Λ : Type} [Inhabited Γ] [Inhabited Λ]
    (M : TM0.Machine Γ Λ) (S : Finset Λ) (hs : TM0.Supports M (↑S : Set Λ)) :
    letI : Inhabited (↥S) := ⟨⟨default, hs.1⟩⟩
    ∃ R : TM0.Machine Γ (↥S), ∀ l : List Γ, (TM0.eval R l).Dom ↔ (TM0.eval M l).Dom := by
  classical
  let _ : Inhabited (↥S) := ⟨⟨default, hs.1⟩⟩
  let trim (q : Λ) : ↥S := if h : q ∈ S then ⟨q,h⟩ else default
  have htrim {q : Λ} (hq : q ∈ S) : (trim q).val = q := by simp [trim, hq]
  let pt : PointedMap Λ (↥S) := ⟨trim, Subtype.ext (htrim hs.1)⟩
  let symb : PointedMap Γ Γ := ⟨id,rfl⟩
  let R := M.map symb symb pt Subtype.val
  refine ⟨R, fun l => ?_⟩
  have hr := M.map_respects symb symb pt Subtype.val hs
    (fun _ => rfl) (fun _ h => htrim h)
  change (StateTransition.eval (TM0.step R) (TM0.init l)).Dom ↔
    (StateTransition.eval (TM0.step M) (TM0.init l)).Dom
  apply StateTransition.tr_eval_dom hr
  refine ⟨hs.1, ?_⟩
  change TM0.Cfg.mk (pt default) ((Tape.mk₁ l).map symb) = ⟨default,Tape.mk₁ l⟩
  rw [pt.map_pt', Tape.map_mk₁]
  simp [symb]

end CoconutDecember.PET1RawREEquivalence

namespace CoconutDecember.PET1RawREEquivalence.RawSimulation

open Turing PEFixedMachine
variable {Γ Λ Q S : Type*} [Inhabited Γ] [Inhabited Λ]

/-- A missing source instruction enters the designated accepting state in one step.
Moving rewrites the scanned symbol, and a source write keeps the head stationary. -/
def action (live : Λ → Q) (accept : Q) (code : Γ → S) (symbol : Γ) :
    Option (Λ × TM0.Stmt Γ) → Action Q S
  | none => ⟨accept, code symbol, .stay⟩
  | some (q, .move .left) => ⟨live q, code symbol, .left⟩
  | some (q, .move .right) => ⟨live q, code symbol, .right⟩
  | some (q, .write value) => ⟨live q, code value, .stay⟩

/-- The integer-tape head may be anywhere. Offset zero is precisely the
head of the source tape, on both the blank tail and every visited cell. -/
def Rep (live : Λ → Q) (code : Γ → S) (p : TapeConfig Q S) (c : TM0.Cfg Γ Λ) : Prop :=
  p.state = live c.q ∧ ∀ z : ℤ, p.tape (p.head+z) = code (c.Tape.nth z)

section Simulation

variable (tm : TM0.Machine Γ Λ) (P : Machine Q S) (live : Λ → Q) (accept : Q) (code : Γ → S)
variable (ht : ∀ q a, P.transition (live q) (code a) = some (action live accept code a (tm q a)))

include ht in
theorem step_spec {p : TapeConfig Q S} {c : TM0.Cfg Γ Λ} (h : Rep live code p c) :
    match TM0.step tm c with
    | none => (P.step p).state = accept
    | some c' => Rep live code (P.step p) c' := by
  rcases c with ⟨q,T⟩
  obtain ⟨hs, hcell⟩ := h
  have hread : p.tape p.head = code T.head := by simpa using hcell 0
  have hupdate : Function.update p.tape p.head (code T.head) = p.tape :=
    Function.update_eq_self_iff.mpr hread.symm
  cases e : tm q T.head with
  | none =>
    simp [TM0.step, Machine.step, hs, hread, ht, e, action]
  | some r =>
    rcases r with ⟨q', s⟩
    cases s with
    | move dir =>
      cases dir with
      | left =>
        simp only [eq_self, TM0.step, e, Option.map_some, Machine.step, hs, hread, ht, action, Rep,
          Move.displacement, hupdate, Tape.move_left_nth, true_and]
        intro z
        convert hcell (z-1) using 1
        congr 1
        omega
      | right =>
        simp only [eq_self, TM0.step, e, Option.map_some, Machine.step, hs, hread, ht, action, Rep,
          Move.displacement, hupdate, Tape.move_right_nth, true_and]
        intro z
        convert hcell (z+1) using 1
        congr 1
        omega
    | write v =>
      simp only [eq_self, TM0.step, e, Option.map_some, Machine.step, hs, hread, ht, action, Rep,
        Move.displacement, add_zero, Tape.write_nth, true_and]
      intro z
      by_cases hz : z = 0
      · simp [hz]
      · simpa [hz, Function.update_of_ne (show p.head+z ≠ p.head by omega)] using hcell z

private theorem run_shift (p : TapeConfig Q S) (t : ℕ) :
    P.run p (t+1) = P.run (P.step p) t := by
  induction t with
  | zero => rfl
  | succ t ih => exact congrArg P.step ih

include ht in
/-- Recognition from any already initialized pair of tapes. A preprocessor
can use arbitrary other states before entering this simulation. -/
theorem accepts_iff_eval_dom
    (hlive : ∀ q, live q ∉ P.accepting) (hacc : accept ∈ P.accepting)
    {p : TapeConfig Q S} {c : TM0.Cfg Γ Λ} (hpc : Rep live code p c) :
    (∃ t, (P.run p t).state ∈ P.accepting) ↔ (StateTransition.eval (TM0.step tm) c).Dom := by
  constructor
  · rintro ⟨t, h⟩
    induction t generalizing p c with
    | zero =>
      have hstate : p.state ∈ P.accepting := h
      exact (hlive c.q (hpc.1 ▸ hstate)).elim
    | succ t ih =>
      have hstep := step_spec tm P live accept code ht hpc
      cases he : TM0.step tm c with
      | none =>
        exact Part.dom_iff_mem.mpr ⟨c, StateTransition.mem_eval.mpr ⟨.refl, he⟩⟩
      | some c' =>
        rw [he] at hstep
        rw [run_shift] at h
        rw [StateTransition.reaches_eval (f := TM0.step tm) (Relation.ReflTransGen.single he)]
        exact ih hstep h
  · intro hd
    obtain ⟨last, hh⟩ := Part.dom_iff_mem.mp hd
    obtain ⟨hr, hf⟩ := StateTransition.mem_eval.mp hh
    have advance : ∃ t, Rep live code (P.run p t) last := by
      clear hh hf hd
      induction hr with
      | refl => exact ⟨0, hpc⟩
      | tail _ he ih =>
        obtain ⟨t, ht'⟩ := ih
        have hstep := step_spec tm P live accept code ht ht'
        rw [show TM0.step tm _ = some _ from he] at hstep
        exact ⟨t+1, hstep⟩
    obtain ⟨t, hrep⟩ := advance
    have hstep := step_spec tm P live accept code ht hrep
    rw [hf] at hstep
    exact ⟨t+1, hstep ▸ hacc⟩

include ht in
theorem accepts_iff_tm0_eval_dom
    (hlive : ∀ q, live q ∉ P.accepting) (hacc : accept ∈ P.accepting)
    (l : List Γ) {p : TapeConfig Q S} (hpc : Rep live code p (TM0.init l)) :
    (∃ t, (P.run p t).state ∈ P.accepting) ↔ (TM0.eval tm l).Dom :=
  accepts_iff_eval_dom tm P live accept code ht hlive hacc hpc

end Simulation

def machine (tm : TM0.Machine Γ Λ) (code : Γ → S) (read : S → Γ)
    (bit : Bool → S) (hbit : bit false ≠ bit true) : Machine (Option Λ) S where
  initial := some default
  accepting := {none}
  blank := code default
  bit := bit
  bits_ne := hbit
  transition
    | none, _ => none
    | some q, sym => some (action some none code (read sym) (tm q (read sym)))

private theorem contents_mk₁ (code : Γ → S) (l : List Γ) (z : ℤ) :
    contents (code default) [] (l.map code) z = code ((Tape.mk₁ l).nth z) := by
  cases z with
  | ofNat n =>
    change (l.map code).getD n (code default) = code ((Tape.mk' (ListBlank.mk []) (ListBlank.mk l)).nth (n:ℤ))
    rw [Tape.mk'_nth_nat, ListBlank.nth_mk, ← List.getD_default_eq_getI]
    simp [List.getD_eq_getElem?_getD, Option.getD_map]
  | negSucc n =>
    change [].getD n (code default) = code ((ListBlank.mk ([] : List Γ)).nth n)
    simp

/-- The same fixed machine works for every source input list; its input
bits can be chosen freely before a prefix writer or encoder is attached. -/
theorem machine_accepts_iff (tm : TM0.Machine Γ Λ) (code : Γ → S) (read : S → Γ)
    (bit : Bool → S) (hbit : bit false ≠ bit true) (hdecode : Function.LeftInverse read code)
    (l : List Γ) :
    (∃ t, ((machine tm code read bit hbit).run
      ⟨some default, 0, contents (code default) [] (l.map code)⟩ t).state ∈
        (machine tm code read bit hbit).accepting) ↔ (TM0.eval tm l).Dom := by
  refine accepts_iff_tm0_eval_dom tm _ some none code ?_ ?_ ?_ l ?_
  · intro q a
    simp [machine, hdecode a]
  · intro q
    simp [machine]
  · simp [machine]
  · exact ⟨rfl, fun z => by simpa [TM0.init] using contents_mk₁ code l z⟩


end CoconutDecember.PET1RawREEquivalence.RawSimulation

namespace CoconutDecember.PET1RawREEquivalence.RawInit

open PEFixedMachine

variable {Q Γ : Type}

/-- The input can contain any finite string over the source alphabet. -/
def startList (M : Machine Q Γ) (l : List Γ) : TapeConfig Q Γ :=
  ⟨M.initial, 0, contents M.blank [] l⟩

def AcceptsList (M : Machine Q Γ) (l : List Γ) : Prop :=
  ∃ t, (M.run (startList M l) t).state ∈ M.accepting

theorem startList_bits (M : Machine Q Γ) (w : List Bool) :
    startList M (w.map M.bit) = M.start w.get := by
  unfold startList Machine.start
  congr 2
  exact (List.ofFn_getElem_eq_map w M.bit).symm

private def running : Q ↪ Bool ⊕ Q := ⟨Sum.inr, Sum.inr_injective⟩

/-- Preserve the first input symbol, move into the blank cell immediately
to its left, write the new symbol there, and enter the old initial state. -/
def prependOne (M : Machine Q Γ) (s : Γ) : Machine (Bool ⊕ Q) Γ where
  initial := .inl false
  accepting := M.accepting.map running
  blank := M.blank
  bit := M.bit
  bits_ne := M.bits_ne
  transition
    | .inl false, a => some ⟨.inl true, a, .left⟩
    | .inl true, _ => some ⟨.inr M.initial, s, .stay⟩
    | .inr q, a => (M.transition q a).map fun b => ⟨.inr b.next, b.write, b.move⟩

private def shifted (c : TapeConfig Q Γ) : TapeConfig (Bool ⊕ Q) Γ :=
  ⟨.inr c.state, c.head - 1, fun z => c.tape (z + 1)⟩

private theorem step_shifted (M : Machine Q Γ) (s : Γ) (c : TapeConfig Q Γ) :
    (prependOne M s).step (shifted c) = shifted (M.step c) := by
  simp only [Machine.step, prependOne, shifted, sub_add_cancel]
  cases h : M.transition c.state (c.tape c.head) with
  | none => rfl
  | some b =>
    apply TapeConfig.ext
    · rfl
    · change c.head - 1 + b.move.displacement = c.head + b.move.displacement - 1
      omega
    · funext z
      change Function.update (fun i => c.tape (i+1)) (c.head-1) b.write z =
        Function.update c.tape c.head b.write (z+1)
      by_cases hz : z = c.head - 1
      · subst z; simp
      · rw [Function.update_of_ne hz, Function.update_of_ne (by omega : z+1 ≠ c.head)]

private theorem left_cell (b a : Γ) (l : List Γ) (z : ℤ) :
    Function.update (contents b [] l) (-1) a z = contents b [] (a :: l) (z+1) := by
  cases z with
  | ofNat n =>
    rw [Function.update_of_ne (by simp : Int.ofNat n ≠ -1)]
    rfl
  | negSucc n =>
    cases n with
    | zero => simp [contents]
    | succ n =>
      rw [Function.update_of_ne (by omega : Int.negSucc (n+1) ≠ -1)]
      change b = contents b [] (a::l) (Int.negSucc (n+1)+1)
      rw [show Int.negSucc (n+1)+1 = Int.negSucc n by omega]; rfl

private theorem entry (M : Machine Q Γ) (a : Γ) (l : List Γ) :
    (prependOne M a).run (startList (prependOne M a) l) 2 = shifted (startList M (a :: l)) := by
  change TapeConfig.mk (Sum.inr M.initial : Bool ⊕ Q) _ _ = _
  apply TapeConfig.ext
  · rfl
  · rfl
  · change Function.update
      (Function.update (contents M.blank [] l) 0 (contents M.blank [] l 0)) (-1) a =
        fun z => contents M.blank [] (a :: l) (z+1)
    rw [Function.update_eq_self]
    exact funext (left_cell M.blank a l)

theorem prependOne_run (M : Machine Q Γ) (a : Γ) (l : List Γ) (t : ℕ) :
    (prependOne M a).run (startList (prependOne M a) l) (t+2) =
      shifted (M.run (startList M (a::l)) t) := by
  induction t with
  | zero => exact entry M a l
  | succ t ih =>
    change (prependOne M a).step ((prependOne M a).run (startList (prependOne M a) l) (t+2)) = _
    rw [ih, step_shifted]
    rfl

private theorem running_mem (M : Machine Q Γ) (a : Γ) (q : Q) :
    Sum.inr q ∈ (prependOne M a).accepting ↔ q ∈ M.accepting := by
  simp [prependOne, running]

private theorem init_not_mem (M : Machine Q Γ) (a : Γ) (q : Bool) :
    Sum.inl q ∉ (prependOne M a).accepting := by
  simp [prependOne, running]

theorem prependOne_accepts (M : Machine Q Γ) (a : Γ) (l : List Γ) :
    AcceptsList (prependOne M a) l ↔ AcceptsList M (a :: l) := by
  constructor
  · rintro ⟨t,h⟩
    rcases t with _ | t
    · exact False.elim (init_not_mem M a false h)
    rcases t with _ | t
    · exact False.elim (init_not_mem M a true h)
    rw [prependOne_run] at h
    exact ⟨t, (running_mem M a _).mp h⟩
  · rintro ⟨t,h⟩
    refine ⟨t+2, ?_⟩
    rw [prependOne_run]
    exact (running_mem M a _).mpr h

/-- Prefixes have fixed length and content; their finite control is
compiled once, independently of the suffix. -/
theorem prefixMachine [Fintype Q] (M : Machine Q Γ) (pre : List Γ) :
    ∃ (S : Type) (_ : Fintype S) (N : Machine S Γ),
      N.blank = M.blank ∧ N.bit = M.bit ∧
      ∀ l : List Γ, AcceptsList N l ↔ AcceptsList M (pre ++ l) := by
  induction pre generalizing Q with
  | nil => exact ⟨Q, inferInstance, M, rfl, rfl, fun _ => Iff.rfl⟩
  | cons a rest ih =>
    obtain ⟨S,iS,N,hb,hi,h⟩ := ih (prependOne M a)
    exact ⟨S,iS,N,hb,hi,fun l => (h l).trans (prependOne_accepts M a (rest++l))⟩

/-- The caller starts the PE source exactly on its raw input tape. -/
theorem prefixRaw [Fintype Q] (M : Machine Q Γ) (pre : List Γ) :
    ∃ (S : Type) (_ : Fintype S) (N : Machine S Γ),
      ∀ w : List Bool, (∃ t, (N.run (N.start w.get) t).state ∈ N.accepting) ↔
        AcceptsList M (pre ++ w.map M.bit) := by
  obtain ⟨S,iS,N,_,hi,h⟩ := prefixMachine M pre
  refine ⟨S,iS,N,fun w => ?_⟩
  rw [← startList_bits, ← hi]
  exact h (w.map N.bit)

end CoconutDecember.PET1RawREEquivalence.RawInit

namespace CoconutDecember.PET1RawREEquivalence

open PET1NoDeadlineRE PET1EffectiveWindow Encoding PEFixedMachine Turing

private instance stackIndexFintype : Fintype PartrecToTM2.K' where
  elems := {.main, .rev, .aux, .stack}
  complete i := by cases i <;> decide

/-- The finitely supported recognizer on the prefixed tape gives one
finite-control PE source machine on the raw bits, uniformly for all words. -/
theorem source_of_supported {Γ Λ : Type} [Inhabited Γ] [Inhabited Λ]
    (T : TM0.Machine Γ Λ) (S : Finset Λ) (hs : TM0.Supports T (↑S : Set Λ))
    (pre : List Γ) (bits : Bool → Γ) (hbits : bits false ≠ bits true) :
    ∃ (Q : Type) (_ : Fintype Q) (M : Machine Q Γ), ∀ w : Word,
      (∃ t, (M.run (M.start w.get) t).state ∈ M.accepting) ↔
        (TM0.eval T (pre ++ w.map bits)).Dom := by
  classical
  let _ : Inhabited (↥S) := ⟨⟨default, hs.1⟩⟩
  obtain ⟨R,hR⟩ := finite_control T S hs
  let B := RawSimulation.machine R id id bits hbits
  obtain ⟨Q,hQ,M,hM⟩ := RawInit.prefixRaw B pre
  refine ⟨Q,hQ,M,fun w => (hM w).trans ?_⟩
  change RawInit.AcceptsList B (pre ++ w.map bits) ↔ _
  apply Iff.trans _ (hR (pre ++ w.map bits))
  have h := RawSimulation.machine_accepts_iff R id id bits hbits (fun _ => rfl) (pre ++ w.map bits)
  unfold RawInit.AcceptsList RawInit.startList B
  rw [List.map_id] at h
  exact h

/-- Every mathlib RE language has a recognizer in the paper's machine
model, starting on the original binary input at integer tape position zero. -/
theorem raw_machine_of_re {L : Word → Prop} (hL : REPred L) :
    ∃ (Q : Type) (_ : Fintype Q) (M : Machine Q TapeSymbol), ∀ w : Word,
      (∃ t, (M.run (M.start w.get) t).state ∈ M.accepting) ↔ L w := by
  obtain ⟨Λ,iΛ,T,S,hs,hT⟩ := prefixedTM_of_re hL
  let _ : Inhabited Λ := iΛ
  obtain ⟨Q,hQ,M,hM⟩ := source_of_supported T S hs tapePrefix bit bits_ne
  exact ⟨Q,hQ,M,fun w => (hM w).trans (hT w)⟩

/-- For each prescribed positive rational LayerNorm constant, the fixed
geometric PE decoders recognize precisely the mathlib RE predicates on raw
binary words. The same language predicate occurs on both sides. -/
theorem language_iff (eps : ℚ) (hε : 0 < eps) (L : List Bool → Prop) :
    REPred L ↔ ∃ (d depth : ℕ) (net : Fin depth → I4.LayerWeights d)
      (D : PET1NoDeadlineRE.Decoder net), D.eps = eps ∧ D.Recognizes L := by
  classical
  constructor
  · intro hL
    obtain ⟨Q, hQ, M, hM⟩ := raw_machine_of_re hL
    let _ : Fintype Q := hQ
    let eQ := Fintype.equivFin Q
    let eΓ := Fintype.equivFin TapeSymbol
    let D := Forward.decoder (M.compileWith eQ eΓ) eps hε
    refine ⟨_,5,_,D,rfl,?_⟩
    have sim := Forward.recognizes_machine M eQ eΓ eps hε
    exact ⟨fun w hw => sim.positive w ((hM w).mpr hw),
      fun w hw => sim.negative w (fun h => hw ((hM w).mp h))⟩
  · rintro ⟨_,_,_,D,_,hr⟩
    exact PET1EffectiveWindow.language_re D hr

end CoconutDecember.PET1RawREEquivalence

namespace CoconutDecember.PET1RawREEquivalence.Encoding.Boundary
open Turing
open PartrecToTM2
private def inputFrames (w : List Bool) :=
  (TM2to1.trInit (Γ := fun _ : K' => Γ') K'.main (trList [wordCode w])).map fun x =>
    (x.1, x.2 .main, x.2 .rev, x.2 .aux, x.2 .stack)
private def expected (m : Bool) (s : Γ') :
    Bool × Option Γ' × Option Γ' × Option Γ' × Option Γ' :=
  (m,some s,none,none,none)
#guard inputFrames [] == [expected true .cons, expected false .bit1]
#guard inputFrames [false, false, true, false] ==
  [expected true .cons, expected false .bit1, expected false .bit0, expected false .bit0,
   expected false .bit1, expected false .bit0]
#guard inputFrames [false] != inputFrames []
#guard inputFrames [false, true] != inputFrames [true]
#guard inputFrames [true, false] != inputFrames [true]
#guard inputFrames [false] ==
  [expected true .cons, expected false .bit1, expected false .bit0]
#guard inputFrames [false,false] ==
  [expected true .cons, expected false .bit1, expected false .bit0, expected false .bit0]
#guard inputFrames [false,true] ==
  [expected true .cons, expected false .bit1, expected false .bit0, expected false .bit1]
#guard inputFrames [true,false] ==
  [expected true .cons, expected false .bit1, expected false .bit1, expected false .bit0]
end CoconutDecember.PET1RawREEquivalence.Encoding.Boundary

namespace CoconutDecember.PET1RawREEquivalence.Boundary

open RawInit PEFixedMachine Encoding Turing.PartrecToTM2

/-- Compare the bottom flag and all four tracks of the translated tape. -/
private def cell (s : TapeSymbol) :=
  (s.1, s.2 .main, s.2 .rev, s.2 .aux, s.2 .stack)

/-- Read the two initialization symbols and then test the first two raw
digits, accepting a word beginning with 01. Failed tests have no transition. -/
private def checker : Machine (Fin 5) TapeSymbol where
  initial := 0
  accepting := {4}
  blank := default
  bit := Encoding.bit
  bits_ne := Encoding.bits_ne
  transition q g :=
    if q = 0 ∧ cell g = cell marker then some ⟨1,g,.right⟩
    else if q = 1 ∧ cell g = cell sentinel then some ⟨2,g,.right⟩
    else if q = 2 ∧ cell g = cell (Encoding.bit false) then some ⟨3,g,.right⟩
    else if q = 3 ∧ cell g = cell (Encoding.bit true) then some ⟨4,g,.stay⟩
    else none

private def prepared := prependOne (prependOne checker marker) sentinel

private def atTime (w : List Bool) := prepared.run (prepared.start w.get)

private def accepted (w : List Bool) (n : ℕ) := decide ((atTime w n).state ∈ prepared.accepting)

private def entryCheck (w : List Bool) : Bool := Id.run do
  let c := atTime w 4
  let data := (List.range w.length).map (fun i => cell (c.tape (i : ℤ)))
  return c.head == -2 && c.state == Sum.inr (Sum.inr 0) &&
    cell (c.tape (-3)) == cell default && cell (c.tape (-2)) == cell marker &&
    cell (c.tape (-1)) == cell sentinel &&
    data == w.map (fun b => cell (Encoding.bit b)) &&
    cell (c.tape (w.length : ℤ)) == cell default

#guard [[],[false,false],[false,true],[true,false]].all entryCheck
#guard (List.range 8).all (fun t => !(accepted [false,true] t)) && accepted [false,true] 8

private theorem stays_after (w : List Bool) (n : ℕ)
    (hf : prepared.step (atTime w n) = atTime w n) (k : ℕ) :
    atTime w (n+k) = atTime w n := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change prepared.step (atTime w (n+k)) = _
    rw [ih,hf]

private theorem never_of_frozen (w : List Bool) (n : ℕ)
    (early : ∀ t ≤ n, accepted w t = false)
    (hf : prepared.step (atTime w n) = atTime w n) (t : ℕ) :
    accepted w t = false := by
  by_cases h : t ≤ n
  · exact early t h
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_ge h)
    simpa only [accepted, stays_after w n hf k] using early n le_rfl

/-- Concrete rejecting runs remain at their first failed read for every
later observation. The empty input fails on the first blank after the prefix. -/
theorem rejected_inputs_never_accept (t : ℕ) :
    accepted [] t = false ∧ accepted [false,false] t = false ∧ accepted [true,false] t = false := by
  refine ⟨never_of_frozen [] 6 ?_ (by rfl) t,
    never_of_frozen [false,false] 7 ?_ (by rfl) t,
    never_of_frozen [true,false] 6 ?_ (by rfl) t⟩ <;>
    intro j hj <;> interval_cases j <;> rfl

end CoconutDecember.PET1RawREEquivalence.Boundary

namespace CoconutDecember.PET1RawREEquivalence.RawSimulation.Checks
open Turing PEFixedMachine

private def moving : TM0.Machine Bool (Fin 4) := fun q b =>
  if q = 0 then some (1,.move .left)
  else if q = 1 then some (2,.write true)
  else if q = 2 then some (3,.move .right)
  else if b then none else some (3,.write false)

private def compiled := machine moving id id id (by decide)
private def start (w : List Bool) : TapeConfig (Option (Fin 4)) Bool :=
  ⟨some 0, 0, contents false [] w⟩
private def snapshot (w : List Bool) (n : ℕ) :=
  let p := compiled.run (start w) n
  (p.state, p.head, p.tape (-1), p.tape 0)

#guard snapshot [true] 1 == (some 1, -1, false, true)
#guard snapshot [true] 2 == (some 2, -1, true, true)
#guard snapshot [true] 3 == (some 3, 0, true, true)
#guard snapshot [true] 4 == (none, 0, true, true)
#guard snapshot [true] 5 == (none, 0, true, true)
#guard snapshot [] 10 == (some 3, 0, true, false)

example : (TM0.eval moving [true]).Dom := by
  apply (machine_accepts_iff moving id id id (by decide) (fun _ => rfl) [true]).mp
  exact ⟨4, by decide⟩

private def loop : TM0.Machine Bool Unit := fun _ _ => some ((), .move .right)

example : ¬ (TM0.eval loop []).Dom := by
  intro h
  rcases Part.dom_iff_mem.mp (show (StateTransition.eval (TM0.step loop) (TM0.init [])).Dom from h)
    with ⟨c,hc⟩
  have hf := (StateTransition.mem_eval.mp hc).2
  rcases c with ⟨q,T⟩
  simp [TM0.step, loop] at hf

end CoconutDecember.PET1RawREEquivalence.RawSimulation.Checks
