import Coconut.Acceptance
import Coconut.RobustCodeStackDecode
import Mathlib.Computability.TuringMachine.ToPartrec
import Mathlib.Computability.Halting
import Mathlib.Data.Fintype.EquivFin

/-!
# A fixed NoPE source machine on unprefixed binary words

The coding and finite support argument below are ported from PET1NoDeadlineRE
and PET1RawREEquivalence (3fa824ec). Only the input alphabet and control
are renumbered. The two fixed cells are written by the machine itself.
The time index for compilation starts at the original raw word.
-/

namespace Coconut.T3RawSource

abbrev Word := List Bool

namespace Encoding

open Turing Encodable

/-- Compile a partial recursive recognizer to a machine on finite encodings. -/
theorem encodedMachine_eval {α β : Type} [Primcodable α] [Primcodable β]
    {f : α →. β} (hf : Partrec f) :
    ∃ c : Turing.ToPartrec.Code, ∀ a : α,
      StateTransition.eval (Turing.TM2.step Turing.PartrecToTM2.tr)
          (Turing.PartrecToTM2.init c [encode a]) =
        (fun b : β => Turing.PartrecToTM2.halt [encode b]) <$> f a := by
  let g : ℕ →. ℕ := fun n => Part.bind (decode (α := α) n) fun a => (f a).map encode
  have hg : Nat.Partrec g := hf
  obtain ⟨c, hc⟩ := Turing.ToPartrec.Code.exists_code (Nat.Partrec'.part_iff₁.mpr (Partrec.nat_iff.mpr hg))
  refine ⟨c, fun a => ?_⟩
  rw [Turing.PartrecToTM2.tr_eval]
  let v : List.Vector ℕ 1 := ⟨[encode a], rfl⟩
  have hcode : c.eval [encode a] = (fun n : ℕ => [n]) <$> g (encode a) := hc v
  rw [hcode]
  simp [g, Encodable.encodek, Part.map_map, Function.comp_def]
  rfl

theorem encodedMachine_dom {α β : Type} [Primcodable α] [Primcodable β]
    {f : α →. β} (hf : Partrec f) :
    ∃ c : Turing.ToPartrec.Code, ∀ a : α,
      (StateTransition.eval (Turing.TM2.step Turing.PartrecToTM2.tr)
          (Turing.PartrecToTM2.init c [encode a])).Dom ↔ (f a).Dom := by
  obtain ⟨c, hc⟩ := encodedMachine_eval hf
  exact ⟨c, fun a => by rw [hc]; rfl⟩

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

end Encoding

open Turing TapeMachine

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

namespace Simulation

variable {Γ Λ : Type} [Inhabited Γ] [Inhabited Λ] {q m : ℕ}

/-- A missing source instruction enters the designated accepting state in one step.
Moving rewrites the scanned symbol, and a source write keeps the head stationary. -/
def action (live : Λ → Fin q) (accept : Fin q) (code : Γ → Fin m) (symbol : Γ) :
    Option (Λ × TM0.Stmt Γ) → Instruction q m
  | none => ⟨accept, code symbol, .stay⟩
  | some (q, .move .left) => ⟨live q, code symbol, .left⟩
  | some (q, .move .right) => ⟨live q, code symbol, .right⟩
  | some (q, .write value) => ⟨live q, code value, .stay⟩

/-- The integer-tape head may be anywhere. Offset zero is precisely the
head of the source tape, on both the blank tail and every visited cell. -/
def Rep (live : Λ → Fin q) (code : Γ → Fin m) (p : Config q m) (c : TM0.Cfg Γ Λ) : Prop :=
  p.state = live c.q ∧ ∀ z : ℤ, p.tape (p.head+z) = code (c.Tape.nth z)

section Soundness

variable (tm : TM0.Machine Γ Λ) (P : Program q m) (live : Λ → Fin q) (accept : Fin q) (code : Γ → Fin m)
variable (ht : ∀ q a, P.delta (live q) (code a) = some (action live accept code a (tm q a)))

include ht in
theorem step_spec {p : Config q m} {c : TM0.Cfg Γ Λ} (h : Rep live code p c) :
    match TM0.step tm c with
    | none => (step P p).state = accept
    | some c' => Rep live code (step P p) c' := by
  rcases c with ⟨q,T⟩
  obtain ⟨hs, hcell⟩ := h
  have hread : p.tape p.head = code T.head := by simpa using hcell 0
  have hupdate : Function.update p.tape p.head (code T.head) = p.tape :=
    Function.update_eq_self_iff.mpr hread.symm
  cases e : tm q T.head with
  | none =>
    simp [TM0.step, step, execute, hs, hread, ht, e, action]
  | some r =>
    rcases r with ⟨q', s⟩
    cases s with
    | move dir =>
      cases dir with
      | left =>
        simp only [eq_self, TM0.step, e, Option.map_some, step, execute, hs, hread, ht, action, Rep,
          displacement, hupdate, Tape.move_left_nth, true_and]
        intro z
        convert hcell (z-1) using 1
        congr 1
        omega
      | right =>
        simp only [eq_self, TM0.step, e, Option.map_some, step, execute, hs, hread, ht, action, Rep,
          displacement, hupdate, Tape.move_right_nth, true_and]
        intro z
        convert hcell (z+1) using 1
        congr 1
        omega
    | write v =>
      simp only [eq_self, TM0.step, e, Option.map_some, step, execute, hs, hread, ht, action, Rep,
        displacement, add_zero, Tape.write_nth, true_and]
      intro z
      by_cases hz : z = 0
      · simp [hz]
      · simpa [hz, Function.update_of_ne (show p.head+z ≠ p.head by omega)] using hcell z

include ht in
/-- Recognition from any already initialized pair of tapes. A preprocessor
can use arbitrary other states before entering this simulation. -/
theorem accepts_iff_eval_dom
    (hlive : ∀ q, live q ≠ accept)
    {p : Config q m} {c : TM0.Cfg Γ Λ} (hpc : Rep live code p c) :
    (∃ t, (run P p t).state = accept) ↔ (StateTransition.eval (TM0.step tm) c).Dom := by
  constructor
  · rintro ⟨t, h⟩
    induction t generalizing p c with
    | zero =>
      have hstate : p.state = accept := h
      exact (hlive c.q (hpc.1 ▸ hstate)).elim
    | succ t ih =>
      have hstep := step_spec tm P live accept code ht hpc
      cases he : TM0.step tm c with
      | none =>
        exact Part.dom_iff_mem.mpr ⟨c, StateTransition.mem_eval.mpr ⟨.refl, he⟩⟩
      | some c' =>
        rw [he] at hstep
        rw [Nat.add_comm, Acceptance.run_add] at h
        rw [StateTransition.reaches_eval (f := TM0.step tm) (Relation.ReflTransGen.single he)]
        exact ih hstep h
  · intro hd
    obtain ⟨last, hh⟩ := Part.dom_iff_mem.mp hd
    obtain ⟨hr, hf⟩ := StateTransition.mem_eval.mp hh
    have advance : ∃ t, Rep live code (run P p t) last := by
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
    exact ⟨t+1, hstep⟩

include ht in
theorem accepts_iff_tm0_eval_dom
    (hlive : ∀ q, live q ≠ accept)
    (l : List Γ) {p : Config q m} (hpc : Rep live code p (TM0.init l)) :
    (∃ t, (run P p t).state = accept) ↔ (TM0.eval tm l).Dom :=
  accepts_iff_eval_dom tm P live accept code ht hlive hpc

end Soundness

private theorem contents_mk₁ (code : Γ → Fin m) (l : List Γ) (z : ℤ) :
    contents (code default) [] (l.map code) z = code ((Tape.mk₁ l).nth z) := by
  cases z with
  | ofNat n =>
    change (l.map code).getD n (code default) = code ((Tape.mk' (ListBlank.mk []) (ListBlank.mk l)).nth (n:ℤ))
    rw [Tape.mk'_nth_nat, ListBlank.nth_mk, ← List.getD_default_eq_getI]
    simp [List.getD_eq_getElem?_getD, Option.getD_map]
  | negSucc n =>
    change [].getD n (code default) = code ((ListBlank.mk ([] : List Γ)).nth n)
    simp

/-- States 0, 1, 2 move off the input, write the sentinel and write the
marker, respectively. State 3 is reserved for acceptance. -/
def build (tm : TM0.Machine Γ Λ) (e : (Fin 4 ⊕ Λ) ≃ Fin q) (code : Γ → Fin m)
    (read : Fin m → Γ) (a b : Γ) : Program q m where
  blank := code default
  delta s x :=
    match e.symm s with
    | .inl i =>
      if i = 0 then some ⟨e (.inl 1), x, .left⟩
      else if i = 1 then some ⟨e (.inl 2), code b, .left⟩
      else if i = 2 then some ⟨e (.inr default), code a, .stay⟩
      else none
    | .inr i => some (action (fun j => e (.inr j)) (e (.inl 3)) code (read x) (tm i (read x)))

private theorem prefixed (blank a b : Fin m) (l : List (Fin m)) (z : ℤ) :
    Function.update (Function.update (contents blank [] l) (-1) b) (-2) a (-2 + z) =
      contents blank [] (a :: b :: l) z := by
  cases z with
  | negSucc n =>
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
    rw [show (-2 : ℤ) + .negSucc n = .negSucc (n+2) by omega]
    simp [contents]
  | ofNat n =>
    cases n with
    | zero => rfl
    | succ n =>
      cases n with
      | zero => rfl
      | succ k =>
        rw [show (-2 : ℤ) + Int.ofNat (k+1+1) = Int.ofNat k by simp only [Int.ofNat_eq_natCast]; omega]
        rw [Function.update_of_ne (by simp only [Int.ofNat_eq_natCast]; omega),
          Function.update_of_ne (by simp only [Int.ofNat_eq_natCast]; omega)]
        simp [contents]

section Boot

variable (tm : TM0.Machine Γ Λ) (e : (Fin 4 ⊕ Λ) ≃ Fin q) (code : Γ → Fin m)
  (read : Fin m → Γ) (a b : Γ) (l : List Γ)

local notation "P" => build tm e code read a b
local notation "start" => initial (code default) (e (Sum.inl 0)) (List.map code l)

private theorem first :
    run P start 1 =
      ⟨e (.inl 1), -1, contents (code default) [] (l.map code)⟩ := by
  rw [initial_decode]
  have h : (fun z => contents (code default) [] (l.map code) (z - 0)) =
      contents (code default) [] (l.map code) := by simp
  simp only [run, step, decode, h, build, Equiv.symm_apply_apply, if_true,
    execute, displacement, zero_add]
  rw [Function.update_eq_self_iff.mpr rfl]

private theorem second :
    run P start 2 =
      ⟨e (.inl 2), -2, Function.update (contents (code default) [] (l.map code)) (-1) (code b)⟩ := by
  change step P (run P start 1) = _
  rw [first]
  simp only [step, build, Equiv.symm_apply_apply, if_neg (show (1 : Fin 4) ≠ 0 by decide),
    if_true, execute, displacement]
  rfl

/-- After three actual source steps the head is at −2, also for the empty word. -/
theorem entry :
    Rep (fun j => e (.inr j)) code (run P start 3) (TM0.init (a :: b :: l)) := by
  change Rep _ _ (step P (run P start 2)) _
  rw [second]
  simp only [step, build, Equiv.symm_apply_apply, if_neg (show (2 : Fin 4) ≠ 0 by decide),
    if_neg (show (2 : Fin 4) ≠ 1 by decide), if_true, execute, displacement, add_zero]
  refine ⟨rfl, fun z => ?_⟩
  exact (prefixed (code default) (code a) (code b) (l.map code) z).trans
    (contents_mk₁ code (a :: b :: l) z)

/-- No accepting control can occur during initialization. Hence divergence
of the underlying partial computation rules out a hit at *every* time. -/
theorem build_accepts (left : Function.LeftInverse read code) :
    (∃ t, (run P start t).state = e (.inl 3)) ↔ (TM0.eval tm (a :: b :: l)).Dom := by
  have ht : ∀ i x, (P).delta (e (.inr i)) (code x) =
      some (action (fun j => e (.inr j)) (e (.inl 3)) code x (tm i x)) := by
    intro i x
    simp [build, left x]
  have h := accepts_iff_tm0_eval_dom tm P (fun j => e (.inr j)) (e (.inl 3)) code ht
    (fun _ h => by cases e.injective h) _ (entry tm e code read a b l)
  rw [← h]
  constructor
  · rintro ⟨t, hit⟩
    match t with
    | 0 => exact False.elim ((by decide : (0 : Fin 4) ≠ 3) (Sum.inl.inj (e.injective hit)))
    | 1 =>
      rw [first] at hit
      exact False.elim ((by decide : (1 : Fin 4) ≠ 3) (Sum.inl.inj (e.injective hit)))
    | 2 =>
      rw [second] at hit
      exact False.elim ((by decide : (2 : Fin 4) ≠ 3) (Sum.inl.inj (e.injective hit)))
    | t+3 =>
      rw [Nat.add_comm, Acceptance.run_add] at hit
      exact ⟨t,hit⟩
  · rintro ⟨t, hit⟩
    exact ⟨3+t, by rw [Acceptance.run_add]; exact hit⟩

end Boot
end Simulation

open RobustCodeStackDecode (symbol)

/-- Keep the prescribed codes 0 and 1. All other cells, including the
blank, use indices at least 2. Unused alphabet indices are harmless. -/
theorem number_symbols {Γ : Type} [Fintype Γ] (bits : Bool → Γ)
    (hne : bits false ≠ bits true) :
    ∃ (m : ℕ) (hm : 2 ≤ m) (code : Γ → Fin m),
      Function.Injective code ∧ ∀ b, code (bits b) = symbol hm b := by
  classical
  let e := Fintype.equivFin Γ
  let m := Fintype.card Γ + 2
  have hm : 2 ≤ m := by unfold m; omega
  let other (x : Γ) : Fin m := ⟨(e x).val + 2, Nat.add_lt_add_right (e x).isLt 2⟩
  let code (x : Γ) := if x = bits false then symbol hm false
    else if x = bits true then symbol hm true else other x
  refine ⟨m, hm, code, ?_, ?_⟩
  · intro x y eq
    have hev := congrArg Fin.val eq
    unfold code at hev
    split_ifs at hev <;> simp only [symbol, other, Bool.false_eq_true, if_false, if_true] at hev
      <;> first | (subst_vars; rfl) | exact e.injective (Fin.ext (by omega))
  · intro b
    cases b <;> simp [code, Ne.symm hne]

section Compilation

variable {q m : ℕ}

/-- Step 0 is the handoff itself. There is no time reindexing when
compiling the raw machine, even on halting configurations. -/
theorem raw_run_decode (M : Program q m) (hm : 2 ≤ m) (q₀ : Fin q) (w : Word) (t : ℕ) :
    let c : Machine.Config q m := ⟨q₀, [], w.map (symbol hm)⟩
    run M (initial M.blank q₀ (w.map (symbol hm))) t =
      decode M.blank (heads M 0 c t) (MachineScale.configurations (compile M) c t) := by
  rw [initial_decode, run_decode]

theorem raw_step (M : Program q m) (hm : 2 ≤ m) (q₀ : Fin q) (w : Word) (t : ℕ) :
    (MachineScale.configurations (compile M) ⟨q₀, [], w.map (symbol hm)⟩ t).state =
      (run M (initial M.blank q₀ (w.map (symbol hm))) t).state := by
  rw [raw_run_decode]
  rfl

/-- This applies also to machines accepting immediately at the handoff. -/
theorem raw_accepts (M : Program q m) (hm : 2 ≤ m) (q₀ : Fin q) (A : Finset (Fin q))
    (w : Word) :
    (∃ t, (MachineScale.configurations (compile (Acceptance.absorb M A))
      ⟨q₀, [], w.map (symbol hm)⟩ t).state ∈ A) ↔
    ∃ t, (run M (initial M.blank q₀ (w.map (symbol hm))) t).state ∈ A := by
  simp only [raw_step]
  exact Acceptance.reaches_accept_iff M A _

theorem raw_persistent (M : Program q m) (hm : 2 ≤ m) (q₀ : Fin q) (A : Finset (Fin q))
    (w : Word) (t k : ℕ)
    (h : (MachineScale.configurations (compile (Acceptance.absorb M A))
      ⟨q₀, [], w.map (symbol hm)⟩ t).state ∈ A) :
    MachineScale.configurations (compile (Acceptance.absorb M A))
      ⟨q₀, [], w.map (symbol hm)⟩ (t+k) =
    MachineScale.configurations (compile (Acceptance.absorb M A))
      ⟨q₀, [], w.map (symbol hm)⟩ t := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [← Nat.add_assoc, MachineScale.configurations, ih]
    apply Machine.halt_identity
    simp only [compile, Acceptance.absorb] at h ⊢
    rw [if_pos h]
    rfl

end Compilation

open Encoding

private instance stackIndexFintype : Fintype PartrecToTM2.K' where
  elems := {.main, .rev, .aux, .stack}
  complete i := by cases i <;> decide


/-- The witnesses are chosen once, before the word. The last equivalence
uses exactly the initialized stack and the time variable of the NoPE run. -/
theorem raw_machine_of_re {L : List Bool → Prop} (hL : REPred L) :
    ∃ (q m : ℕ) (_ : 2 ≤ q) (hm : 2 ≤ m) (M : Program q m) (q₀ : Fin q)
      (A : Finset (Fin q)),
      (∀ b, M.blank ≠ symbol hm b) ∧
      (∀ s ∈ A, ∀ x, M.delta s x = none) ∧
      ∀ w : List Bool, L w ↔ ∃ t, (MachineScale.configurations (compile M)
        ⟨q₀, [], w.map (symbol hm)⟩ t).state ∈ A := by
  classical
  obtain ⟨Λ, iΛ, T, S, hs, hT⟩ := prefixedTM_of_re hL
  let _ : Inhabited Λ := iΛ
  let _ : Inhabited (↥S) := ⟨⟨default, hs.1⟩⟩
  obtain ⟨R, hR⟩ := finite_control T S hs
  obtain ⟨m, hm, code, inj, hb⟩ := number_symbols bit bits_ne
  let read := Function.invFun code
  let q := Fintype.card (Fin 4 ⊕ ↥S)
  let e : (Fin 4 ⊕ ↥S) ≃ Fin q := Fintype.equivFin _
  let M := Simulation.build R e code read marker sentinel
  let A : Finset (Fin q) := {e (.inl 3)}
  refine ⟨q,m,by simp [q]; omega,hm,Acceptance.absorb M A,e (.inl 0),A,?_,?_,?_⟩
  · intro b
    change code default ≠ _
    rw [← hb]
    exact fun h => bit_ne_blank b (inj h.symm)
  · intro s h x
    simp [Acceptance.absorb, h]
  · intro w
    rw [raw_accepts, ← hT, ← hR]
    have input : w.map (symbol hm) = (w.map bit).map code := by
      rw [List.map_map]
      exact List.map_congr_left fun b _ => (hb b).symm
    rw [input]
    simp only [A, Finset.mem_singleton]
    exact (Simulation.build_accepts R e code read marker sentinel (w.map bit)
      (Function.leftInverse_invFun inj)).symm

end Coconut.T3RawSource
