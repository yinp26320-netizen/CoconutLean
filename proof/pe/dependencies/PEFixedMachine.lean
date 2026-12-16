import PERunStack
import Mathlib.Data.Fintype.EquivFin


/-! The source has an independent integer-head tape. Its finite state and
symbol types are encoded before the input and deadline are chosen.
The tape identities below adapt the geometric PE reference development's
`Coconut.TapeMachine` to the checked A.2/PERunStack stack update. -/
namespace CoconutDecember.PEFixedMachine

open PERunStack

inductive Move
  | left
  | right
  | stay
  deriving DecidableEq

def Move.motion : Move → PETargetCommit.Motion
  | .left => .left
  | .right => .right
  | .stay => .stay

def Move.displacement : Move → ℤ
  | .left => -1
  | .right => 1
  | .stay => 0

structure Action (Q Γ : Type*) where
  next : Q
  write : Γ
  move : Move

/-- An undefined entry halts by preserving the current configuration. The
accepting set may contain the initial state. -/
structure Machine (Q Γ : Type*) where
  initial : Q
  accepting : Finset Q
  blank : Γ
  bit : Bool → Γ
  bits_ne : bit false ≠ bit true
  transition : Q → Γ → Option (Action Q Γ)

@[ext] structure TapeConfig (Q Γ : Type*) where
  state : Q
  head : ℤ
  tape : ℤ → Γ

def Machine.step (M : Machine Q Γ) (c : TapeConfig Q Γ) : TapeConfig Q Γ :=
  match M.transition c.state (c.tape c.head) with
  | none => c
  | some a =>
      ⟨a.next, c.head + a.move.displacement, Function.update c.tape c.head a.write⟩

def Machine.run (M : Machine Q Γ) (c : TapeConfig Q Γ) : ℕ → TapeConfig Q Γ
  | 0 => c
  | t+1 => M.step (M.run c t)

/-- Relative tape contents. Both unused tails extend indefinitely by blank. -/
def contents (blank : Γ) (left right : List Γ) : ℤ → Γ
  | .ofNat n => right.getD n blank
  | .negSucc n => left.getD n blank

def Machine.start (M : Machine Q Γ) {n : ℕ} (input : Fin n → Bool) : TapeConfig Q Γ :=
  ⟨M.initial, 0, contents M.blank [] (List.ofFn (fun j => M.bit (input j)))⟩

structure Branch (q m : ℕ) where
  next : Fin q
  write : Fin m
  motion : PETargetCommit.Motion

/-- One total row per old control and pair of raw stack-top tags. -/
structure Program (q m : ℕ) where
  initial : Fin q
  accepting : Finset (Fin q)
  blank : Fin m
  branch : Fin q → Fin (m+1) → Fin (m+1) → Branch q m

abbrev Configuration (q m : ℕ) := Fin q × Stack m × Stack m

def Program.active (P : Program q m) (c : Configuration q m) : Branch q m :=
  P.branch c.1 (top c.2.1) (top c.2.2)

def Program.step (P : Program q m) (c : Configuration q m) : Configuration q m :=
  let a := P.active c
  ⟨a.next, moveWords P.blank a.write a.motion c.2.1 c.2.2⟩

def Program.run (P : Program q m) (c : Configuration q m) : ℕ → Configuration q m
  | 0 => c
  | t+1 => P.step (P.run c t)

def Program.start (P : Program q m) (hm : 2 ≤ m) {n : ℕ}
    (input : Fin n → Bool) : Configuration q m :=
  ⟨P.initial, [], inputStack hm input⟩

def displacement : PETargetCommit.Motion → ℤ
  | .left => -1
  | .right => 1
  | .stay | .halt => 0

def Program.heads (P : Program q m) (h : ℤ) (c : Configuration q m) : ℕ → ℤ
  | 0 => h
  | t+1 => P.heads h c t + displacement (P.active (P.run c t)).motion

/-- The two distinguished digit codes agree with the existing EOS loader.
Codes starting at two carry the indices of the other source symbols. -/
def symbolCode [DecidableEq Γ] (M : Machine Q Γ) (E : Γ ≃ Fin k) (x : Γ) : Fin (k+2) :=
  if x = M.bit false then 0
  else if x = M.bit true then 1
  else (Fin.natAdd 2 (E x)).cast (Nat.add_comm 2 k)

def symbolDecode (M : Machine Q Γ) (E : Γ ≃ Fin k) (c : Fin (k+2)) : Γ :=
  if c.val = 0 then M.bit false
  else if c.val = 1 then M.bit true
  else E.symm ⟨c.val-2, by have := c.isLt; have := (E M.blank).isLt; omega⟩

@[simp] theorem decode_code [DecidableEq Γ] (M : Machine Q Γ) (E : Γ ≃ Fin k) (x : Γ) :
    symbolDecode M E (symbolCode M E x) = x := by
  by_cases h₀ : x = M.bit false
  · simp [symbolCode, symbolDecode, h₀]
  by_cases h₁ : x = M.bit true
  · subst x
    simp [symbolCode, symbolDecode, M.bits_ne.symm]
  simp only [symbolCode, h₀, h₁, if_false, symbolDecode, Fin.val_cast, Fin.val_natAdd]
  rw [if_neg (by omega), if_neg (by omega)]
  have heq : (⟨2 + (E x).val - 2, by have := (E x).isLt; omega⟩ : Fin k) = E x :=
    Fin.ext (by change 2 + (E x).val - 2 = (E x).val; omega)
  rw [heq, Equiv.symm_apply_apply]

theorem symbolCode_injective [DecidableEq Γ] (M : Machine Q Γ) (E : Γ ≃ Fin k) :
    Function.Injective (symbolCode M E) := fun _ _ h =>
  (decode_code M E _).symm.trans ((congrArg (symbolDecode M E) h).trans (decode_code M E _))

@[simp] theorem symbolCode_bit [DecidableEq Γ] (M : Machine Q Γ) (E : Γ ≃ Fin k)
    (b : Bool) :
    symbolCode M E (M.bit b) = bitSymbol (show 2 ≤ k+2 by omega) b := by
  cases b
  · simp [symbolCode, bitSymbol]
  · simp [symbolCode, bitSymbol, M.bits_ne.symm]

/-- Explicit equivalences give an executable compiler. Spare indices
from reservation of the two EOS bit codes still have legal branches. -/
def Machine.compileWith [DecidableEq Γ] (M : Machine Q Γ) (EQ : Q ≃ Fin q)
    (EΓ : Γ ≃ Fin k) : Program q (k+2) where
  initial := EQ M.initial
  accepting := M.accepting.map EQ.toEmbedding
  blank := symbolCode M EΓ M.blank
  branch := fun state _ right =>
    match M.transition (EQ.symm state) (symbolDecode M EΓ (readTag (symbolCode M EΓ M.blank) right)) with
    | none => ⟨state, symbolCode M EΓ M.blank, .halt⟩
    | some a => ⟨EQ a.next, symbolCode M EΓ a.write, a.move.motion⟩

noncomputable def Machine.compile [Fintype Q] [Fintype Γ] [DecidableEq Γ]
    (M : Machine Q Γ) : Program (Fintype.card Q) (Fintype.card Γ+2) :=
  M.compileWith (Fintype.equivFin Q) (Fintype.equivFin Γ)

private theorem getD_tail {α : Type*} (xs : List α) (n : ℕ) (d : α) : xs.tail.getD n d = xs.getD (n + 1) d := by
  cases xs <;> simp

private theorem contents_zero (blank : Γ) (l r : List Γ) :
    contents blank l r 0 = r.headD blank := by cases r <;> rfl

private theorem contents_right (blank w : Γ) (l r : List Γ) (z : ℤ) :
    contents blank (w :: l) r.tail z = Function.update (contents blank l r) 0 w (z + 1) := by
  cases z with
  | ofNat n =>
    rw [Function.update_of_ne (by simp only [Int.ofNat_eq_natCast]; omega)]
    have heq : (Int.ofNat n : ℤ) + 1 = Int.ofNat (n + 1) := by simp only [Int.ofNat_eq_natCast]; omega
    rw [heq]
    exact getD_tail r n blank
  | negSucc n =>
    cases n with
    | zero => simp [contents]
    | succ n =>
      rw [Function.update_of_ne (by omega)]
      have heq : Int.negSucc (n + 1) + 1 = Int.negSucc n := by omega
      rw [heq]
      simp [contents]

private theorem contents_left (blank w : Γ) (l r : List Γ) (z : ℤ) :
    contents blank l.tail (l.headD blank :: w :: r.tail) z =
      Function.update (contents blank l r) 0 w (z - 1) := by
  cases z with
  | negSucc n =>
    rw [Function.update_of_ne (by omega)]
    have heq : Int.negSucc n - 1 = Int.negSucc (n + 1) := by omega
    rw [heq]
    exact getD_tail l n blank
  | ofNat n =>
    cases n with
    | zero => simp [contents]; cases l <;> rfl
    | succ n =>
      cases n with
      | zero => simp [contents]
      | succ n =>
        rw [Function.update_of_ne (by simp only [Int.ofNat_eq_natCast]; omega)]
        have heq : Int.ofNat (n + 1 + 1) - 1 = Int.ofNat (n + 1) := by simp only [Int.ofNat_eq_natCast]; omega
        rw [heq]
        simp [contents]

private theorem contents_stay (blank w : Γ) (l r : List Γ) (z : ℤ) :
    contents blank l (w :: r.tail) z = Function.update (contents blank l r) 0 w z := by
  cases z with
  | negSucc n => simp [contents]
  | ofNat n =>
    cases n with
    | zero => simp [contents]
    | succ n =>
      rw [Function.update_of_ne (by simp only [Int.ofNat_eq_natCast]; omega)]
      simp [contents]

private theorem update_translate {α : Type*} (f : ℤ → α) (h z : ℤ) (w : α) :
    Function.update (fun x => f (x - h)) h w z = Function.update f 0 w (z - h) := by
  by_cases hz : z = h
  · subst z; rw [sub_self, Function.update_self, Function.update_self]
  · rw [Function.update_of_ne hz, Function.update_of_ne (sub_ne_zero.mpr hz)]

private theorem contents_moveWords (blank w : Fin m) (l r : Stack m) (d : Move) (z : ℤ) :
    let next := moveWords blank w d.motion l r
    contents blank next.1 next.2 z =
      Function.update (contents blank l r) 0 w (z + d.displacement) := by
  cases d
  · simpa only [Move.motion, Move.displacement, moveWords, sub_eq_add_neg] using
      contents_left blank w l r z
  · exact contents_right blank w l r z
  · simpa only [Move.motion, Move.displacement, moveWords, add_zero] using
      contents_stay blank w l r z

@[simp] theorem displacement_motion (d : Move) : displacement d.motion = d.displacement := by
  cases d <;> rfl

/-- Decode both stacks on the entire integer tape, including the
implicitly blank part. The head index is tracked separately. -/
def Machine.decodeWith [DecidableEq Γ] (M : Machine Q Γ) (EQ : Q ≃ Fin q)
    (EΓ : Γ ≃ Fin k) (h : ℤ) (c : Configuration q (k+2)) : TapeConfig Q Γ :=
  ⟨EQ.symm c.1, h, fun z => symbolDecode M EΓ
    (contents (symbolCode M EΓ M.blank) c.2.1 c.2.2 (z-h))⟩

/-- Relative tape simulation for each actual machine transition.
Halt is a self-transition; all other branches write then move. -/
theorem Machine.step_decodeWith [DecidableEq Γ] (M : Machine Q Γ) (EQ : Q ≃ Fin q)
    (EΓ : Γ ≃ Fin k) (h : ℤ) (c : Configuration q (k+2)) :
    let P := M.compileWith EQ EΓ
    M.step (M.decodeWith EQ EΓ h c) =
      M.decodeWith EQ EΓ (h + displacement (P.active c).motion) (P.step c) := by
  dsimp only
  let P := M.compileWith EQ EΓ
  let read := symbolDecode M EΓ (c.2.2.headD P.blank)
  have happly : P.active c =
      match M.transition (EQ.symm c.1) read with
      | none => ⟨c.1, P.blank, .halt⟩
      | some a => ⟨EQ a.next, symbolCode M EΓ a.write, a.move.motion⟩ := by
    simp only [P, Program.active, Machine.compileWith, read, readTag_top]
  have hscan : (M.decodeWith EQ EΓ h c).tape (M.decodeWith EQ EΓ h c).head = read := by
    simp only [Machine.decodeWith, sub_self, contents_zero]
    rfl
  unfold Machine.step
  rw [hscan]
  change _ = M.decodeWith EQ EΓ (h + displacement (P.active c).motion) (P.step c)
  rw [show (M.decodeWith EQ EΓ h c).state = EQ.symm c.1 from rfl]
  cases ha : M.transition (EQ.symm c.1) read with
  | none =>
    simp only [Program.step, happly, ha, displacement, add_zero, moveWords]
  | some a =>
    simp only [Program.step, happly, ha, displacement_motion]
    apply TapeConfig.ext
    · simp only [Machine.decodeWith, Equiv.symm_apply_apply]
    · rfl
    · funext z
      change Function.update (fun x => symbolDecode M EΓ (contents P.blank c.2.1 c.2.2 (x-h)))
        h a.write z =
        symbolDecode M EΓ (contents P.blank
          (moveWords P.blank (symbolCode M EΓ a.write) a.move.motion c.2.1 c.2.2).1
          (moveWords P.blank (symbolCode M EΓ a.write) a.move.motion c.2.1 c.2.2).2
          (z-(h+a.move.displacement)))
      rw [update_translate (fun x => symbolDecode M EΓ (contents P.blank c.2.1 c.2.2 x))
        h z a.write, contents_moveWords]
      rw [show z-(h+a.move.displacement)+a.move.displacement = z-h by omega]
      by_cases hz : z-h = 0
      · simp [hz]
      · simp only [Function.update_of_ne hz]

/-- The source state, integer head and every tape cell agree at every
finite time. No running-time bound enters the compiler. -/
theorem Machine.run_decodeWith [DecidableEq Γ] (M : Machine Q Γ) (EQ : Q ≃ Fin q)
    (EΓ : Γ ≃ Fin k) (h : ℤ) (c : Configuration q (k+2)) (t : ℕ) :
    let P := M.compileWith EQ EΓ
    M.run (M.decodeWith EQ EΓ h c) t =
      M.decodeWith EQ EΓ (P.heads h c t) (P.run c t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [Machine.run, Program.run, Program.heads] at *
    rw [ih, M.step_decodeWith]

/-- The table's accepting set is exactly the image of the source set. -/
@[simp] theorem Machine.accept_compileWith [DecidableEq Γ] (M : Machine Q Γ)
    (EQ : Q ≃ Fin q) (EΓ : Γ ≃ Fin k) (state : Fin q) :
    state ∈ (M.compileWith EQ EΓ).accepting ↔ EQ.symm state ∈ M.accepting := by
  change state ∈ M.accepting.map EQ.toEmbedding ↔ _
  rw [Finset.mem_map]
  constructor
  · rintro ⟨x, hx, rfl⟩
    simpa only [Equiv.toEmbedding_apply, Equiv.symm_apply_apply] using hx
  · intro hx
    exact ⟨EQ.symm state, hx, EQ.apply_symm_apply state⟩

/-- The EOS input stack is the exact binary initial tape of the source. -/
theorem Machine.start_decodeWith [DecidableEq Γ] (M : Machine Q Γ) (EQ : Q ≃ Fin q)
    (EΓ : Γ ≃ Fin k) {n : ℕ} (input : Fin n → Bool) :
    M.decodeWith EQ EΓ 0 ((M.compileWith EQ EΓ).start (by omega) input) = M.start input := by
  apply TapeConfig.ext
  · simp [Machine.decodeWith, Machine.start, Program.start, Machine.compileWith]
  · rfl
  · funext z
    let blank := symbolCode M EΓ M.blank
    change symbolDecode M EΓ (contents blank [] (inputStack _ input) (z-0)) =
      contents M.blank [] (List.ofFn (fun j => M.bit (input j))) z
    rw [sub_zero]
    cases z with
    | negSucc i => simp [contents, blank]
    | ofNat i =>
      by_cases h : i < n
      · simp only [contents, inputStack, List.getD_eq_getElem?_getD, List.getElem?_ofFn,
          dif_pos h, Option.getD_some]
        rw [← symbolCode_bit M EΓ (input ⟨i, h⟩), decode_code]
      · simp [contents, inputStack, List.getD_eq_getElem?_getD, h, blank]

/-- Follow the source computation from the actual EOS stack for every
finite input and every deadline, including the empty prompt and time zero. -/
theorem Machine.run_input_decodeWith [DecidableEq Γ] (M : Machine Q Γ) (EQ : Q ≃ Fin q)
    (EΓ : Γ ≃ Fin k) {n : ℕ} (input : Fin n → Bool) (t : ℕ) :
    let P := M.compileWith EQ EΓ
    let c := P.start (by omega) input
    M.run (M.start input) t = M.decodeWith EQ EΓ (P.heads 0 c t) (P.run c t) := by
  let P := M.compileWith EQ EΓ
  have h := M.run_decodeWith EQ EΓ 0 (P.start (by omega) input) t
  dsimp only at h
  rw [M.start_decodeWith EQ EΓ input] at h
  exact h

theorem Machine.run_acceptWith_iff [DecidableEq Γ] (M : Machine Q Γ) (EQ : Q ≃ Fin q)
    (EΓ : Γ ≃ Fin k) {n : ℕ} (input : Fin n → Bool) (t : ℕ) :
    let P := M.compileWith EQ EΓ
    (P.run (P.start (by omega) input) t).1 ∈ P.accepting ↔
      (M.run (M.start input) t).state ∈ M.accepting := by
  let P := M.compileWith EQ EΓ
  let c := P.start (by omega) input
  have h := M.run_input_decodeWith EQ EΓ input t
  dsimp only at h
  have hstate := congrArg TapeConfig.state h
  change (M.run (M.start input) t).state = EQ.symm (P.run c t).1 at hstate
  rw [hstate]
  exact M.accept_compileWith EQ EΓ _

theorem Machine.run_accept_iff [Fintype Q] [Fintype Γ] [DecidableEq Γ]
    (M : Machine Q Γ) {n : ℕ} (input : Fin n → Bool) (t : ℕ) :
    let P := M.compile
    (P.run (P.start (by omega) input) t).1 ∈ P.accepting ↔
      (M.run (M.start input) t).state ∈ M.accepting :=
  M.run_acceptWith_iff (Fintype.equivFin Q) (Fintype.equivFin Γ) input t

#print axioms decode_code
#print axioms symbolCode_injective
#print axioms symbolCode_bit
#print axioms Machine.step_decodeWith
#print axioms Machine.run_decodeWith
#print axioms Machine.accept_compileWith
#print axioms Machine.start_decodeWith
#print axioms Machine.run_input_decodeWith
#print axioms Machine.run_acceptWith_iff
#print axioms Machine.run_accept_iff

end CoconutDecember.PEFixedMachine
