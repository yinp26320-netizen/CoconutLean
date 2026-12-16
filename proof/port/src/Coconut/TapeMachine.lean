import Coconut.CachedExecution
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.GetD

/-! An independent deterministic single-tape machine: an integer head position
and an infinite tape function. A transition writes one cell and then moves.
Finite double stacks are a representation, not the definition of tape execution. -/
namespace Coconut.TapeMachine

inductive Move | left | right | stay
  deriving DecidableEq

def displacement : Move → ℤ | .left => -1 | .right => 1 | .stay => 0

structure Instruction (q m : ℕ) where
  next : Fin q
  write : Fin m
  move : Move

structure Program (q m : ℕ) where
  blank : Fin m
  delta : Fin q → Fin m → Option (Instruction q m)

@[ext] structure Config (q m : ℕ) where
  state : Fin q
  head : ℤ
  tape : ℤ → Fin m

def execute {q m : ℕ} (r : Instruction q m) (c : Config q m) : Config q m :=
  ⟨r.next, c.head + displacement r.move, Function.update c.tape c.head r.write⟩

def step {q m : ℕ} (M : Program q m) (c : Config q m) : Config q m :=
  match M.delta c.state (c.tape c.head) with | none => c | some r => execute r c

def compileInstruction {q m : ℕ} (r : Instruction q m) : Machine.Rule q m :=
  ⟨r.next, r.write, match r.move with | .left => .left | .right => .right | .stay => .stay⟩

def compile {q m : ℕ} (M : Program q m) : Machine.Program q m :=
  ⟨M.blank, fun a d => (M.delta a d).map compileInstruction⟩

/-- Index zero is the current cell; negative indices are the left stack.
The default blank supplies the unbounded part of both sides of the tape. -/
def contents {m : ℕ} (blank : Fin m) (left right : List (Fin m)) : ℤ → Fin m
  | .ofNat n => right.getD n blank
  | .negSucc n => left.getD n blank

def decode {q m : ℕ} (blank : Fin m) (head : ℤ) (c : Machine.Config q m) : Config q m :=
  ⟨c.state, head, fun z => contents blank c.left c.right (z - head)⟩

theorem getD_tail {α : Type*} (xs : List α) (n : ℕ) (d : α) : xs.tail.getD n d = xs.getD (n + 1) d := by
  cases xs <;> simp

theorem contents_zero {m : ℕ} (blank : Fin m) (l r : List (Fin m)) :
    contents blank l r 0 = r.headD blank := by cases r <;> rfl

theorem contents_right {m : ℕ} (blank w : Fin m) (l r : List (Fin m)) (z : ℤ) :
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

theorem contents_left {m : ℕ} (blank w : Fin m) (l r : List (Fin m)) (z : ℤ) :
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

theorem contents_stay {m : ℕ} (blank w : Fin m) (l r : List (Fin m)) (z : ℤ) :
    contents blank l (w :: r.tail) z = Function.update (contents blank l r) 0 w z := by
  cases z with
  | negSucc n => simp [contents]
  | ofNat n =>
    cases n with
    | zero => simp [contents]
    | succ n =>
      rw [Function.update_of_ne (by simp only [Int.ofNat_eq_natCast]; omega)]
      simp [contents]

theorem update_translate {α : Type*} (f : ℤ → α) (h z : ℤ) (w : α) :
    Function.update (fun x => f (x - h)) h w z = Function.update f 0 w (z - h) := by
  by_cases hz : z = h
  · subst z; rw [sub_self, Function.update_self, Function.update_self]
  · rw [Function.update_of_ne hz, Function.update_of_ne (sub_ne_zero.mpr hz)]

theorem execute_decode {q m : ℕ} (blank : Fin m) (h : ℤ) (c : Machine.Config q m) (r : Instruction q m) :
    execute r (decode blank h c) =
      decode blank (h + displacement r.move) (Machine.applyRule blank (compileInstruction r) c) := by
  apply Config.ext
  · cases hm : r.move <;> simp [execute, decode, Machine.applyRule, compileInstruction, hm]
  · rfl
  · funext z
    change Function.update (fun x => contents blank c.left c.right (x - h)) h r.write z = _
    rw [update_translate]
    cases hm : r.move
    · simp only [decode, displacement, compileInstruction, hm, Machine.applyRule]
      rw [contents_left]
      congr 1
      omega
    · simp only [decode, displacement, compileInstruction, hm, Machine.applyRule]
      rw [contents_right]
      congr 1
      omega
    · simp only [decode, displacement, compileInstruction, hm, Machine.applyRule]
      simp [contents_stay]

def nextHead {q m : ℕ} (M : Program q m) (h : ℤ) (c : Machine.Config q m) : ℤ :=
  match M.delta c.state (c.right.headD M.blank) with
  | none => h
  | some r => h + displacement r.move

theorem step_decode {q m : ℕ} (M : Program q m) (h : ℤ) (c : Machine.Config q m) :
    step M (decode M.blank h c) = decode M.blank (nextHead M h c) (Machine.step (compile M) c) := by
  change (match M.delta c.state (contents M.blank c.left c.right (h - h)) with
    | none => decode M.blank h c
    | some r => execute r (decode M.blank h c)) = _
  rw [sub_self, contents_zero]
  cases hd : M.delta c.state (c.right.headD M.blank) with
  | none =>
    change decode M.blank h c = decode M.blank
      (match M.delta c.state (c.right.headD M.blank) with | none => h | some r => h + displacement r.move)
      (match (M.delta c.state (c.right.headD M.blank)).map compileInstruction with
       | none => c | some r => Machine.applyRule M.blank r c)
    rw [hd]
    rfl
  | some r =>
    change execute r (decode M.blank h c) = decode M.blank
      (match M.delta c.state (c.right.headD M.blank) with | none => h | some r => h + displacement r.move)
      (match (M.delta c.state (c.right.headD M.blank)).map compileInstruction with
       | none => c | some r => Machine.applyRule M.blank r c)
    rw [hd]
    exact execute_decode M.blank h c r

/-- Explicit finite window for the independently defined infinite tape. -/
def Window {q m : ℕ} (blank : Fin m) (c : Config q m) (N : ℕ) : Prop :=
  ∀ z, z < c.head - (N : ℤ) ∨ c.head + (N : ℤ) < z → c.tape z = blank

def encodeWindow {q m : ℕ} (c : Config q m) (N : ℕ) : Machine.Config q m :=
  ⟨c.state,
   List.ofFn (fun i : Fin N => c.tape (c.head - ((i.val : ℤ) + 1))),
   List.ofFn (fun i : Fin (N + 1) => c.tape (c.head + (i.val : ℤ)))⟩

theorem decode_encodeWindow {q m : ℕ} (blank : Fin m) (c : Config q m) (N : ℕ) (hc : Window blank c N) :
    decode blank c.head (encodeWindow c N) = c := by
  apply Config.ext
  · rfl
  · rfl
  · funext z
    change contents blank _ _ (z - c.head) = c.tape z
    generalize hr : z - c.head = d
    cases d with
    | ofNat n =>
      simp only [Int.ofNat_eq_natCast] at hr
      change (List.ofFn (fun i : Fin (N + 1) => c.tape (c.head + (i.val : ℤ)))).getD n blank = _
      by_cases hn : n < N + 1
      · simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, dif_pos hn, Option.getD_some]
        congr 1
        omega
      · simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, dif_neg hn, Option.getD_none]
        symm
        exact hc z (Or.inr (by omega))
    | negSucc n =>
      change (List.ofFn (fun i : Fin N => c.tape (c.head - ((i.val : ℤ) + 1)))).getD n blank = _
      by_cases hn : n < N
      · simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, dif_pos hn, Option.getD_some]
        congr 1
        omega
      · simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, dif_neg hn, Option.getD_none]
        symm
        exact hc z (Or.inl (by omega))

theorem step_encodeWindow {q m : ℕ} (M : Program q m) (c : Config q m) (N : ℕ) (hc : Window M.blank c N) :
    step M c = decode M.blank (nextHead M c.head (encodeWindow c N))
      (Machine.step (compile M) (encodeWindow c N)) := by
  simpa only [decode_encodeWindow M.blank c N hc] using step_decode M c.head (encodeWindow c N)

def run {q m : ℕ} (M : Program q m) (c : Config q m) : ℕ → Config q m
  | 0 => c
  | n + 1 => step M (run M c n)

def heads {q m : ℕ} (M : Program q m) (h : ℤ) (c : Machine.Config q m) : ℕ → ℤ
  | 0 => h
  | n + 1 => nextHead M (heads M h c n) (MachineScale.configurations (compile M) c n)

theorem run_decode {q m : ℕ} (M : Program q m) (h : ℤ) (c : Machine.Config q m) (n : ℕ) :
    run M (decode M.blank h c) n =
      decode M.blank (heads M h c n) (MachineScale.configurations (compile M) c n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [run, heads, MachineScale.configurations]
    rw [ih, step_decode]

def initial {q m : ℕ} (blank : Fin m) (start : Fin q) (input : List (Fin m)) : Config q m :=
  ⟨start, 0, fun z => match z with | .ofNat n => input.getD n blank | .negSucc _ => blank⟩

theorem initial_decode {q m : ℕ} (blank : Fin m) (start : Fin q) (input : List (Fin m)) :
    initial blank start input = decode blank 0 ⟨start, [], input⟩ := by
  apply Config.ext
  · rfl
  · rfl
  · funext z
    cases z <;> simp [initial, decode, contents]

end Coconut.TapeMachine
