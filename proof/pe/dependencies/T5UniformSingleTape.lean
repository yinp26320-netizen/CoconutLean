import PET2Polytime

/-! §6 Theorem 5 and §5 Theorem 4 (reverse), 145-page manuscript.

The finite-state compiler, parsing and cleanup are unconditional.
`BitRuns` or the more local `Replay.Continuations` is needed to instantiate
the decoder's host. Neither a compiled host for an arbitrary decoder
nor a polynomial-time assumption on the single-tape answer is built
into the definition of a recognizer. -/

namespace CoconutDecember.T5UniformSingleTape

open PET2Polytime PEJ5WindowMachineTime PEFixedMachine PET2Polytime.Tracks
open Polynomial Turing MachineCost

/-- Encode each raw bit as a pair starting with one. The first zero at a
pair boundary terminates the word, leaving the canonical little-endian H. -/
def pairWord (w : List Bool) (H : ℕ) : List Bool :=
  w.flatMap (fun b => [true,b]) ++ [false] ++ H.bits

namespace FrameParser

open Prep

abbrev Cells := List (Option Bool)

def bank (i j : Fin 10) (a b : Cells) : Stacks :=
  fun k => if k = i then a else if k = j then b else []

def move (i j : Fin 10) (x : Option Bool) : Code := .seq (.pop i) (.push j x)

def isOne (z : Option (Option Bool)) : Bool := z == some (some true)

def one (i j : Fin 10) : Code :=
  .branch i (fun z => z == some none) (move i j none)
    (.branch i isOne (move i j (some true)) (move i j (some false)))

def drain (i j : Fin 10) : Code := .loop i Option.isSome (one i j)

def decode : Code := .loop 1 isOne (.seq (.pop 1) (one 1 2))

def program : Code :=
  .seq (drain 0 1) (.seq decode (.seq (move 1 2 none) (.seq (drain 1 2) (drain 2 0))))

theorem pop_exec (i j : Fin 10) (x : Option Bool) (a b : Cells) :
    Exec (.pop i) (bank i j (x :: a) b) (bank i j a b) 1 := by
  have e : Function.update (bank i j (x :: a) b) i ((bank i j (x :: a) b i).tail) =
      bank i j a b := by
    funext k
    by_cases h : k = i <;> simp [h, bank]
  exact e ▸ (Exec.pop (bank i j (x :: a) b) i)

theorem move_exec (i j : Fin 10) (h : j ≠ i) (x y : Option Bool) (a b : Cells) :
    Exec (move i j y) (bank i j (x :: a) b) (bank i j a (y :: b)) 3 := by
  have e : Function.update (bank i j a b) j (y :: bank i j a b j) =
      bank i j a (y :: b) := by
    funext k
    by_cases hk : k = j <;> simp [hk, h, bank]
  exact Exec.seq (pop_exec i j x a b) (e ▸ Exec.push (bank i j a b) j y)

theorem one_exec (i j : Fin 10) (h : j ≠ i) (x : Option Bool) (a b : Cells) :
    ∃ n ≤ 5, Exec (one i j) (bank i j (x :: a) b) (bank i j a (x :: b)) n := by
  cases x with
  | none => exact ⟨4, by decide, .yes (by simp [bank]) (move_exec i j h _ _ a b)⟩
  | some x =>
    cases x with
    | true => exact ⟨5, by decide, .no (by simp [bank])
        (.yes (by simp [bank, isOne]) (move_exec i j h _ _ a b))⟩
    | false => exact ⟨5, by decide, .no (by simp [bank])
        (.no (by simp [bank, isOne]) (move_exec i j h _ _ a b))⟩

theorem drain_exec (i j : Fin 10) (h : j ≠ i) (a b : Cells) :
    ∃ n ≤ 6 * a.length + 1,
      Exec (drain i j) (bank i j a b) (bank i j [] (a.reverse ++ b)) n := by
  induction a generalizing b with
  | nil => exact ⟨1, by simp, .done (by simp [bank])⟩
  | cons x a ih =>
    obtain ⟨u,hu,body⟩ := one_exec i j h x a b
    obtain ⟨v,hv,rest⟩ := ih (x :: b)
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons]
    refine ⟨_, ?_, Exec.more (j := i) (test := Option.isSome) (by simp [bank]) body rest⟩
    omega

def payload (w : List Bool) : Cells := (w.flatMap (fun b => [true,b])).map some

theorem decode_exec (w : List Bool) (h a : Cells) :
    ∃ n ≤ 8 * w.length + 1,
      Exec decode (bank 1 2 (payload w ++ some false :: h) a)
        (bank 1 2 (some false :: h) ((w.map some).reverse ++ a)) n := by
  induction w generalizing a with
  | nil => exact ⟨1, by simp, .done rfl⟩
  | cons x w ih =>
    obtain ⟨u,hu,body⟩ := one_exec 1 2 (by decide) (some x) (payload w ++ some false :: h) a
    obtain ⟨v,hv,rest⟩ := ih (some x :: a)
    simp only [List.map_cons, List.reverse_cons, List.append_assoc, List.singleton_append,
      List.length_cons]
    refine ⟨_, ?_, Exec.more (j := 1) (test := isOne) rfl
      (.seq (pop_exec 1 2 (some true) _ a) body) rest⟩
    omega

theorem enter (a : Cells) : input a = bank 0 1 a [] := by
  funext k
  fin_cases k <;> rfl

theorem handoff (a : Cells) : bank 0 1 [] a = bank 1 2 a [] := by
  funext k
  fin_cases k <;> rfl

theorem restore (a : Cells) : bank 1 2 [] a = bank 2 0 a [] := by
  funext k
  fin_cases k <;> rfl

theorem finish (a : Cells) : bank 2 0 [] a = input a := by
  funext k
  fin_cases k <;> rfl

theorem pairWord_length (w : List Bool) (H : ℕ) :
    (pairWord w H).length = 2 * w.length + 1 + H.bits.length := by
  have p : (w.flatMap (fun b => [true,b])).length = 2 * w.length := by
    induction w with
    | nil => rfl
    | cons x w ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil, ih]
      omega
  simp only [pairWord, List.length_append, p, List.length_cons, List.length_nil]

end FrameParser

open FrameParser in
/-- The same parser handles every word and cutoff. Stack 1 receives the
raw input in reading order. Stack 2 gets the decoded bits, the separator
and the unchanged cutoff. The final drain includes the separator cell. -/
theorem parse_program : ∃ (p : Prep.Code) (c : ℕ), ∀ (w : List Bool) (H : ℕ),
    ∃ u ≤ c * windowLength w H,
      Prep.Exec p (Prep.input ((pairWord w H).reverse.map some))
        (Prep.input (windowInput w H)) u := by
  refine ⟨program, 26, ?_⟩
  intro w H
  obtain ⟨n,hn,read⟩ := drain_exec 0 1 (by decide) ((pairWord w H).reverse.map some) []
  obtain ⟨m,hm,word⟩ := decode_exec w (H.bits.map some) []
  have sep := move_exec 1 2 (by decide) (some false) none (H.bits.map some) (w.map some).reverse
  obtain ⟨k,hk,cut⟩ := drain_exec 1 2 (by decide) (H.bits.map some) (none :: (w.map some).reverse)
  obtain ⟨l,hl,last⟩ := drain_exec 2 0 (by decide)
    ((H.bits.map some).reverse ++ none :: (w.map some).reverse) []
  have repr : (pairWord w H).map some = payload w ++ some false :: H.bits.map some := by
    simp [pairWord, payload, List.append_assoc]
  rw [← enter, ← List.map_reverse, List.reverse_reverse, List.append_nil, handoff, repr] at read
  rw [List.append_nil] at word
  rw [restore] at cut
  rw [List.append_nil, finish] at last
  have out : ((H.bits.map some).reverse ++ none :: (w.map some).reverse).reverse =
      windowInput w H := by simp [windowInput, List.append_assoc]
  rw [out] at last
  refine ⟨_, ?_, Prep.Exec.seq read (.seq word (.seq sep (.seq cut last)))⟩
  have ticks := FixedWindow.inputTicks_le w H
  simp only [List.length_map, List.length_reverse, List.length_append, List.length_cons,
    pairWord_length, FixedWindow.inputTicks, windowLength, eosRow] at hn hk hl ticks ⊢
  omega

theorem pairWord_injective {w v : List Bool} {H G : ℕ} (h : pairWord w H = pairWord v G) :
    w = v ∧ H = G := by
  induction w generalizing v with
  | nil =>
    cases v with
    | nil =>
      change false :: H.bits = false :: G.bits at h
      have recover (n : ℕ) : n.bits.foldr Nat.bit 0 = n := by
        induction n using Nat.binaryRec' with
        | zero => rfl
        | bit b n hn ih => rw [Nat.bits_append_bit n b hn, List.foldr_cons, ih]
      exact ⟨rfl, (recover H).symm.trans (by rw [(List.cons.inj h).2, recover])⟩
    | cons y v => cases h
  | cons x w ih =>
    cases v with
    | nil => cases h
    | cons y v =>
      change true :: x :: pairWord w H = true :: y :: pairWord v G at h
      obtain ⟨rfl, ht⟩ := List.cons.inj (List.cons.inj h).2
      obtain ⟨rfl, hg⟩ := ih ht
      exact ⟨rfl, hg⟩

theorem pairWord_le (w : List Bool) (H : ℕ) :
    (pairWord w H).length ≤ 2 * windowLength w H := by
  rw [FrameParser.pairWord_length]
  have ticks := FixedWindow.inputTicks_le w H
  unfold FixedWindow.inputTicks at ticks
  omega

private theorem left_guard {K Q : Type} [DecidableEq K] (k : K) (code : Q → Op K Q)
    (q : Q) (p : Fin 9) (l : Letter K) (hp : 2 ≤ p.val) :
    ∀ a, action k code q l p = some a →
      2 ≤ a.next.2.val ∧ (a.next.2 = 3 → a.move = .right) ∧
      (a.move = .left → p = 3 ∨ l ≠ none) ∧ (l = none → a.write = none) := by
  fin_cases p
  · contradiction
  · contradiction
  · cases e : code q <;> simp [action, e]
  · by_cases b : (get (port k (code q)) l).isSome = true
    · simp [action, b]
    · simp only [action, b, Bool.false_eq_true, if_false]
      cases code q <;> simp [put]
  · cases e : code q <;> cases l <;> simp [action, e, put]
  · cases l <;> simp [action]
  · by_cases b : get (port k (code q)) l = some (some true) <;> simp [action, b]
  · simp [action]
  · simp [action]

private def leftSafe {K Q : Type} (z : TapeConfig (Ctrl Q) (Letter K)) : Prop :=
  -1 ≤ z.head ∧ 2 ≤ z.state.2.val ∧ (z.state.2 = 3 → 0 ≤ z.head) ∧
    z.tape (-1) = none ∧ ∀ i : ℤ, i < -1 → z.tape i = blank

private theorem leftSafe_step {K Q : Type} [DecidableEq K] [Fintype Q]
    (k : K) (code : Q → Op K Q) (entry : Q) {z : TapeConfig (Ctrl Q) (Letter K)}
    (h : leftSafe z) : leftSafe ((driver k code entry).step z) := by
  obtain ⟨hh, hp, hs, hm, ht⟩ := h
  simp only [Machine.step, driver]
  cases e : action k code z.state.1 (z.tape z.head) z.state.2 with
  | none => exact ⟨hh, hp, hs, hm, ht⟩
  | some a =>
    obtain ⟨p, right, left, mark⟩ := left_guard k code z.state.1 z.state.2 _ hp a e
    refine ⟨?_, p, ?_, ?_, ?_⟩
    · change -1 ≤ z.head + a.move.displacement
      cases d : a.move with
      | stay | right => simp only [Move.displacement]; omega
      | left =>
        have : 0 ≤ z.head := by
          rcases left d with seek | read
          · exact hs seek
          · by_contra neg
            exact read (by rw [show z.head = -1 by omega, hm])
        simp only [Move.displacement]
        omega
    · intro seek
      change 0 ≤ z.head + a.move.displacement
      rw [right seek]
      simp only [Move.displacement]
      omega
    · change Function.update z.tape z.head a.write (-1) = none
      by_cases m : (-1 : ℤ) = z.head
      · rw [m, Function.update_self]
        exact mark (by rw [← m, hm])
      · rwa [Function.update_of_ne m]
    · intro i hi
      change Function.update z.tape z.head a.write i = blank
      rw [Function.update_of_ne (show i ≠ z.head by omega), ht i hi]

theorem far_blank {K Q : Type} [DecidableEq K] [Fintype Q]
    (k : K) (code : Q → Op K Q) (entry : Q) (w : List Bool) (n : ℕ) :
    let M := driver k code entry
    ∀ i : ℤ, i < -1 → (M.run (M.start w.get) n).tape i = blank := by
  intro M
  let z := (M.start w.get).tape
  have initial : ∀ i : ℤ, i < -1 → z i = blank := by
    intro i hi
    cases i with
    | negSucc n => rfl
    | ofNat n => change (n : ℤ) < -1 at hi; omega
  have one : M.step (M.start w.get) = cfg entry 1 (-1) z :=
    keep_step k code entry (q := entry) (p := 0) (i := 0) (d := .left) rfl
  match n with
  | 0 => exact initial
  | 1 =>
    change ∀ i : ℤ, i < -1 → (M.step (M.start w.get)).tape i = blank
    rw [one]
    exact initial
  | n+2 =>
    have safe : leftSafe (M.run (M.start w.get) (n+2)) := by
      induction n with
      | zero =>
        have two : M.step (cfg entry 1 (-1) z) =
            cfg entry 2 (-1) (Function.update z (-1) none) :=
          write_step k code entry (d := .stay) rfl
        change leftSafe (M.step (M.step (M.start w.get)))
        rw [one, two]
        refine ⟨le_rfl, le_rfl, by simp [cfg], by simp [cfg], ?_⟩
        intro i hi
        change Function.update z (-1) none i = blank
        rw [Function.update_of_ne hi.ne, initial i hi]
      | succ n ih => exact leftSafe_step k code entry ih
    exact safe.2.2.2.2

/-- A canonical output consists of the raw output letter at the origin,
the head at the origin, a matching decision state and no work letters. -/
def CleanHalt {A B : Type} (M : Machine A B) (w : List Bool) (t : ℕ) (b : Bool) : Prop :=
  let z := M.run (M.start w.get) t
  M.transition z.state (z.tape z.head) = none ∧ (z.state ∈ M.accepting ↔ b = true) ∧
    z.head = 0 ∧ ∀ i, z.tape i = if i = 0 then M.bit b else M.blank

namespace Cleanup

variable {A B : Type} [DecidableEq A] (M : Machine A B)

/-- On the simulated halt, write the decision in the raw alphabet, erase
the fence on the left, then stop back at the bit. -/
def cleanup : Machine (A ⊕ Bool × Bool) B where
  initial := .inl M.initial
  accepting := {.inr (true,true)}
  blank := M.blank
  bit := M.bit
  bits_ne := M.bits_ne
  transition q l := match q with
    | .inl i => match M.transition i l with
      | some u => some ⟨.inl u.next, u.write, u.move⟩
      | none =>
        let b := decide (i ∈ M.accepting)
        some ⟨.inr (b,false),M.bit b,.left⟩
    | .inr (b,false) => some ⟨.inr (b,true),M.blank,.right⟩
    | .inr (_,true) => none

def embed (z : TapeConfig A B) : TapeConfig (A ⊕ Bool × Bool) B :=
  ⟨.inl z.state,z.head,z.tape⟩

theorem shadow (z : TapeConfig A B) (n : ℕ) :
    ∃ m ≤ n, (cleanup M).run (embed z) m = embed (M.run z n) := by
  induction n with
  | zero => exact ⟨0,le_rfl,rfl⟩
  | succ n ih =>
    obtain ⟨m,hm,he⟩ := ih
    cases h : M.transition (M.run z n).state ((M.run z n).tape (M.run z n).head) with
    | none =>
      exact ⟨m, by omega, by rw [he,Machine.run]; simp [Machine.step,h]⟩
    | some a =>
      refine ⟨m+1,by omega,?_⟩
      rw [Machine.run,he,Machine.run]
      simp [Machine.step,cleanup,embed,h]

theorem finish (w : List Bool) (n : ℕ) (b : Bool)
    (stopped : let z := M.run (M.start w.get) n
      M.transition z.state (z.tape z.head) = none ∧ (z.state ∈ M.accepting ↔ b = true) ∧
      z.head = 0 ∧ ∀ i, i < -1 ∨ 0 < i → z.tape i = M.blank) :
    ∃ m ≤ n+2, CleanHalt (cleanup M) w m b := by
  obtain ⟨m,hm,he⟩ := shadow M (M.start w.get) n
  let z := M.run (M.start w.get) n
  obtain ⟨hs,ha,hh,ht⟩ := stopped
  change z.head = 0 at hh
  change M.transition z.state (z.tape z.head) = none at hs
  rw [hh] at hs
  have hb : decide (z.state ∈ M.accepting) = b := by simp [z,ha]
  have hrun : (cleanup M).run ((cleanup M).start w.get) (m+2) =
      ⟨.inr (b,true),0,Function.update (Function.update z.tape 0 (M.bit b)) (-1) M.blank⟩ := by
    change (cleanup M).step ((cleanup M).step ((cleanup M).run (embed (M.start w.get)) m)) = _
    rw [he]
    change (cleanup M).step ((cleanup M).step (embed z)) = _
    simp [Machine.step,embed,cleanup,hh,hs,hb,Move.displacement]
  refine ⟨m+2,by omega,?_⟩
  unfold CleanHalt
  rw [hrun]
  refine ⟨rfl,by simp [cleanup],rfl,?_⟩
  intro i
  by_cases hi : i = 0
  · subst i; simp [cleanup]
  by_cases hj : i = -1
  · subst i; simp [cleanup]
  simpa [Function.update_of_ne hi,Function.update_of_ne hj,hi,cleanup,z] using
    ht i (by omega)

open Renumber

omit [DecidableEq A] in
theorem transfer {q k : ℕ} (e : A ≃ Fin q) (f : B ≃ Fin k)
    {w : List Bool} {n : ℕ} {b : Bool} (h : CleanHalt M w n b) :
    CleanHalt (machine e f M) w n b := by
  have r : ∀ t, (machine e f M).run ((machine e f M).start w.get) t =
      config e f (M.run (M.start w.get) t) := by
    intro t
    induction t with
    | zero => exact start e f M w
    | succ t ih => rw [Machine.run,ih,Renumber.step,Machine.run]
  obtain ⟨hs,ha,hh,ht⟩ := h
  unfold CleanHalt
  rw [r]
  refine ⟨by simp [config,machine,hs],?_,hh,?_⟩
  · simpa [config,machine] using ha
  · intro i
    simp only [config,machine,ht i]
    split <;> rfl

end Cleanup

namespace Cleanup

theorem renamed_wf {A B : Type} [DecidableEq A] (M : Machine A B)
    (bits : ∀ b, M.bit b ≠ M.blank) {q k : ℕ}
    (e : (A ⊕ Bool × Bool) ≃ Fin q) (f : B ≃ Fin k) :
    WellFormed (Renumber.machine e f (cleanup M)) := by
  refine ⟨fun x => f.injective.ne (bits x),?_⟩
  intro s hs a
  obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hs
  have h : i = Sum.inr (true,true) := Finset.mem_singleton.mp hi
  subst i
  simp [Renumber.machine,cleanup]

theorem read_clean {K Q : Type} [DecidableEq K] [Fintype Q] [DecidableEq Q]
    (k : K) (code : Q → Op K Q) (entry : Q)
    (w : List Bool) (n : ℕ) {q : Q} {s : Bank K} {t : Tape K} {j : K} {b : Bool}
    (hs : Represents s t) (out : code q = .finish j) (bit : s j = [some b])
    (small : ∀ i, (s i).length ≤ 1)
    (hr : let M := driver k code entry
      M.run (M.start w.get) n = cfg q 2 (-1) t) :
    ∃ m ≤ n+2+2, CleanHalt (cleanup (driver k code entry)) w m b := by
  let M := driver k code entry
  have first : M.step (cfg q 2 (-1) t) = cfg q 6 0 t :=
    keep_step k code entry (d := .right) (by simp [action,out])
  have cell : get j (t 0) = some (some b) := by
    simpa [Tracks.get,column,bit] using congrArg (get j) (hs.2 0)
  have last : M.step (cfg q 6 0 t) = cfg q (if b then 7 else 8) 0 t :=
    keep_step k code entry (d := .stay) (by simp [action,out,port,cell])
  have er : M.run (M.start w.get) (n+2) = cfg q (if b then 7 else 8) 0 t := by
    change M.step (M.step (M.run (M.start w.get) n)) = _
    dsimp only at hr
    rw [hr,first,last]
  apply finish M w (n+2) b
  dsimp only
  rw [er]
  refine ⟨by cases b <;> rfl, by cases b <;> simp [cfg,M,driver], rfl, ?_⟩
  rintro i (hi|hi)
  · have h := far_blank k code entry w (n+2) i hi
    rw [er] at h
    exact h
  · obtain ⟨u,rfl⟩ := Int.eq_ofNat_of_zero_le hi.le
    change t (u : ℤ) = blank
    rw [hs.2]
    congr 1
    funext l
    exact List.getElem?_eq_none (by rw [List.length_reverse]; have := small l; omega)

end Cleanup

/-- All the simulated host transitions use the very same finite table. -/
theorem compile_trace {K Λ σ Q : Type} [DecidableEq K]
    (M : Λ → TM2.Stmt (fun _ : K => Cell) Λ σ)
    (code : Q → Op K Q) (dispatch : Option Λ → σ → Q) (c : ℕ)
    (compiled : ∀ x y, TM2.step M x = some y → ∃ n ≤ c,
      Trace code (dispatch x.l x.var) x.stk (dispatch y.l y.var) y.stk n)
    {x y} {t : ℕ} (run : Runs (TM2.step M) x y t) :
    ∃ n ≤ c*t, Trace code (dispatch x.l x.var) x.stk (dispatch y.l y.var) y.stk n := by
  induction t generalizing y with
  | zero =>
    change some x = some y at run
    cases Option.some.inj run
    exact ⟨0,Nat.zero_le _,.refl _ _⟩
  | succ t ih =>
    obtain ⟨z,hz⟩ := runs_live_prefix _ run (Nat.le_succ t)
    have hop : TM2.step M z = some y := by
      unfold Runs at run
      rw [Function.iterate_succ_apply',hz] at run
      exact run
    obtain ⟨n,hn,a⟩ := ih hz
    obtain ⟨m,hm,b⟩ := compiled _ _ hop
    exact ⟨n+m, by rw [Nat.mul_succ]; exact Nat.add_le_add hn hm, .trans a b⟩

def tapeFactor (D : ℕ) := 6 + D * (2*(2+D)+5)

theorem tape_cost {J R u n B C V m v : ℕ} (hj : 1 ≤ J) (hR : J ≤ R)
    (hu : u ≤ B*J) (hn : n ≤ C*V) (hm : m ≤ 2*J) (hv : v ≤ (u+n)*(2*(m+(u+n))+5))
    {F : ℕ} (hV : V ≤ F*R^8) :
    2+v+2+2 ≤ tapeFactor (B+C*F) * R^16 := by
  let D := B+C*F
  have j8 := hR.trans (Nat.le_pow (by decide : 0 < 8))
  have h8 : 1 ≤ R^8 := hj.trans j8
  have h16 : 1 ≤ R^16 := (hj.trans hR).trans (Nat.le_pow (by decide : 0 < 16))
  have small := hm.trans (Nat.mul_le_mul_left 2 j8)
  have tr : u+n ≤ D*R^8 := by
    unfold D
    rw [add_mul,mul_assoc C]
    exact Nat.add_le_add (hu.trans (Nat.mul_le_mul_left _ j8))
      (hn.trans (Nat.mul_le_mul_left _ hV))
  calc
    _ = 6+v := by omega
    _ ≤ 6*R^16 + D*R^8*(2*(2*R^8+D*R^8)+5*R^8) := by
      apply Nat.add_le_add (by omega)
      refine hv.trans (Nat.mul_le_mul tr (Nat.add_le_add ?_ (by omega)))
      exact Nat.mul_le_mul_left 2 (Nat.add_le_add small tr)
    _ = _ := by unfold tapeFactor D; ring

/-- Uniform compilation for a literal bit-stack program. The transition
table and its packing constant are fixed even before the choice of clock,
word, deadline and answer. The trace bound counts every simulated push. -/
theorem compile_pairs (K Λ σ : Type) [DecidableEq K] [Fintype K] [Fintype Λ] [Fintype σ]
    (M : Λ → TM2.Stmt (fun _ : K => Cell) Λ σ) (input out : K)
    (main : Λ) (v₀ : σ) :
    ∃ (q k : ℕ) (N : Machine (Fin q) (Fin k)) (B C : ℕ), WellFormed N ∧
    ∀ (w : List Bool) (H : ℕ) (b : Bool) (R F V : ℕ) (x y),
      windowLength w H ≤ R → V ≤ F*R^8 →
      x.l = some main → x.var = v₀ →
      x.stk = Function.update (fun _ => []) input (windowInput w H) →
      Runs (TM2.step M) x y V → y.l = none → y.stk out = [some b] →
      (∀ i, (y.stk i).length ≤ 1) →
      ∃ m ≤ tapeFactor (B+C*F) * R^16, CleanHalt N (pairWord w H) m b := by
  classical
  obtain ⟨p,B,ready⟩ := parse_program
  obtain ⟨P,finP,prologue,start,hp⟩ := prep_compile p
  obtain ⟨Q,finQ,prog,dispatch,C,exit,compiled⟩ := tm_compile K Λ σ M out
  let pin : Fin 10 → Fin 10 ⊕ K := Sum.inl
  let wire := connected input
  have hw : Function.Injective wire := connected_inj input
  have hi : Function.Injective pin := fun _ _ h => Sum.inl.inj h
  let link : Option P → P ⊕ Q
    | some i => .inl i
    | none => .inr (dispatch (some main) v₀)
  let code : P ⊕ Q → Op (Fin 10 ⊕ K) (P ⊕ Q)
    | .inl i => (prologue i).rename pin link
    | .inr i => (prog i).rename wire Sum.inr
  let entry : P ⊕ Q := .inl start
  let A := driver (pin 0) code entry
  let e := Fintype.equivFin (Ctrl (P ⊕ Q) ⊕ Bool × Bool)
  let f := Fintype.equivFin (Letter (Fin 10 ⊕ K))
  refine ⟨_,_,Renumber.machine e f (Cleanup.cleanup A),B,C,
    Cleanup.renamed_wf A (driver_wf (pin 0) code entry).1 e f,?_⟩
  intro w H b R F V x y hR hV xl xv xs run yl bit small
  obtain ⟨u,hu,tr⟩ := ready w H
  have init := hp _ _ _ tr
  have rel := rename_trace hi link (code' := code) (by
    rintro (_|i) live
    · exact (live 0 rfl).elim
    · rfl) init
  simp only [Prep.input,expand_single hi] at rel
  obtain ⟨n,hn,hops⟩ := compile_trace M prog dispatch C compiled run
  have host := rename_trace hw Sum.inr (code' := code) (fun _ _ => rfl) hops
  rw [xl,xv,xs,yl,expand_single hw,show wire input = pin 0 by simp [wire,connected,pin]] at host
  have joined := Trace.trans rel host
  let word := pairWord w H
  obtain ⟨t,ht,hboot⟩ := boot (pin 0) code entry word
  have short : ∀ j, ((Function.update (fun _ => []) (pin 0) (word.reverse.map some)) j).length
      ≤ word.length := by
    intro j
    by_cases h : j = pin 0
    · subst j; simp
    · simp [Function.update_of_ne h]
  obtain ⟨_,v,hv,t',ht',hr⟩ := trace_run (pin 0) code entry joined ht short
  have done : code (.inr (dispatch none y.var)) = .finish (wire out) := by
    simp only [code,exit,Op.rename]
  obtain ⟨m,hm,halt⟩ := Cleanup.read_clean (pin 0) code entry word (2+v)
    (q := .inr (dispatch none y.var)) (j := wire out) (b := b)
    ht' done ((expand_apply hw y.stk out).trans bit) (expand_bound hw small)
    (by dsimp only; rw [split_run,hboot]; exact hr)
  have hj : 1 ≤ windowLength w H := by unfold windowLength eosRow; omega
  exact ⟨m,hm.trans (tape_cost hj hR hu hn (pairWord_le w H) hv hV),
    Cleanup.transfer _ e f halt⟩

/-- The host must supply its actual initialized-to-halted TM2 execution,
including disposition of all work stacks. No input-specific machine
occurs under the quantifiers on w and H. -/
theorem uniform_simulation {power : ℕ} (R : HostFor power) :
    ∃ (q k : ℕ) (M : Machine (Fin q) (Fin k)) (B C : ℕ), WellFormed M ∧
    ∀ (w : List Bool) (H : ℕ) (b : Bool) (X F : ℕ), windowLength w H ≤ X →
      Nonempty (TM2OutputsInTime R.tm (windowInput w H) (some [some b]) (F*X^8)) →
      ∃ m ≤ tapeFactor (B+C*F) * X^16, CleanHalt M (pairWord w H) m b := by
  let _ := R.tm.kDecidableEq
  let _ := R.tm.kFin
  let _ := R.tm.ΛFin
  let _ := R.tm.σFin
  obtain ⟨q,k,M,B,C,wf,sim⟩ := compile_pairs R.tm.K R.tm.Λ R.tm.σ R.tm.m R.tm.k₀ R.tm.k₁
    R.tm.main R.tm.initialState
  refine ⟨q,k,M,B,C,wf,?_⟩
  rintro w H b X F hX ⟨run⟩
  refine sim w H b X F run.steps (initList R.tm (windowInput w H)) (haltList R.tm [some b])
    hX run.steps_le_m rfl rfl ?_ run.evals_in_steps rfl ?_ ?_
  · funext j
    by_cases h : j = R.tm.k₀
    · subst j
      dsimp only [initList]
      rw [dif_pos rfl,Function.update_self]
      rfl
    · dsimp only [initList]
      rw [dif_neg h,Function.update_of_ne h]
      rfl
  · dsimp only [haltList]
    rw [dif_pos rfl]
    rfl
  · intro i
    by_cases h : i = R.tm.k₁
    · subst i
      dsimp only [haltList]
      rw [dif_pos rfl]
      exact le_rfl
    · dsimp only [haltList]
      rw [dif_neg h]
      exact Nat.zero_le _

/-! ## The finite observation window

Only the precision routines see the transformed length parameter.
The actual prompt, EOS, feedback modes and radii still use the original word.
The trajectory has no argument for the observation deadline. -/

variable {d l : ℕ} {net : Fin l → I4.LayerWeights d}
variable (cfg : Recognizer net) (w : List Bool)

def numerical (i : ℕ) : Option (PEJ5KVOnline.State net i) :=
  let len := Schedule145.lengthArg cfg.encoding w
  let pos := position cfg w
  PEJ5KVOnline.runOnline net (radii cfg w) cfg.bias cfg.eps pos.pe cfg.a 1 len cfg.dmax
    (PEJ5FramedOnlineEvaluator.referenceInputs pos cfg.a 1 len cfg.embedding (events w)) i

theorem precision_used (i : ℕ) :
    J5.rowPrecision cfg.a 1 (Schedule145.lengthArg cfg.encoding w) i =
      cfg.a * ((w.length+2)^Schedule145.exponent cfg.encoding+i) :=
  Schedule145.base_precision _ _ _ _

theorem hidden_exists (i : ℕ) :
    ∃ state x, numerical cfg w (i+1) = some state ∧ state.hidden = some x := by
  apply PEJ5KVOnline.runOnline_has_hidden (x := fun j =>
    cfg.embedding 0 j + (position cfg w).referenceOffset cfg.a 1
      (Schedule145.lengthArg cfg.encoding w) 0)
  simp only [PEJ5FramedOnlineEvaluator.referenceInputs, PEJ5FramedOnlineEvaluator.referenceInput,
    events_bos, PEJ5FramedOnlineEvaluator.Input.toMode, PEJ6OnlineTrajectoryError.numericInput]

def Observed (s : ℕ) : Prop :=
  ∃ state x, numerical cfg w (eosRow w+s) = some state ∧ state.hidden = some x ∧
    cfg.threshold ≤ x cfg.coordinate

def readAt (s : ℕ) : Bool :=
  match (numerical cfg w (eosRow w+s)).bind (fun state => state.hidden) with
  | some x => decide (cfg.threshold ≤ x cfg.coordinate)
  | none => false

def windowBit (H : ℕ) : Bool :=
  (List.range (H+1)).any (readAt cfg w)

theorem readAt_iff (s : ℕ) : readAt cfg w s = true ↔ Observed cfg w s := by
  unfold readAt Observed
  cases numerical cfg w (eosRow w+s) with
  | none => simp
  | some state => cases hx : state.hidden <;> simp [hx]

theorem windowBit_iff (H : ℕ) :
    windowBit cfg w H = true ↔ ∃ s ≤ H, Observed cfg w s := by
  simp only [windowBit,List.any_eq_true,List.mem_range,Nat.lt_succ_iff,readAt_iff]

theorem eos_only : windowBit cfg w 0 = true ↔ Observed cfg w 0 := by
  simp [windowBit_iff]

theorem last_equal (H : ℕ) {state : PEJ5KVOnline.State net (eosRow w+H)} {x : Fin d → ℚ}
    (hr : numerical cfg w (eosRow w+H) = some state) (hx : state.hidden = some x)
    (he : x cfg.coordinate = cfg.threshold) : windowBit cfg w H = true :=
  (windowBit_iff cfg w H).2 ⟨H,le_rfl,state,x,hr,hx,he.ge⟩

theorem windowBit_geometric (D : PET1LinearRecognition.Decoder net) (H : ℕ) :
    windowBit D.windowConfig w H = finiteWindowHit D.windowConfig w H := by
  apply Bool.eq_iff_iff.mpr
  rw [windowBit_iff,finiteWindowHit_iff _ _ D.windowConfig_valid]
  simp only [Observed,ReferenceHit,numerical,reference,
    show D.windowConfig.encoding = .geometric D.base from rfl,
    Schedule145.geom_length, show D.windowConfig.k0 = 1 from rfl]

/-- Bit time of the fixed host in §6, before single-tape compilation. -/
def bitClock (H c : ℕ) :=
  let J := windowLength w H
  let b := GeometricClock.bits J (Schedule145.peak cfg.encoding w cfg.a H)
  c * (J^2*b^5 + J^4*b^4)

def eighthFactor (a c : ℕ) := c * ((2*a+2)^5+(2*a+2)^4)

theorem bitClock_le (H c : ℕ) :
    bitClock cfg w H c ≤ eighthFactor cfg.a c * Schedule145.radius cfg.encoding w H ^ 8 := by
  refine le_trans (le_of_eq ?_) (Schedule145.total_eighth cfg.encoding w cfg.a H c)
  unfold bitClock GeometricClock.localWork
  ring

/-- This premise refers to runs of the actual fixed stack machine.
The stack input is the raw word, a separator and the little-endian
deadline. The successful output includes an empty work bank. -/
def BitRuns (R : Host) (c : ℕ) : Prop :=
  ∀ (v : List Bool) (H : ℕ), Nonempty (TM2OutputsInTime R.tm (windowInput v H)
    (some [some (windowBit cfg v H)]) (bitClock cfg v H c))

def EighthRuns (R : Host) (B : ℕ) : Prop :=
  ∀ (v : List Bool) (H : ℕ), Nonempty (TM2OutputsInTime R.tm (windowInput v H)
    (some [some (windowBit cfg v H)]) (B * Schedule145.radius cfg.encoding v H ^ 8))

theorem eighth_runs (R : Host) (c : ℕ) (runs : BitRuns cfg R c) :
    EighthRuns cfg R (eighthFactor cfg.a c) := by
  intro v H
  obtain ⟨r⟩ := runs v H
  exact ⟨⟨⟨r.steps,r.evals_in_steps⟩,r.steps_le_m.trans (bitClock_le cfg v H c)⟩⟩

def UniformDecision : Prop :=
  ∃ (q k : ℕ) (M : Machine (Fin q) (Fin k)) (b : ℕ), WellFormed M ∧
    ∀ (v : List Bool) (H : ℕ), ∃ m ≤ b * Schedule145.radius cfg.encoding v H ^ 16,
      CleanHalt M (pairWord v H) m (windowBit cfg v H)

theorem single_of_eighth (R : Host) (B : ℕ) (runs : EighthRuns cfg R B) :
    UniformDecision cfg := by
  obtain ⟨q,k,M,D,C,wf,sim⟩ := uniform_simulation R
  exact ⟨q,k,M,tapeFactor (D+C*B),wf,fun v H =>
    sim v H _ _ B (Schedule145.span cfg.encoding v H) (runs v H)⟩

theorem single_of_bit_runs (R : Host) (c : ℕ) (runs : BitRuns cfg R c) :
    UniformDecision cfg :=
  single_of_eighth cfg R _ (eighth_runs cfg R c runs)

/-- Geometric specialization with the same ready-bank interface as Theorem 2.
The deadline remains a separate binary input. -/
theorem geometric_of_rows (D : PET1LinearRecognition.Decoder net) (R : Host) (c : ℕ)
    (installed : PET2Polytime.Installed R D.coefficient)
    (rows : ∀ v H, RowExecution R D c v H) : UniformDecision D.windowConfig := by
  apply single_of_eighth _ R (hostFactor R D.coefficient c)
  intro v H
  rw [windowBit_geometric]
  simpa only [Schedule145.radius,Schedule145.base,Schedule145.exponent,
    show D.windowConfig.encoding = .geometric D.base from rfl,pow_one,windowLength] using
    window_tm2 R D c v H installed (rows v H)

/-- A directly usable form of the independent deadline test. Both answers
halt with exactly one raw bit. The hit on the right includes equality. -/
theorem decide_window_iff (h : UniformDecision cfg) :
    ∃ (q k : ℕ) (M : Machine (Fin q) (Fin k)) (c : ℕ), WellFormed M ∧
    ∀ (v : List Bool) (H : ℕ), ∃ m ≤ c * ((v.length+2)^Schedule145.exponent cfg.encoding+H)^16,
      ∃ b : Bool, CleanHalt M (pairWord v H) m b ∧
        (b = true ↔ ∃ s ≤ H, Observed cfg v s) := by
  obtain ⟨q,k,M,c,wf,run⟩ := h
  refine ⟨q,k,M,c,wf,?_⟩
  intro v H
  obtain ⟨m,hm,hb⟩ := run v H
  exact ⟨m,hm,_,hb,windowBit_iff cfg v H⟩

theorem polynomial_in_positions (h : UniformDecision cfg) :
    ∃ (q k : ℕ) (M : Machine (Fin q) (Fin k)) (b : ℕ), WellFormed M ∧
    ∀ (v : List Bool) (H : ℕ), ∃ m ≤ b * windowLength v H ^ 128,
      CleanHalt M (pairWord v H) m (windowBit cfg v H) := by
  obtain ⟨q,k,M,c,wf,run⟩ := h
  refine ⟨q,k,M,c*2^16,wf,?_⟩
  intro v H
  obtain ⟨m,hm,hb⟩ := run v H
  let J := windowLength v H
  have hj : 1 ≤ J := by unfold J windowLength eosRow; omega
  have hn : eosRow v ≤ J := Nat.le_add_right _ _
  have hH : H ≤ J := Nat.le_add_left _ _
  have he : Schedule145.exponent cfg.encoding ≤ 8 := by
    cases cfg.encoding <;> simp [Schedule145.exponent]
  have rb : Schedule145.radius cfg.encoding v H ≤ 2*J^8 := by
    rw [two_mul]
    exact Nat.add_le_add ((Nat.pow_le_pow_left hn _).trans (Nat.pow_le_pow_right hj he))
      (hH.trans (Nat.le_pow (by decide)))
  refine ⟨m,hm.trans ?_,hb⟩
  have scale := Nat.mul_le_mul_left c (Nat.pow_le_pow_left rb 16)
  rw [mul_pow,← pow_mul,← Nat.mul_assoc] at scale
  exact scale

def augmented (t : ℕ → ℝ) (n : ℕ) : ℝ := t n + ((n:ℝ)+1)^8

theorem nope_clock_within {t : ℕ → ℝ} (ht : PositiveTail t) {H : Polynomial ℕ}
    (hH : Within H.eval (augmented t)) (b : ℕ) :
    Within (fun n => b*((n+2)^8+H.eval n)^16) (fun n => (augmented t n)^16) := by
  obtain ⟨N,hpos⟩ := ht
  obtain ⟨C,N',h⟩ := hH
  refine ⟨b*(2^8+C)^16, N+N', ?_⟩
  intro n hn
  have hscale : ((n:ℝ)+2)^8 ≤ (2:ℝ)^8 * augmented t n := by
    calc
      _ ≤ (2*((n:ℝ)+1))^8 :=
        pow_le_pow_left₀ (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) n]) _
      _ ≤ _ := by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (hpos n (by omega)).le)
          (by positivity)
  have hR : ((n:ℝ)+2)^8+↑(H.eval n) ≤ ((2:ℝ)^8+C) * augmented t n := by
    rw [add_mul]
    exact add_le_add hscale (h n (by omega))
  have scale := pow_le_pow_left₀ (by positivity) hR 16
  norm_num only [show (2:ℝ)^8 = 256 by norm_num] at scale
  push_cast
  rw [mul_assoc, ← mul_pow]
  exact mul_le_mul_of_nonneg_left scale (Nat.cast_nonneg _)


/-- The boot and stack scans still see the true window length. Only their
time bound is enlarged to the NoPE radius when applying the compiler. -/
theorem decide_nope_runs (H : ℕ[X]) (L : Language) (flag : List Bool → ℕ → Bool)
    (lang : ∀ w : List Bool, flag w (H.eval w.length) = true ↔ L w)
    {power : ℕ} (R : HostFor power) (B : ℕ)
    (outputs : ∀ w : List Bool, let h := H.eval w.length
      Nonempty (TM2OutputsInTime R.tm (windowInput w h)
        (some [some (flag w h)]) (B * ((w.length+2)^8+h)^8))) :
    ∃ (q k : ℕ) (M : Machine (Fin q) (Fin k)) (b : ℕ),
      Decides M L (fun n => b*((n+2)^8+H.eval n)^16) := by
  obtain ⟨q,k,M,rep,a,sim⟩ := tapeCompilation R H
  refine ⟨q,k,M,singleFactor a B (pushLimit R.tm),sim.1,?_⟩
  intro w
  let h := H.eval w.length
  obtain ⟨run⟩ := outputs w
  obtain ⟨_,s,hs,hrep⟩ := simulate_prefix R H M rep a sim w run.steps
    (y := haltList R.tm [some (flag w h)]) run.evals_in_steps
  obtain ⟨u,hu,halt,accept⟩ := sim.2.2.2 (flag w h) _ hrep
  have span : windowLength w h ≤ (w.length+2)^8+h := Schedule145.span .none w h
  have pos := (show 1 ≤ windowLength w h by unfold windowLength eosRow; omega).trans span
  refine ⟨s+u,?_,?_⟩
  · apply le_trans _ (single_clock16 pos run.steps_le_m a (pushLimit R.tm))
    exact Nat.add_le_add (hs.trans (Nat.add_le_add
      (Nat.mul_le_mul_left a (Nat.pow_le_pow_left span 2))
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left a
        (Nat.add_le_add_right (Nat.add_le_add_right span _) _))))) hu
  · unfold HaltsWith
    rw [Tracks.split_run]
    exact ⟨halt,accept.trans (lang w)⟩

theorem time1_nope_runs (H : ℕ[X]) (L : Language) (flag : List Bool → ℕ → Bool)
    (lang : ∀ w : List Bool, flag w (H.eval w.length) = true ↔ L w)
    {power : ℕ} (R : HostFor power) (B : ℕ)
    (outputs : ∀ w : List Bool, let h := H.eval w.length
      Nonempty (TM2OutputsInTime R.tm (windowInput w h)
        (some [some (flag w h)]) (B * ((w.length+2)^8+h)^8)))
    {t : ℕ → ℝ} (ht : PositiveTail t) (hH : Within H.eval (augmented t)) :
    Time1 (fun n => (augmented t n)^16) L := by
  obtain ⟨q,k,M,b,dec⟩ := decide_nope_runs H L flag lang R B outputs
  exact ⟨q,k,M,_,dec,nope_clock_within ht hH b⟩

/-! ## The reverse inclusion in Theorem 4

The fixed machine of Theorem 5 reads an independent binary deadline.
For the language inclusion we instead run the polynomial prologue on
the raw word and use exactly the same host and the same observation bit. -/

def Admissible (eps : ℚ) : Prop :=
  cfg.eps = eps ∧ 0 < eps ∧ 0 < cfg.a ∧ cfg.k0 = 1 ∧ cfg.Valid ∧
    d ≤ cfg.dmax ∧ (∀ j h, ((net j).heads h).qkDim ≤ cfg.dmax) ∧
    ∀ j h, ((net j).heads h).valueDim ≤ cfg.dmax

def RecognizesWithin (low : ℚ) (H : ℕ[X]) (L : Language) : Prop :=
  low < cfg.threshold ∧
  (∀ v, L v → ∃ s ≤ H.eval v.length, Observed cfg v s) ∧
  ∀ v, ¬ L v → ∀ s ≤ H.eval v.length, ∀ state x,
    numerical cfg v (eosRow v+s) = some state → state.hidden = some x →
      x cfg.coordinate ≤ low

theorem recognizes_iff_bit {low : ℚ} {H : ℕ[X]} {L : Language}
    (h : RecognizesWithin cfg low H L) :
    windowBit cfg w (H.eval w.length) = true ↔ L w := by
  rw [windowBit_iff]
  refine ⟨?_,h.2.1 w⟩
  rintro ⟨s,hs,z,x,hr,hx,high⟩
  by_contra hn
  exact (not_le_of_gt h.1) (high.trans (h.2.2 w hn s hs z x hr hx))

def NoPE (eps : ℚ) (t : ℕ → ℝ) (L : Language) : Prop :=
  ∃ (d l : ℕ) (net : Fin l → I4.LayerWeights d) (D : Recognizer net) (lo : ℚ) (H : ℕ[X]),
    D.encoding = .none ∧ Admissible D eps ∧ RecognizesWithin D lo H L ∧ Within H.eval t

def NoPEPoly (eps : ℚ) (L : Language) : Prop :=
  ∃ (d l : ℕ) (net : Fin l → I4.LayerWeights d) (D : Recognizer net) (lo : ℚ) (H : ℕ[X]),
    D.encoding = .none ∧ Admissible D eps ∧ RecognizesWithin D lo H L

def NoPEHosts (eps : ℚ) : Prop :=
  ∀ {d l : ℕ} {net : Fin l → I4.LayerWeights d} (D : Recognizer net),
    D.encoding = .none → Admissible D eps → ∃ (R : Host) (B : ℕ), EighthRuns D R B

theorem nope_decider (hn : cfg.encoding = .none) (R : Host) (B : ℕ)
    (runs : EighthRuns cfg R B) {L : Language} {lo : ℚ} {H : ℕ[X]}
    (lang : RecognizesWithin cfg lo H L) :
    ∃ (q k : ℕ) (M : Machine (Fin q) (Fin k)) (b : ℕ),
      Decides M L (fun n => b*((n+2)^8+H.eval n)^16) := by
  apply decide_nope_runs H L (windowBit cfg) (fun v => recognizes_iff_bit cfg v lang) R B
  intro v
  have hp := runs v (H.eval v.length)
  rw [hn] at hp
  exact hp

theorem nope_subset_time1_pow16 {eps : ℚ} (hosts : NoPEHosts eps)
    {t : ℕ → ℝ} (ht : PositiveTail t) {L : Language} (h : NoPE eps (augmented t) L) :
    Time1 (fun n => (augmented t n)^16) L := by
  obtain ⟨_,_,_,D,_,H,hn,hD,lang,hH⟩ := h
  obtain ⟨R,B,hr⟩ := hosts D hn hD
  obtain ⟨q,k,M,b,dec⟩ := nope_decider D hn R B hr lang
  exact ⟨q,k,M,_,dec,nope_clock_within ht hH b⟩

theorem nope_subset_P {eps : ℚ} (hosts : NoPEHosts eps)
    {L : Language} (h : NoPEPoly eps L) : P L := by
  obtain ⟨_,_,_,D,_,H,hn,hD,lang⟩ := h
  obtain ⟨R,B,hr⟩ := hosts D hn hD
  obtain ⟨q,k,M,b,dec⟩ := nope_decider D hn R B hr lang
  refine ⟨q,k,M,C b * ((X + C 2)^8 + H)^16,?_⟩
  have he : (C b * ((X + C 2)^8 + H)^16).eval = fun n => b*((n+2)^8+H.eval n)^16 := by
    funext n
    simp only [eval_mul,eval_C,eval_pow,eval_add,eval_X]
  rw [he]
  exact dec

/-- A single fixed host supplies both the independent-pair decision
and the polynomial-deadline language decider. Only the input prologues
differ. The latter starts on the unframed raw word. -/
theorem nope_both (hn : cfg.encoding = .none) (R : Host) (B : ℕ)
    (runs : EighthRuns cfg R B) {L : Language} {lo : ℚ} {H : ℕ[X]}
    (lang : RecognizesWithin cfg lo H L) {t : ℕ → ℝ} (ht : PositiveTail t)
    (hH : Within H.eval (augmented t)) :
    UniformDecision cfg ∧ Time1 (fun n => (augmented t n)^16) L := by
  refine ⟨single_of_eighth cfg R B runs,?_⟩
  apply time1_nope_runs H L (windowBit cfg) (fun v => recognizes_iff_bit cfg v lang) R B _ ht hH
  intro v
  have hp := runs v (H.eval v.length)
  rw [hn] at hp
  exact hp

theorem body_cost (mode : PositionalEncoding) (w : List Bool) (H a c : ℕ) :
    let J := windowLength w H
    let Q := Schedule145.peak mode w a H
    FixedWindow.inputTicks w H + 2*w.length + 3 + Schedule145.Driver.extraTicks mode w +
        J*(9+14*Q + c*GeometricClock.localWork J Q) + 1 ≤
      (75 + (23+c)*((2*a+2)^5+(2*a+2)^4)) * Schedule145.radius mode w H ^ 8 := by
  intro J Q
  let X := Schedule145.radius mode w H
  have j1 : 1 ≤ J := by unfold J windowLength eosRow; omega
  have span : J ≤ X := Schedule145.span mode w H
  have x1 := j1.trans span
  have init := FixedWindow.precisionEntryTicks_le w H
  have extra : Schedule145.Driver.extraTicks mode w ≤ 70 * X^2 := by
    cases mode with
    | geometric _ => exact Nat.zero_le _
    | none =>
      exact RowPrecisionMachine.bootTicks_le (eosRow w) 8 _ (by unfold eosRow; omega)
        (by decide) ((Nat.le_add_right _ H).trans span) (Nat.le_add_right _ H)
  have pre : FixedWindow.inputTicks w H + 2*w.length + 3 +
      Schedule145.Driver.extraTicks mode w + 1 ≤ 75 * X^8 := by
    have sl := Nat.pow_le_pow_right x1 (show 2 ≤ 8 by decide)
    have h : X ≤ X^8 := Nat.le_pow (by decide)
    omega
  have bits : 1+Q ≤ GeometricClock.localWork J Q := by
    calc
      _ ≤ GeometricClock.bits J Q := by unfold GeometricClock.bits; omega
      _ ≤ GeometricClock.bits J Q ^ 5 := Nat.le_pow (by decide)
      _ ≤ J * GeometricClock.bits J Q ^ 5 := Nat.le_mul_of_pos_left _ j1
      _ ≤ _ := Nat.le_add_right _ _
  rw [Nat.add_mul 75, Nat.add_right_comm _ (J * _)]
  refine Nat.add_le_add pre (le_trans (Nat.mul_le_mul_left J ?_)
    (Schedule145.total_eighth mode w a H (23+c)))
  rw [Nat.add_mul 23]
  have step : 9+14*Q ≤ 23 * GeometricClock.localWork J Q := by omega
  exact Nat.add_le_add_right step _

attribute [local instance] HostFor.eqA HostFor.finA HostFor.finCaller HostFor.finStore

theorem exit_work_radius (R : Host) (B X : ℕ) (w : List Bool) (H t : ℕ) {dst : R.tm.Cfg}
    (run : Runs R.tm.step (initList R.tm (windowInput w H)) dst t)
    (hX : windowLength w H ≤ X) (ht : t+1 ≤ B*X^8) :
    t + (FixedExit.liveCells (K := EntryMachine.Ports R.A) dst.stk + 1) ≤
      (B + Fintype.card (EntryMachine.Ports R.A) * (1 + B * pushLimit R.tm)) * X^8 := by
  let m := (1+B*pushLimit R.tm) * X^8
  have hw (j : EntryMachine.Ports R.A) : (dst.stk j).length ≤ m := by
    refine (stack_run R w H t run j).trans ?_
    have hp := Nat.mul_le_mul_right (pushLimit R.tm) ((Nat.le_succ t).trans ht)
    unfold m
    rw [Nat.add_mul, Nat.one_mul, show B*pushLimit R.tm*X^8 = B*X^8*pushLimit R.tm by ring]
    exact Nat.add_le_add (hX.trans (Nat.le_pow (by decide))) hp
  have hu : FixedExit.liveCells (K := EntryMachine.Ports R.A) dst.stk ≤
      Fintype.card (EntryMachine.Ports R.A) * m := by
    unfold FixedExit.liveCells
    simpa only [Finset.sum_const, Finset.card_univ, smul_eq_mul] using
      Finset.sum_le_sum (s := Finset.univ) (fun j _ => hw j)
  rw [Nat.add_mul, Nat.mul_assoc (Fintype.card _), Nat.add_comm _ 1, ← Nat.add_assoc]
  exact Nat.add_le_add ht hu

/-! ## Joining the published J.5 driver to the single-tape compiler

The open interface starts *after* each precision computation. It supplies
executions of the row continuation in the given finite table. The initial
parser, power setup, scheduler, final stack clearing and single-tape cleanup
are not charged to that interface. -/

namespace Replay

open Schedule145 Schedule145.Driver RowPrecisionMachine EntryMachine
open FixedWindow (rowLabel bootPayload inputTicks)

variable {A U S : Type} [DecidableEq A] [Fintype A] [Fintype U] [Fintype S]
  (slots : Fin 7 ↪ A) (event out : A) (initial : S) (caches : List A)
  (order : List (Ports A)) (ready : U) (tail : U → Code A U S)

/-- Only the existing driver and its finite caller table are installed. -/
def host : Host where
  A := A
  Caller := Caller U
  Store := S
  event := event
  out := out
  first := boot 0
  initial := initial
  caches := caches
  order := order
  ready := here ready
  callerCode := instructions cfg.encoding cfg.a slots tail
  slots := slots
  back := boot 1
  setup := boot 2

local notation "R" => host cfg slots event out initial caches order ready tail
local notation "P₀" => payloadPorts slots

/-- A sequence of concrete checkpoints, with a timed run from each
ready bank to its successor. The last checkpoint must actually select
the exit label for the reference observation. This is the external
machine-correctness obligation. No trajectory or runtime field is
added to the decoder. -/
def Continuations (c H : ℕ) : Prop :=
  ∃ boundary : ℕ → (R).tm.Cfg,
    boundary 0 = atRow P₀ (rowLabel seed) initial (seedBank w H event caches)
      0 (base cfg.encoding w+1) cfg.a 0 ∧
    (∀ i < windowLength w H, ∃ (v : S) (bank : Ports A → List Symbol),
      let z := base cfg.encoding w + (i+1)
      boundary i = atRow P₀ (rowLabel seed) v bank 0 z cfg.a i ∧
      ∃ t ≤ c*GeometricClock.localWork (windowLength w H) (peak cfg.encoding w cfg.a H),
        Runs (R).tm.step
          (readyBank P₀ (reach ready) v bank z cfg.a i (precision cfg.encoding w cfg.a (i+1)))
          (boundary (i+1)) t) ∧
    (boundary (windowLength w H)).l = some (FixedWindow.exitLabel (windowBit cfg w H))

noncomputable def fullFactor (T : Host) (a c : ℕ) :=
  let B := 75 + (23+c)*((2*a+2)^5+(2*a+2)^4)
  B + Fintype.card (Ports T.A) * (1+B*pushLimit T.tm)

theorem replay (free : ∀ j, bootPayload event caches (slots j) = [])
    (cover : ∀ k, k ∈ order) (ha : 1 ≤ cfg.a) (c H : ℕ)
    (steps : Continuations cfg w slots event out initial caches order ready tail c H) :
    Nonempty (TM2OutputsInTime (R).tm (windowInput w H) (some [some (windowBit cfg w H)])
      (fullFactor R cfg.a c * radius cfg.encoding w H ^ 8)) := by
  obtain ⟨boundary,init,rows,done⟩ := steps
  let J := windowLength w H
  let Q := peak cfg.encoding w cfg.a H
  let entry := inputTicks w H + 2*w.length + 3 + extraTicks cfg.encoding w
  let unit := 9+14*Q + c*GeometricClock.localWork J Q
  have prefixRun (i : ℕ) (hi : i ≤ J) :
      ∃ t ≤ entry + i*unit,
        Runs (R).tm.step (initList (R).tm (windowInput w H)) (boundary i) t := by
    induction i with
    | zero =>
      rw [init]
      exact ⟨entry, Nat.le_add_right _ _, enter cfg.encoding cfg.a slots event out initial
        caches order ready tail free w H⟩
    | succ i ih =>
      obtain ⟨t,ht,hr⟩ := ih (Nat.le_of_succ_le hi)
      obtain ⟨v,bank,hb,m,hm,hs⟩ := rows i hi
      rw [hb] at hr
      obtain ⟨n,hn,hq⟩ := precision_run cfg.encoding cfg.a slots event out initial
        caches order ready tail w H i hi ha v bank
      refine ⟨t+(n+m),?_,thenRun (R).tm.step hr (thenRun (R).tm.step hq hs)⟩
      rw [Nat.succ_mul, ← Nat.add_assoc entry]
      exact Nat.add_le_add ht (Nat.add_le_add hn hm)
  obtain ⟨t,ht,hr⟩ := prefixRun J le_rfl
  have last := FixedWindow.windowMachine_finish event out (R).first initial caches order
    (R).body cover (windowBit cfg w H) (boundary J) done
  have hw := exit_work_radius R _ _ w H t hr (span cfg.encoding w H)
    ((Nat.add_le_add_right ht 1).trans (body_cost cfg.encoding w H cfg.a c))
  exact ⟨⟨⟨_,thenRun (R).tm.step hr last⟩,hw⟩⟩

theorem host_of_continuations (free : ∀ j, bootPayload event caches (slots j) = [])
    (cover : ∀ k, k ∈ order) (ha : 1 ≤ cfg.a) (c : ℕ)
    (steps : ∀ v H, Continuations cfg v slots event out initial caches order ready tail c H) :
    EighthRuns cfg R (fullFactor R cfg.a c) :=
  fun v H => replay cfg v slots event out initial caches order ready tail free cover ha c H
    (steps v H)

theorem single_of_continuations (free : ∀ j, bootPayload event caches (slots j) = [])
    (cover : ∀ k, k ∈ order) (ha : 1 ≤ cfg.a) (c : ℕ)
    (steps : ∀ v H, Continuations cfg v slots event out initial caches order ready tail c H) :
    UniformDecision cfg :=
  single_of_eighth cfg R _ (host_of_continuations cfg slots event out initial caches order
    ready tail free cover ha c steps)

end Replay

end CoconutDecember.T5UniformSingleTape
