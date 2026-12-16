import Coconut.NoPERecognition145
import Coconut.RobustCodeStackDecode
import Coconut.MachineCircuit
import Mathlib.Data.Nat.Log
import PET2Polytime

/-!
# Two presentations of the same single-tape computation

The integer head and the entire tape are retained. The tape program supplies
its blank and transition table. The initial state, accepting set and two
input symbols are the original parameters of the raw machine. The conversion
does not count decoding the input as a move.
-/

namespace CoconutDecember.NoPESourceEquivalence

open Coconut PEFixedMachine PET2Polytime

variable {q m : ℕ}

/-- The state and alphabet indices do not change. -/
def instruction : Action (Fin q) (Fin m) ≃ TapeMachine.Instruction q m where
  toFun a := ⟨a.next, a.write, match a.move with
    | .left => .left | .right => .right | .stay => .stay⟩
  invFun a := ⟨a.next, a.write, match a.move with
    | .left => .left | .right => .right | .stay => .stay⟩
  left_inv := by rintro ⟨_, _, mv⟩; cases mv <;> rfl
  right_inv := by rintro ⟨_, _, mv⟩; cases mv <;> rfl

def config : TapeConfig (Fin q) (Fin m) ≃ TapeMachine.Config q m where
  toFun c := ⟨c.state, c.head, c.tape⟩
  invFun c := ⟨c.state, c.head, c.tape⟩
  left_inv _ := rfl
  right_inv _ := rfl

def toTape (M : Machine (Fin q) (Fin m)) : TapeMachine.Program q m :=
  ⟨M.blank, fun s x => (M.transition s x).map instruction⟩

def ofTape (T : TapeMachine.Program q m) (i : Fin q) (A : Finset (Fin q))
    (bit : Bool → Fin m) (ne : bit false ≠ bit true) : Machine (Fin q) (Fin m) :=
  ⟨i, A, T.blank, bit, ne, fun s x => (T.delta s x).map instruction.symm⟩

theorem to_of (T : TapeMachine.Program q m) (i : Fin q) (A : Finset (Fin q))
    (bit : Bool → Fin m) (ne : bit false ≠ bit true) :
    toTape (ofTape T i A bit ne) = T := by
  rcases T with ⟨b, δ⟩
  unfold toTape ofTape
  congr 1
  funext s x
  change ((δ s x).map instruction.symm).map instruction = δ s x
  cases δ s x <;> simp

theorem of_to (M : Machine (Fin q) (Fin m)) :
    ofTape (toTape M) M.initial M.accepting M.bit M.bits_ne = M := by
  rcases M with ⟨i, A, b, bit, ne, δ⟩
  unfold ofTape toTape
  congr 1
  funext s x
  change ((δ s x).map instruction).map instruction.symm = δ s x
  cases δ s x <;> simp

variable (M : Machine (Fin q) (Fin m))

theorem none_iff (s : Fin q) (x : Fin m) :
    (toTape M).delta s x = none ↔ M.transition s x = none := by
  simp [toTape]

theorem wellFormed_iff :
    WellFormed M ↔
      (∀ b, (toTape M).blank ≠ M.bit b) ∧
      ∀ s ∈ M.accepting, ∀ x, (toTape M).delta s x = none := by
  simp only [WellFormed, none_iff]
  exact and_congr (forall_congr' fun _ => ne_comm) Iff.rfl

/-- Negative cells are blank, and nonnegative cells read the word in
its original order, including any initial zeros. -/
theorem start_eq (w : List Bool) :
    config (M.start w.get) = TapeMachine.initial (toTape M).blank M.initial (w.map M.bit) := by
  have input : List.ofFn (fun j => M.bit (w.get j)) = w.map M.bit := by
    rw [← Function.comp_def M.bit w.get, ← List.map_ofFn, List.ofFn_get]
  apply TapeMachine.Config.ext
  · rfl
  · rfl
  · funext z
    change contents M.blank [] (List.ofFn (fun j => M.bit (w.get j))) z = _
    rw [input]
    cases z <;> simp [contents, TapeMachine.initial, toTape]

/-- A defined entry writes the old cell before moving the integer head.
Both undefined entries preserve the whole configuration. -/
theorem step_eq (c : TapeConfig (Fin q) (Fin m)) :
    config (M.step c) = TapeMachine.step (toTape M) (config c) := by
  change config (M.step c) =
    match (M.transition c.state (c.tape c.head)).map instruction with
    | none => config c
    | some a => TapeMachine.execute a (config c)
  unfold PEFixedMachine.Machine.step
  cases M.transition c.state (c.tape c.head) with
  | none => rfl
  | some a => rcases a with ⟨_, _, mv⟩; cases mv <;> rfl

theorem run_from (c : TapeConfig (Fin q) (Fin m)) (t : ℕ) :
    config (M.run c t) = TapeMachine.run (toTape M) (config c) t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Machine.run, TapeMachine.run, step_eq, ih]

theorem run_eq (w : List Bool) (t : ℕ) :
    config (M.run (M.start w.get) t) =
      TapeMachine.run (toTape M)
        (TapeMachine.initial (toTape M).blank M.initial (w.map M.bit)) t := by
  rw [run_from, start_eq]

/-- The stack instance used at handoff is a representation of the
same two-sided tape at time t. It may keep explicit written blanks. -/
theorem decoded_run (w : List Bool) (t : ℕ) :
    let T := toTape M
    let c : Coconut.Machine.Config q m := ⟨M.initial, [], w.map M.bit⟩
    config (M.run (M.start w.get) t) =
      TapeMachine.decode T.blank (TapeMachine.heads T 0 c t)
        (MachineScale.configurations (TapeMachine.compile T) c t) := by
  dsimp only
  rw [run_eq, TapeMachine.initial_decode, TapeMachine.run_decode]

theorem run_eq_ofTape (T : TapeMachine.Program q m) (i : Fin q) (A : Finset (Fin q))
    (bit : Bool → Fin m) (ne : bit false ≠ bit true) (w : List Bool) (t : ℕ) :
    let N := ofTape T i A bit ne
    N.run (N.start w.get) t =
      config.symm (TapeMachine.run T (TapeMachine.initial T.blank i (w.map bit)) t) := by
  apply config.apply_eq_iff_eq_symm_apply.mp
  rw [run_eq, to_of]
  rfl

theorem haltsWith_iff (w : List Bool) (t : ℕ) (answer : Prop) :
    HaltsWith M w t answer ↔
      let c := TapeMachine.run (toTape M)
        (TapeMachine.initial (toTape M).blank M.initial (w.map M.bit)) t
      (toTape M).delta c.state (c.tape c.head) = none ∧
        (c.state ∈ M.accepting ↔ answer) := by
  dsimp only
  rw [← run_eq, none_iff]
  rfl

/-- Use the same f even on the exceptional short words outside any
asymptotic estimate. The answer is inspected at the actual halt. -/
theorem program_decides_iff (T : TapeMachine.Program q m) (i : Fin q)
    (A : Finset (Fin q)) (bit : Bool → Fin m) (ne : bit false ≠ bit true)
    (L : Language) (f : ℕ → ℕ) :
    Decides (ofTape T i A bit ne) L f ↔
      ((∀ b, T.blank ≠ bit b) ∧ ∀ s ∈ A, ∀ x, T.delta s x = none) ∧
      ∀ w : List Bool, ∃ t ≤ f w.length,
        let c := TapeMachine.run T (TapeMachine.initial T.blank i (w.map bit)) t
        T.delta c.state (c.tape c.head) = none ∧ (c.state ∈ A ↔ L w) := by
  simp only [Decides, wellFormed_iff, haltsWith_iff, to_of]
  rfl

theorem diverges_iff (w : List Bool) :
    (∀ t, let c := M.run (M.start w.get) t
          M.transition c.state (c.tape c.head) ≠ none) ↔
    (∀ t, let c := TapeMachine.run (toTape M)
            (TapeMachine.initial (toTape M).blank M.initial (w.map M.bit)) t
          (toTape M).delta c.state (c.tape c.head) ≠ none) := by
  apply forall_congr'
  intro t
  dsimp only
  simp only [← run_eq, ne_eq, none_iff]
  rfl

section LanguageClasses

open Coconut.NoPERecognition145 (Raw)

/-- Retain the original bit names and the original accepting states. -/
def fromRaw (R : Raw) : Machine (Fin R.q) (Fin R.m) :=
  ofTape R.M R.q₀ R.A R.bit R.distinct

theorem fromRaw_wf (R : Raw) : WellFormed (fromRaw R) := by
  rw [wellFormed_iff, fromRaw, to_of]
  exact ⟨R.blank, R.absorbing⟩

def asRaw (h : WellFormed M) : Raw :=
  ⟨q, m, toTape M, M.initial, M.accepting, M.bit, M.bits_ne,
    ((wellFormed_iff M).mp h).1, ((wellFormed_iff M).mp h).2⟩

theorem roundtrip (h : WellFormed M) : fromRaw (asRaw M h) = M := of_to M

theorem raw_run (R : Raw) (w : List Bool) (t : ℕ) :
    config ((fromRaw R).run ((fromRaw R).start w.get) t) = R.tape w t := by
  rw [run_eq, fromRaw, to_of]
  rfl

theorem decides_iff (R : Raw) (L : Language) (f : ℕ → ℕ) :
    Decides (fromRaw R) L f ↔ R.Decides L f := by
  exact (program_decides_iff R.M R.q₀ R.A R.bit R.distinct L f).trans
    (and_iff_right ⟨R.blank, R.absorbing⟩)

theorem asRaw_decides_iff (h : WellFormed M) (L : Language) (f : ℕ → ℕ) :
    (asRaw M h).Decides L f ↔ Decides M L f := by
  exact (decides_iff (asRaw M h) L f).symm.trans
    (iff_of_eq (congrArg (fun T => Decides T L f) (roundtrip M h)))

/-- The two time classes use the very same natural deadline on every word. -/
theorem time1_iff (t : ℕ → ℝ) (L : Language) :
    Coconut.NoPERecognition145.TIME₁ t L ↔ Time1 t L := by
  constructor
  · rintro ⟨R, f, dec, within⟩
    exact ⟨R.q, R.m, fromRaw R, f, (decides_iff R L f).mpr dec, within⟩
  · rintro ⟨q', m', T, f, dec, within⟩
    exact ⟨asRaw T dec.1, f, (asRaw_decides_iff T dec.1 L f).mpr dec, within⟩

theorem p_iff (L : Language) : Coconut.NoPERecognition145.P L ↔ P L := by
  constructor
  · rintro ⟨R, H, dec⟩
    exact ⟨R.q, R.m, fromRaw R, H, (decides_iff R L H.eval).mpr dec⟩
  · rintro ⟨q', m', T, H, dec⟩
    exact ⟨asRaw T dec.1, H, (asRaw_decides_iff T dec.1 L H.eval).mpr dec⟩

end LanguageClasses

section Sized

open NoPERecognition145 (Raw)
open RobustCodeStackDecode (symbol)
open MachineCircuit (branches)

variable (R : Raw)

/-- The fixed bit codes occupy 0 and 1. All other digits, including the
blank, are shifted by two. The target size stays visible in the type. -/
def writeSymbol (x : Fin R.m) : Fin (R.m + 2) :=
  if x = R.bit false then ⟨0, by omega⟩
  else if x = R.bit true then ⟨1, by omega⟩
  else ⟨x.val + 2, Nat.add_lt_add_right x.isLt 2⟩

/-- The two reserved digits can be read without choosing an inverse. -/
def readSymbol (x : Fin (R.m + 2)) : Fin R.m :=
  if x.val = 0 then R.bit false
  else if x.val = 1 then R.bit true
  else ⟨x.val - 2, by have := R.M.blank.isLt; omega⟩

theorem read_number : Function.LeftInverse (readSymbol R) (writeSymbol R) := by
  intro x
  unfold writeSymbol
  split
  · rename_i h
    exact h.symm
  · split
    · rename_i h
      exact h.symm
    · simp [readSymbol]

def numberSymbols : Fin R.m ↪ Fin (R.m + 2) :=
  ⟨writeSymbol R, (read_number R).injective⟩

theorem number_symbols_sized (b : Bool) :
    numberSymbols R (R.bit b) = symbol (show 2 ≤ R.m + 2 by omega) b := by
  change writeSymbol R (R.bit b) = _
  cases b <;> simp [writeSymbol, symbol, Ne.symm R.distinct]

def numberStates : Fin R.q ↪ Fin (R.q + 1) :=
  ⟨Fin.castSucc, fun _ _ h => Fin.ext (congrArg (fun j : Fin (R.q + 1) => j.val) h)⟩

/-- The extra state has no outgoing instruction. No prefix is written
and no initialization step is charged. -/
def sizedProgram : TapeMachine.Program (R.q + 1) (R.m + 2) where
  blank := numberSymbols R R.M.blank
  delta s x :=
    if h : s.val < R.q then
      (R.M.delta ⟨s.val, h⟩ (readSymbol R x)).map fun a =>
        ⟨numberStates R a.next, numberSymbols R a.write, a.move⟩
    else none

theorem sized_delta (j : Fin R.q) (x : Fin R.m) :
    (sizedProgram R).delta (numberStates R j) (numberSymbols R x) =
      (R.M.delta j x).map fun a =>
        ⟨numberStates R a.next, numberSymbols R a.write, a.move⟩ := by
  have hj : (numberStates R j).val < R.q := j.isLt
  have hx : readSymbol R (numberSymbols R x) = x := read_number R x
  dsimp only [sizedProgram]
  rw [dif_pos hj, hx]
  rfl

/-- The original raw-machine type records the program, start, blank,
binary alphabet and absorbing accepts of the sized presentation. -/
def sizedRaw : Raw where
  q := R.q + 1
  m := R.m + 2
  M := sizedProgram R
  q₀ := numberStates R R.q₀
  A := R.A.map (numberStates R)
  bit b := numberSymbols R (R.bit b)
  distinct := (numberSymbols R).injective.ne R.distinct
  blank b := (numberSymbols R).injective.ne (R.blank b)
  absorbing := by
    intro s hs x
    obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hs
    have h : (numberStates R j).val < R.q := j.isLt
    dsimp only [sizedProgram]
    rw [dif_pos h]
    change (R.M.delta j (readSymbol R x)).map _ = none
    rw [R.absorbing j hj]
    rfl

/-- A single witness for the exact dimensions and the data consumed
by Raw.Renaming. In particular a one-state machine becomes two-state. -/
theorem renumber_sized :
    (sizedRaw R).q = R.q + 1 ∧ (sizedRaw R).m = R.m + 2 ∧
    2 ≤ (sizedRaw R).q ∧ 2 ≤ (sizedRaw R).m ∧
    (∀ j, numberStates R j ≠ Fin.last R.q) ∧
    (sizedRaw R).q₀ = numberStates R R.q₀ ∧
    (sizedRaw R).M.blank = numberSymbols R R.M.blank ∧
    (∀ b, (sizedRaw R).bit b = symbol (show 2 ≤ R.m + 2 by omega) b) ∧
    (∀ j, numberStates R j ∈ (sizedRaw R).A ↔ j ∈ R.A) ∧
    ∀ j x, (sizedRaw R).M.delta (numberStates R j) (numberSymbols R x) =
      (R.M.delta j x).map fun a =>
        ⟨numberStates R a.next, numberSymbols R a.write, a.move⟩ := by
  refine ⟨rfl, rfl, ?_, ?_, ?_, rfl, rfl, number_symbols_sized R, ?_, sized_delta R⟩
  · change 2 ≤ R.q + 1
    have := R.q₀.isLt
    omega
  · exact Nat.le_add_left 2 R.m
  · intro j h
    exact j.isLt.ne (congrArg (fun i : Fin (R.q+1) => i.val) h)
  · intro j
    exact Finset.mem_map' (numberStates R)

theorem sized_branches :
    branches (sizedRaw R).q (sizedRaw R).m ≤ 8 * branches R.q R.m := by
  have hq : R.q + 1 ≤ 2 * R.q := by have := R.q₀.isLt; omega
  have hm : R.m + 2 + 1 ≤ 2 * (R.m + 1) := by have := R.M.blank.isLt; omega
  exact (Nat.mul_le_mul hq (Nat.mul_le_mul hm hm)).trans (by unfold branches; ring_nf; exact le_rfl)

/-- This integer envelope is for reporting the load time only. The
actual program continues to use its original sigma and coefficient. -/
def loadEnvelope (K q m : ℕ) : ℕ := 2 ^ (K * Nat.clog 2 (2 + branches q m))

theorem loadEnvelope_bounds {D σ K q' m' : ℕ} (hd : D ≤ 2 ^ σ)
    (hs : σ ≤ K * Nat.clog 2 (2 + branches q' m')) :
    D ≤ loadEnvelope K q' m' ∧
    loadEnvelope K q' m' ≤ (2 * (2 + branches q' m')) ^ K := by
  refine ⟨hd.trans (Nat.pow_le_pow_right (by decide) hs), ?_⟩
  let n := 2 + branches q' m'
  have hn : 1 < n := by unfold n; omega
  have hp := Nat.clog_pos (by decide : 1 < 2) hn
  have h : 2 ^ Nat.clog 2 n ≤ 2 * n := by
    calc
      2 ^ Nat.clog 2 n = 2 ^ (Nat.clog 2 n - 1 + 1) := by rw [Nat.sub_add_cancel hp]
      _ = 2 * 2 ^ (Nat.clog 2 n - 1) := by rw [pow_succ, Nat.mul_comm]
      _ ≤ 2 * n := Nat.mul_le_mul_left 2 (Nat.pow_pred_clog_lt_self (by decide) hn).le
  unfold loadEnvelope
  rw [Nat.mul_comm K, pow_mul]
  exact Nat.pow_le_pow_left h K

theorem sized_envelope {D σ K : ℕ} (hd : D ≤ 2 ^ σ)
    (hs : σ ≤ K * Nat.clog 2 (2 + branches (sizedRaw R).q (sizedRaw R).m)) :
    D ≤ loadEnvelope K (R.q + 1) (R.m + 2) ∧
    loadEnvelope K (R.q + 1) (R.m + 2) ≤ (2 * (2 + 8 * branches R.q R.m)) ^ K := by
  obtain ⟨lo, hi⟩ := loadEnvelope_bounds hd hs
  exact ⟨lo, hi.trans (Nat.pow_le_pow_left
    (Nat.mul_le_mul_left 2 (Nat.add_le_add_left (sized_branches R) 2)) K)⟩

end Sized

end CoconutDecember.NoPESourceEquivalence
