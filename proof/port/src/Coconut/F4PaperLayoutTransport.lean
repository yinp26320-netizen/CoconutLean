import Coconut.F4RealRatioLoop
import Coconut.F4ReturnInitPC

/-!
C.1 and F.4 coordinates. The same permutation is used for the logical
registers and for both halves of the physical paired representation.
-/

namespace Coconut.F4PaperLayoutTransport

open FiniteCircuit
open F4SquareProductGates (RoundLayout)

abbrev Layout := ReturnSlots.Layout

def omegaSlot {p : ℕ} (D : Layout p) (i : Fin 40) : Fin p :=
  NoPELayout.analog (ReturnSlots.nl D) ⟨i.val, by
    have := (ReturnSlots.nl D).analog_ge
    exact lt_of_lt_of_le i.isLt this⟩

@[simp] theorem omegaSlot_eq {p : ℕ} (D : Layout p) (i j : Fin 40) :
    omegaSlot D i = omegaSlot D j ↔ i = j := by
  constructor
  · intro h
    exact Fin.ext (congrArg (fun k : Fin (ReturnSlots.nl D).analogCount => k.val) (NoPELayout.analog_injective (ReturnSlots.nl D) h))
  · exact congrArg (omegaSlot D)

/-- The actual local divider fields x, y, v, X, Y and digit map to the
C.1 offsets 17, 18, 19, 20, 21 and 6. The opposite endpoints become available
as native arithmetic scratch. -/
def permutation {p : ℕ} (D : Layout p) : Equiv.Perm (Fin p) :=
  (Equiv.swap (omegaSlot D 10) (omegaSlot D 17)).trans
  ((Equiv.swap (omegaSlot D 11) (omegaSlot D 18)).trans
  ((Equiv.swap (omegaSlot D 12) (omegaSlot D 19)).trans
  ((Equiv.swap (omegaSlot D 13) (omegaSlot D 20)).trans
  ((Equiv.swap (omegaSlot D 14) (omegaSlot D 21)).trans
    (Equiv.swap (omegaSlot D 15) (omegaSlot D 6))))))

def analogDestination : Fin 6 → Fin 40 := ![17, 18, 19, 20, 21, 6]

theorem divider_slot_transport {p : ℕ} (D : Layout p) (j : Fin 6) :
    permutation D (DivisionConsumer.slot D j) = omegaSlot D (analogDestination j) := by
  have hs : DivisionConsumer.slot D j = omegaSlot D ⟨10+j.val, by omega⟩ := by
    apply Fin.ext
    rfl
  rw [hs]
  fin_cases j <;>
    simp (config := { decide := true }) [permutation, analogDestination, Equiv.swap_apply_def]

private theorem public_before_omega {p : ℕ} (D : Layout p) (i : Fin 24) :
    (ReturnSource.reg (ReturnSlots.pl D) i).val < NoPELayout.analogStart (ReturnSlots.nl D) := by
  change i.val < NoPELayout.analogStart (ReturnSlots.nl D)
  have hbase : 32 ≤ NoPELayout.digitalStart (ReturnSlots.nl D) := by
    change 32 ≤ (Initialization.constant (ReturnSlots.nl D).base).val
    exact Initialization.constant_large (ReturnSlots.nl D).base
  unfold NoPELayout.analogStart NoPELayout.shadowStart
  omega

theorem public_ne_omega {p : ℕ} (D : Layout p) (i : Fin 24) (j : Fin 40) :
    ReturnSource.reg (ReturnSlots.pl D) i ≠ omegaSlot D j := by
  intro he
  have h := public_before_omega D i
  rw [he] at h
  change NoPELayout.analogStart (ReturnSlots.nl D) + j.val <
    NoPELayout.analogStart (ReturnSlots.nl D) at h
  omega

theorem keeps_unmoved {p : ℕ} (D : Layout p) (i : Fin p)
    (h : ∀ j ∈ ([6, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21] : List (Fin 40)),
      i ≠ omegaSlot D j) :
    permutation D i = i := by
  unfold permutation
  simp only [Equiv.trans_apply]
  rw [Equiv.swap_apply_of_ne_of_ne (h 10 (by decide)) (h 17 (by decide)),
    Equiv.swap_apply_of_ne_of_ne (h 11 (by decide)) (h 18 (by decide)),
    Equiv.swap_apply_of_ne_of_ne (h 12 (by decide)) (h 19 (by decide)),
    Equiv.swap_apply_of_ne_of_ne (h 13 (by decide)) (h 20 (by decide)),
    Equiv.swap_apply_of_ne_of_ne (h 14 (by decide)) (h 21 (by decide)),
    Equiv.swap_apply_of_ne_of_ne (h 15 (by decide)) (h 6 (by decide))]

@[simp] theorem public_transport {p : ℕ} (D : Layout p) (i : Fin 24) :
    permutation D (ReturnSource.reg (ReturnSlots.pl D) i) =
      ReturnSource.reg (ReturnSlots.pl D) i :=
  keeps_unmoved D _ fun j _ => public_ne_omega D i j

/-- Common address space for the public registers followed by the first
forty coordinates of Ω. -/
private def addrFn {p : ℕ} (D : Layout p) (i : Fin 64) : Fin p :=
  if hi : i.val < 24 then ReturnSource.reg (ReturnSlots.pl D) ⟨i.val, hi⟩
  else omegaSlot D ⟨i.val - 24, by omega⟩

private def addr {p : ℕ} (D : Layout p) : Fin 64 ↪ Fin p :=
  ⟨addrFn D, by
    intro i j h
    unfold addrFn at h
    split at h <;> split at h
    · exact Fin.ext (congrArg (fun k : Fin p => k.val) h)
    · exact (public_ne_omega D _ _ h).elim
    · exact (public_ne_omega D _ _ h.symm).elim
    · have hval := congrArg Fin.val ((omegaSlot_eq D _ _).mp h)
      apply Fin.ext
      change i.val - 24 = j.val - 24 at hval
      omega⟩

/-- Carrier, A, B, x_d, y_d, X_d, Y_d, Z, v_d, u+, u−, F+, F−, P*, a_s, h_s, f_s. -/
private def paperRoundList : List (Fin 64) :=
  [0, 19, 20, 41, 42, 44, 45, 27, 43, 35, 36, 37, 38, 39, 32, 33, 34]

private def paperRoundAddresses : Fin 17 ↪ Fin 64 :=
  ⟨fun i => paperRoundList.get (Fin.cast rfl i), by
    have hn : paperRoundList.Nodup := by decide
    intro i j h
    exact Fin.ext (congrArg Fin.val (hn.get_inj_iff.mp h))⟩

def paperRound {p : ℕ} (D : Layout p) : RoundLayout p :=
  paperRoundAddresses.trans (addr D)

private def pullback {p : ℕ} (e : Equiv.Perm (Fin p)) (L : RoundLayout p) : RoundLayout p :=
  ⟨fun i => e.symm (L i), e.symm.injective.comp L.injective⟩

private theorem pullback_image {p : ℕ} (e : Equiv.Perm (Fin p)) (L : RoundLayout p) (i : Fin 17) :
    e (pullback e L i) = L i := e.apply_symm_apply (L i)

def nativeRound {p : ℕ} (D : Layout p) : RoundLayout p :=
  pullback (permutation D) (paperRound D)

@[simp] theorem round_slot_transport {p : ℕ} (D : Layout p) (i : Fin 17) :
    permutation D (nativeRound D i) = paperRound D i :=
  pullback_image (permutation D) (paperRound D) i

theorem paper_round_ports {p : ℕ} (D : Layout p) :
    paperRound D 0 = DivisionConsumer.h D ∧
    paperRound D 1 = DivisionConsumer.obsA D ∧
    paperRound D 2 = DivisionConsumer.obsB D ∧
    paperRound D 3 = omegaSlot D 17 ∧ paperRound D 4 = omegaSlot D 18 ∧
    paperRound D 5 = omegaSlot D 20 ∧ paperRound D 6 = omegaSlot D 21 ∧
    paperRound D 7 = omegaSlot D 3 ∧ paperRound D 8 = omegaSlot D 19 ∧
    paperRound D 9 = omegaSlot D 11 ∧ paperRound D 10 = omegaSlot D 12 ∧
    paperRound D 11 = omegaSlot D 13 ∧ paperRound D 12 = omegaSlot D 14 ∧
    paperRound D 13 = omegaSlot D 15 ∧ paperRound D 14 = omegaSlot D 8 ∧
    paperRound D 15 = omegaSlot D 9 ∧ paperRound D 16 = omegaSlot D 10 := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem native_divider_ports {p : ℕ} (D : Layout p) :
    nativeRound D 0 = DivisionConsumer.h D ∧
    nativeRound D 1 = DivisionConsumer.obsA D ∧
    nativeRound D 2 = DivisionConsumer.obsB D ∧
    nativeRound D 3 = DivisionConsumer.x D ∧ nativeRound D 4 = DivisionConsumer.y D ∧
    nativeRound D 5 = DivisionConsumer.slot D 3 ∧ nativeRound D 6 = DivisionConsumer.slot D 4 ∧
    nativeRound D 8 = DivisionConsumer.slot D 2 := by
  simp only [nativeRound, pullback, Function.Embedding.coeFn_mk]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    apply (permutation D).injective
    rw [Equiv.apply_symm_apply]
    first
    | rw [public_transport]; rfl
    | rw [divider_slot_transport]; rfl

def move {p : ℕ} (e : Equiv.Perm (Fin p)) (v : Vec p) : Vec p :=
  fun i => v (e.symm i)

@[simp] theorem move_at {p : ℕ} (e : Equiv.Perm (Fin p)) (v : Vec p) (i : Fin p) :
    move e v (e i) = v i := by simp [move]

def moveGroup {p r : ℕ} (e : Equiv.Perm (Fin p)) (G : Groups.Group p r) :
    Groups.Group p r where
  A i j := G.A (e.symm i) (e.symm j)
  C a j := G.C a (e.symm j)
  D i a := G.D (e.symm i) a

theorem group_transport {p r : ℕ} (e : Equiv.Perm (Fin p))
    (G : Groups.Group p r) (v : Vec p) :
    Groups.eval (moveGroup e G) (move e v) = move e (Groups.eval G v) := by
  funext i
  change dot (fun j => G.A (e.symm i) (e.symm j)) (move e v) +
    dot (G.D (e.symm i)) (fun a => relu (dot (fun j => G.C a (e.symm j)) (move e v))) =
      dot (G.A (e.symm i)) v + dot (G.D (e.symm i)) (fun a => relu (dot (G.C a) v))
  unfold move
  rw [dot_reindex]
  congr 1
  congr 1
  funext a
  rw [dot_reindex]

theorem groups_transport {p r : ℕ} (e : Equiv.Perm (Fin p))
    (gs : List (Groups.Group p r)) (v : Vec p) :
    Groups.run (gs.map (moveGroup e)) (move e v) = move e (Groups.run gs v) := by
  induction gs generalizing v with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.map_cons, Groups.run, group_transport, ih]

theorem firstWrite_transport {p : ℕ} (D : Layout p) (v : Vec p) :
    let e := permutation D
    let w := Groups.eval (moveGroup e (DivisionConsumer.initGroup D)) (move e v)
    w = move e (DivisionConsumer.initTarget D v) ∧
    w (omegaSlot D 17) = v (DivisionConsumer.h D) - v (DivisionConsumer.obsB D) ∧
    w (omegaSlot D 18) = 0 ∧
    (∀ i : Fin 24, w (ReturnSource.reg (ReturnSlots.pl D) i) =
      v (ReturnSource.reg (ReturnSlots.pl D) i)) := by
  dsimp only
  rw [group_transport, DivisionConsumer.init_eval]
  refine ⟨rfl, ?_, ?_, ?_⟩
  · change move (permutation D) (DivisionConsumer.initTarget D v) (omegaSlot D (analogDestination 0)) = _
    rw [← divider_slot_transport D 0, move_at]
    exact (DivisionConsumer.init_ports D v).1
  · change move (permutation D) (DivisionConsumer.initTarget D v) (omegaSlot D (analogDestination 1)) = _
    rw [← divider_slot_transport D 1, move_at]
    exact (DivisionConsumer.init_ports D v).2.1
  · intro i
    conv_lhs => rw [← public_transport D i, move_at]
    exact (DivisionConsumer.init_ports D v).2.2 i

end Coconut.F4PaperLayoutTransport


namespace Coconut.F4PaperLayoutTransport

open FiniteCircuit
open F4SquareProductGates (f4RoundGroups squarePrecision productPrecision)

private theorem write_bit_transport {p : ℕ} (e : Equiv.Perm (Fin p))
    (q : Fin p) (v : Vec p) (b : Bool) :
    (fun i => if i = e q then (if b then 1 else 0) else move e v i) =
      move e (fun i => if i = q then (if b then 1 else 0) else v i) := by
  funext i
  have he : i = e q ↔ e.symm i = q := e.symm_apply_eq.symm
  simp [move, he]

/-- One bit pop writes the transported physical address of the digit input. -/
theorem digit_transport {p : ℕ} (e : Equiv.Perm (Fin p)) (q : Fin p) (v : Vec p)
    (bits : List Bool) :
    F4ReciprocalBitStream.popToPort (e q) (move e v) bits =
      (F4ReciprocalBitStream.popToPort q v bits).map
        (fun (bit, w, rest) => (bit, move e w, rest)) := by
  unfold F4ReciprocalBitStream.popToPort
  cases F4ReciprocalBitStream.pop bits with
  | none => rfl
  | some value =>
    rcases value with ⟨bit, rest⟩
    exact congrArg (fun w : Vec p => some (bit, w, rest)) (write_bit_transport e q v bit)

noncomputable def consumeMoved {p : ℕ} (D : Layout p) :
    ℕ → Vec p → List Bool → Vec p × List Bool
  | 0, v, bits => (v, bits)
  | k+1, v, bits =>
    match F4ReciprocalBitStream.popToPort (permutation D (DivisionConsumer.digit D)) v bits with
    | none => (v, bits)
    | some (_, next, rest) =>
      consumeMoved D k
        (Groups.eval (moveGroup (permutation D) (DivisionConsumer.hornerGroup D)) next) rest

set_option maxHeartbeats 1000000 in
theorem consume_transport {p : ℕ} (D : Layout p) (k : ℕ) (v : Vec p) (bits : List Bool) :
    consumeMoved D k (move (permutation D) v) bits =
      let result := F4RealRatioLoop.consume D k v bits
      (move (permutation D) result.1, result.2) := by
  induction k generalizing v bits with
  | zero => rfl
  | succ k ih =>
    cases bits with
    | nil => rfl
    | cons bit rest =>
      let port := DivisionConsumer.digit D
      obtain ⟨next, hn, _, _⟩ := F4ReciprocalBitStream.popToPort_spec port v bit rest
      have hm := digit_transport (permutation D) port v (bit :: rest)
      rw [hn] at hm
      change F4ReciprocalBitStream.popToPort (permutation D port) (move (permutation D) v)
        (bit :: rest) = some (bit, move (permutation D) next, rest) at hm
      rw [consumeMoved, F4RealRatioLoop.consume, hm, hn]
      change consumeMoved D k
        (Groups.eval (moveGroup (permutation D) (DivisionConsumer.hornerGroup D))
          (move (permutation D) next)) rest = _
      rw [group_transport]
      exact ih (Groups.eval (DivisionConsumer.hornerGroup D) next) rest

private def moveStart {p : ℕ} (D : Layout p) (s : F4RealRatioLoop.Start p) :
    F4RealRatioLoop.Start p :=
  ⟨move (permutation D) s.registers, s.rounds, s.bits⟩

noncomputable def prepareAfterInitMoved {p : ℕ} (D : Layout p)
    (n b t : List Bool) (tail : F4ReciprocalBitStream.Records) (w : Vec p) :
    Option (F4RealRatioLoop.Start p) := do
  let mode ← F4ReciprocalBitStream.run (F4ReciprocalBitStream.framedRecords n b t tail)
  match mode with
  | .directA => return ⟨Groups.eval
        (moveGroup (permutation D) (F4RealRatioLoop.entryGroup D (nativeRound D) true)) w,
      F4ClippedRatio.rounds (F4ReciprocalBitStream.valueLE b.reverse)
        (F4ReciprocalBitStream.valueLE t.reverse),
      F4ClippedRatio.workBits 1 (F4ReciprocalBitStream.valueLE b.reverse)
        (F4ReciprocalBitStream.valueLE t.reverse)⟩
  | .reciprocal digits =>
    let (fed, rest) := consumeMoved D digits.budget w digits.bits
    if rest.isEmpty then
      return ⟨Groups.eval
        (moveGroup (permutation D) (F4RealRatioLoop.entryGroup D (nativeRound D) false)) fed,
        digits.precision, digits.budget⟩
    else none

noncomputable def prepareMoved {p : ℕ} (D : Layout p)
    (n b t : List Bool) (tail : F4ReciprocalBitStream.Records) (v : Vec p) :
    Option (F4RealRatioLoop.Start p) :=
  prepareAfterInitMoved D n b t tail
    (Groups.eval (moveGroup (permutation D) (DivisionConsumer.initGroup D)) v)

theorem prepare_transport {p : ℕ} (D : Layout p)
    (n b t : List Bool) (tail : F4ReciprocalBitStream.Records) (v : Vec p) :
    prepareMoved D n b t tail (move (permutation D) v) =
      (F4RealRatioLoop.prepare D (nativeRound D) n b t tail v).map (moveStart D) := by
  unfold prepareMoved prepareAfterInitMoved F4RealRatioLoop.prepare
  cases F4ReciprocalBitStream.run (F4ReciprocalBitStream.framedRecords n b t tail) with
  | none => rfl
  | some mode =>
    cases mode with
    | directA =>
      simp [group_transport, moveStart]
    | reciprocal d =>
      simp [group_transport, consume_transport, moveStart]

noncomputable def roundMoved {p : ℕ} (D : Layout p) (u : ℕ) (v : Vec p) : Vec p :=
  Groups.eval (moveGroup (permutation D) (F4RealRatioLoop.commitGroup (nativeRound D)))
    (Groups.run ((f4RoundGroups (nativeRound D) (squarePrecision u) (productPrecision u)).map
      (moveGroup (permutation D))) v)

/-- At every arithmetic instruction boundary the entire paper row is the
relabeled native row, including all ports live during squaring and multiplication. -/
theorem round_prefix_transport {p : ℕ} (D : Layout p) (u k : ℕ) (v : Vec p) :
    let gs := f4RoundGroups (nativeRound D) (squarePrecision u) (productPrecision u)
    Groups.run ((gs.map (moveGroup (permutation D))).take k) (move (permutation D) v) =
      move (permutation D) (Groups.run (gs.take k) v) := by
  intro gs
  rw [← List.map_take]
  exact groups_transport (permutation D) (gs.take k) v

theorem round_transport {p : ℕ} (D : Layout p) (u : ℕ) (v : Vec p) :
    roundMoved D u (move (permutation D) v) =
      move (permutation D) (F4RealRatioLoop.realRound (nativeRound D) u v) := by
  simp [roundMoved, F4RealRatioLoop.realRound, groups_transport, group_transport]

noncomputable def loopMoved {p : ℕ} (D : Layout p) (u : ℕ) : ℕ → Vec p → Vec p
  | 0, v => v
  | j+1, v => roundMoved D u (loopMoved D u j v)

theorem loop_transport {p : ℕ} (D : Layout p) (u j : ℕ) (v : Vec p) :
    loopMoved D u j (move (permutation D) v) =
      move (permutation D) (F4RealRatioLoop.realLoop (nativeRound D) u j v) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [loopMoved, ih, round_transport, F4RealRatioLoop.realLoop]

noncomputable def runMoved {p : ℕ} (D : Layout p) (n b t : List Bool)
    (tail : F4ReciprocalBitStream.Records) (v : Vec p) : Option (Vec p) :=
  (prepareMoved D n b t tail v).map fun s => loopMoved D s.bits s.rounds s.registers

theorem run_transport {p : ℕ} (D : Layout p) (n b t : List Bool)
    (tail : F4ReciprocalBitStream.Records) (v : Vec p) :
    runMoved D n b t tail (move (permutation D) v) =
      (F4RealRatioLoop.run D (nativeRound D) n b t tail v).map (move (permutation D)) := by
  rw [runMoved, prepare_transport, F4RealRatioLoop.run]
  cases F4RealRatioLoop.prepare D (nativeRound D) n b t tail v with
  | none => rfl
  | some s =>
    simp [moveStart, loop_transport]

theorem run_to_y_d {p : ℕ} (D : Layout p)
    (n b t : List Bool) (tail : F4ReciprocalBitStream.Records) (v : Vec p)
    (hn : 0 < F4ReciprocalBitStream.valueLE n.reverse)
    (hh : v (DivisionConsumer.h D) = 1)
    (hA : v (DivisionConsumer.obsA D) ∈ Set.Icc (0 : ℝ) 1)
    (hB : v (DivisionConsumer.obsB D) ∈ Set.Icc (0 : ℝ) 1)
    (hAnchor : F4ClippedRatio.dyadic (F4ReciprocalBitStream.valueLE b.reverse) ≤
      v (DivisionConsumer.obsB D))
    (hTarget : v (DivisionConsumer.obsA D) /
      ((F4ReciprocalBitStream.valueLE n.reverse : ℝ) * v (DivisionConsumer.obsB D))
        ∈ Set.Icc (0 : ℝ) (1/2)) :
    let target := v (DivisionConsumer.obsA D) /
      ((F4ReciprocalBitStream.valueLE n.reverse : ℝ) * v (DivisionConsumer.obsB D))
    ∃ out, runMoved D n b t tail (move (permutation D) v) = some out ∧
      out (DivisionConsumer.h D) = 1 ∧
      out (DivisionConsumer.obsA D) = v (DivisionConsumer.obsA D) ∧
      out (DivisionConsumer.obsB D) = v (DivisionConsumer.obsB D) ∧
      out (omegaSlot D 17) ∈ Set.Icc (0 : ℝ) 1 ∧ out (omegaSlot D 18) ∈ Set.Icc (0 : ℝ) 1 ∧
      (∀ j : Fin 17, 5 ≤ j.val → out (paperRound D j) = 0) ∧
      |out (omegaSlot D 18) - target| <
        F4ClippedRatio.dyadic (F4ReciprocalBitStream.valueLE t.reverse) := by
  dsimp only
  obtain ⟨out, hRun, h, hRA, hRB, hx, hy, clean, err⟩ :=
    F4RealRatioLoop.run_spec D (nativeRound D) n b t tail v hn hh hA hB hAnchor hTarget
  have hr (j : Fin 17) := move_at (permutation D) out (nativeRound D j)
  simp only [round_slot_transport] at hr
  have ⟨h0, h1, h2, h3, h4, _⟩ := paper_round_ports D
  refine ⟨move (permutation D) out, by rw [run_transport, hRun]; rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← h0, hr]; exact h
  · rw [← h1, hr]; exact hRA
  · rw [← h2, hr]; exact hRB
  · rw [← h3, hr]; exact hx
  · rw [← h4, hr]; exact hy
  · intro j hj; rw [hr]; exact clean j hj
  · rw [← h4, hr]; exact err

end Coconut.F4PaperLayoutTransport


/-! Physical coordinate transport leaves the head-space coordinates and each
history row unchanged. The same permutation acts on the positive and
negative halves of the physical hidden vector. -/
namespace Coconut.F4PaperLayoutTransport.Physical

open scoped BigOperators
open CausalNetwork

def move {ι : Type*} (e : Equiv.Perm ι) (x : ι → ℝ) : ι → ℝ :=
  fun i => x (e.symm i)

def coordPerm {p : ℕ} (e : Equiv.Perm (Fin p)) : Equiv.Perm (Fin p ⊕ Fin p) :=
  Equiv.sumCongr e e

def movePhys {p : ℕ} (e : Equiv.Perm (Fin p)) (x : Phys p) : Phys p :=
  move (coordPerm e) x

@[simp] theorem move_apply_image {ι : Type*} (e : Equiv.Perm ι) (x : ι → ℝ) (i : ι) :
    move e x (e i) = x i := by simp [move]

theorem movePhys_pair {p : ℕ} (e : Equiv.Perm (Fin p)) (c : ℝ) (v : Vec p) :
    movePhys e (c • pair v) = c • pair (move e v) := by
  funext i
  cases i <;> rfl

theorem qmul_move {ι κ : Type*} [Fintype κ] (ei : Equiv.Perm ι)
    (ej : Equiv.Perm κ) (M : Matrix ι κ ℚ) (v : κ → ℝ) :
    qmul (fun i j => M (ei.symm i) (ej.symm j)) (move ej v) = move ei (qmul M v) := by
  funext i
  exact ej.symm.sum_comp (fun j => (M (ei.symm i) j : ℝ) * v j)

private theorem qmul_move_col {ι κ : Type*} [Fintype κ] (e : Equiv.Perm κ)
    (M : Matrix ι κ ℚ) (v : κ → ℝ) :
    qmul (fun i j => M i (e.symm j)) (move e v) = qmul M v :=
  qmul_move (Equiv.refl ι) e M v

private theorem mean_move {ι : Type*} [Fintype ι] (e : Equiv.Perm ι) (v : ι → ℝ) :
    mean (move e v) = mean v := by
  unfold mean
  exact congrArg (fun z : ℝ => z / (Fintype.card ι : ℝ)) (e.symm.sum_comp v)

private theorem variance_move {ι : Type*} [Fintype ι] (e : Equiv.Perm ι) (v : ι → ℝ) :
    variance (move e v) = variance v := by
  unfold variance
  rw [mean_move]
  exact mean_move e (fun i => (v i - mean v)^2)

theorem layerNorm_move {ι : Type*} [Fintype ι] (e : Equiv.Perm ι) (eps : ℚ)
    (v : ι → ℝ) : layerNorm eps (move e v) = move e (layerNorm eps v) := by
  unfold layerNorm
  rw [mean_move, variance_move]
  rfl

def moveHead {p d : ℕ} (e : Equiv.Perm (Fin p)) (h : Head p d) : Head p d :=
  { h with
    WQ := fun i j => h.WQ i ((coordPerm e).symm j)
    WK := fun i j => h.WK i ((coordPerm e).symm j)
    WV := fun i j => h.WV i ((coordPerm e).symm j) }

@[simp] theorem query_move {p d : ℕ} (e : Equiv.Perm (Fin p)) (h : Head p d) (x : Phys p) :
    query (moveHead e h) (movePhys e x) = query h x := by
  simp only [query, moveHead, movePhys, qmul_move_col]

@[simp] theorem bornKV_move {p d : ℕ} (e : Equiv.Perm (Fin p)) (h : Head p d) (x : Phys p) :
    bornKV (moveHead e h) (movePhys e x) = bornKV h x := by
  simp only [bornKV, moveHead, movePhys, qmul_move_col]

theorem attention_move {p d t : ℕ} (e : Equiv.Perm (Fin p)) (h : Head p d) (past : Cache t d)
    (x : Phys p) : attention (moveHead e h) past (movePhys e x) = attention h past x := by
  simp only [attention, query_move, bornKV_move]

def moveBlock {p H d r : ℕ} (e : Equiv.Perm (Fin p))
    (B : AttentionBlock.Parameters p H d r) : AttentionBlock.Parameters p H d r :=
  { B with
    heads := fun a => moveHead e (B.heads a)
    WO := fun i j => B.WO ((coordPerm e).symm i) j
    bO := fun i => B.bO ((coordPerm e).symm i)
    W1 := fun i j => B.W1 i ((coordPerm e).symm j)
    W2 := fun i j => B.W2 ((coordPerm e).symm i) j
    b2 := fun i => B.b2 ((coordPerm e).symm i) }

@[simp] theorem moveBlock_eps {p H d r : ℕ} (e : Equiv.Perm (Fin p))
    (B : AttentionBlock.Parameters p H d r) : (moveBlock e B).eps = B.eps := rfl

theorem mix_move {p H d r : ℕ} (e : Equiv.Perm (Fin p)) (B : AttentionBlock.Parameters p H d r)
    (a : Fin H → Vec d) : AttentionBlock.mix (moveBlock e B) a = movePhys e (AttentionBlock.mix B a) :=
  rfl

theorem feedForward_move {p H d r : ℕ} (e : Equiv.Perm (Fin p))
    (B : AttentionBlock.Parameters p H d r) (x : Phys p) :
    AttentionBlock.feedForward (moveBlock e B) (movePhys e x) =
      movePhys e (AttentionBlock.feedForward B x) := by
  simp only [AttentionBlock.feedForward, moveBlock, movePhys, qmul_move_col]
  rfl

private theorem movePhys_add {p : ℕ} (e : Equiv.Perm (Fin p)) (x y : Phys p) :
    movePhys e (x + y) = movePhys e x + movePhys e y := rfl

private theorem layerNorm_movePhys {p : ℕ} (e : Equiv.Perm (Fin p)) (eps : ℚ) (x : Phys p) :
    layerNorm eps (movePhys e x) = movePhys e (layerNorm eps x) :=
  layerNorm_move (coordPerm e) eps x

theorem finish_move {p H d r : ℕ} (e : Equiv.Perm (Fin p))
    (B : AttentionBlock.Parameters p H d r) (x : Phys p) (a : Fin H → Vec d) :
    AttentionBlock.finish (moveBlock e B) (movePhys e x) a =
      movePhys e (AttentionBlock.finish B x a) := by
  simp only [AttentionBlock.finish, moveBlock_eps, mix_move, ← movePhys_add,
    layerNorm_movePhys, feedForward_move]

theorem step_move {p H d r t : ℕ} (e : Equiv.Perm (Fin p))
    (B : AttentionBlock.Parameters p H d r) (past : AttentionBlock.History H t d) (x : Phys p) :
    AttentionBlock.step (moveBlock e B) past (movePhys e x) =
      (movePhys e (AttentionBlock.step B past x).1, (AttentionBlock.step B past x).2) := by
  have reads : (fun a => attention ((moveBlock e B).heads a) (past a) (movePhys e x)) =
      (fun a => attention (B.heads a) (past a) x) := by
    funext a
    exact attention_move e (B.heads a) (past a) x
  apply Prod.ext
  · simp only [AttentionBlock.step, reads, finish_move]
  · funext a
    change appendKV (past a) (bornKV (moveHead e (B.heads a)) (movePhys e x)) =
      appendKV (past a) (bornKV (B.heads a) x)
    rw [bornKV_move]

def moveNetwork {p H d r : ℕ} (e : Equiv.Perm (Fin p)) (bs : Network p H d r) :
    Network p H d r := bs.map (moveBlock e)

@[simp] theorem moveNetwork_length {p H d r : ℕ} (e : Equiv.Perm (Fin p))
    (bs : Network p H d r) : (moveNetwork e bs).length = bs.length := List.length_map _

private theorem moveNetwork_cons {p H d r : ℕ} (e : Equiv.Perm (Fin p))
    (B : AttentionBlock.Parameters p H d r) (bs : Network p H d r) :
    moveNetwork e (B :: bs) = moveBlock e B :: moveNetwork e bs := rfl

/-- Relabel the type-level network spine, retaining the exact KV row in
each head at each layer. -/
def moveCaches {p H d r n : ℕ} (e : Equiv.Perm (Fin p)) :
    (bs : Network p H d r) → Caches bs n → Caches (moveNetwork e bs) n
  | [], _ => PUnit.unit
  | _ :: bs, past => (past.1, moveCaches e bs past.2)

theorem empty_move {p H d r : ℕ} (e : Equiv.Perm (Fin p)) (bs : Network p H d r) :
    empty (moveNetwork e bs) = moveCaches e bs (empty bs) := by
  induction bs with
  | nil => rfl
  | cons B bs ih =>
    simp only [moveNetwork_cons, empty, moveCaches, ih]
    rfl

theorem pass_move {p H d r n : ℕ} (e : Equiv.Perm (Fin p))
    (bs : Network p H d r) (past : Caches bs n) (x : Phys p) :
    pass (moveNetwork e bs) (moveCaches e bs past) (movePhys e x) =
      (movePhys e (pass bs past x).1, moveCaches e bs (pass bs past x).2) := by
  induction bs generalizing x with
  | nil => rfl
  | cons B bs ih =>
    simp only [moveNetwork_cons, pass, moveCaches, step_move, ih]
    rfl

theorem cacheAt_move {p H d r n : ℕ} (e : Equiv.Perm (Fin p))
    (bs : Network p H d r) (past : Caches bs n) (i : Fin bs.length) :
    cacheAt (moveNetwork e bs) (moveCaches e bs past) (i.cast (moveNetwork_length e bs).symm) =
      cacheAt bs past i := by
  induction bs with
  | nil => exact Fin.elim0 i
  | cons B bs ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · exact ih past.2 j

def moveState {p H d r n : ℕ} (e : Equiv.Perm (Fin p)) (bs : Network p H d r)
    (s : FeedbackPrefix.State bs n) : FeedbackPrefix.State (moveNetwork e bs) n :=
  ⟨movePhys e s.hidden, moveCaches e bs s.caches⟩

theorem advance_move {p H d r n : ℕ} (e : Equiv.Perm (Fin p)) (bs : Network p H d r)
    (s : FeedbackPrefix.State bs n) :
    FeedbackPrefix.advance (moveNetwork e bs) (moveState e bs s) =
      moveState e bs (FeedbackPrefix.advance bs s) := by
  simp only [FeedbackPrefix.advance, moveState, pass_move, feedback]

theorem feedback_run_move {p H d r : ℕ} (e : Equiv.Perm (Fin p))
    (bs : Network p H d r) (seed : Phys p) (n : ℕ) :
    FeedbackPrefix.run (moveNetwork e bs) (movePhys e seed) n =
      moveState e bs (FeedbackPrefix.run bs seed n) := by
  induction n with
  | zero => simp only [FeedbackPrefix.run, moveState, empty_move]
  | succ n ih => simp only [FeedbackPrefix.run, ih, advance_move]

theorem prefill_move {p H d r n : ℕ} (e : Equiv.Perm (Fin p))
    (bs : Network p H d r) (seed : Phys p) (tokens : Fin n → Phys p) :
    Prefill.prefill (moveNetwork e bs) (movePhys e seed) (fun j => movePhys e (tokens j)) =
      moveState e bs (Prefill.prefill bs seed tokens) := by
  induction n with
  | zero => simp only [Prefill.prefill, moveState, empty_move]
  | succ n ih => simp only [Prefill.prefill, ih, moveState, pass_move, feedback]

theorem continue_move {p H d r n : ℕ} (e : Equiv.Perm (Fin p))
    (bs : Network p H d r) (s : FeedbackPrefix.State bs n) (k : ℕ) :
    Prefill.continueRun (moveNetwork e bs) (moveState e bs s) k =
      moveState e bs (Prefill.continueRun bs s k) := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [Prefill.continueRun, ih, advance_move]

end Coconut.F4PaperLayoutTransport.Physical

namespace Coconut.F4PaperLayoutTransport

open FiniteCircuit

noncomputable def normalized {p : ℕ} (D : Layout p) (x : Phys p) : Vec p :=
  fun i => x (.inl i) / x (.inl (DivisionConsumer.h D))

theorem normalized_pair {p : ℕ} (D : Layout p) (v : Vec p) {a : ℝ} (ha : 0 < a)
    (hh : v (DivisionConsumer.h D) = 1) : normalized D (a • pair v) = v := by
  funext i
  exact RepeatCallerHandoff.coordinate_ratio (DivisionConsumer.h D) i v ha hh _ rfl

noncomputable def runFromFirstWrite {p : ℕ} (D : Layout p) (n b t : List Bool)
    (tail : F4ReciprocalBitStream.Records) (row : Phys p) : Option (Vec p) :=
  (prepareAfterInitMoved D n b t tail (normalized D row)).map fun s =>
    loopMoved D s.bits s.rounds s.registers

theorem firstWrite_run_transport {p : ℕ} (D : Layout p)
    (n b t : List Bool) (tail : F4ReciprocalBitStream.Records)
    (v : Vec p) {a : ℝ} (ha : 0 < a) (hh : v (DivisionConsumer.h D) = 1)
    (hx : v (DivisionConsumer.x D) = v (DivisionConsumer.h D) - v (DivisionConsumer.obsB D))
    (hy : v (DivisionConsumer.y D) = 0) :
    runFromFirstWrite D n b t tail (Physical.movePhys (permutation D) (a • pair v)) =
      runMoved D n b t tail (move (permutation D) v) := by
  have hv : DivisionConsumer.initTarget D v = v := by
    funext i
    unfold DivisionConsumer.initTarget
    split
    · rename_i hi
      rw [hi, hx]
    · split
      · rename_i hi
        rw [hi, hy]
      · rfl
  have hMove : move (permutation D) v (DivisionConsumer.h D) = 1 := by
    change move (permutation D) v (ReturnSource.reg (ReturnSlots.pl D) 0) = 1
    rw [← public_transport D 0, move_at]
    exact hh
  unfold runFromFirstWrite runMoved prepareMoved
  rw [Physical.movePhys_pair]
  change (prepareAfterInitMoved D n b t tail
      (normalized D (a • pair (move (permutation D) v)))).map _ = _
  rw [normalized_pair D _ ha hMove, group_transport, DivisionConsumer.init_eval, hv]

end Coconut.F4PaperLayoutTransport

namespace Coconut.F4PaperLayoutTransport.Collision

open FiniteCircuit F4SquareProductGates

private def analog {p : ℕ} (D : ReturnSlots.Layout p) (i : Fin 40) : Fin p :=
  NoPELayout.analog (ReturnSlots.nl D) (i.castLE (ReturnSlots.nl D).analog_ge)

private theorem carrier_ne_analog {p : ℕ} (D : ReturnSlots.Layout p) (j : Fin 40) :
    DivisionConsumer.h D ≠ analog D j := by
  intro he
  have h := congrArg Fin.val he
  change 0 = NoPELayout.analogStart (ReturnSlots.nl D) + j.val at h
  have hr := Initialization.constant_large (ReturnSlots.nl D).base
  change 32 ≤ NoPELayout.digitalStart (ReturnSlots.nl D) at hr
  unfold NoPELayout.analogStart NoPELayout.shadowStart at h
  omega

private def aliasPorts {p : ℕ} (D : ReturnSlots.Layout p) : (Unit ⊕ Fin 40) ↪ Fin p :=
  ⟨Sum.elim (fun _ => DivisionConsumer.h D) (analog D), by
    intro i j h
    cases i with
    | inl u =>
      cases j with
      | inl v => cases u; cases v; rfl
      | inr j => exact False.elim (carrier_ne_analog D j h)
    | inr i =>
      cases j with
      | inl v => exact False.elim (carrier_ne_analog D i h.symm)
      | inr j =>
        congr 1
        have he := congrArg (fun (k : Fin p) => k.val) h
        change NoPELayout.analogStart (ReturnSlots.nl D) + i.val =
          NoPELayout.analogStart (ReturnSlots.nl D) + j.val at he
        exact Fin.ext (by omega)⟩

-- The untransported x_d occupies Ω10, so f_s would write into the same slot.
private def aliasSquare {p : ℕ} (D : ReturnSlots.Layout p) : SquareLayout p :=
  (⟨![.inl (), .inr 1, .inr 3, .inr 8, .inr 9, .inr 10], by decide⟩ :
      Fin 6 ↪ (Unit ⊕ Fin 40)).trans (aliasPorts D)

private noncomputable def entry {p : ℕ} (D : ReturnSlots.Layout p) : Vec p :=
  fun i => if i = DivisionConsumer.h D then 1
    else if i = DivisionConsumer.obsA D then 1/4
    else if i = DivisionConsumer.obsB D then 1/2
    else 0

noncomputable def squarePrefix {p : ℕ} (D : ReturnSlots.Layout p) (v : Vec p) : Vec p :=
  let withInput := Groups.eval (copyGroup (analog D 1) (DivisionConsumer.x D)) v
  Groups.eval (squareRoundGroup (aliasSquare D))
    (Groups.eval (squareInitGroup (aliasSquare D)) withInput)

-- The untransported y_d occupies Ω11, so writing u_+ would destroy the old quotient.
noncomputable def productPrefix {p : ℕ} (D : ReturnSlots.Layout p) (v : Vec p) : Vec p :=
  let row := (1/2 : ℚ) • (basis (DivisionConsumer.h D) + basis (DivisionConsumer.x D))
  let withV := Groups.eval (writeGroup (analog D 19) row) v
  Groups.eval (productPrepareGroup (DivisionConsumer.y D) (analog D 19)
    (DivisionConsumer.y D) (analog D 12)) withV

private theorem square_alias {p : ℕ} (D : ReturnSlots.Layout p) (v : Vec p)
    (hh : v (DivisionConsumer.h D) = 1) (hx : v (DivisionConsumer.x D) = 1/2) :
    squarePrefix D v (DivisionConsumer.x D) = 1/4 := by
  let w := Groups.eval (copyGroup (analog D 1) (DivisionConsumer.x D)) v
  have hcopy : w (analog D 1) = 1/2 := (copy_writes ..).trans hx
  have hcarrier : w (DivisionConsumer.h D) = 1 :=
    (copy_keeps _ _ _ _ (carrier_ne_analog D 1)).trans hh
  obtain ⟨ha, ht, hf⟩ := squareInit_writes (aliasSquare D) w
  have h := (squareRound_writes (aliasSquare D) (Groups.eval (squareInitGroup (aliasSquare D)) w)).2.2
  change squarePrefix D v (DivisionConsumer.x D) = 1/4
  rw [show squarePrefix D v (DivisionConsumer.x D) = _ from h, ha, ht, hf]
  change w (analog D 1) - squareGateQ (w (DivisionConsumer.h D)) (w (analog D 1)) = 1/4
  rw [hcopy, hcarrier]
  norm_num [squareGateQ, relu]

private theorem product_alias {p : ℕ} (D : ReturnSlots.Layout p) (v : Vec p)
    (hh : v (DivisionConsumer.h D) = 1) (hx : v (DivisionConsumer.x D) = 1/2)
    (hy : v (DivisionConsumer.y D) = 1/4) :
    productPrefix D v (DivisionConsumer.y D) = 1/2 := by
  let row := (1/2 : ℚ) • (basis (DivisionConsumer.h D) + basis (DivisionConsumer.x D))
  let w := Groups.eval (writeGroup (analog D 19) row) v
  have hne : DivisionConsumer.y D ≠ analog D 19 := by
    intro h
    have he := congrArg Fin.val h
    change NoPELayout.analogStart (ReturnSlots.nl D) + 11 =
      NoPELayout.analogStart (ReturnSlots.nl D) + 19 at he
    omega
  have hvy : w (DivisionConsumer.y D) = 1/4 := by
    simp [w, writeGroup_eval, hne, hy]
  have hv : w (analog D 19) = 3/4 := by
    norm_num [w, writeGroup_eval, row, hh, hx]
  change Groups.eval (productPrepareGroup (DivisionConsumer.y D) (analog D 19)
    (DivisionConsumer.y D) (analog D 12)) w (DivisionConsumer.y D) = 1/2
  rw [productPrepare_plus, hvy, hv]
  norm_num

/-- A legal F.4 numerical entry reaches both counterexamples. These are two
alternative untransported prefixes of the same reachable state, so the
product witness measures the y/u_+ collision with its x input still intact. -/
theorem reachable {p : ℕ} (D : ReturnSlots.Layout p) (L : RoundLayout p)
    (hc : L 0 = DivisionConsumer.h D) (hx : L 3 = DivisionConsumer.x D)
    (hy : L 4 = DivisionConsumer.y D) (tail : F4ReciprocalBitStream.Records) :
    ∃ v s, v (DivisionConsumer.h D) = 1 ∧ v (DivisionConsumer.obsA D) = 1/4 ∧
      v (DivisionConsumer.obsB D) = 1/2 ∧
      F4RealRatioLoop.prepare D L [true] [true] [] tail v = some s ∧
      0 < s.rounds ∧ 1 ≤ squarePrecision s.bits ∧
      s.registers (DivisionConsumer.x D) = 1/2 ∧
      squarePrefix D s.registers (DivisionConsumer.x D) = 1/4 ∧
      s.registers (DivisionConsumer.y D) = 1/4 ∧
      productPrefix D s.registers (DivisionConsumer.y D) = 1/2 := by
  have hh : entry D (DivisionConsumer.h D) = 1 := by simp [entry]
  have hAh : DivisionConsumer.obsA D ≠ DivisionConsumer.h D :=
    fun e => (by decide : (19 : ℕ) ≠ 0) (congrArg Fin.val e)
  have hBh : DivisionConsumer.obsB D ≠ DivisionConsumer.h D :=
    fun e => (by decide : (20 : ℕ) ≠ 0) (congrArg Fin.val e)
  have hBa : DivisionConsumer.obsB D ≠ DivisionConsumer.obsA D :=
    fun e => (by decide : (20 : ℕ) ≠ 19) (congrArg Fin.val e)
  have hA : entry D (DivisionConsumer.obsA D) = 1/4 := by simp [entry, hAh]
  have hB : entry D (DivisionConsumer.obsB D) = 1/2 := by simp [entry, hBh, hBa]
  have hab : entry D (DivisionConsumer.obsA D) ∈ Set.Icc 0 1 := by
    norm_num [hA, Set.mem_Icc]
  obtain ⟨s, hprepare, hrounds, hbits, hc', _, _, hx', hy', _⟩ :=
    F4RealRatioLoop.initialize_spec D L [true] [true] [] tail (entry D) (by decide) hh hab
  rw [hc] at hc'
  rw [hx, hB] at hx'
  rw [hy, hA] at hy'
  have hxx : s.registers (DivisionConsumer.x D) = 1/2 := by linarith
  have hyy : s.registers (DivisionConsumer.y D) = 1/4 := by
    simpa [F4ReciprocalBitStream.valueLE, F4RealRatioLoop.truncatedStart] using hy'
  have hLoop : 0 < s.rounds := by
    rw [hrounds]
    change 0 < F4ClippedRatio.rounds 1 0
    unfold F4ClippedRatio.rounds
    omega
  have hRefine : 1 ≤ squarePrecision s.bits := by
    rw [hbits]
    change 1 ≤ squarePrecision (F4ClippedRatio.workBits 1 1 0)
    unfold squarePrecision F4ClippedRatio.workBits
    omega
  exact ⟨entry D, s, hh, hA, hB, hprepare, hLoop, hRefine,
    hxx, square_alias D _ hc' hxx, hyy, product_alias D _ hc' hxx hyy⟩

end Coconut.F4PaperLayoutTransport.Collision

/-! D.4/F.5 at the normalized paper registers. The caller supplies the
decoded signed coefficient, with its bits least-significant first. The
fixed analog rows read the ratio directly at y_d. -/
namespace Coconut.F4PaperLayoutTransport.Consumer

open FiniteCircuit

/-- In order: h, y_d, H_d, G_d, b_d, s_d, R_acc. -/
abbrev Layout (p : ℕ) := Fin 7 ↪ Fin p

private def linear {p : ℕ} (rows : Fin p → Fin p → ℚ) : Groups.Group p 2 :=
  ⟨rows, 0, 0⟩

private theorem linear_eval {p : ℕ} (rows : Fin p → Fin p → ℚ) (v : Vec p) (i : Fin p) :
    Groups.eval (linear rows) v i = dot (rows i) v := by
  change dot (rows i) v + dot (0 : Fin 2 → ℚ) _ = _
  simp

/-- The two D.4 ReLUs write G_d from the old source and bit. -/
def selectGroup {p : ℕ} (L : Layout p) (src bit : Fin p) : Groups.Group p 2 where
  A i := if i = L 3 then 0 else basis i
  C j := (if j = 0 then basis src else -basis src) + basis bit - basis (L 0)
  D i := if i = L 3 then basis 0 - basis 1 else 0

theorem select_eval {p : ℕ} (L : Layout p) (src bit : Fin p) (v : Vec p) (i : Fin p) :
    Groups.eval (selectGroup L src bit) v i =
      if i = L 3 then relu (v src + v bit - v (L 0)) - relu (-v src + v bit - v (L 0))
      else v i := by
  change dot ((selectGroup L src bit).A i) v +
    dot ((selectGroup L src bit).D i) (fun j => relu (dot ((selectGroup L src bit).C j) v)) = _
  by_cases hi : i = L 3 <;> simp (config := { decide := true }) [selectGroup, hi]

private theorem select_bit (x : ℝ) (hx : -1 ≤ x ∧ x ≤ 1) (b : Bool) :
    relu (x + (if b then 1 else 0) - 1) - relu (-x + (if b then 1 else 0) - 1) =
      (if b then 1 else 0) * x := by
  cases b
  · simp only [Bool.false_eq_true, if_false, add_zero, zero_mul]
    rw [relu_of_nonpos (by linarith only [hx.2]), relu_of_nonpos (by linarith only [hx.1])]
    ring
  · simp only [if_true, add_sub_cancel_right, one_mul]
    by_cases h : 0 ≤ x
    · rw [relu_of_nonneg h, relu_of_nonpos (neg_nonpos.mpr h), sub_zero]
    · rw [relu_of_nonpos (le_of_not_ge h), relu_of_nonneg (by linarith)]
      ring

private def consumeGate {p : ℕ} (L : Layout p) (lhs rhs : ℚ) : Groups.Group p 2 :=
  linear fun i => if i = L 2 then lhs • basis (L 2) + rhs • basis (L 3)
    else if i = L 3 then 0 else basis i

private theorem consumeGate_eval {p : ℕ} (L : Layout p) (lhs rhs : ℚ) (v : Vec p) (i : Fin p) :
    Groups.eval (consumeGate L lhs rhs) v i =
      if i = L 2 then (lhs : ℝ) * v (L 2) + (rhs : ℝ) * v (L 3)
      else if i = L 3 then 0 else v i := by
  rw [consumeGate, linear_eval]
  split_ifs <;> simp

private def bitLoad {p : ℕ} (L : Layout p) (slot : Fin p) (b : Bool) : Groups.Group p 2 :=
  linear fun i => if i = slot then (if b then basis (L 0) else 0) else basis i

private theorem bitLoad_eval {p : ℕ} (L : Layout p) (slot : Fin p) (b : Bool) (v : Vec p) (i : Fin p) :
    Groups.eval (bitLoad L slot b) v i =
      if i = slot then (if b then v (L 0) else 0) else v i := by
  rw [bitLoad, linear_eval]
  split_ifs <;> simp

private def gateGroups {p : ℕ} (L : Layout p) (src bit : Fin p) (b : Bool) (lhs rhs : ℚ) :
    List (Groups.Group p 2) :=
  [bitLoad L bit b, selectGroup L src bit, consumeGate L lhs rhs]

private theorem gateGroups_eval {p : ℕ} (L : Layout p) (src bit : Fin p) (b : Bool) (lhs rhs : ℚ)
    (v : Vec p) (hs : src ≠ bit) (h0 : L 0 ≠ bit) (h2 : L 2 ≠ bit)
    (hsrc : -1 ≤ v src ∧ v src ≤ 1) (hh : v (L 0) = 1) (i : Fin p) :
    Groups.run (gateGroups L src bit b lhs rhs) v i =
      if i = L 2 then (lhs : ℝ) * v (L 2) + (rhs : ℝ) * ((if b then 1 else 0) * v src)
      else if i = L 3 then 0 else if i = bit then (if b then 1 else 0) else v i := by
  simp only [gateGroups, Groups.run, consumeGate_eval, select_eval, bitLoad_eval, hs, h0,
    L.injective.eq_iff, if_false, if_true, hh]
  by_cases hi2 : i = L 2
  · subst i
    simpa (config := { decide := true }) [L.injective.eq_iff, h2] using
      congrArg (fun q : ℝ => (lhs : ℝ) * v (L 2) + (rhs : ℝ) * q) (select_bit _ hsrc b)
  · by_cases hi3 : i = L 3 <;> simp [hi2, hi3]

/-- One analog Horner digit. Bit loads are dispatched from the decoded digit. -/
def digitGroups {p : ℕ} (L : Layout p) (b : Bool) : List (Groups.Group p 2) :=
  gateGroups L (L 1) (L 4) b (1/2) (1/2)

theorem digit_eval {p : ℕ} (L : Layout p) (b : Bool) (v : Vec p)
    (hh : v (L 0) = 1) (hx : 0 ≤ v (L 1) ∧ v (L 1) ≤ 1) (i : Fin p) :
    Groups.run (digitGroups L b) v i =
      if i = L 2 then (v (L 2) + (if b then 1 else 0)*v (L 1))/2
      else if i = L 3 then 0 else if i = L 4 then (if b then 1 else 0) else v i := by
  rw [digitGroups, gateGroups_eval L (L 1) (L 4) _ _ _ v
    (by simp (config := { decide := true }) [L.injective.eq_iff])
    (by simp (config := { decide := true }) [L.injective.eq_iff])
    (by simp (config := { decide := true }) [L.injective.eq_iff])
    ⟨by linarith only [hx.1], hx.2⟩ hh]
  split_ifs <;> push_cast <;> ring

def digitsGroups {p : ℕ} (L : Layout p) : List Bool → List (Groups.Group p 2)
  | [] => []
  | b :: rest => digitGroups L b ++ digitsGroups L rest

theorem digits_spec {p : ℕ} (L : Layout p) (bits : List Bool) (v : Vec p)
    (hh : v (L 0) = 1) (hx : 0 ≤ v (L 1) ∧ v (L 1) ≤ 1)
    (ha : 0 ≤ v (L 2) ∧ v (L 2) ≤ 1) (hg : v (L 3) = 0) :
    let w := Groups.run (digitsGroups L bits) v
    w (L 2) = (v (L 2) + v (L 1) * (F4ReciprocalBitStream.valueLE bits : ℝ)) /
        (2 : ℝ)^bits.length ∧
      (0 ≤ w (L 2) ∧ w (L 2) ≤ 1) ∧ w (L 3) = 0 ∧
      ∀ i, i ≠ L 2 → i ≠ L 3 → i ≠ L 4 → w i = v i := by
  induction bits generalizing v with
  | nil => simp [digitsGroups, Groups.run, F4ReciprocalBitStream.valueLE, ha, hg]
  | cons b bits ih =>
    let first := Groups.run (digitGroups L b) v
    have he := digit_eval L b v hh hx
    have hA : first (L 2) = (v (L 2) + (if b then 1 else 0)*v (L 1))/2 := by
      simp [first, he]
    have hG : first (L 3) = 0 := by
      simp (config := { decide := true }) [first, he, L.injective.eq_iff]
    have hk (i : Fin p) (h2 : i ≠ L 2) (h3 : i ≠ L 3) (h4 : i ≠ L 4) :
        first i = v i := by simp [first, he, h2, h3, h4]
    have hh₁ : first (L 0) = 1 := by
      rw [hk _] <;> simp (config := { decide := true }) [hh, L.injective.eq_iff]
    have hx₁ : first (L 1) = v (L 1) := by
      apply hk <;> simp (config := { decide := true }) [L.injective.eq_iff]
    have ha₁ : 0 ≤ first (L 2) ∧ first (L 2) ≤ 1 := by
      rw [hA]
      cases b <;> simp <;> constructor <;> linarith only [ha.1,ha.2,hx.1,hx.2]
    obtain ⟨hv, hr, hz, hf⟩ := ih first hh₁ (by simpa only [hx₁] using hx) ha₁ hG
    simp only [digitsGroups, Groups.run_append]
    refine ⟨?_, hr, hz, fun i h2 h3 h4 => (hf i h2 h3 h4).trans (hk i h2 h3 h4)⟩
    rw [hv, hA, hx₁, List.length_cons, pow_succ]
    cases b <;> push_cast [F4ReciprocalBitStream.valueLE] <;> ring

def signGroups {p : ℕ} (L : Layout p) (negative : Bool) : List (Groups.Group p 2) :=
  gateGroups L (L 2) (L 5) negative 1 (-2)

theorem sign_eval {p : ℕ} (L : Layout p) (negative : Bool) (v : Vec p)
    (hh : v (L 0) = 1) (hx : 0 ≤ v (L 2) ∧ v (L 2) ≤ 1) (i : Fin p) :
    Groups.run (signGroups L negative) v i =
      if i = L 2 then (if negative then -1 else 1)*v (L 2)
      else if i = L 3 then 0 else if i = L 5 then (if negative then 1 else 0) else v i := by
  have h2 : L 2 ≠ L 5 := by simp (config := { decide := true }) [L.injective.eq_iff]
  have h0 : L 0 ≠ L 5 := by simp (config := { decide := true }) [L.injective.eq_iff]
  rw [signGroups, gateGroups_eval L (L 2) (L 5) _ _ _ v h2 h0 h2
    ⟨by linarith only [hx.1], hx.2⟩ hh]
  cases negative <;> split_ifs <;> norm_num <;> ring

/-- The paper's separate copy branch for magnitude one and the fractional
branch, including the empty or an all-zero word. -/
inductive Magnitude where
  | one
  | fractional (bits : List Bool)

noncomputable def magnitudeValue : Magnitude → ℝ
  | .one => 1
  | .fractional bits => (F4ReciprocalBitStream.valueLE bits : ℝ) / (2 : ℝ)^bits.length

noncomputable def coefficient (negative : Bool) (m : Magnitude) : ℝ :=
  (if negative then -1 else 1) * magnitudeValue m

private def reset {p : ℕ} (L : Layout p) (clearH : Bool) : Groups.Group p 2 :=
  linear fun i => if (clearH = true ∧ i = L 2) ∨ i = L 3 ∨ i = L 4 ∨ i = L 5 then 0
    else basis i

private theorem reset_eval {p : ℕ} (L : Layout p) (clearH : Bool) (v : Vec p) (i : Fin p) :
    Groups.eval (reset L clearH) v i =
      if (clearH = true ∧ i = L 2) ∨ i = L 3 ∨ i = L 4 ∨ i = L 5 then 0 else v i := by
  rw [reset, linear_eval]
  split_ifs <;> simp

private def copyY {p : ℕ} (L : Layout p) : Groups.Group p 2 :=
  linear fun i => if i = L 2 then basis (L 1) else basis i

private theorem copyY_eval {p : ℕ} (L : Layout p) (v : Vec p) (i : Fin p) :
    Groups.eval (copyY L) v i = if i = L 2 then v (L 1) else v i := by
  rw [copyY, linear_eval]
  split_ifs <;> simp

private def unsignedGroups {p : ℕ} (L : Layout p) (m : Magnitude) : List (Groups.Group p 2) :=
  reset L true :: match m with
  | .one => [copyY L]
  | .fractional bits => digitsGroups L bits

private theorem unsigned_spec {p : ℕ} (L : Layout p) (m : Magnitude) (v : Vec p)
    (hh : v (L 0) = 1) (hx : 0 ≤ v (L 1) ∧ v (L 1) ≤ 1) :
    let w := Groups.run (unsignedGroups L m) v
    w (L 2) = magnitudeValue m * v (L 1) ∧ (0 ≤ w (L 2) ∧ w (L 2) ≤ 1) ∧
      ∀ i, i ≠ L 2 → i ≠ L 3 → i ≠ L 4 → i ≠ L 5 → w i = v i := by
  let start := Groups.eval (reset L true) v
  have keep (i : Fin p) (j2 : i ≠ L 2) (j3 : i ≠ L 3) (j4 : i ≠ L 4) (j5 : i ≠ L 5) :
      start i = v i := by simp [start, reset_eval, j2, j3, j4, j5]
  have hs0 : start (L 0) = 1 := by
    simp (config := { decide := true }) [start, reset_eval, L.injective.eq_iff, hh]
  have hs1 : start (L 1) = v (L 1) := by
    simp (config := { decide := true }) [start, reset_eval, L.injective.eq_iff]
  have hs2 : start (L 2) = 0 := by simp [start, reset_eval]
  have hs3 : start (L 3) = 0 := by simp [start, reset_eval]
  cases m with
  | one =>
    dsimp only [unsignedGroups, Groups.run]
    change Groups.eval (copyY L) start (L 2) = _ ∧
      (0 ≤ Groups.eval (copyY L) start (L 2) ∧ Groups.eval (copyY L) start (L 2) ≤ 1) ∧
      ∀ i, i ≠ L 2 → i ≠ L 3 → i ≠ L 4 → i ≠ L 5 → Groups.eval (copyY L) start i = v i
    exact ⟨by simp [copyY_eval, hs1, magnitudeValue],
      by simpa only [copyY_eval, if_true, hs1] using hx,
      fun i h2 h3 h4 h5 => by simpa [copyY_eval, h2] using keep i h2 h3 h4 h5⟩
  | fractional bits =>
    obtain ⟨hd, hr, _, hk⟩ :=
      digits_spec L bits start hs0 (by simpa only [hs1] using hx) (by simp [hs2]) hs3
    change Groups.run (digitsGroups L bits) start (L 2) = _ ∧ _ ∧ _
    refine ⟨?_, hr, fun i h2 h3 h4 h5 => (hk i h2 h3 h4).trans (keep i h2 h3 h4 h5)⟩
    rw [hd, hs2, hs1, magnitudeValue, zero_add]
    ring

/-- Direct arithmetic consumption of y_d. G_d and the bit/sign slots are
cleared on return. -/
def multiplyGroups {p : ℕ} (L : Layout p) (negative : Bool) (m : Magnitude) :
    List (Groups.Group p 2) :=
  unsignedGroups L m ++ signGroups L negative ++ [reset L false]

theorem multiply_spec {p : ℕ} (L : Layout p) (negative : Bool) (m : Magnitude)
    (v : Vec p) (hh : v (L 0) = 1) (hx : 0 ≤ v (L 1) ∧ v (L 1) ≤ 1) :
    let w := Groups.run (multiplyGroups L negative m) v
    w (L 2) = coefficient negative m * v (L 1) ∧
      w (L 3) = 0 ∧ w (L 4) = 0 ∧ w (L 5) = 0 ∧
      ∀ i, i ≠ L 2 → i ≠ L 3 → i ≠ L 4 → i ≠ L 5 → w i = v i := by
  let u := Groups.run (unsignedGroups L m) v
  obtain ⟨hv, hu, hk⟩ := unsigned_spec L m v hh hx
  change u (L 2) = magnitudeValue m * v (L 1) at hv
  change ∀ i, i ≠ L 2 → i ≠ L 3 → i ≠ L 4 → i ≠ L 5 → u i = v i at hk
  have h0 : u (L 0) = 1 := by
    rw [hk _] <;> simp (config := { decide := true }) [hh, L.injective.eq_iff]
  let w := Groups.eval (reset L false) (Groups.run (signGroups L negative) u)
  have hi := sign_eval L negative u h0 hu
  simp only [multiplyGroups, Groups.run_append]
  change w (L 2) = _ ∧ w (L 3) = 0 ∧ w (L 4) = 0 ∧ w (L 5) = 0 ∧
    ∀ i, i ≠ L 2 → i ≠ L 3 → i ≠ L 4 → i ≠ L 5 → w i = v i
  refine ⟨?_, by simp [w, reset_eval], by simp [w, reset_eval], by simp [w, reset_eval], ?_⟩
  · simp (config := { decide := true }) [w, reset_eval, hi, L.injective.eq_iff, coefficient, hv]
  · intro i h2 h3 h4 h5
    simp [w, reset_eval, h2, h3, h4, h5, hi, hk i h2 h3 h4 h5]

/-- F.5 adds the signed product to R_acc and clears H_d simultaneously. -/
def accCommit {p : ℕ} (L : Layout p) : Groups.Group p 2 :=
  linear fun i => if i = L 6 then basis (L 6) + basis (L 2) else if i = L 2 then 0 else basis i

theorem accCommit_eval {p : ℕ} (L : Layout p) (v : Vec p) (i : Fin p) :
    Groups.eval (accCommit L) v i =
      if i = L 6 then v (L 6) + v (L 2) else if i = L 2 then 0 else v i := by
  rw [accCommit, linear_eval]
  split_ifs <;> simp

def consumeGroups {p : ℕ} (L : Layout p) (negative : Bool) (m : Magnitude) :
    List (Groups.Group p 2) :=
  multiplyGroups L negative m ++ [accCommit L]

noncomputable def consume {p : ℕ} (L : Layout p) (negative : Bool)
    (m : Magnitude) (v : Vec p) : Vec p :=
  Groups.run (consumeGroups L negative m) v

theorem consume_spec {p : ℕ} (L : Layout p) (negative : Bool) (m : Magnitude)
    (v : Vec p) (hh : v (L 0) = 1) (hx : 0 ≤ v (L 1) ∧ v (L 1) ≤ 1) :
    let w := consume L negative m v
    w (L 6) = v (L 6) + coefficient negative m * v (L 1) ∧
      w (L 2) = 0 ∧ w (L 3) = 0 ∧ w (L 4) = 0 ∧ w (L 5) = 0 ∧
      ∀ i, i ≠ L 2 → i ≠ L 3 → i ≠ L 4 → i ≠ L 5 → i ≠ L 6 → w i = v i := by
  let u := Groups.run (multiplyGroups L negative m) v
  obtain ⟨hp, h3, h4, h5, hk⟩ := multiply_spec L negative m v hh hx
  have ha : u (L 6) = v (L 6) := by
    apply hk <;> simp (config := { decide := true }) [L.injective.eq_iff]
  change u (L 2) = coefficient negative m * v (L 1) at hp
  change ∀ i, i ≠ L 2 → i ≠ L 3 → i ≠ L 4 → i ≠ L 5 → u i = v i at hk
  let w := Groups.eval (accCommit L) u
  simp only [consume, consumeGroups, Groups.run_append]
  change w (L 6) = _ ∧ w (L 2) = 0 ∧ w (L 3) = 0 ∧ w (L 4) = 0 ∧ w (L 5) = 0 ∧
    ∀ i, i ≠ L 2 → i ≠ L 3 → i ≠ L 4 → i ≠ L 5 → i ≠ L 6 → w i = v i
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [w, accCommit_eval, if_true, ha, hp]
  · simp (config := { decide := true }) [w, accCommit_eval, L.injective.eq_iff]
  · have h : u (L 3) = 0 := h3
    simp (config := { decide := true }) [w, accCommit_eval, L.injective.eq_iff, h]
  · have h : u (L 4) = 0 := h4
    simp (config := { decide := true }) [w, accCommit_eval, L.injective.eq_iff, h]
  · have h : u (L 5) = 0 := h5
    simp (config := { decide := true }) [w, accCommit_eval, L.injective.eq_iff, h]
  · intro i h2 h3 h4 h5 h6
    simp [w, accCommit_eval, h2, h6, hk i h2 h3 h4 h5]

/-- A signed coefficient record denotes a value in the allowed D.4 range. -/
theorem coefficient_bound (negative : Bool) (m : Magnitude) :
    |coefficient negative m| ≤ 1 := by
  have h (m : Magnitude) : magnitudeValue m ∈ Set.Icc (0 : ℝ) 1 := by
    cases m with
    | one => simp [magnitudeValue]
    | fractional bits =>
      constructor
      · simp only [magnitudeValue]
        positivity
      · simp only [magnitudeValue]
        apply (div_le_one (by positivity)).2
        exact le_of_lt (by exact_mod_cast F4ReciprocalBitStream.valueLE_lt_pow bits)
  cases negative <;> simpa [coefficient, abs_of_nonneg (h m).1] using (h m).2

/-- Physical zero-attention POST-LN execution of the exact F.5 consumer.
The local invocation uses supplied heads and per-layer histories, with the
analog result in the same paired representation and positive carrier. -/
theorem consume_physical {p d t : ℕ} (L : Layout p) (negative : Bool) (m : Magnitude)
    (eps K : ℚ) (heps : 0 < eps) (hK : 0 < K) (heads : ℕ → Head p d)
    (past : ℕ → Cache t d) (offset : ℕ) (v : Vec p) {c : ℝ} (hc : 0 < c) :
    let gs := consumeGroups L negative m
    let result := Groups.runStandard eps K heads past gs offset (c • pair v)
    ∃ c' : ℝ, 0 < c' ∧ result.1 = c' • pair (consume L negative m v) ∧
      result.2.length = gs.length := by
  let gs := consumeGroups L negative m
  have hp : 0 < p := Nat.zero_lt_of_lt (L 0).isLt
  exact ⟨Groups.runScale eps K gs c v, Groups.runScale_pos eps K heps hK gs hc v,
    Groups.runStandard_pair hp eps K heps hK heads past gs offset hc v,
    Groups.runStandard_cache_count eps K heads past gs offset _⟩

example : coefficient true (.fractional [true, true, false]) = -(3/8 : ℝ) := by
  norm_num [coefficient, magnitudeValue, F4ReciprocalBitStream.valueLE]

end Coconut.F4PaperLayoutTransport.Consumer



namespace Coconut.F4PaperLayoutTransport.Physical

open ReturnSlots

/-- The actual first-write model, with its fixed paper capture threshold. -/
def ratioNetwork {p : ℕ} (D : Layout p) (eps c : ℚ) (next : Fin 15)
    (heps : 0 < eps) : CausalNetwork.Network p 2 p 2 :=
  F4ReturnInitPC.compiledNetwork D eps
    (DispatchMergeBudget.gain D (23/100) eps F4ReturnInitPC.ratioPC) c (23/100) next heps

/-- Fresh prefill and feedback of the transported first-write network.
The seed and every BOS, word, and EOS token receive the same permutation. -/
noncomputable def ratioStateMoved {p n : ℕ} (e : Equiv.Perm (Fin p)) (D : Layout p)
    (eps c : ℚ) (next : Fin 15) (heps : 0 < eps) (seed : Phys p) (bits : Fin n → Bool)
    (k : ℕ) :=
  let bs := moveNetwork e (ratioNetwork D eps c next heps)
  Prefill.continueRun bs (Prefill.prefill bs (movePhys e seed)
    (fun j => movePhys e (BosProtocol.embed (nl D).base.reader.base (BootSampleInput.prompt bits j)))) k

theorem ratioStateMoved_spec {p n : ℕ} (e : Equiv.Perm (Fin p)) (D : Layout p)
    (eps c : ℚ) (next : Fin 15) (heps : 0 < eps) (seed : Phys p) (bits : Fin n → Bool)
    (k : ℕ) :
    ratioStateMoved e D eps c next heps seed bits k =
      moveState e (ratioNetwork D eps c next heps)
        (F4ReturnInitPC.rawState D eps c next heps seed bits k) := by
  let bs := ratioNetwork D eps c next heps
  let tokens := fun j : Fin (n+2) =>
    BosProtocol.embed (nl D).base.reader.base (BootSampleInput.prompt bits j)
  change Prefill.continueRun (moveNetwork e bs)
    (Prefill.prefill (moveNetwork e bs) (movePhys e seed) (fun j => movePhys e (tokens j))) k =
    moveState e bs (Prefill.continueRun bs (Prefill.prefill bs seed tokens) k)
  rw [prefill_move e bs seed tokens, continue_move]

theorem ratioStateMoved_step {p n : ℕ} (e : Equiv.Perm (Fin p)) (D : Layout p)
    (eps c : ℚ) (next : Fin 15) (heps : 0 < eps) (seed : Phys p) (bits : Fin n → Bool)
    (k : ℕ) :
    FeedbackPrefix.advance (moveNetwork e (ratioNetwork D eps c next heps))
      (ratioStateMoved e D eps c next heps seed bits k) =
        ratioStateMoved e D eps c next heps seed bits (k+1) := rfl

theorem ratioCacheMoved_spec {p n : ℕ} (e : Equiv.Perm (Fin p)) (D : Layout p)
    (eps c : ℚ) (next : Fin 15) (heps : 0 < eps) (seed : Phys p) (bits : Fin n → Bool)
    (k : ℕ) (layer : Fin (ratioNetwork D eps c next heps).length) :
    CausalNetwork.cacheAt (moveNetwork e (ratioNetwork D eps c next heps))
      (ratioStateMoved e D eps c next heps seed bits k).caches
      (layer.cast (moveNetwork_length e (ratioNetwork D eps c next heps)).symm) =
    CausalNetwork.cacheAt (ratioNetwork D eps c next heps)
      (F4ReturnInitPC.rawState D eps c next heps seed bits k).caches layer := by
  rw [ratioStateMoved_spec]
  exact cacheAt_move _ _ _ _

/-- The actual two reader blocks at the capture position, using only
the caches from the transported run at this position. -/
noncomputable def ratioReadMoved {p n : ℕ} (e : Equiv.Perm (Fin p)) (D : Layout p)
    (eps c : ℚ) (next : Fin 15) (heps : 0 < eps) (seed : Phys p) (bits : Fin n → Bool) : Phys p :=
  let K := DispatchMergeBudget.gain D (23/100) eps F4ReturnInitPC.ratioPC
  let s := ratioStateMoved e D eps c next heps seed bits (DispatchMergeReadEntry.steps p)
  let reader := BosRead.parameters (r := 2) (nl D).base.reader.base eps K heps
  let readout := ReaderPadding.initial (r := 2) (nl D).base eps K c heps
  (AttentionBlock.step (moveBlock e readout) s.caches.2.1
    (AttentionBlock.step (moveBlock e reader) s.caches.1 s.hidden).1).1

private theorem moveTwoReaders {p H d r t : ℕ} (e : Equiv.Perm (Fin p))
    (reader readout : AttentionBlock.Parameters p H d r) (tail : CausalNetwork.Network p H d r)
    (s : FeedbackPrefix.State (reader :: readout :: tail) t) :
    let u := moveState e (reader :: readout :: tail) s
    (AttentionBlock.step (moveBlock e readout) u.caches.2.1
      (AttentionBlock.step (moveBlock e reader) u.caches.1 u.hidden).1).1 =
    movePhys e ((AttentionBlock.step readout s.caches.2.1
      (AttentionBlock.step reader s.caches.1 s.hidden).1).1) := by
  dsimp only [moveState, moveCaches]
  rw [step_move, step_move]

set_option maxHeartbeats 600000 in
theorem ratioReadMoved_spec {p n : ℕ} (e : Equiv.Perm (Fin p)) (D : Layout p)
    (eps c : ℚ) (next : Fin 15) (heps : 0 < eps) (seed : Phys p) (bits : Fin n → Bool) :
    ratioReadMoved e D eps c next heps seed bits =
      movePhys e (F4ReturnInitPC.rawRead D eps c next heps seed bits) := by
  unfold ratioReadMoved
  dsimp only
  rw [ratioStateMoved_spec]
  let K := DispatchMergeBudget.gain D (23/100) eps F4ReturnInitPC.ratioPC
  let reader := BosRead.parameters (r := 2) (nl D).base.reader.base eps K heps
  let readout := ReaderPadding.initial (r := 2) (nl D).base eps K c heps
  let tail := BootNetwork.tail (sl D).base eps K heps
    (F4ReturnInitPC.groups D (23/100) (F4ReturnInitPC.guardBudget D (23/100)) next)
  let s := F4ReturnInitPC.rawState D eps c next heps seed bits (DispatchMergeReadEntry.steps p)
  exact moveTwoReaders e reader readout tail s

end Coconut.F4PaperLayoutTransport.Physical

namespace Coconut.F4PaperLayoutTransport

open FiniteCircuit F4SquareProductGates

private theorem consume_keeps {p : ℕ} (D : ReturnSlots.Layout p) (k : ℕ)
    (v : Vec p) (bits : List Bool) (i : Fin p)
    (hd : i ≠ DivisionConsumer.digit D) (hy : i ≠ DivisionConsumer.y D) :
    (F4RealRatioLoop.consume D k v bits).1 i = v i := by
  induction k generalizing v bits with
  | zero => rfl
  | succ k ih =>
    cases bits with
    | nil => simp [F4RealRatioLoop.consume, F4ReciprocalBitStream.popToPort_exit]
    | cons b bits =>
      obtain ⟨w, hpop, _, hkeep⟩ :=
        F4ReciprocalBitStream.popToPort_spec (DivisionConsumer.digit D) v b bits
      rw [F4RealRatioLoop.consume, hpop]
      rw [ih, DivisionConsumer.horner_eval, DivisionConsumer.horner_keeps _ _ _ hy, hkeep i hd]

private theorem entry_keeps {p : ℕ} (D : ReturnSlots.Layout p) (L : RoundLayout p)
    (direct : Bool) (v : Vec p) (i : Fin p) (hi : ∀ j : Fin 17, i ≠ L j) :
    Groups.eval (F4RealRatioLoop.entryGroup D L direct) v i = v i := by
  have hnone : ¬ ∃ j : Fin 17, L j = i := fun ⟨j, h⟩ => hi j h.symm
  change dot (F4RealRatioLoop.entryMatrix D L direct i) v +
    dot (0 : Fin 1 → ℚ) _ = _
  simp [F4RealRatioLoop.entryMatrix, hi, hnone]

private theorem prepare_keeps {p : ℕ} (D : ReturnSlots.Layout p) (L : RoundLayout p)
    (n b t : List Bool) (tail : F4ReciprocalBitStream.Records) (v : Vec p)
    (s : F4RealRatioLoop.Start p) (i : Fin p) (hx : i ≠ DivisionConsumer.x D)
    (hy : i ≠ DivisionConsumer.y D) (hd : i ≠ DivisionConsumer.digit D)
    (hi : ∀ j : Fin 17, i ≠ L j)
    (hprep : F4RealRatioLoop.prepare D L n b t tail v = some s) :
    s.registers i = v i := by
  let w := Groups.eval (DivisionConsumer.initGroup D) v
  have hinit : w i = v i := by
    simp [w, DivisionConsumer.init_eval, DivisionConsumer.initTarget, hx, hy]
  cases hs : F4ReciprocalBitStream.run (F4ReciprocalBitStream.framedRecords n b t tail) with
  | none => simp [F4RealRatioLoop.prepare, hs] at hprep
  | some mode =>
    cases mode with
    | directA =>
      simp [F4RealRatioLoop.prepare, hs] at hprep
      rw [← hprep]
      exact (entry_keeps D L true w i hi).trans hinit
    | reciprocal digits =>
      let fed := F4RealRatioLoop.consume D digits.budget w digits.bits
      by_cases hEmpty : fed.2.isEmpty = true
      · have hNil :
            (F4RealRatioLoop.consume D digits.budget
              (Groups.eval (DivisionConsumer.initGroup D) v) digits.bits).2 = [] := by
          simpa [fed, w] using hEmpty
        simp [F4RealRatioLoop.prepare, hs, hNil] at hprep
        rw [← hprep]
        exact (entry_keeps D L false fed.1 i hi).trans
          ((consume_keeps D digits.budget w digits.bits i hd hy).trans hinit)
      · have hNonempty :
            (F4RealRatioLoop.consume D digits.budget
              (Groups.eval (DivisionConsumer.initGroup D) v) digits.bits).2 ≠ [] := by
          simpa [fed, w] using hEmpty
        simp [F4RealRatioLoop.prepare, hs, hNonempty] at hprep

/-- The actual F.4 program preserves a caller slot outside both of its
initialization/bit-consumption ports and the installed round layout. -/
theorem native_run_keeps_outside {p : ℕ} (D : ReturnSlots.Layout p) (L : RoundLayout p)
    (n b t : List Bool) (tail : F4ReciprocalBitStream.Records) (v out : Vec p)
    (i : Fin p) (hx : i ≠ DivisionConsumer.x D) (hy : i ≠ DivisionConsumer.y D)
    (hd : i ≠ DivisionConsumer.digit D) (hi : ∀ j : Fin 17, i ≠ L j)
    (hrun : F4RealRatioLoop.run D L n b t tail v = some out) :
    out i = v i := by
  cases hprep : F4RealRatioLoop.prepare D L n b t tail v with
  | none => simp [F4RealRatioLoop.run, hprep] at hrun
  | some s =>
    have he : F4RealRatioLoop.realLoop L s.bits s.rounds s.registers = out := by
      simpa [F4RealRatioLoop.run, hprep] using hrun
    rw [← he, F4RealRatioLoop.realLoop_keeps_outside L _ _ _ i hi]
    exact prepare_keeps D L n b t tail v s i hx hy hd hi hprep

end Coconut.F4PaperLayoutTransport


namespace Coconut.F4PaperLayoutTransport

theorem run_keeps_outside {p : ℕ} (D : Layout p) (n b t : List Bool)
    (tail : F4ReciprocalBitStream.Records) (v out : Vec p) (i : Fin p)
    (hx : i ≠ permutation D (DivisionConsumer.x D))
    (hy : i ≠ permutation D (DivisionConsumer.y D))
    (hd : i ≠ permutation D (DivisionConsumer.digit D))
    (hi : ∀ j : Fin 17, i ≠ paperRound D j)
    (hrun : runMoved D n b t tail (move (permutation D) v) = some out) :
    out i = move (permutation D) v i := by
  rw [run_transport] at hrun
  cases hn : F4RealRatioLoop.run D (nativeRound D) n b t tail v with
  | none => simp [hn] at hrun
  | some src =>
    have he : move (permutation D) src = out := by simpa [hn] using hrun
    subst out
    let e := permutation D
    change src (e.symm i) = v (e.symm i)
    exact native_run_keeps_outside D (nativeRound D) n b t tail v src (e.symm i)
      (fun h => hx (e.symm_apply_eq.mp h))
      (fun h => hy (e.symm_apply_eq.mp h))
      (fun h => hd (e.symm_apply_eq.mp h))
      (fun j h => hi j ((e.symm_apply_eq.mp h).trans (round_slot_transport D j)))
      hn

theorem run_keeps_accumulator {p : ℕ} (D : Layout p) (n b t : List Bool)
    (tail : F4ReciprocalBitStream.Records) (v out : Vec p)
    (hrun : runMoved D n b t tail (move (permutation D) v) = some out) :
    out (omegaSlot D 22) = move (permutation D) v (omegaSlot D 22) := by
  have hp (j : Fin 6) : omegaSlot D 22 ≠ permutation D (DivisionConsumer.slot D j) := by
    rw [divider_slot_transport, ne_eq, omegaSlot_eq]
    fin_cases j <;> decide
  refine run_keeps_outside D n b t tail v out _ (hp 0) (hp 1) (hp 5) ?_ hrun
  intro j he
  change addr D 46 = addr D (paperRoundAddresses j) at he
  have hv := (addr D).injective he
  fin_cases j <;> exact (by decide : (46 : Fin 64) ≠ _) hv

end Coconut.F4PaperLayoutTransport


namespace Coconut.F4PaperLayoutTransport

def ratioStep (p : ℕ) : ℕ := DispatchMergeReadEntry.steps p + 3 + 1

noncomputable def paperState {p n : ℕ} (D : Layout p) (eps c : ℚ) (next : Fin 15)
    (heps : 0 < eps) (seed : Phys p) (bits : Fin n → Bool) (k : ℕ) :=
  Physical.ratioStateMoved (permutation D) D eps c next heps seed bits k

theorem feedback_transport {p n : ℕ} (D : Layout p) (eps c : ℚ) (next : Fin 15)
    (heps : 0 < eps) (seed : Phys p) (bits : Fin n → Bool) (k : ℕ) :
    paperState D eps c next heps seed bits k =
      Physical.moveState (permutation D) (Physical.ratioNetwork D eps c next heps)
        (F4ReturnInitPC.rawState D eps c next heps seed bits k) :=
  Physical.ratioStateMoved_spec (permutation D) D eps c next heps seed bits k

theorem cacheAt_transport {p n : ℕ} (D : Layout p) (eps c : ℚ) (next : Fin 15)
    (heps : 0 < eps) (seed : Phys p) (bits : Fin n → Bool) (k : ℕ) :
    let bs := Physical.ratioNetwork D eps c next heps
    let e := permutation D
    ∀ layer : Fin bs.length,
      CausalNetwork.cacheAt (Physical.moveNetwork e bs) (paperState D eps c next heps seed bits k).caches
        (layer.cast (Physical.moveNetwork_length e bs).symm) =
      CausalNetwork.cacheAt bs (F4ReturnInitPC.rawState D eps c next heps seed bits k).caches layer := by
  intro bs e layer
  exact Physical.ratioCacheMoved_spec e D eps c next heps seed bits k layer

theorem normalized_move_fixed {p : ℕ} (D : Layout p) (x : Phys p) (i : Fin p)
    (hi : permutation D i = i) :
    normalized D (Physical.movePhys (permutation D) x) i = normalized D x i := by
  have h := public_transport D 0
  change permutation D (DivisionConsumer.h D) = DivisionConsumer.h D at h
  have hi' := (permutation D).symm_apply_eq.mpr hi.symm
  have hh' := (permutation D).symm_apply_eq.mpr h.symm
  change x (.inl ((permutation D).symm i)) /
    x (.inl ((permutation D).symm (DivisionConsumer.h D))) = _
  rw [hi', hh']
  rfl

noncomputable def paperReading {p n : ℕ} (D : Layout p) (eps c : ℚ) (next : Fin 15)
    (heps : 0 < eps) (seed : Phys p) (bits : Fin n → Bool) (i : Fin 17) : ℝ :=
  normalized D (Physical.ratioReadMoved (permutation D) D eps c next heps seed bits)
    (DispatchMergeMarkers.reg D i)

theorem paperReading_transport {p n : ℕ} (D : Layout p) (eps c : ℚ) (next : Fin 15)
    (heps : 0 < eps) (seed : Phys p) (bits : Fin n → Bool) (i : Fin 17) :
    paperReading D eps c next heps seed bits i =
      normalized D (F4ReturnInitPC.rawRead D eps c next heps seed bits) (DispatchMergeMarkers.reg D i) := by
  rw [paperReading, Physical.ratioReadMoved_spec]
  exact normalized_move_fixed D _ _ (public_transport D (i.castLE (by decide)))

private theorem transported_output {p H d r k : ℕ} (e : Equiv.Perm (Fin p))
    (bs : CausalNetwork.Network p H d r) (s : FeedbackPrefix.State bs k)
    (t : FeedbackPrefix.State (Physical.moveNetwork e bs) k) (row : Phys p)
    (hs : t = Physical.moveState e bs s) (hr : s.hidden = row) :
    t.hidden = Physical.movePhys e row := by
  cases hs
  exact congrArg (Physical.movePhys e) hr

set_option maxHeartbeats 1000000 in
/-- Use the actual same-network first write after DISPATCH. Its paired output
has the same scale and same readings under the fixed change of coordinates. -/
theorem raw_firstWrite_transport {p n : ℕ} (D : Layout p) (eps c : ℚ) (next : Fin 15)
    (heps : 0 < eps) (hc : -1 ≤ (c : ℝ) ∧ (c : ℝ) ≤ 1) (hn : 2 ≤ n)
    (seed : Phys p) (bits : Fin n → Bool) :
    let out := (paperState D eps c next heps seed bits (ratioStep p)).hidden
    let A := paperReading D eps c next heps seed bits 15
    let B := paperReading D eps c next heps seed bits 16
    ∃ scale : ℝ, ∃ w : Vec p,
      0 < scale ∧ out = Physical.movePhys (permutation D) (scale • pair w) ∧
      w (DivisionConsumer.h D) = 1 ∧ w (DivisionConsumer.obsA D) = A ∧
      w (DivisionConsumer.obsB D) = B ∧ A ∈ Set.Icc 0 1 ∧ B ≤ 1 ∧
      w (DivisionConsumer.x D) = w (DivisionConsumer.h D) - w (DivisionConsumer.obsB D) ∧
      w (DivisionConsumer.y D) = 0 ∧
      PrepareData.Control (ReturnSlots.pl D) w next := by
  dsimp only
  obtain ⟨_, scale, v, _, hscale, _, hv, _, _, hout, hpc, _, _, _, hAread, hBread, _, _, _⟩ :=
    F4ReturnInitPC.raw_first_init D eps c next heps hc hn seed bits
  let w := F4ReturnInitPC.ratioTarget D next v
  obtain ⟨hx, hy, hpub⟩ := F4ReturnInitPC.ratioTarget_ports D next v
  have h := (hpub 0).trans hv.carrier
  let e := permutation D
  let bs := Physical.ratioNetwork D eps c next heps
  let native := F4ReturnInitPC.rawState D eps c next heps seed bits (ratioStep p)
  let paper := paperState D eps c next heps seed bits (ratioStep p)
  have hw : native.hidden = scale • pair w := hout
  have hs : paper = Physical.moveState e bs native :=
    feedback_transport D eps c next heps seed bits (ratioStep p)
  have hPaper : paper.hidden = Physical.movePhys e (scale • pair w) :=
    transported_output e bs native paper (scale • pair w) hs hw
  have hNorm : normalized D native.hidden = w :=
    (congrArg (normalized D) hw).trans (normalized_pair D w hscale h)
  have hA : w (DivisionConsumer.obsA D) = paperReading D eps c next heps seed bits 15 := by
    rw [paperReading_transport]
    exact (congrFun hNorm (DivisionConsumer.obsA D)).symm.trans hAread
  have hB : w (DivisionConsumer.obsB D) = paperReading D eps c next heps seed bits 16 := by
    rw [paperReading_transport]
    exact (congrFun hNorm (DivisionConsumer.obsB D)).symm.trans hBread
  have hAlo : 0 ≤ paperReading D eps c next heps seed bits 15 := by
    rw [paperReading_transport, F4ReturnInitPC.raw_read_eq D eps c next heps hc hn seed bits]
    exact RepeatCallerHandoff.raw_read_nonneg D eps c F4ReturnInitPC.ratioPC heps hc hn seed bits
  refine ⟨scale, w, hscale, hPaper, h, hA, hB, ⟨hAlo, ?_⟩, ?_, ?_, hy, hpc⟩
  · exact hA.symm.le.trans ((hpub 19).le.trans (hv.box _).2)
  · exact hB.symm.le.trans ((hpub 20).le.trans (hv.box _).2)
  · exact hx.trans (congrArg₂ (fun h B : ℝ => h - B) (hpub 0).symm (hpub 20).symm)

/-- Direct physical readback at the stated C.1 offsets after the actual
first-write pass. The normalization uses the same unchanged carrier as A/B. -/
theorem raw_firstWrite_ports {p n : ℕ} (D : Layout p) (eps c : ℚ) (next : Fin 15)
    (heps : 0 < eps) (hc : -1 ≤ (c : ℝ) ∧ (c : ℝ) ≤ 1) (hn : 2 ≤ n)
    (seed : Phys p) (bits : Fin n → Bool) :
    let row := (paperState D eps c next heps seed bits (ratioStep p)).hidden
    let regs := normalized D row
    0 < row (.inl (DivisionConsumer.h D)) ∧
      regs (omegaSlot D 17) = 1 - paperReading D eps c next heps seed bits 16 ∧
      regs (omegaSlot D 18) = 0 ∧
      regs (DivisionConsumer.obsA D) = paperReading D eps c next heps seed bits 15 ∧
      regs (DivisionConsumer.obsB D) = paperReading D eps c next heps seed bits 16 := by
  dsimp only
  obtain ⟨a, w, ha, hrow, hh, hA, hB, _, _, hx, hy, _⟩ :=
    raw_firstWrite_transport D eps c next heps hc hn seed bits
  have h0 (i : Fin 24) : move (permutation D) w (ReturnSource.reg (ReturnSlots.pl D) i) =
      w (ReturnSource.reg (ReturnSlots.pl D) i) := by
    conv_lhs => rw [← public_transport D i, move_at]
  have h := (h0 0).trans hh
  let row := (paperState D eps c next heps seed bits (ratioStep p)).hidden
  have hN : normalized D row = move (permutation D) w := by
    rw [show row = _ from hrow, Physical.movePhys_pair]
    exact normalized_pair D _ ha h
  have hPos : 0 < row (.inl (DivisionConsumer.h D)) := by
    rw [show row = _ from hrow, Physical.movePhys_pair]
    change 0 < a * move (permutation D) w (DivisionConsumer.h D)
    rw [h, mul_one]
    exact ha
  have hxp := divider_slot_transport D 0
  have hyp := divider_slot_transport D 1
  change permutation D (DivisionConsumer.x D) = omegaSlot D 17 at hxp
  change permutation D (DivisionConsumer.y D) = omegaSlot D 18 at hyp
  refine ⟨hPos, ?_, ?_, ?_, ?_⟩
  · exact (congrFun hN _).trans (by rw [← hxp, move_at, hx, hh, hB])
  · exact (congrFun hN _).trans (by rw [← hyp, move_at, hy])
  · exact (congrFun hN _).trans ((h0 19).trans hA)
  · exact (congrFun hN _).trans ((h0 20).trans hB)

private def consumerList : List (Fin 64) := [0, 42, 28, 29, 30, 31, 46]

def paperConsumer {p : ℕ} (D : Layout p) : Consumer.Layout p :=
  let ids : Fin 7 ↪ Fin 64 := ⟨fun i => consumerList.get (Fin.cast rfl i), by
    have hn : consumerList.Nodup := by decide
    intro i j h
    exact Fin.ext (congrArg Fin.val (hn.get_inj_iff.mp h))⟩
  ids.trans (addr D)

theorem consumer_slots {p : ℕ} (D : Layout p) :
    paperConsumer D 0 = DivisionConsumer.h D ∧ paperConsumer D 1 = omegaSlot D 18 ∧
    paperConsumer D 2 = omegaSlot D 4 ∧ paperConsumer D 3 = omegaSlot D 5 ∧
    paperConsumer D 4 = omegaSlot D 6 ∧ paperConsumer D 5 = omegaSlot D 7 ∧
    paperConsumer D 6 = omegaSlot D 22 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

noncomputable def runFromRaw {p n : ℕ} (D : Layout p) (eps c : ℚ) (next : Fin 15)
    (heps : 0 < eps) (seed : Phys p) (input : Fin n → Bool)
    (nBits bBits tBits : List Bool) (tail : F4ReciprocalBitStream.Records) : Option (Vec p) :=
  runFromFirstWrite D nBits bBits tBits tail
    (paperState D eps c next heps seed input (ratioStep p)).hidden

set_option maxHeartbeats 1800000 in
/-- The input and saved pair are from the actual same-network raw run.
After the first write the theorem uses normalized arithmetic. Legal decoded
digital records are inputs to the real ratio and signed coefficient consumer. -/
theorem raw_to_consumer {p n : ℕ} (D : Layout p) (eps c : ℚ) (next : Fin 15)
    (heps : 0 < eps) (hc : -1 ≤ (c : ℝ) ∧ (c : ℝ) ≤ 1) (hn : 2 ≤ n)
    (seed : Phys p) (input : Fin n → Bool) (nBits bBits tBits : List Bool)
    (tail : F4ReciprocalBitStream.Records) (negative : Bool) (coef : Consumer.Magnitude)
    (hCount : F4ReciprocalBitStream.valueLE nBits.reverse = n)
    (hAnchor : F4ClippedRatio.dyadic (F4ReciprocalBitStream.valueLE bBits.reverse) ≤
      paperReading D eps c next heps seed input 16)
    (hTarget : paperReading D eps c next heps seed input 15 /
      ((n : ℝ) * paperReading D eps c next heps seed input 16) ∈ Set.Icc 0 (1/2)) :
    let target := paperReading D eps c next heps seed input 15 /
      ((n : ℝ) * paperReading D eps c next heps seed input 16)
    ∃ out, runFromRaw D eps c next heps seed input nBits bBits tBits tail = some out ∧
      |out (omegaSlot D 18) - target| <
        F4ClippedRatio.dyadic (F4ReciprocalBitStream.valueLE tBits.reverse) ∧
      out (omegaSlot D 22) = normalized D
        (paperState D eps c next heps seed input (ratioStep p)).hidden (omegaSlot D 22) ∧
      let done := Consumer.consume (paperConsumer D) negative coef out
      done (omegaSlot D 22) = out (omegaSlot D 22) +
        Consumer.coefficient negative coef * out (omegaSlot D 18) ∧
      done (omegaSlot D 18) = out (omegaSlot D 18) ∧
      done (omegaSlot D 4) = 0 ∧ done (omegaSlot D 5) = 0 ∧
      done (omegaSlot D 6) = 0 ∧ done (omegaSlot D 7) = 0 := by
  dsimp only
  obtain ⟨a, w, ha, hrow, hh, hA, hB, hAB, hBhi, hx, hy, _⟩ :=
    raw_firstWrite_transport D eps c next heps hc hn seed input
  have hB0 : 0 ≤ w (DivisionConsumer.obsB D) := by
    rw [hB]
    exact le_trans (by unfold F4ClippedRatio.dyadic; positivity) hAnchor
  have hRun : runFromRaw D eps c next heps seed input nBits bBits tBits tail =
      runMoved D nBits bBits tBits tail (move (permutation D) w) := by
    rw [runFromRaw, hrow]
    exact firstWrite_run_transport D nBits bBits tBits tail w ha hh hx hy
  obtain ⟨out, ho, hu, _, _, _, houtY, _, herr⟩ :=
    run_to_y_d D nBits bBits tBits tail w (by rw [hCount]; omega) hh
      (by rwa [hA]) ⟨hB0, by rwa [hB]⟩ (by rwa [hB]) (by rwa [hCount, hA, hB])
  rw [hCount, hA, hB] at herr
  obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := consumer_slots D
  obtain ⟨hR, hHd, hGd, hBd, hSd, hKeep⟩ := Consumer.consume_spec (paperConsumer D) negative coef out
    (by rwa [h0]) (by rwa [h1])
  refine ⟨out, hRun.trans ho, herr, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hCarrier : move (permutation D) w (DivisionConsumer.h D) = 1 := by
      change move (permutation D) w (ReturnSource.reg (ReturnSlots.pl D) 0) = 1
      rw [← public_transport D 0, move_at]
      exact hh
    rw [hrow, Physical.movePhys_pair]
    change out (omegaSlot D 22) =
      normalized D (a • pair (move (permutation D) w)) (omegaSlot D 22)
    rw [normalized_pair D _ ha hCarrier]
    exact run_keeps_accumulator D nBits bBits tBits tail w out ho
  · simpa only [h6, h1] using hR
  · rw [← h1]
    exact hKeep _ (fun he => (by decide : (1 : Fin 7) ≠ 2) ((paperConsumer D).injective he))
      (fun he => (by decide : (1 : Fin 7) ≠ 3) ((paperConsumer D).injective he))
      (fun he => (by decide : (1 : Fin 7) ≠ 4) ((paperConsumer D).injective he))
      (fun he => (by decide : (1 : Fin 7) ≠ 5) ((paperConsumer D).injective he))
      (fun he => (by decide : (1 : Fin 7) ≠ 6) ((paperConsumer D).injective he))
  · simpa only [h2] using hHd
  · simpa only [h3] using hGd
  · simpa only [h4] using hBd
  · simpa only [h5] using hSd

theorem reachable_legacy_alias {p : ℕ} (D : Layout p) (tail : F4ReciprocalBitStream.Records) :
    ∃ v s, v (DivisionConsumer.h D) = 1 ∧ v (DivisionConsumer.obsA D) = 1/4 ∧
      v (DivisionConsumer.obsB D) = 1/2 ∧
      F4RealRatioLoop.prepare D (nativeRound D) [true] [true] [] tail v = some s ∧
      0 < s.rounds ∧ 1 ≤ F4SquareProductGates.squarePrecision s.bits ∧
      s.registers (DivisionConsumer.x D) = 1/2 ∧
      Collision.squarePrefix D s.registers (DivisionConsumer.x D) = 1/4 ∧
      s.registers (DivisionConsumer.y D) = 1/4 ∧
      Collision.productPrefix D s.registers (DivisionConsumer.y D) = 1/2 := by
  obtain ⟨h, _, _, hx, hy, _⟩ := native_divider_ports D
  exact Collision.reachable D (nativeRound D) h hx hy tail

end Coconut.F4PaperLayoutTransport
