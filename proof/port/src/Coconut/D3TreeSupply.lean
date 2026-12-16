import Coconut.D3TreeEndpoints
import Coconut.D3ProductQuotient
import Coconut.D3BlendRoot

/-!
# Actual gate library for the two physical D.3 endpoint programs

All six operations reuse the same thirteen scratch registers. In the root
case the first program is the installed floor quotient. Its result is the
entire padded word required by the digit-pair algorithm. The wrapper owns
the cleanup of scratch, including when one of the operands is empty.

The number of control labels is bounded before the choice of the host.
Only the lengths of the static literals use the width and the rational
parameters. A single installation serves both continuations. The input
condition says how to find the four operands in the caller's stacks.
-/

namespace Coconut.ParallelStore.Tree.Physical

open D3MomentRecordTape (Output)
open D3MomentRecordTape.Configured D3MomentRecordTape.Configured.Routed
open D3MomentRecordTape.Configured.Routed.Digital
open F4ReciprocalBitStream (valueLE)

noncomputable section
set_option maxRecDepth 12000
set_option maxHeartbeats 1200000

variable {q k p H A L r base : ℕ} {eps K : ℚ}

/-- Number of labels reserved for a single primitive, including
the divider followed by all thirteen root labels. -/
def Q := PQ.count + 13

def labels := 104*(Q+5)+33

def raise {g : Gate} {D : Ports k} (I : Ports.Primitive D q g A L)
    (le : L ≤ H) : Ports.Primitive D q g A H where
  code := I.code
  small pc ret i x j := (I.small pc ret i x j).trans le
  runs := I.runs

/-- Combine the two libraries at their actual ports. The arity of the
ambient table and the selected input and output slots are unrestricted. -/
def gates (hh : 2 ≤ H) : Supply 12 32 H Q := by
  intro k q D priv sep g
  let X : PQ.Scratch D :=
    ⟨priv,fun i => (sep i).2.1,fun i => (sep i).2.2,fun i => (sep i).1⟩
  let B : BR.Space D :=
    ⟨priv,fun i => (sep i).2.1,fun i => (sep i).2.2,fun i => (sep i).1⟩
  have lo : 1 ≤ H := (by decide : 1 ≤ 2).trans hh
  have label : 13 ≤ Q := Nat.le_add_left _ _
  cases g with
  | plus =>
    exact ⟨raise (BR.addSub B q false) hh,(BR.addSub_count B q false).le.trans label⟩
  | minus =>
    exact ⟨raise (BR.addSub B q true) hh,(BR.addSub_count B q true).le.trans label⟩
  | product =>
    exact ⟨raise (PQ.product D X q) lo,
      (PQ.product_count D X q).le.trans (Nat.le_add_right PQ.count 13)⟩
  | divide up =>
    exact ⟨raise (PQ.divide D X q up) lo,
      (PQ.divide_count D X q up).le.trans (Nat.le_add_right PQ.count 13)⟩
  | root =>
    exact ⟨raise (BR.root B (PQ.divide D X q false)) hh,
      (BR.root_labels B _).le.trans (Nat.add_le_add_right (PQ.divide_count D X q false).le 13)⟩

/-- The price of static prefixes, as distinct from the widths of
the words stored in the stacks at run time. -/
def literalBound (p : ℕ) (eps K : ℚ) :=
  ExecutedPrice.sizeLimit p eps K (G5FixedPrice.Node.keyLimit eps K)

def literalRate (eps K : ℚ) :=
  Nat.clog 2 (ExecutedPrice.pre eps K) + G5FixedPrice.Node.keyLimit eps K + 12

theorem enough (p : ℕ) (eps K : ℚ) : 2 ≤ literalBound p eps K := by
  unfold literalBound ExecutedPrice.sizeLimit
  omega

theorem charged (p G : ℕ) (eps K : ℚ) :
    literalBound p eps K ≤ literalRate eps K * G2CaptureResidual.bits p G := by
  have wp : Nat.clog 2 p ≤ G2CaptureResidual.bits p G := by unfold G2CaptureResidual.bits; omega
  have pos : 0 < G2CaptureResidual.bits p G := by unfold G2CaptureResidual.bits; omega
  have cost := Nat.le_mul_of_pos_right
    (Nat.clog 2 (ExecutedPrice.pre eps K) + G5FixedPrice.Node.keyLimit eps K + 11) pos
  unfold literalBound ExecutedPrice.sizeLimit literalRate
  rw [show Nat.clog 2 (ExecutedPrice.pre eps K) + G5FixedPrice.Node.keyLimit eps K + 12 =
      Nat.clog 2 (ExecutedPrice.pre eps K) + G5FixedPrice.Node.keyLimit eps K + 11 + 1 by omega,
    Nat.add_mul,one_mul]
  omega

theorem grid (p n : ℕ) : 0 < valueLE (words p n).grid := by
  rw [show valueLE (words p n).grid = ExponentialMomentNodes.queryGrid n from payload_value _,
    ExponentialMomentNodes.queryGrid]
  positivity

section Host

variable (S : Site k 12) (hh : 2 ≤ H)

def key (q p : ℕ) (eps K : ℚ) : Piece q k :=
  Site.keyProgram (supply (gates hh) S.pair) (supply (gates hh) S.endpoint) q p eps K

def weight (q p : ℕ) (eps K : ℚ) : Piece q k :=
  Site.weightProgram (supply (gates hh) S.pair) (supply (gates hh) S.endpoint) q p eps K

local notation "C₀" => key S hh q p eps K
local notation "E₀" => weight S hh q p eps K
local notation "L₀" => supply (gates hh) S.pair
local notation "M₀" => supply (gates hh) S.endpoint

theorem counts :
    (C₀).count ≤ 62*(Q+5)+16 ∧ (E₀).count ≤ 42*(Q+5)+15 :=
  Site.counts (q:=q) L₀ M₀ p eps K

theorem small (hp : 0<p) (he : 0<eps) (hk : 0<K)
    (cap : literalBound p eps K ≤ H) :
    (C₀).Small H ∧ (E₀).Small H :=
  Site.small (q:=q) L₀ M₀ hp he hk.le (ExecutedPrice.offset_le he hk hp) cap

variable {P : Code q k}

theorem room_add {d : ℕ} (h : base+(104*(d+5)+33) ≤ q) :
    base+104*(d+5)+33 ≤ q := by
  rw [Nat.add_assoc]
  exact h

/-- Install into a host containing arbitrary other rows. Neither
continuation is overwritten. The host can call either branch repeatedly. -/
def install (hp : 0<p) (he : 0<eps) (hk : 0<K)
    (cap : literalBound p eps K ≤ H) (short : Short P H) (room : base+labels ≤ q) :
    Piece.Together C₀ E₀ P H base :=
  Site.allocate (P:=P) (base:=base) L₀ M₀ hp he hk.le (ExecutedPrice.offset_le he hk hp)
    cap short (room_add (d:=Q) (base:=base) room)

/-- A call from any larger table with exactly these installed internal
rows. The logical endpoint execution and its duration are constructed here. -/
theorem key_call (hp : 0<p) (he : 0<eps)
    (pc : Fin (C₀).count ↪ Fin q) {ret : Fin q}
    (sep : ∀ i,pc i ≠ ret) (installed : ((C₀).block pc ret).Installed P)
    (l : Lanes) (o : Output) (j w x y : Word) (b : Bits k)
    (i : S.input b j x y l.grid) (hg : 0 < valueLE l.grid) :
    ∃ t v,(Endpoint.keyBox p eps K).Runs (.key l o j w x y) t v ∧
      (C₀).Complete P pc ret S.keep b 35 (t+1) (S.keyReady v) := by
  obtain ⟨t,v,run,_⟩ := Site.keyRun (q:=q) (K:=K) (l:=l) (w:=w) L₀ M₀ hp he o i hg
  exact ⟨t,v,run,Site.keyFirst L₀ M₀ hp he i hg run pc sep installed⟩

theorem weight_call (pc : Fin (E₀).count ↪ Fin q) {ret : Fin q}
    (sep : ∀ i,pc i ≠ ret) (installed : ((E₀).block pc ret).Installed P)
    (l : Lanes) (o : Output) (j w x y : Word) (b : Bits k)
    (i : S.input b j x y l.grid) :
    ∃ t v,(Endpoint.weightBox p eps K).Runs (.weight l o j w x y) t v ∧
      (E₀).Complete P pc ret S.keep b 35 (t+1) (S.weightReady v) := by
  obtain ⟨t,v,run,_⟩ := Site.weightRun (q:=q) (p:=p) (eps:=eps) (K:=K)
    (l:=l) (w:=w) L₀ M₀ o i
  exact ⟨t,v,run,Site.weightFirst L₀ M₀ i run pc sep installed⟩

/-- Both entries refer to one concrete table. The grid hypothesis follows
from the caller's canonical D.3 lanes for every natural length, including
the one-symbol case. The first return can be used even if the external
continuation itself does not halt. -/
theorem calls (hp : 0<p) (he : 0<eps)
    (T : Piece.Together C₀ E₀ P H base) :
    T.table.code T.left = P.code T.left ∧ T.table.code T.right = P.code T.right ∧
    ∀ (n : ℕ) (o : Output) (j w x y : Word) (b : Bits k),
      S.input b j x y (words p n).grid →
      (∃ t v,(Endpoint.keyBox p eps K).Runs (.key (words p n) o j w x y) t v ∧
        (C₀).Complete T.table T.a T.left S.keep b 35 (t+1) (S.keyReady v)) ∧
      (∃ t v,(Endpoint.weightBox p eps K).Runs (.weight (words p n) o j w x y) t v ∧
        (E₀).Complete T.table T.b T.right S.keep b 35 (t+1) (S.weightReady v)) := by
  refine ⟨T.outside _ (fun a => (T.freeA a).1) (fun a => (T.freeB a).2),
    T.outside _ (fun b => (T.freeA b).2) (fun b => (T.freeB b).1),?_⟩
  intro n o j w x y b i
  exact ⟨key_call S hh hp he T.a (fun a => (T.freeA a).1) T.first
    (words p n) o j w x y b i (grid p n),
    weight_call S hh T.b (fun a => (T.freeB a).1) T.second
      (words p n) o j w x y b i⟩

end Host

/-- A concrete witness with the two distinct external return labels
included in the size. It requires neither a larger host nor a gate oracle. -/
def standalone (S : Site k 12) (hp : 0<p) (he : 0<eps) (hk : 0<K) :
    let hh := enough p eps K
    Piece.Together (key S hh labels p eps K) (weight S hh labels p eps K)
      (emptyTable labels k) (literalBound p eps K) 0 :=
  Site.build S (gates (enough p eps K)) hp he hk.le (ExecutedPrice.offset_le he hk hp) le_rfl

/-- Physical register layout. Registers 0..3 contain the borrowed inputs,
4..14 hold the eleven control words, and 15..59 are reserved by Series
and Floor. The two endpoint programs share 60..88. The coefficient stage starts at 89. -/
def seat : Site 185 12 :=
  Site.consecutive (d:=60) (by decide) 11 13 14 7

theorem seat_input (b : Bits 185) (j x y g : Word) :
    seat.input b j x y g ↔
      b 11 = enc j ∧ b 13 = enc x ∧ b 14 = enc y ∧ b 7 = enc g := Iff.rfl

theorem seat_keeps (i : Fin 185) : seat.keep i ↔ i.val < 60 ∨ 89 ≤ i.val := Iff.rfl

theorem seat_addr (i : Fin 16) : (seat.addr i).val = 60 + i.val := rfl
theorem seat_work (i : Fin 13) : (seat.work i).val = 76 + i.val := rfl

theorem key_slots {z : Bits 185} {a : Series.Argument} (h : seat.keyReady a z) :
    a.neg = !a.m.isEmpty ∧ z 62 = enc a.m ∧ z 63 = Counter.clock a.shifts ∧
    ∀ i : Fin 185, 60 ≤ i.val → i.val < 89 → i ≠ 62 → i ≠ 63 → z i = [] := by
  refine ⟨h.1,h.2.1,h.2.2.1,?_⟩
  intro i lo hi hx hy
  have off : ¬ seat.keep i := fun e =>
    ((seat_keeps i).mp e).elim (Nat.not_lt.mpr lo) (Nat.not_le.mpr hi)
  exact h.2.2.2 i off hx hy

theorem weight_slots {z : Bits 185} {v : Word} (h : seat.weightReady v z) :
    z 62 = enc v ∧ ∀ i : Fin 185, 60 ≤ i.val → i.val < 89 → i ≠ 62 → z i = [] := by
  refine ⟨h.1,?_⟩
  intro i lo hi hx
  have off : ¬ seat.keep i := fun e =>
    ((seat_keeps i).mp e).elim (Nat.not_lt.mpr lo) (Nat.not_le.mpr hi)
  exact h.2 i off hx

/-- The two reserved returns fit before the external host begins.
This arithmetic identity does not enumerate a host control table. -/
theorem label_room (start tail : ℕ) :
    start + labels ≤ start + (104*(Q+5)+31) + 2 + tail := by
  exact (show ∀ u : ℕ, start + (u+33) ≤ start + (u+31) + 2 + tail by
    intro u; omega) (104*(Q+5))

end
end Coconut.ParallelStore.Tree.Physical
