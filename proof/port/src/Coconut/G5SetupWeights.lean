import Coconut.G5DeployedSetup
import Coconut.G6RationalDecoder

/-!
G.6. Keep the fixed budget and setup arms separate from the caller.
Their entries are priced before the downstream program is chosen. The
selectors use the actual row sums and padded radii of both branches.
-/

namespace Coconut.G5SetupWeights
open Groups (Group)
open G6RationalDecoder
open G5DeployedSetup
open F4FixedFeedbackSchedule NativeLayerPlan SelectGroup
open private F4FixedFeedbackSchedule.SelectGroup.inputRows
  F4FixedFeedbackSchedule.SelectGroup.outputRows from Coconut.F4FixedFeedbackSchedule

noncomputable section
set_option maxHeartbeats 700000
set_option maxRecDepth 8500

section Gates
variable {s : Scale} {n r t k l : ℕ}

theorem budget {M : Matrix (Fin n) (Fin r) ℚ} (h : ArrayOK s k M)
    (hn : n ≤ 2^s.b) (hr : r ≤ 2^s.b) :
    Coeff s (k+2) (GroupBudget.matrixBudget M) :=
  Coeff.sumFin hn (fun i => (h i).budget hr)

/-- Cost of one multiplicative factor in the prefix radius. -/
def factorLevel (k : ℕ) := k+2+(k+2)+1

theorem factor {g : Group n r} (h : GroupOK s k g)
    (hn : n ≤ 2^s.b) (hr : r ≤ 2^s.b) :
    Coeff s (factorLevel k) (GroupBudget.factor g) := by
  have a := (Coeff.one s (k+2)).add (budget h.A hn hn)
  exact (a.mono (by omega : k+2+1 ≤ k+2+(k+2))).add
    ((budget h.D hn hr).mul (budget h.C hr hn))

theorem radius {xs : List (Group n r)} (h : Rows s k xs)
    (hn : n ≤ 2^s.b) (hr : r ≤ 2^s.b) :
    Coeff s (factorLevel k * xs.length) (GroupBudget.radius xs) := by
  induction xs with
  | nil => exact Coeff.one _ _
  | cons g gs ih =>
    rw [List.length_cons,Nat.mul_succ,Nat.add_comm]
    exact (factor (h g List.mem_cons_self) hn hr).mul
      (ih (fun q hq => h _ (List.mem_cons_of_mem _ hq)))

theorem pad {xs : List (Group n r)} (h : Rows s k xs) (u : ℕ) :
    Rows s k (padded u xs) := by
  intro g hg
  rcases List.mem_append.mp hg with first|tail
  · obtain ⟨_,rfl⟩ := List.mem_replicate.mp first
    exact ⟨fun i => Form.basis i, ArrayOK.zero, ArrayOK.zero⟩
  exact h _ tail

theorem sharedRadius {xs : List (Group n r)} {ys : List (Group n t)}
    (a : Rows s k xs) (b : Rows s k ys)
    (hn : n ≤ 2^s.b) (hr : r ≤ 2^s.b) (ht : t ≤ 2^s.b) :
    Coeff s (factorLevel k * Switch.depth xs ys) (Switch.bound xs ys) := by
  have x := radius (pad a (Switch.depth xs ys)) hn hr
  have y := radius (pad b (Switch.depth xs ys)) hn ht
  rw [padded_length (Switch.depth xs ys) xs (le_max_left _ _)] at x
  rw [padded_length (Switch.depth xs ys) ys (le_max_right _ _)] at y
  unfold Switch.bound
  rw [max_def]
  split
  · exact y
  · exact x

theorem guardCoeff {g : Group n r} {h : Group n t} {R : ℚ}
    (a : GroupOK s k g) (b : GroupOK s k h)
    (hn : n ≤ 2^s.b) (hr : r ≤ 2^s.b) (ht : t ≤ 2^s.b) (v : Coeff s l R) :
    Coeff s (k+4+l) (boxBudget g h R) := by
  have diff : ArrayOK s (k+1) (h.A-g.A) := fun i => (b.A i).sub (a.A i)
  exact (((budget a.C hr hn).add (budget b.C ht hn)).add (budget diff hn hn)).mul v

/-- Both the previously active channels and the two linear differences
are masked. The choice of enumeration of the channels is immaterial. -/
theorem selector {g : Group n r} {h : Group n t} {M : ℚ}
    (a : GroupOK s k g) (b : GroupOK s k h) (c f : Fin n)
    (v : Coeff s l M) (le : k ≤ l) :
    GroupOK s (l+2) (select g h c f M) := by
  have input (j : Channels n r t) : Form s (l+2) (F4FixedFeedbackSchedule.SelectGroup.inputRows g h c f M j) := by
    have off := Form.smul v ((Form.basis (k:=0) (s:=s) f).sub (Form.basis c))
    rcases j with (i|i)|(i|i)
    · exact (((a.C i).mono le).sub (Form.smul v (Form.basis (k:=0) f))).mono (Nat.le_succ _)
    · exact ((b.C i).mono (by omega : k ≤ l+1)).add off
    · exact (((b.A i).sub (a.A i)).mono (Nat.succ_le_succ le)).add off
    · exact (((b.A i).sub (a.A i)).neg.mono (Nat.succ_le_succ le)).add off
  have output (i : Fin n) (j : Channels n r t) :
      Coeff s (l+2) (F4FixedFeedbackSchedule.SelectGroup.outputRows g h i j) := by
    rcases j with (u|u)|(u|u)
    · exact (a.D i u).mono (by omega)
    · exact (b.D i u).mono (by omega)
    · exact Form.basis i u
    · exact (Form.basis i).neg u
  exact ⟨a.A.mono (by omega),fun j => input ((Fintype.equivFin _).symm j),
    fun i j => output i ((Fintype.equivFin _).symm j)⟩

/-- The exponent counts layers. It does not scale with the number of
entries in a matrix or with the actual number of feedback steps. -/
def forkLevel (k depth : ℕ) := k+4+factorLevel k * depth+2

theorem fork {xs : List (Group n r)} {ys : List (Group n t)}
    (a : Rows s k xs) (b : Rows s k ys) (c f : Fin n)
    (hn : n ≤ 2^s.b) (hr : r ≤ 2^s.b) (ht : t ≤ 2^s.b)
    {depth : ℕ} (hd : max xs.length ys.length ≤ depth) :
    Rows s (forkLevel k depth) (Switch.fork c f xs ys) := by
  have v := sharedRadius a b hn hr ht
  have hi : forkLevel k (Switch.depth xs ys) ≤ forkLevel k depth :=
    Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left _ hd) _) _
  refine Rows.mono ?_ hi
  generalize hv : Switch.bound xs ys = R at v
  unfold Switch.fork
  rw [hv]
  have left := pad a (Switch.depth xs ys)
  have right := pad b (Switch.depth xs ys)
  generalize padded (Switch.depth xs ys) xs = xs₁ at left ⊢
  generalize padded (Switch.depth xs ys) ys = ys₁ at right ⊢
  induction xs₁ generalizing ys₁ with
  | nil => exact Rows.nil
  | cons x xs₁ ih =>
    cases ys₁ with
    | nil => exact Rows.nil
    | cons y ys₁ =>
      have guard := guardCoeff (left _ List.mem_cons_self) (right _ List.mem_cons_self) hn hr ht v
      exact Rows.cons (selector (left _ List.mem_cons_self) (right _ List.mem_cons_self)
        c f guard (by omega)) (ih (fun g hg => left _ (List.mem_cons_of_mem _ hg)) ys₁
          (fun g hg => right _ (List.mem_cons_of_mem _ hg)))

end Gates

section Setup
open C7R9Tap (base)
open G2TerminalTransport (armedRows)
open PostC7BudgetSetup.BudgetTape (H tag)
open G3SetupTape (a g stopPort)
variable {d r : ℕ} (cap : Space d a)

/-- FF widths under the actual gate constructor, before any upper bound. -/
def writerWidth (d : ℕ) := base d + H
def codeWidth (d : ℕ) := neurons (base d) 1 (base d + g)
def innerWidth (d r : ℕ) := neurons (base d) (codeWidth d) r
def outerWidth (d r : ℕ) := neurons (base d) (writerWidth d) (innerWidth d r)

def writer : List (Group (base d) (writerWidth d)) := armedRows d cap.safe
def localRows : List (Group (base d) (codeWidth d)) :=
  localCode cap (arithmetic cap stopPort G3SetupTape.rows)

/-- Both sets are fixed before choosing the successor. This includes
the launch selector and its masks, the budget tape and the release gate. -/
def fixedPool := Bank.pool (writer cap) ∪ Bank.pool (localRows cap)

theorem fixed_on {s : Scale} {k : ℕ}
    (hd : Bank.denom (fixedPool cap) ∣ s.D)
    (hw : Bank.width (fixedPool cap) ≤ s.b) (hk : 1 ≤ k) :
    Rows s k (writer cap) ∧ Rows s k (localRows cap) := by
  have both : ∀ x ∈ fixedPool cap, Coeff s 1 x := fun _ => Bank.from_fixed hd hw
  have A : Rows s 1 (writer cap) := Bank.rows (fun x hx => both x (Finset.mem_union_left _ hx))
  have B : Rows s 1 (localRows cap) := Bank.rows (fun x hx => both x (Finset.mem_union_right _ hx))
  exact ⟨A.mono hk,B.mono hk⟩

theorem fixed :
    ∃ D w : ℕ, 0 < D ∧ 1 ≤ w ∧
      ∀ (s : Scale), D ∣ s.D → w ≤ s.b → ∀ k, 1 ≤ k →
        Rows s k (writer cap) ∧ Rows s k (localRows cap) := by
  refine ⟨Bank.denom (fixedPool cap),Bank.width (fixedPool cap),Bank.positive _,Nat.succ_pos _,?_⟩
  intro s div mag k hk
  exact fixed_on cap div mag hk

theorem local_length : (localRows cap).length = 6 := by
  simp only [localRows,localCode,arithmetic,PostC7BudgetSetup.BudgetTape.liftedRows]
  rfl

/-- The two remaining gates are precisely the two selection layers
which depend on the post-setup program. -/
def dispatch (after : List (Group (base d) r)) : List (Group (base d) (innerWidth d r)) :=
  Switch.fork (init d) (sent cap) (localRows cap) after

theorem installed (after : List (Group (base d) r)) :
    fullTable cap stopPort G3SetupTape.rows after =
      Switch.fork (init d) (tag d cap.safe 1) (writer cap) (dispatch cap after) := rfl

def overhead (d : ℕ) := 8 * base d + H + 1 + g

theorem widths (d r : ℕ) :
    codeWidth d = 1 + 3 * base d + g ∧
    innerWidth d r = r + 1 + 5 * base d + g ∧
    outerWidth d r = r + overhead d := by
  simp only [outerWidth,innerWidth,codeWidth,writerWidth,neuron_count,overhead]
  constructor
  · ring
  constructor <;> ring

theorem branch_width {m b : ℕ} (d : ℕ) (pos : 1 ≤ m) (later : r ≤ b*m) :
    outerWidth d r ≤ (b + overhead d) * m := by
  rw [(widths d r).2.2, Nat.add_mul]
  exact Nat.add_le_add later (Nat.le_mul_of_pos_right _ pos)

/-- A common exponent chosen from a fixed bound on the number of groups.
None of `D`, `w` or `tableLevel` below is chosen from downstream entries. -/
def tableLevel (k m : ℕ) := forkLevel (forkLevel k m) m

theorem table {s : Scale} {k m : ℕ} (after : List (Group (base d) r))
    (hd : Bank.denom (fixedPool cap) ∣ s.D)
    (hw : Bank.width (fixedPool cap) ≤ s.b)
    (hk : 1 ≤ k) (ok : Rows s k after)
    (size : r + overhead d ≤ 2^s.b) (depth : max 10 after.length ≤ m) :
    Rows s (tableLevel k m) (fullTable cap stopPort G3SetupTape.rows after) ∧
    (fullTable cap stopPort G3SetupTape.rows after).length = max 10 after.length ∧
    outerWidth d r = r + overhead d := by
  obtain ⟨first,local_⟩ := fixed_on cap hd hw hk
  have dim : outerWidth d r ≤ 2^s.b := ((widths d r).2.2).le.trans size
  simp only [outerWidth,innerWidth,neuron_count] at dim
  have hb : base d ≤ 2^s.b := by omega
  have hc : codeWidth d ≤ 2^s.b := by omega
  have hw' : writerWidth d ≤ 2^s.b := by omega
  have hi : innerWidth d r ≤ 2^s.b := by rw [innerWidth,neuron_count]; omega
  have mid : Rows s (forkLevel k m) (dispatch cap after) := by
    apply fork local_ ok _ _ hb hc (by omega)
    rw [local_length]
    exact (max_le_max (by decide : 6 ≤ 10) le_rfl).trans depth
  refine ⟨?_,Effective.table_depth cap after,(widths d r).2.2⟩
  rw [installed]
  apply fork (first.mono (show k ≤ forkLevel k m from (Nat.le_add_right k 4).trans
    ((Nat.le_add_right _ _).trans (Nat.le_add_right _ 2)))) mid _ _ hb hw' hi
  change Switch.depth (writer cap) (dispatch cap after) ≤ m
  rw [← Switch.size (init d) (tag d cap.safe 1),← installed]
  exact (Effective.table_depth cap after).le.trans depth

open G2CaptureResidual (bits)

/-- Both overheads depend only on the fixed setup layout. In particular
the magnitude coefficient can be fixed before pricing the decoder. -/
def widthCharge (F : ℕ) :=
  Bank.width (fixedPool cap) + Nat.clog 2 (F + overhead d) + 1

def denCharge := Nat.clog 2 (Bank.denom (fixedPool cap))

theorem charge_width {p G F a₀ b : ℕ} (hp : 1 ≤ p) (hr : r ≤ F*p)
    (hb : (a₀ + widthCharge cap F)*bits p G ≤ b) :
    a₀*bits p G ≤ b ∧ Bank.width (fixedPool cap) ≤ b ∧ r + overhead d ≤ 2^b := by
  let W := bits p G
  let z := Nat.clog 2 (F + overhead d)
  have hw : 1 ≤ W := Bill.oneW p G
  have le : a₀*W + (Bank.width (fixedPool cap) * W + z*W + W) ≤ b := by
    unfold widthCharge at hb
    rw [Nat.add_mul,Nat.add_mul,Nat.add_mul,one_mul] at hb
    exact hb
  have fixed := Nat.le_mul_of_pos_right (Bank.width (fixedPool cap)) hw
  have pay := Nat.le_mul_of_pos_right z hw
  refine ⟨(Nat.le_add_right _ _).trans le,by omega,?_⟩
  calc
    r + overhead d ≤ (F+overhead d) * p := by
      rw [Nat.add_mul]
      exact Nat.add_le_add hr (Nat.le_mul_of_pos_right _ hp)
    _ ≤ 2^z * 2^W := Nat.mul_le_mul (Nat.le_pow_clog (by decide : 1<2) _)
      ((show p ≤ 2*p by omega).trans (Bill.twice p G))
    _ ≤ 2^b := by rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)

/-- Consume only the successor's bill. The public CAPTURE, RESTORE and
DISPATCH priorities remain outside this table and can use `fork` again. -/
theorem caller {p G F B₀ a₀ a₁ k m : ℕ} {after : List (Group (base d) r)}
    (hp : 1 ≤ p) (hr : r ≤ F*p) (depth : max 10 after.length ≤ m)
    (bill : Bill.Caller p G B₀ a₀ a₁ k after) :
    Bill.Caller p G (B₀ * Bank.denom (fixedPool cap)) (a₀ + widthCharge cap F)
      (a₁ + denCharge cap) (tableLevel k m)
      (fullTable cap stopPort G3SetupTape.rows after) := by
  refine ⟨Nat.mul_pos bill.pos (Bank.positive _),?_,?_,?_⟩
  · have h := bill.degree
    unfold tableLevel forkLevel
    omega
  · have le : Bank.denom (fixedPool cap) ≤ 2^(denCharge cap * bits p G) :=
      (Nat.le_pow_clog (by decide : 1<2) _).trans
        (Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_right _ (Bill.oneW p G)))
    rw [Nat.add_mul,pow_add]
    exact Nat.mul_le_mul bill.price le
  intro s hd hb
  obtain ⟨a,w,u⟩ := charge_width cap hp hr hb
  have first := (dvd_mul_right B₀ _).trans hd
  have second := (dvd_mul_left (Bank.denom (fixedPool cap)) B₀).trans hd
  exact (table cap after second w (le_trans (by decide : 1 ≤ 9) bill.degree)
    (bill.localRows s first a) u depth).1

end Setup
end
end Coconut.G5SetupWeights
