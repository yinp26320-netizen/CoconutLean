import Coconut.G6RationalDecoder
import Coconut.E3PCRational
import Coconut.E3RequestWord
import Coconut.G5SetupWeights
import Coconut.F4UniformMomentRun

/-!
# Weights of the actual NoPE caller

All coefficients come from the tables used on a single physical pass.
There are two different uniformity requirements. The power controlling
row magnitudes is fixed before the number of WAIT groups is chosen.
The cost of clearing the static query coefficients may also use that
fixed number of groups. Neither number depends on the input word.
-/

namespace Coconut.G6CallerWeights

open G6RationalDecoder
open G2CaptureResidual (bits)
open G2DeployedParameters (gain)
open Groups (Group)
open FiniteCircuit (basis)
open Relaxation
noncomputable section

set_option maxRecDepth 12500
set_option maxHeartbeats 1300000
variable {s : Scale} {p G B a₀ a₁ k l u v n r d W : ℕ} {eps : ℚ} {E : Finset ℚ}

section Prices

/-- A single nonzero grid for the lower continuation, the finite set of
fixed matrices, the base-ten return stack and the static preparation PC. -/
def denominator (B : ℕ) (E : Finset ℚ) (p G : ℕ) (eps : ℚ) :=
  B * Bank.denom E * 10 * SeedGrid.denominator p G eps (gain eps)

/-- The width of any intermediate matrix is bounded by `W * p`. -/
def magnitude (a₀ W : ℕ) (E : Finset ℚ) :=
  a₀ + Bank.width E + Nat.clog 2 W + 5

def bitRate (a₁ : ℕ) (E : Finset ℚ) (G : ℕ) (eps : ℚ) :=
  a₁ + Nat.clog 2 (Bank.denom E) + 4 +
    (13 + 71 + Nat.clog 2 (SeedGrid.price G eps (gain eps)))

theorem positive (hB : 0 < B) (hp : 0 < p) :
    0 < denominator B E p G eps :=
  Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hB (Bank.positive E)) (by decide))
    (SeedGrid.positive p G eps (gain eps) hp)

theorem grid_cost (p G : ℕ) (eps : ℚ) :
    SeedGrid.denominator p G eps (gain eps) ≤
      2^((13 + 71 + Nat.clog 2 (SeedGrid.price G eps (gain eps))) * bits p G) := by
  apply (SeedGrid.bound p G eps (gain eps)).trans
  apply Nat.pow_le_pow_right (by decide : 0 < 2)
  have h : Nat.clog 2 p ≤ bits p G := by unfold bits; omega
  rw [add_mul,add_mul]
  have z := Nat.le_mul_of_pos_right (Nat.clog 2 (SeedGrid.price G eps (gain eps))) (Bill.oneW p G)
  have q := Nat.le_mul_of_pos_right 71 (Bill.oneW p G)
  omega

theorem den_cost (hB : B ≤ 2^(a₁ * bits p G)) (E : Finset ℚ) (eps : ℚ) :
    denominator B E p G eps ≤ 2^(bitRate a₁ E G eps * bits p G) := by
  have h := Nat.le_pow_clog (by decide : 1 < 2) (Bank.denom E)
  have e := h.trans (Nat.pow_le_pow_right (by decide : 0 < 2)
    (Nat.le_mul_of_pos_right _ (Bill.oneW p G)))
  have ten : 10 ≤ (2:ℕ)^(4 * bits p G) :=
    (by decide : 10 ≤ (2:ℕ)^4).trans
      (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_mul_of_pos_right _ (Bill.oneW p G)))
  unfold denominator bitRate
  rw [add_mul,add_mul,add_mul,pow_add,pow_add,pow_add]
  exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hB e) ten) (grid_cost p G eps)

/-- Width and coefficient facts used below the next selector. -/
structure Available (s : Scale) (p G W : ℕ) (eps : ℚ) (E : Finset ℚ) : Prop where
  room : W * p ≤ 2^s.b
  ten : 10 ∣ s.D
  constants : 20 ≤ 2^s.b
  static : Bank.denom E ∣ s.D
  fixed : Bank.width E ≤ s.b
  seed : SeedGrid.denominator p G eps (gain eps) ∣ s.D
  fine : 4 * bits p G ≤ s.b

theorem split_budget (den : denominator B E p G eps ∣ s.D)
    (mag : magnitude a₀ W E * bits p G ≤ s.b) :
    (B ∣ s.D ∧ a₀ * bits p G ≤ s.b) ∧ Available s p G W eps E := by
  unfold denominator at den
  have seed := dvd_trans (dvd_mul_left ..) den
  have work := dvd_trans (dvd_mul_right ..) den
  have ten := dvd_trans (dvd_mul_left ..) work
  have lower := dvd_trans (dvd_mul_right ..) work
  have h : magnitude a₀ W E ≤ s.b :=
    (Nat.le_mul_of_pos_right _ (Bill.oneW p G)).trans mag
  unfold magnitude at mag h
  have width : Nat.clog 2 W + bits p G ≤ s.b := by
    have e := Nat.le_mul_of_pos_right (Nat.clog 2 W) (Bill.oneW p G)
    rw [add_mul,add_mul] at mag
    omega
  have capacity : W * p ≤ 2^s.b := by
    have wp := Nat.le_pow_clog (by decide : 1 < 2) W
    have hp : p ≤ 2^bits p G := (Nat.le_mul_of_pos_left p (by decide : 0 < 2)).trans
      (Bill.twice p G)
    apply (Nat.mul_le_mul wp hp).trans
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) width
  refine ⟨⟨dvd_trans (dvd_mul_right ..) lower, ?_⟩, capacity, ten, ?_,
    dvd_trans (dvd_mul_left ..) lower, by omega, seed, ?_⟩
  · exact (Nat.mul_le_mul_right _ (by omega)).trans mag
  · exact (by decide : 20 ≤ (2:ℕ)^5).trans (Nat.pow_le_pow_right (by decide) (by omega))
  · exact (Nat.mul_le_mul_right _ (by omega)).trans mag

theorem Available.static_table (a : Available s p G W eps E)
    {ls : List (Group n r)} (fixed : Bank.pool ls ⊆ E) :
    Rows s 1 ls :=
  Bank.rows (fun _ hx => Bank.from_fixed a.static a.fixed (fixed hx))

/-- Two tables with their own grids. Only the product is charged. No
common-scale hypothesis about the two implementations is needed. -/
theorem transfer {m f i b c t : ℕ} {xs : List (Group n r)} {ys : List (Group n m)}
    {zs : List (Group n f)} (eps : ℚ) (E : Finset ℚ) (W : ℕ)
    (hp : 0 < p) (x : Bill.Caller p G B a₀ a₁ k xs) (y : Bill.Caller p G i b c t ys)
    (hl : 9 ≤ l)
    (build : ∀ z : Scale, Available z p G W eps E →
      Rows z (max k t) xs → Rows z (max k t) ys → Rows z l zs) :
    Bill.Caller p G (denominator (B*i) E p G eps)
      (magnitude (a₀+b) W E) (bitRate (a₁+c) E G eps) l zs := by
  have total : B*i ≤ 2^((a₁+c)*bits p G) := by
    rw [add_mul,pow_add]
    exact Nat.mul_le_mul x.price y.price
  refine ⟨positive (Nat.mul_pos x.pos y.pos) hp,hl,den_cost total E eps,?_⟩
  intro z den mag
  obtain ⟨⟨old,cap⟩,av⟩ := split_budget den mag
  rw [add_mul] at cap
  exact build z av
    ((x.localRows z (dvd_trans (dvd_mul_right ..) old) (by omega)).mono (le_max_left ..))
    ((y.localRows z (dvd_trans (dvd_mul_left ..) old) (by omega)).mono (le_max_right ..))

/-- A table independent of the family parameters can be priced directly.
In particular this covers an empty continuation and a static exit row. -/
theorem constant (xs : List (Group n r)) (p G : ℕ) :
    Bill.Caller p G (Bank.denom (Bank.pool xs)) (Bank.width (Bank.pool xs))
      (Nat.clog 2 (Bank.denom (Bank.pool xs))) 9 xs := by
  refine ⟨Bank.positive _,le_rfl,?_,?_⟩
  · exact (Nat.le_pow_clog (by decide : 1<2) _).trans
      (Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_right _ (Bill.oneW p G)))
  intro z hd hb
  have hw := (Nat.le_mul_of_pos_right _ (Bill.oneW p G)).trans hb
  exact (Bank.rows (fun _ h => Bank.from_fixed hd hw h)).mono (by decide)

end Prices

section Query
open C7R9Tap (base)
open C7DeployedLayout (Fits)
open PrivatePC (Window sources)

/-- Every installed entry, including repeated output columns in the seal,
uses the square of the same static denominator. -/
theorem Available.coordinate (a : Available s p G W eps E) {x : ℚ}
    (h : PrivatePC.Rational.Sized p G eps (gain eps) x) :
    Coeff s 2 x := by
  refine ⟨h.2.1.trans (pow_dvd_pow_of_dvd a.seed 2), ?_⟩
  exact h.2.2.trans (pow_le_pow_right₀ (by norm_num)
    (a.fine.trans (Nat.le_mul_of_pos_right _ (by decide))))

theorem Available.block (a : Available s p G W eps E) {g : Group n r}
    (h : PrivatePC.Rational.MatrixBounds p G eps (gain eps) g) :
    GroupOK s 2 g :=
  ⟨fun i j => a.coordinate (h.1 i j), fun i j => a.coordinate (h.2.1 i j),
    fun i j => a.coordinate (h.2.2 i j)⟩

/-- These are the actual three pieces of the query computation. In
particular there is no assumption that the incoming shadow has already
been copied to temporary cells or that the output is externally set. -/
theorem query (a : Available s p G W eps E)
    (R : ReadySlots.Layout p) (fit : Fits d R.base.base)
    (w : Window (base d)) (tape word : Fin (base d))
    (hp : 4≤p) (he : 0<eps) :
    GroupOK s 2 (PrivatePC.attach w.space w.flag (sources (d:=d) tape word) p) ∧
    Rows s 2 (w.blocks p G eps (gain eps)) ∧
    GroupOK s 2 (PrivatePC.finish R fit w.space) := by
  have installed := PrivatePC.Rational.installed_entries R fit w tape word G eps (gain eps)
    hp he (G2DeployedParameters.gain_bos eps he)
  exact ⟨a.block installed.1,fun g hg => a.block (installed.2.1 g hg),a.block installed.2.2⟩

end Query

open C7R9Tap (base)
open F4UniformMomentRun
open F4FixedFeedbackSchedule.SelectGroup (neurons neuron_count)
open G5SetupWeights (forkLevel tableLevel outerWidth overhead)
open G3SetupTape (a stopPort)
variable {h f j : ℕ}

/-- A subtree is paid for once the full parent width fits. In particular
padding does not introduce a second width assumption on a child. -/
structure Rated (s : Scale) (k h : ℕ) {n r : ℕ} (xs : List (Group n r)) : Prop where
  len : xs.length ≤ h
  rows : r ≤ 2^s.b → Rows s k xs

/-- One application for each nested branch test, not for each iteration
of a control loop. -/
def levels (k h : ℕ) : ℕ → ℕ
  | 0 => k
  | t+1 => forkLevel (levels k h t) h

theorem step (k h j : ℕ) : levels k h j ≤ levels k h (j+1) := by
  rw [levels]
  exact (Nat.le_add_right _ 4).trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ 2))

theorem grows {i : ℕ} (z : i ≤ j) : levels k h i ≤ levels k h j := by
  induction z with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (step ..)

theorem base_le (k h j : ℕ) : k ≤ levels k h j :=
  grows (Nat.zero_le j)

namespace Rated

variable {xs : List (Group n r)} {ys : List (Group n f)}

theorem raise (x : Rated s k h xs) (hi : k ≤ l) : Rated s l h xs :=
  ⟨x.len,fun b => (x.rows b).mono hi⟩

theorem up {i : ℕ} (x : Rated s (levels k h i) h xs) (hi : i ≤ j) :
    Rated s (levels k h j) h xs := x.raise (grows hi)

theorem start (x : Rows s k xs) (len : xs.length ≤ h) : Rated s k h xs :=
  ⟨len,fun _ => x⟩

theorem single {g : Group n r} (x : GroupOK s k g) (len : 1 ≤ h) :
    Rated s k h [g] :=
  start (Rows.cons x Rows.nil) len

/-- The two definitions of the selector use the very same padding,
bounds and gated rows. -/
theorem combine (x : Rated s k h xs) (y : Rated s k h ys) (c b : Fin n) :
    Rated s (forkLevel k h) h (Router.combine c b xs ys) := by
  have len := max_le x.len y.len
  refine ⟨by rw [Router.depth];exact len,?_⟩
  intro z
  rw [neuron_count] at z
  have hn : n ≤ 2^s.b := by omega
  have hr : r ≤ 2^s.b := by omega
  have hf : f ≤ 2^s.b := by omega
  exact G5SetupWeights.fork (x.rows hr) (y.rows hf) c b hn hr hf len

theorem join (x : Rated s (levels k h j) h xs) (y : Rated s (levels k h j) h ys)
    (c b : Fin n) : Rated s (levels k h (j+1)) h (Router.combine c b xs ys) :=
  x.combine y c b

end Rated

theorem Available.sub (a₀ : Available s p G W eps E) {F : Finset ℚ} (hf : F ⊆ E) :
    Bank.denom F ∣ s.D ∧ Bank.width F ≤ s.b := by
  have high : Bank.high F ≤ Bank.high E :=
    Nat.add_le_add_left (Finset.sum_le_sum_of_subset_of_nonneg hf (fun _ _ _ => Nat.zero_le _)) 1
  have le : Nat.clog 2 (Bank.high F) ≤ Nat.clog 2 (Bank.high E) :=
    (Nat.clog_le_iff_le_pow (by decide : 1<2)).mpr
      (high.trans (Nat.le_pow_clog (by decide : 1<2) _))
  have hd : Bank.denom F ∣ Bank.denom E := by
    unfold Bank.denom
    rw [← Finset.prod_sdiff hf]
    exact dvd_mul_left ..
  exact ⟨dvd_trans hd a₀.static,
    (Nat.add_le_add_right le 1).trans a₀.fixed⟩

theorem Rated.setup {cap : G5DeployedSetup.Space d a}
    {xs : List (Group (base d) r)} (x : Rated s k h xs)
    (avail : Available s p G W eps E) (fixed : G5SetupWeights.fixedPool cap ⊆ E)
    (hk : 1 ≤ k) (hh : 10 ≤ h) :
    Rated s (tableLevel k h) h
      (G5DeployedSetup.fullTable cap stopPort G3SetupTape.rows xs) := by
  have depth := max_le hh x.len
  have sub := avail.sub fixed
  refine ⟨by rw [G5DeployedSetup.Effective.table_depth];exact depth,?_⟩
  intro z
  change outerWidth d r ≤ 2^s.b at z
  rw [(G5SetupWeights.widths d r).2.2] at z
  exact (G5SetupWeights.table cap xs sub.1 sub.2 hk (x.rows (by omega)) z depth).1

section Public
open Caller
variable (P : Plan d a)

/-- The caller pushes a base-ten return symbol before issuing SAVE. -/
theorem issue_ok (cost : Available s p G W eps E) :
    GroupOK s 3 (issue P) := by
  have ht : Coeff s 1 (1/10) := by
    simpa using Coeff.reciprocal cost.ten (by decide : 0 < 10)
  have four : Coeff s 1 4 := by
    simpa using Coeff.small (s:=s) ((by decide : 4 ≤ 20).trans cost.constants)
  refine ⟨fun j => ?_, ArrayOK.zero, ArrayOK.zero⟩
  simp only [issue]
  split
  · exact Form.smul ht ((Form.basis _).add (Form.smul four (Form.basis (k:=0) _)))
  · split <;> first | exact Form.zero | exact Form.basis _

theorem save_ok (s : Scale) : GroupOK s 0 (save P) := by
  refine ⟨fun j => ?_,ArrayOK.zero,ArrayOK.zero⟩
  simp only [save]
  split <;> exact Form.basis _

theorem buffer_ok (s : Scale) (d : ℕ) : GroupOK s 0 (buffer d) := by
  refine ⟨fun j => ?_,ArrayOK.zero,ArrayOK.zero⟩
  simp only [buffer]
  split_ifs <;> first | exact Form.basis _ | exact Form.zero

theorem restore_ok (s : Scale) : GroupOK s 0 (restore P) := by
  refine ⟨fun j => ?_,ArrayOK.zero,ArrayOK.zero⟩
  simp only [restore]
  split_ifs <;> first | exact Form.basis _ | exact Form.zero

/-- The dispatch row includes the unselected hinge and the pop. -/
theorem jump_ok (cost : Available s p G W eps E) (i : Fin 8) :
    GroupOK s 2 (jump P i) := by
  have limb {u v : ℚ} (hu : Coeff s 1 u) (hv : Coeff s 1 v) (x y : Fin (base d)) :
      Form s 2 (u • basis x - v • basis y) :=
    (Form.smul hu (Form.basis (k:=0) _)).sub (Form.smul hv (Form.basis (k:=0) _))
  have hh (b : ℕ) (hb : b ≤ 20) : Coeff s 1 (b:ℚ) :=
    Coeff.small (hb.trans cost.constants)
  constructor
  · intro z
    simp only [jump]
    split
    · exact limb (by simpa using hh 10 (by decide)) (by simpa using hh 4 (by decide)) _ _
    · split <;> first | exact Form.zero | exact Form.basis _
  · intro t
    simp only [jump]
    apply limb (by simpa using hh 20 (by decide))
    split
    · simpa using hh 7 (by decide)
    · simpa using hh 8 (by decide)
  · intro z
    simp only [jump]
    split
    · exact (Form.basis _).sub (Form.basis _)
    · exact Form.zero

/-- Every enclosing branch is charged using the width of the actual
parent. The three public branches are still present on every pass. -/
theorem outer {xs : List (Group (base d) r)}
    (cost : Available s p G W eps E) (i : Fin 8)
    (hk : 2 ≤ k) (hh : 1 ≤ h) (x : Rated s k h xs) :
    Rated s (levels k h 3) h (route P i xs) := by
  have u := Rated.single ((jump_ok P cost i).mono hk) hh
  have v := Rated.single ((restore_ok P s).mono (show 0 ≤ levels k h 1 from Nat.zero_le _)) hh
  have w := Rated.single ((buffer_ok s d).mono (show 0 ≤ levels k h 2 from Nat.zero_le _)) hh
  unfold route gate3 gate4
  exact ((x.combine u _ _).combine v _ _).combine w _ _

end Public

section Shell

open Caller

variable {P : Plan d a}
local notation "room" => space P
local notation "cap" => Successor.capacity room

/-- Only these fixed program rows and the converter for the public
request words must be put into a finite set. There is no enumeration
of the private PC matrices at varying widths. -/
def fixed (P : Plan d a) (L : E3RequestWord.Layout (base d)) :=
  G5SetupWeights.fixedPool (Successor.capacity (space P)) ∪
    Bank.pool (F3CoefficientRun.SharedLength.groups (Successor.lane (space P))) ∪
    Bank.pool (E3RequestWord.groups L 1)

theorem shell (av : Available s p G W eps E)
    (fixed₀ : G5SetupWeights.fixedPool cap ⊆ E)
    (length₀ : Bank.pool (F3CoefficientRun.SharedLength.groups (Successor.lane room)) ⊆ E)
    {xs : List (Group (base d) r)} (hx : Rated s k h xs)
    (hk : 2 ≤ k) (hh : 10 ≤ h) :
    Rated s (levels k h 6) h
      (route P 3 (G5DeployedSetup.fullTable cap stopPort G3SetupTape.rows
        (Successor.table room xs))) := by
  have li : Rated s k h (F3CoefficientRun.SharedLength.groups (Successor.lane room)) :=
    Rated.start ((av.static_table length₀).mono (by omega))
      (show 1 ≤ h from by omega)
  have si : Rated s (forkLevel k h) h (Successor.table room xs) := by
    unfold Successor.table
    exact li.combine hx _ _
  have hi : 2 ≤ forkLevel k h := hk.trans (step k h 0)
  have pre := si.setup av fixed₀ (by omega) hh
  exact outer P av 3 (hi.trans (base_le (forkLevel k h) h 2)) (by omega) pre

/-- Public dispatch contributes three tests, setup two, and the
shared length tape one. The tape has five hidden coordinates and
the return branch has two. -/
def columns {n t : ℕ} (_ : List (Group n t)) := t

theorem columns_eq (x : List (Group n r)) : columns x = r := rfl

theorem columns_of {xs : List (Group n r)} {m : ℕ} (e : r = m) :
    columns xs = m := e

theorem Rated.paid {xs : List (Group n r)} (x : Rated s k h xs)
    (cost : columns xs ≤ 2^s.b) : Rows s k xs := x.rows cost

theorem combine_columns (c b : Fin n) (xs : List (Group n r)) (ys : List (Group n f)) :
    columns (Router.combine c b xs ys) = r + f + 2*n := by
  change neurons n r f = _
  rw [neuron_count]

theorem route_columns (P : Plan d a) (i : Fin 8) (xs : List (Group (base d) r)) :
    columns (route P i xs) = r + 6 * base d + 2 := by
  change neurons (base d) (neurons (base d) (neurons (base d) r 2) 0) 0 = _
  simp only [neuron_count]
  omega

theorem shell_columns (P : Plan d a) (xs : List (Group (base d) r)) :
    columns (route P 3 (G5DeployedSetup.fullTable (Successor.capacity (space P))
      stopPort G3SetupTape.rows (Successor.table (space P) xs))) =
      r + 8 * base d + 7 + overhead d := by
  rw [route_columns]
  change outerWidth d (neurons (base d) 5 r) + 6 * base d + 2 = _
  rw [(G5SetupWeights.widths ..).2.2,neuron_count]
  omega

end Shell

section Engine
open Caller
open C7DeployedLayout (Fits)

variable {P : Plan d a} (Q : PulseSpace P) (size : Q.w = 28)
  (R : ReadySlots.Layout p) (fit : Fits d R.base.base)
  (old : List (Group (base d) r)) (leaf : Group (base d) f)

local notation "room" => space P
local notation "cap" => Successor.capacity room
local notation "pool₀" => fixed P (Q.layout size)
local notation "e₀" => Q.bank size
local notation "input₀" => Q.attachGate size p
local notation "probe₀" => Q.firstGate p G eps (gain eps)
local notation "update₀" => Q.secondGate p G eps (gain eps)
local notation "final₀" => PrivatePC.finish R fit Q.cell
local notation "prior₀" => Q.prior size old input₀
local notation "main₀" => Q.later size R fit G eps (gain eps) old leaf
local notation "net₀" => Q.engine size R fit G eps (gain eps) old leaf

theorem tag_ok {g : Group (base d) 0} (b : Bool) (ok : GroupOK s k g) :
    GroupOK s k (Q.tagWrite size b g) := by
  refine ⟨fun i => ?_,ArrayOK.zero,ArrayOK.zero⟩
  simp only [PulseSpace.tagWrite]
  split_ifs <;> first | exact Form.basis _ | exact Form.zero | exact ok.A _

theorem load_ok (av : Available s p G W eps E) (hk : 3 ≤ k) (hh : 1 ≤ h)
    (x : Rated s k h old) :
    Rated s (levels k h 2) h (Q.loadRows size old) := by
  have ask : Rated s k h [Q.ask size] :=
    Rated.single (tag_ok Q size false ((issue_ok P av).mono hk)) hh
  have post : Rated s (levels k h 1) h [Q.post size] :=
    Rated.single (tag_ok Q size true ((save_ok P s).mono (Nat.zero_le _))) hh
  unfold PulseSpace.loadRows
  exact (x.combine ask _ _).combine post _ _

theorem prepare_ok (av : Available s p G W eps pool₀)
    (hp : 4 ≤ p) (he : 0 < eps) (hk : 3 ≤ k) (hh : 2 ≤ h)
    (x : Rated s k h old) :
    Rated s (levels k h 4) h (Q.arms prior₀ probe₀ update₀ final₀) := by
  have request : Bank.pool (E3RequestWord.groups (Q.layout size) 1) ⊆ pool₀ := by
    unfold fixed
    exact Finset.subset_union_right
  have rep : Rated s k h (E3RequestWord.groups (Q.layout size) 1) :=
    Rated.start ((av.static_table request).mono (by omega)) (by rw [E3RequestWord.groups_length];omega)
  have low : 1 ≤ h := by omega
  have le : 2 ≤ k := by omega
  obtain ⟨copy,passes,last⟩ := query av R fit Q.window (e₀ 2) (e₀ 3) hp he
  have enter : Rated s k h [input₀] := Rated.single (copy.mono le) low
  have body : Rated s k h [probe₀,update₀] :=
    Rated.start (passes.mono le) hh
  have finish : Rated s k h [final₀] := Rated.single (last.mono le) low
  have word : Rated s (levels k h 1) h (Q.wordRows size input₀) := by
    unfold PulseSpace.wordRows
    exact rep.combine enter _ _
  have prior : Rated s (levels k h 3) h prior₀ := by
    unfold PulseSpace.prior
    exact (load_ok Q size old av hk low x).join (word.up (by decide : 1 ≤ 2)) _ _
  have loop : Rated s (levels k h 1) h (Q.loop probe₀ update₀ final₀) := by
    unfold PulseSpace.loop
    exact body.combine finish _ _
  unfold PulseSpace.arms
  exact prior.join (loop.up (by decide : 1 ≤ 3)) _ _

/-- Eleven selector levels suffice, even when the operand lists have
unequal lengths. The actual masks, including masks of inactive rows,
are included by the selector bound at every level. -/
theorem engine_ok (av : Available s p G W eps pool₀)
    (hp : 4 ≤ p) (he : 0 < eps) (hk : 3 ≤ k) (hh : 10 ≤ h)
    (x : Rated s k h old) (y : GroupOK s k leaf) :
    Rated s (levels k h 11) h net₀ := by
  have main : Rated s (levels k h 5) h main₀ := by
    have top := prepare_ok Q size R fit old av hp he hk (by omega) x
    have row := Rated.single (y.mono (base_le k h 4)) (show 1 ≤ h by omega)
    unfold PulseSpace.later completion
    exact top.join row _ _
  have set : G5SetupWeights.fixedPool cap ⊆ pool₀ := by
    unfold fixed
    exact Finset.Subset.trans Finset.subset_union_left Finset.subset_union_left
  have shared : Bank.pool (F3CoefficientRun.SharedLength.groups (Successor.lane room)) ⊆ pool₀ := by
    unfold fixed
    exact Finset.Subset.trans Finset.subset_union_right Finset.subset_union_left
  exact shell av set shared main ((show 2 ≤ k by omega).trans (base_le k h 5)) hh

/-- Actual sizes before the residual embedding and common FF padding. -/
def added (d : ℕ) := 54*base d + 13255 + overhead d

theorem inner_size (n r f t : ℕ) (ht : t = 32*n+102) :
    neurons n
      (neurons n
        (neurons n (neurons n (neurons n r 0) 0) (neurons n t 0))
        (neurons n 13146 0)) f = r + f + 46*n + 13248 := by
  simp only [neuron_count]
  omega

theorem later_columns (G : ℕ) (eps K : ℚ) :
    columns (Q.later size R fit G eps K old leaf) =
      r + f + 46*base d + 13248 :=
  columns_of (xs:=Q.later size R fit G eps K old leaf)
    (inner_size (C7SameNetworkBoot.readerWidth d + d) r f
      (E3RequestWord.request (Q.layout size) 1).1 (E3RequestWord.request_width _ _))

theorem outer_size {m o : ℕ} (h₁ : m = o + 8 * base d + 7 + overhead d)
    (h₂ : o = r + f + 46*base d + 13248) :
    m = r + f + added d := by unfold added;omega

theorem engine_columns (G : ℕ) (eps K : ℚ) :
    columns (Q.engine size R fit G eps K old leaf) = r + f + added d :=
  outer_size (shell_columns P (Q.later size R fit G eps K old leaf))
    ((columns_eq (Q.later size R fit G eps K old leaf)).symm.trans
      (later_columns Q size R fit old leaf G eps K))

end Engine

section Freeze

open Caller
open C7DeployedLayout (Fits)

/-- The only variable programs below the caller are the continuation
and the physical exit row. Their budgets here contain no denominator
and no time-dependent coefficient. -/
structure Arm where
  width : ℕ
  mag : ℕ
  degree : ℕ

structure Budget where
  lower : Arm
  exit : Arm
  after : ℕ
  rate : ℕ
  search : ℕ

/-- A single list of numerical constants, fixed before the depth, the
program and its input are chosen. In particular the returned exponent
does not contain the price of the geometric query series. -/
def Budget.freeze (c : Budget) {P : Plan d a} (Q : PulseSpace P) (size : Q.w = 28) :
    Parameters where
  hidden := c.lower.width + c.exit.width + added d
  mag := magnitude (c.lower.mag + c.exit.mag) (c.lower.width + c.exit.width + added d)
    (fixed P (Q.layout size))
  degree := levels (max c.lower.degree c.exit.degree) (max 10 c.after) 11
  rate := c.rate
  search := c.search
  after := c.after

variable {P : Plan d a} (Q : PulseSpace P) (size : Q.w = 28)
  (R : ReadySlots.Layout p) (fit : Fits d R.base.base)
  (old : List (Group (base d) r)) (leaf : Group (base d) f)
  (c : Budget)

local notation "pool₀" => fixed P (Q.layout size)
local notation "z₀" => c.freeze Q size
local notation "net₀" => Q.engine size R fit G eps (gain eps) old leaf

theorem width_bound {m : ℕ} (pos : 1 ≤ m)
    (left : r ≤ c.lower.width*m) (right : f ≤ c.exit.width*m) (G : ℕ) (eps K : ℚ) :
    columns (Q.engine size R fit G eps K old leaf) ≤ (z₀).hidden*m := by
  rw [engine_columns]
  change _ ≤ (c.lower.width+c.exit.width+added d)*m
  rw [add_mul,add_mul]
  exact Nat.add_le_add (Nat.add_le_add left right) (Nat.le_mul_of_pos_right _ pos)

/-- Conclude on the very next-program matrices. The scalar factor
multiplying the bit length can now use the already determined G.
The two leaf certificates do not assume any outer selector. -/
theorem engine_caller {B₁ B₂ e₁ e₂ : ℕ}
    (hp : 4 ≤ p) (he : 0 < eps) (depth : max 10 old.length = max 10 c.after)
    (width : columns net₀ ≤ (z₀).hidden*p)
    (x : Bill.Caller p G B₁ c.lower.mag e₁ c.lower.degree old)
    (y : Bill.Caller p G B₂ c.exit.mag e₂ c.exit.degree [leaf]) :
    Bill.Caller p G (denominator (B₁*B₂) pool₀ p G eps)
      (z₀).mag (bitRate (e₁+e₂) pool₀ G eps) (z₀).degree net₀ := by
  let k := max c.lower.degree c.exit.degree
  let h := max 10 c.after
  have hk : 9 ≤ k := x.degree.trans (le_max_left ..)
  have hh : 10 ≤ h := le_max_left ..
  have len : old.length ≤ h := (le_max_right ..).trans depth.le
  refine transfer eps pool₀ (z₀).hidden (by omega : 0 < p) x y
    (hk.trans (base_le k h 11)) ?_
  intro t av lower exit
  have ready := engine_ok Q size R fit old leaf av hp he
    (show 3 ≤ k from le_trans (by decide : 3 ≤ 9) hk) hh
    (Rated.start lower len) (exit leaf List.mem_cons_self)
  exact ready.paid (width.trans av.room)

/-- All three static hypotheses of the paper-facing recognition
interface, derived from the two constituent programs. No input, run,
window cutoff or prescribed value of the queried fraction occurs here. -/
theorem assembly {B₁ B₂ e₁ e₂ m : ℕ}
    (hp : 4 ≤ p) (he : 0 < eps) (pos : 1 ≤ m) (room : m ≤ p)
    (depth : max 10 old.length = max 10 c.after)
    (left : r ≤ c.lower.width*m) (right : f ≤ c.exit.width*m)
    (x : Bill.Caller p G B₁ c.lower.mag e₁ c.lower.degree old)
    (y : Bill.Caller p G B₂ c.exit.mag e₂ c.exit.degree [leaf]) :
    (net₀).length = max 10 (z₀).after ∧
    columns net₀ ≤ (z₀).hidden*m ∧
    Bill.Caller p G (denominator (B₁*B₂) pool₀ p G eps)
      (z₀).mag (bitRate (e₁+e₂) pool₀ G eps) (z₀).degree net₀ := by
  have bound := width_bound Q size R fit old leaf c pos left right G eps (gain eps)
  exact ⟨(Q.engine_length size R fit G eps (gain eps) old leaf).trans depth,bound,
    engine_caller Q size R fit old leaf c hp he depth
      (bound.trans (Nat.mul_le_mul_left _ room)) x y⟩

end Freeze

end
end Coconut.G6CallerWeights
