import Coconut.G6DecodeWeights
import Coconut.F4UniformCycle
import Coconut.F4ReciprocalEntry
import Coconut.NativeParallelStore

/-!
# G.6. Price of the non-query continuation

The only variable coefficients entering the three selectors come from
the front program. A single uniform bound on the size of its literals
suffices for the native stack table. The reciprocal branch, the pulse
that starts it and the row advancing the round all have fixed matrices.
The charge for a selector includes its actual masked rows and the
maximum depth of the programs on its two sides.

The list of constants used to form the numerical budget depends on the layout
and the program sizes. Neither the bit price nor the table of actual
literals is used to choose the program sizes.
-/

namespace Coconut.G6ArithmeticWeights

open G6RationalDecoder G6CallerWeights
open G2CaptureResidual (bits)
open Groups (Group)
open F4UniformMomentRun
open F4FixedFeedbackSchedule.SelectGroup (neurons neuron_count)
open C7R9Tap (base)

noncomputable section
set_option maxRecDepth 12000
set_option maxHeartbeats 1250000

variable {s : Scale} {n r k u v w q p m G L H D a e d f h j W : ℕ}

section StackProgram

/-- Use one denominator for all three compiled matrices of the stack
machine, including all unselected control states. -/
theorem stack_coeff {x : ℚ} {B C : ℕ} (pos : 0 < D)
    (hd : D ∣ s.D) (hb : Nat.clog 2 C * bits p G ≤ s.b)
    (z : ParallelStore.Represented D B x) (bound : |x| ≤ (C:ℚ)) :
    Coeff s 9 x := by
  obtain ⟨y,hy,_⟩ := z
  have hC : C ≤ 2^s.b := (Nat.le_pow_clog (by decide : 1<2) C).trans
    (Nat.pow_le_pow_right (by decide)
      ((Nat.le_mul_of_pos_right _ (Bill.oneW p G)).trans hb))
  have cap : (C:ℚ) ≤ 2^s.b := by exact_mod_cast hC
  apply Coeff.mono (k:=1) _ (by decide)
  exact ⟨by rw [pow_one];exact (Coeff.of_int pos ⟨y,hy⟩).trans hd,
    by rw [Nat.mul_one];exact bound.trans cap⟩

theorem stack_table (T : ParallelStore.Table q m k) (short : ParallelStore.Short T H)
    (cost : H ≤ L*bits p G) :
    Bill.Caller p G (ParallelStore.common m H) (Nat.clog 2 (ParallelStore.cap q m k))
      (ParallelStore.bits q m k L) 9 (ParallelStore.bundle T) := by
  obtain ⟨pos,price,_,law⟩ := ParallelStore.family T short (Bill.oneW p G) cost
  refine ⟨pos,le_rfl,price,?_⟩
  intro t hd hb g hg
  obtain ⟨b,A,C,V⟩ := law g hg
  exact ⟨fun i j => stack_coeff pos hd hb (A i j) (b.a i j),
    fun i j => stack_coeff pos hd hb (C i j) (b.c i j),
    fun i j => stack_coeff pos hd hb (V i j) (b.d i j)⟩

end StackProgram

section Relocation
open F4FixedFeedbackSchedule
open private F4FixedFeedbackSchedule.injectRows F4FixedFeedbackSchedule.injectRows_at
  F4FixedFeedbackSchedule.injectRows_outside from Coconut.F4FixedFeedbackSchedule

theorem form_injection (port : Fin u ↪ Fin v) {x : Fin u → ℚ} (a : Form s k x) :
    Form s k (F4FixedFeedbackSchedule.injectRows port x) := by
  intro j
  by_cases hj : ∃ i, port i = j
  · obtain ⟨i,rfl⟩ := hj
    rw [F4FixedFeedbackSchedule.injectRows_at]
    exact a i
  · rw [F4FixedFeedbackSchedule.injectRows_outside _ _ (not_exists.mp hj)]
    exact Coeff.zero _ _

theorem row_injection (port : Fin u ↪ Fin v) {x : Fin u → Fin w → ℚ}
    (a : ∀ i, Form s k (x i)) (i : Fin v) :
    Form s k (F4FixedFeedbackSchedule.injectRows port x i) := by
  by_cases hi : ∃ j, port j = i
  · obtain ⟨j,rfl⟩ := hi
    rw [F4FixedFeedbackSchedule.injectRows_at]
    exact a j
  · rw [F4FixedFeedbackSchedule.injectRows_outside _ _ (not_exists.mp hi)]
    exact Form.zero

theorem embed (port : Fin n ↪ Fin u) (ff : Fin r ↪ Fin v)
    {g : Group n r} (a : GroupOK s k g) :
    GroupOK s (k+2) (extendGroup port ff g) := by
  refine ⟨fun i => ?_,fun i => ?_,fun i => ?_⟩
  · exact Form.add (Form.basis i)
      (row_injection port (fun j => form_injection port ((a.A j).sub (Form.basis j))) i)
  · exact (row_injection ff (fun j => form_injection port (a.C j)) i).mono (by omega)
  · exact (row_injection port (fun j => form_injection ff (a.D j)) i).mono (by omega)

theorem relocate (port : Fin n ↪ Fin u) (ff : Fin r ↪ Fin v)
    {xs : List (Group n r)} (x : Bill.Caller p G D a e k xs) :
    Bill.Caller p G D a e (k+2) (extendGroups port ff xs) := by
  refine ⟨x.pos,x.degree.trans (by omega),x.price,?_⟩
  intro t hd hb g hg
  obtain ⟨h,hin,rfl⟩ := List.mem_map.mp hg
  exact embed port ff (x.localRows _ hd hb h hin)

end Relocation

section Branches

/-- Only matrices from the fixed branches enter this finite set. -/
def bank (localCode : List (Group n f)) (next : Group n 2) (start : Group n 0) :=
  Bank.pool localCode ∪ Bank.pool [next] ∪ Bank.pool [start]

def fee (e : ℕ) (E : Finset ℚ) := e + Nat.clog 2 (Bank.denom E)

def allowance (a W : ℕ) (E : Finset ℚ) :=
  a + Bank.width E + Nat.clog 2 W + 1

theorem fee_bound {E : Finset ℚ} (price : D ≤ 2^(e * bits p G)) :
    D * Bank.denom E ≤ 2^(fee e E * bits p G) := by
  unfold fee
  rw [Nat.add_mul,pow_add]
  exact Nat.mul_le_mul price ((Nat.le_pow_clog (by decide : 1<2) _).trans
    (Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_right _ (Bill.oneW p G))))

theorem available {E : Finset ℚ} (mag : allowance a W E * bits p G ≤ s.b) :
    a * bits p G ≤ s.b ∧ Bank.width E ≤ s.b ∧ W*p ≤ 2^s.b := by
  have ha := Nat.le_mul_of_pos_right (Bank.width E) (Bill.oneW p G)
  have hw := Nat.le_mul_of_pos_right (Nat.clog 2 W) (Bill.oneW p G)
  unfold allowance at mag
  simp only [Nat.add_mul,one_mul] at mag
  refine ⟨by omega,by omega,?_⟩
  have small : p ≤ 2^bits p G :=
    (Nat.le_mul_of_pos_left _ (by decide : 0<2)).trans (Bill.twice p G)
  have bound := Nat.mul_le_mul (Nat.le_pow_clog (by decide : 1<2) W) small
  rw [← pow_add] at bound
  exact bound.trans (Nat.pow_le_pow_right (by decide) (by omega))

/-- The three choices select the entering pulse, the reciprocal, and
the transition to the next round or the decoder. -/
def extra (n f : ℕ) := 6*n + f + 2

private theorem triple_width (n r f : ℕ) :
    neurons n (neurons n (neurons n r 2) f) 0 = r + extra n f := by
  simp only [neuron_count,extra]
  omega

theorem branch_size (c a₃ a₄ a₅ : Fin n) (xs : List (Group n r))
    (ys : List (Group n f)) (next : Group n 2) (start : Group n 0) :
    columns (Router.combine c a₃
      (Router.combine c a₄ (Router.combine c a₅ xs [next]) ys) [start]) =
      r + extra n f :=
  columns_of (triple_width n r f)

theorem branches (c a₃ a₄ a₅ : Fin n) (xs : List (Group n r))
    (ys : List (Group n f)) (next : Group n 2) (start : Group n 0)
    (x : Bill.Caller p G D a e k xs)
    (len : xs.length ≤ h) (other : ys.length ≤ h) (one : 1 ≤ h)
    (cost : r + extra n f ≤ W*p) :
    let E := bank ys next start
    Bill.Caller p G (D*Bank.denom E) (allowance a W E) (fee e E) (levels k h 3)
      (Router.combine c a₃
        (Router.combine c a₄ (Router.combine c a₅ xs [next]) ys) [start]) := by
  intro E
  refine ⟨Nat.mul_pos x.pos (Bank.positive _),x.degree.trans (base_le ..),
    fee_bound x.price,?_⟩
  intro t hd hb
  obtain ⟨low,baseCost,cap⟩ := available hb
  have fixedRows {u : ℕ} (ls : List (Group n u)) (hh : ls.length ≤ h)
      (inc : Bank.pool ls ⊆ E) : Rated t k h ls := by
    have a : Rows t 1 ls := Bank.rows (fun _ z =>
      Bank.from_fixed (dvd_trans (dvd_mul_left ..) hd) baseCost (inc z))
    exact Rated.start (a.mono ((by decide : 1 ≤ 9).trans x.degree)) hh
  have move : Rated t k h [next] :=
    fixedRows _ one (Finset.subset_union_right.trans Finset.subset_union_left)
  have localCost := fixedRows ys other
    (Finset.subset_union_left.trans Finset.subset_union_left)
  have enter := fixedRows [start] one Finset.subset_union_right
  have left := Rated.start (x.localRows t (dvd_trans (dvd_mul_right ..) hd) low) len
  have first : Rated t (levels k h 1) h (Router.combine c a₅ xs [next]) :=
    left.combine move c a₅
  have second := first.join (localCost.raise (base_le ..)) c a₄
  exact (second.join (enter.raise (base_le ..)) c a₃).paid
    ((branch_size c a₃ a₄ a₅ xs ys next start).le.trans (cost.trans cap))

end Branches

section Cost
def lower (n f : ℕ) (E : Finset ℚ) (x : Arm) (after : ℕ) : Arm where
  width := x.width + extra n f
  mag := allowance x.mag (x.width + extra n f) E
  degree := levels x.degree (max 10 after) 3

theorem scaled_width (x : Arm) (h : 1 ≤ m) (hr : r ≤ x.width*m) :
    r + extra n f ≤ (x.width + extra n f)*m := by
  rw [add_mul]
  exact Nat.add_le_add hr (Nat.le_mul_of_pos_right _ h)

theorem length_eq (c a₃ a₄ a₅ : Fin n) (xs : List (Group n r))
    (ys : List (Group n f)) (next : Group n 2) (start : Group n 0)
    (front : max 10 xs.length = max 10 h) :
    max 10 (Router.combine c a₃
      (Router.combine c a₄ (Router.combine c a₅ xs [next]) ys) [start]).length =
      max 10 (max h ys.length) := by
  simp only [Router.depth,List.length_singleton]
  omega

/-- Input to the existing decoder and query price proof. The factor on
the number of machine branches is fixed before choosing the machine. -/
theorem computed (c a₃ a₄ a₅ : Fin n) (xs : List (Group n r))
    (ys : List (Group n f)) (next : Group n 2) (start : Group n 0)
    (x : Arm) (h : ℕ) (positive : 1 ≤ m) (fit : m ≤ p)
    (front : max 10 xs.length = max 10 h) (wide : r ≤ x.width*m)
    (price : Bill.Caller p G D x.mag e x.degree xs) :
    let E := bank ys next start
    let depth := max h ys.length
    let lo := lower n f E x depth
    let old := Router.combine c a₃
      (Router.combine c a₄ (Router.combine c a₅ xs [next]) ys) [start]
    max 10 old.length = max 10 depth ∧ columns old ≤ lo.width*m ∧
    Bill.Caller p G (D*Bank.denom E) lo.mag (fee e E) lo.degree old := by
  intro E depth lo old
  have w := scaled_width (n:=n) (f:=f) x positive wide
  have eq := branch_size c a₃ a₄ a₅ xs ys next start
  have hf : xs.length ≤ max 10 depth :=
    ((le_max_right ..).trans_eq front).trans (max_le_max le_rfl (le_max_left ..))
  have ht : ys.length ≤ max 10 depth := (le_max_right ..).trans (le_max_right ..)
  exact ⟨length_eq c a₃ a₄ a₅ xs ys next start front,eq.le.trans w,
    branches c a₃ a₄ a₅ xs ys next start price hf ht
      (le_trans (by decide : 1 ≤ 10) (le_max_left ..)) (w.trans (Nat.mul_le_mul_left _ fit))⟩

end Cost

section AddBranch

/-- Price an additional fixed selector on either side of a variable
program. Only the fixed list contributes to the extra finite pool. -/
def extendArm (x : Arm) (h : ℕ) (ys : List (Group n f)) : Arm where
  width := x.width + f + 2*n
  mag := allowance x.mag (x.width+f+2*n) (Bank.pool ys)
  degree := levels x.degree (max 10 (max h ys.length)) 1

def Bound (x : Arm) (h m p G D e : ℕ) (xs : List (Group n r)) :=
  max 10 xs.length = max 10 h ∧ columns xs ≤ x.width*m ∧
    Bill.Caller p G D x.mag e x.degree xs

def stackArm (q m k : ℕ) : Arm :=
  ⟨C7R6StackTable.hidden q m k, Nat.clog 2 (ParallelStore.cap q m k), 11⟩

/-- The control and stack capacities determine the arm before its
literal values are supplied. The costed list is the three physical
groups placed in the caller's own vector. -/
theorem placed {b : ℕ} (port : Fin (C7R6StackTable.width q m k) ↪ Fin n)
    (T : ParallelStore.Table q m k) (one : 1 ≤ b)
    (short : ParallelStore.Short T H) (cost : H ≤ L*bits p G) :
    Bound (stackArm q m k) 3 b p G (ParallelStore.common m H)
      (ParallelStore.bits q m k L) (Bus.Wide.place port (ParallelStore.bundle T)) :=
  ⟨rfl,Nat.le_mul_of_pos_right _ one,
    relocate port (Function.Embedding.refl _) (stack_table T short cost)⟩

theorem placed_height {b : ℕ} (port : Fin (C7R6StackTable.width q m k) ↪ Fin n)
    (T : ParallelStore.Table q m k) (one : 1 ≤ b)
    (cost : ParallelStore.height T ≤ L*bits p G) :
    Bound (stackArm q m k) 3 b p G (ParallelStore.common m (ParallelStore.height T))
      (ParallelStore.bits q m k L) (Bus.Wide.place port (ParallelStore.bundle T)) :=
  placed port T one (ParallelStore.short T) cost

theorem selected (c flag : Fin n) (xs : List (Group n r)) (ys : List (Group n f))
    (x : Arm) (h : ℕ) (positive : 1 ≤ m) (fit : m ≤ p) (body : Bound x h m p G D e xs) :
    let y := extendArm x h ys
    let d := max h ys.length
    let F := Bank.pool ys
    Bound y d m p G (D*Bank.denom F) (fee e F) (Router.combine c flag xs ys) ∧
    Bound y d m p G (D*Bank.denom F) (fee e F) (Router.combine c flag ys xs) := by
  intro y d F
  obtain ⟨len,wide,price⟩ := body
  change r ≤ x.width*m at wide
  have wd : r+f+2*n ≤ (x.width+f+2*n)*m := by
    rw [Nat.add_mul,Nat.add_mul]
    exact Nat.add_le_add (Nat.add_le_add wide (Nat.le_mul_of_pos_right _ positive))
      (Nat.le_mul_of_pos_right _ positive)
  have hl : xs.length ≤ max 10 d :=
    ((le_max_right ..).trans_eq len).trans (max_le_max le_rfl (le_max_left ..))
  have hr : ys.length ≤ max 10 d := (le_max_right ..).trans (le_max_right ..)
  have cf (s : Scale) (hd : D*Bank.denom F ∣ s.D)
      (hb : y.mag*bits p G ≤ s.b) :
      Rated s x.degree (max 10 d) xs ∧ Rated s x.degree (max 10 d) ys ∧
        (x.width+f+2*n)*p ≤ 2^s.b := by
    obtain ⟨old,fixed,cap⟩ := available (a:=x.mag) (W:=x.width+f+2*n) (E:=F) hb
    have rows : Rows s 1 ys :=
      Bank.rows (fun _ a => Bank.from_fixed (dvd_trans (dvd_mul_left ..) hd) fixed a)
    exact ⟨Rated.start (price.localRows _ (dvd_trans (dvd_mul_right ..) hd) old) hl,
      Rated.start (rows.mono ((by decide : 1 ≤ 9).trans price.degree)) hr,cap⟩
  have pd : 9 ≤ y.degree := price.degree.trans (base_le ..)
  have raw := Nat.mul_pos price.pos (Bank.positive F)
  have cost := fee_bound (E:=F) price.price
  have total : r+f+2*n ≤ (x.width+f+2*n)*p := wd.trans (Nat.mul_le_mul_left _ fit)
  have alt : f+r+2*n = r+f+2*n := by rw [Nat.add_comm f r]
  constructor
  · refine ⟨?_,(combine_columns c flag xs ys).le.trans wd,raw,pd,cost,?_⟩
    · rw [Router.depth]
      unfold d
      omega
    intro s hd hb
    obtain ⟨a,b,t⟩ := cf s hd hb
    exact (a.combine b c flag).paid ((combine_columns c flag xs ys).le.trans (total.trans t))
  · refine ⟨?_,(combine_columns c flag ys xs).le.trans (alt.le.trans wd),raw,pd,cost,?_⟩
    · rw [Router.depth]
      unfold d
      omega
    intro s hd hb
    obtain ⟨a,b,t⟩ := cf s hd hb
    exact (b.combine a c flag).paid
      ((combine_columns c flag ys xs).le.trans (alt.le.trans (total.trans t)))

end AddBranch

section Front
open Caller
open C7R9ReadyLayout (fixedSlot)
variable {P : Caller.Plan d G3SetupTape.a} (Q : Caller.PulseSpace P)
  (i : Caller.Idx P) (setup : List (Group (base d) f))
  (coef : List (Group (base d) r)) (x : Arm) (h : ℕ)

def firstRows := Router.combine (fixedSlot d 0) (phase P 0) setup (Q.initRows i)

/-- The very same setup and unary countdown that precede the first
coefficient call. A constant setup can be priced before choosing p. -/
theorem front (positive : 1 ≤ m) (fit : m ≤ p)
    (body : Bound x h m p G D e coef) :
    let ys := firstRows Q i setup
    let F := Bank.pool ys
    Bound (extendArm x h ys) (max h ys.length) m p G (D*Bank.denom F) (fee e F)
      (Q.frontRows₀ i setup coef) :=
  (selected (fixedSlot d 0) (phase P 6) coef (firstRows Q i setup) x h positive fit body).2

end Front

section Physical
open C7R9ReadyLayout (fixedSlot)
open C7DeployedLayout (Fits Shape)
open G2DeployedParameters (gain)
open NoPEPostload145 NoPEPostloadRoundedRun
open Caller

variable {P : Caller.Plan d G3SetupTape.a} (Q : Caller.PulseSpace P) (i : Caller.Idx P)
  {b : ℕ} (slot : Fin b ↪ Fin (base d)) (ar : List (Group b f)) (stop initial : Fin b)
  (xs : List (Group (base d) r)) (x : Arm) (depth : ℕ)

local notation "ys₀" => Successor.finish slot ar stop (phase P 4) (phase P 5)
local notation "start₀" => Q.launch (slot initial)
local notation "step₀" => Q.advanceGroup i
local notation "old₀" => Q.ordinary slot ar stop initial xs i
local notation "bank₀" => bank ys₀ step₀ start₀
local notation "depth₀" => max depth (ar.length+1)
local notation "lo₀" => lower (base d) f bank₀ x depth₀

theorem finish_length : (ys₀).length = ar.length+1 := by
  simp only [Successor.finish,Bus.Wide.place,F4FixedFeedbackSchedule.extendGroups,
    List.length_map,List.length_append,List.length_singleton]

theorem ordinary_price (positive : 1 ≤ m) (fit : m ≤ p)
    (front : max 10 xs.length = max 10 depth) (wide : r ≤ x.width*m)
    (price : Bill.Caller p G D x.mag e x.degree xs) :
    max 10 (old₀).length = max 10 depth₀ ∧ columns old₀ ≤ (lo₀).width*m ∧
      Bill.Caller p G (D*Bank.denom bank₀) (lo₀).mag (fee e bank₀) (lo₀).degree old₀ := by
  have h := computed (fixedSlot d 0) (phase P 3) (phase P 4) (phase P 5)
    xs ys₀ step₀ start₀ x depth positive fit front wide price
  dsimp only at h
  rw [finish_length] at h
  exact h

variable (size : Q.w = 28) (R : ReadySlots.Layout p) (fit : Fits d R.base.base)
  (rate search : ℕ) {eps : ℚ}
local notation "z₀" => Budget.freeze (G6DecodeWeights.budget Q lo₀ depth₀ rate search) Q size
local notation "layout₀" => G6DecodeWeights.layout Q
local notation "engine₀" => Q.engine size R fit G eps (gain eps) old₀ (G6DecodeWeights.leaf Q m)
local notation "fixed₀" => G6CallerWeights.fixed P (Q.layout size)

-- Pass the whole price certificate through the decoder before specializing
-- the three nested selector widths or computing their finite weight pool.
private theorem engine_from_bound {w : ℕ} (old : List (Group (base d) w))
    (lo : Arm) (height : ℕ) (hq : 1 ≤ q) (hm : 2 ≤ m) (he : 0 < eps)
    (square : p = G6DecoderSize.half d
      (G2WaitCommit.readyShape (Shape.forStates (max 1 q) (le_max_left _ _))
        (MachineCircuit.width q m)))
    (cost : Bound lo height (MachineCircuit.branches q m) p G D e old) :
    let params := Budget.freeze (G6DecodeWeights.budget Q lo height rate search) Q size
    let net := Q.engine size R fit G eps (gain eps) old (G6DecodeWeights.leaf Q m)
    net.length = max 10 params.after ∧ columns net ≤ params.hidden * MachineCircuit.branches q m ∧
    Bill.Caller p G (denominator (D * G6DecodeWeights.grid layout₀ m) fixed₀ p G eps)
      params.mag (bitRate (e + G6DecodeWeights.rate layout₀) fixed₀ G eps) params.degree net :=
  G6DecodeWeights.assembled Q size R fit old lo height rate search hq hm he square
    cost.1 cost.2.1 cost.2.2

theorem engine (hq : 1 ≤ q) (hm : 2 ≤ m) (he : 0 < eps)
    (square : p = G6DecoderSize.half d
      (G2WaitCommit.readyShape (Shape.forStates (max 1 q) (le_max_left _ _))
        (MachineCircuit.width q m)))
    (len : max 10 xs.length = max 10 depth)
    (wide : r ≤ x.width * MachineCircuit.branches q m)
    (price : Bill.Caller p G D x.mag e x.degree xs) :
    (engine₀).length = max 10 (z₀).after ∧
    columns engine₀ ≤ (z₀).hidden * MachineCircuit.branches q m ∧
    Bill.Caller p G
      (denominator (D * Bank.denom bank₀ * G6DecodeWeights.grid layout₀ m) fixed₀ p G eps)
      (z₀).mag (bitRate (fee e bank₀ + G6DecodeWeights.rate layout₀) fixed₀ G eps)
      (z₀).degree engine₀ := by
  obtain ⟨_,pos,cap,_⟩ := G6DecodeWeights.room hq hm square
  exact engine_from_bound (D := D*Bank.denom bank₀) (e := fee e bank₀)
    Q size R fit rate search old₀ lo₀ depth₀ hq hm he square
    (ordinary_price Q i slot ar stop initial xs x depth pos cap len wide price)

end Physical

section Installed

open Caller
open Reciprocal (addr)

variable {P : Caller.Plan d G3SetupTape.a} (Q : Caller.PulseSpace P)
  (i : Caller.Idx P) (xs : List (Group (base d) r)) (x : Arm) (h : ℕ)

def reciprocal := Reciprocal.table F4ReciprocalEntry.s F4ReciprocalEntry.F
  F4ReciprocalEntry.T F4ReciprocalEntry.Q F4ReciprocalEntry.g

def startPC := addr (F4ReciprocalEntry.e (.pc .start))
def stopPC := addr (F4ReciprocalEntry.F (.pc 13))

local notation "slot₀" => F4ReciprocalEntry.space Q
local notation "next₀" => Q.advanceGroup i
local notation "pulse₀" => Q.launch (slot₀ startPC)

def fixedArm := Successor.finish slot₀ reciprocal stopPC (phase P 4) (phase P 5)

def localPool := bank (fixedArm Q) next₀ pulse₀

def depthOf (h : ℕ) := max h (reciprocal.length+1)

/-- All quantities used here are fixed before the machine, the word,
and the precision-dependent stack literals are chosen. -/
def lowerArm := lower (base d) (columns reciprocal) (localPool Q i) x (depthOf h)

-- Check the equality of the three projections while the reciprocal width
-- is still a variable. The closed table supplies all three equalities by rfl.
private theorem installed_at {b f : ℕ} (slot : Fin b ↪ Fin (base d))
    (ar : List (Group b f)) (stop initial : Fin b)
    (pool : Finset ℚ) (height : ℕ) (lo : Arm)
    (pool_eq : pool = bank (Successor.finish slot ar stop (phase P 4) (phase P 5))
      (Q.advanceGroup i) (Q.launch (slot initial)))
    (height_eq : height = max h (ar.length+1))
    (lo_eq : lo = lower (base d) (columns ar) pool x height)
    (positive : 1 ≤ m) (fit : m ≤ p) (len : max 10 xs.length = max 10 h)
    (wide : r ≤ x.width*m) (price : Bill.Caller p G D x.mag e x.degree xs) :
    let old := Q.ordinary slot ar stop initial xs i
    max 10 old.length = max 10 height ∧ columns old ≤ lo.width*m ∧
    Bill.Caller p G (D * Bank.denom pool) lo.mag (fee e pool) lo.degree old := by
  subst lo
  subst height
  subst pool
  exact ordinary_price Q i slot ar stop initial xs x h positive fit len wide price

theorem installed (positive : 1 ≤ m) (fit : m ≤ p)
    (len : max 10 xs.length = max 10 h)
    (wide : r ≤ x.width*m)
    (price : Bill.Caller p G D x.mag e x.degree xs) :
    let old := Q.ordinary slot₀ reciprocal stopPC startPC xs i
    let lo := lowerArm Q i x h
    max 10 old.length = max 10 (depthOf h) ∧ columns old ≤ lo.width*m ∧
    Bill.Caller p G (D * Bank.denom (localPool Q i))
      lo.mag (fee e (localPool Q i)) lo.degree old :=
  installed_at Q i xs x h slot₀ reciprocal stopPC startPC
    (localPool Q i) (depthOf h) (lowerArm Q i x h) rfl rfl rfl positive fit len wide price

end Installed
end
end Coconut.G6ArithmeticWeights
