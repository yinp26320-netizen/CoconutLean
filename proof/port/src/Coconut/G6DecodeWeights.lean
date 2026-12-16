import Coconut.G6CallerWeights

/-!
# G.6. The price of the F.6 exit branch

All parameters below are attached to the same physical leaf used by the
counter tape. Its ambient dimension and slot assignment are fixed before
choosing the source machine. The alphabet size `m` already includes the
two input symbols. There is no dependence on the source word.

The only varying entries before selection are the two UPDATE rows for
the right stack. Factor these rows through a constant matrix. The index
zero in that constant matrix is only an algebraic reference point, never
an alphabet used for simulating a machine.
-/

namespace Coconut.G6DecodeWeights
open G6RationalDecoder G6CallerWeights
open F6PhysicalDecodeEntry
open F6PhysicalDecodeEntry.CounterTape
open F4FixedFeedbackSchedule.SelectGroup (neurons neuron_count select boxBudget)
open Groups (Group)
open G2CaptureResidual (bits)

noncomputable section
set_option maxRecDepth 12000
set_option maxHeartbeats 1000000
variable {s : Scale} {n r t m p q G k l d : ℕ}

section Arms

theorem reciprocal_factor (m : ℕ) :
    (2*(m:ℚ)+2)⁻¹ = (1 / ((m+1:ℕ):ℚ)) * (2*(0:ℕ)+2:ℚ)⁻¹ := by
  push_cast
  rw [show 2*(m:ℚ)+2 = 2*((m:ℚ)+1) by ring]
  simp only [mul_inv_rev,one_div,mul_zero,zero_add]

/-- One new factor suffices however many UPDATE occurrences are present. -/
theorem wire_factor (op : PC) (j : Cell) (m : ℕ) :
    wire ports m op j = wire ports 0 op j ∨
    wire ports m op j = ((1/((m+1:ℕ):ℚ)) • (wire ports 0 op j).1,
      (wire ports 0 op j).2) := by
  cases j
  case right =>
    cases op
    case update b =>
      right
      simp only [wire,ar,Prod.mk.injEq,and_true,smul_smul]
      rw [reciprocal_factor m]
    all_goals exact Or.inl rfl
  all_goals exact Or.inl rfl

theorem arm_ok {op : PC} (h : GroupOK s 1 (arm ports 0 op))
    (div : m+1 ∣ s.D) : GroupOK s 2 (arm ports m op) := by
  have num := Coeff.reciprocal div (Nat.succ_pos m)
  constructor
  · intro i
    have initial := h.A i
    simp only [arm,put] at initial ⊢
    by_cases hit : ∃ c, slot ports c = i
    · rw [dif_pos hit] at initial ⊢
      rcases wire_factor op hit.choose m with eq|eq
      · rw [eq]
        exact initial.mono (by decide)
      · rw [eq]
        exact Form.smul num initial
    · rw [dif_neg hit] at initial ⊢
      exact initial.mono (by decide)
  · exact h.C.mono (by decide)
  · intro i
    have initial := h.D i
    simp only [arm,put] at initial ⊢
    by_cases hit : ∃ c, slot ports c = i
    · rw [dif_pos hit] at initial ⊢
      rcases wire_factor op hit.choose m with eq|eq <;> rw [eq] <;>
        exact initial.mono (by decide)
    · rw [dif_neg hit] at initial ⊢
      exact initial.mono (by decide)

/-- The physical selectors charge their real box budgets, computed from
both operands, including the rows not selected on this step. -/
theorem selected_group {g : Group n r} {j : Group n t} {R : ℚ}
    (u v : Fin n) (g₀ : GroupOK s k g) (j₀ : GroupOK s k j)
    (hn : n ≤ 2^s.b) (hr : r ≤ 2^s.b) (ht : t ≤ 2^s.b)
    (hradius : Coeff s l R) :
    GroupOK s (k+4+l+2) (select g j u v (boxBudget g j R)) :=
  G5SetupWeights.selector g₀ j₀ u v
    (G5SetupWeights.guardCoeff g₀ j₀ hn hr ht hradius) (by omega)

def controlWidth : ℕ := 4+2*484

theorem pick_size (m : ℕ) (cs : List PC) :
    (pick ports m 2 cs).1 = controlWidth * cs.length := by
  induction cs with
  | nil => simp only [pick,List.length_nil,mul_zero]
  | cons i is ih =>
    rw [pick,List.length_cons,Nat.mul_succ]
    change neurons 484 (pick ports m 2 is).1 4 = _
    rw [neuron_count,ih]
    unfold controlWidth
    omega

theorem pick_ok (m : ℕ) (cs : List PC)
    (hs : ∀ i ∈ cs, GroupOK s 1 (arm ports 0 i))
    (div : m+1 ∣ s.D) (space : 484 ≤ 2^s.b)
    (size : controlWidth * cs.length ≤ 2^s.b) :
    GroupOK s (2+7*cs.length) (pick ports m 2 cs).2 := by
  induction cs with
  | nil => exact ⟨fun i => Form.basis i,ArrayOK.zero,ArrayOK.zero⟩
  | cons i is ih =>
    rw [List.length_cons,Nat.mul_succ] at size
    have sub : controlWidth * is.length ≤ 2^s.b := (Nat.le_add_right ..).trans size
    have prev := ih (fun j hj => hs _ (List.mem_cons_of_mem _ hj)) sub
    have cur := (arm_ok (hs i List.mem_cons_self) div).mono (Nat.le_add_right 2 (7*is.length))
    have hr : (pick ports m 2 is).1 ≤ 2^s.b := by rw [pick_size];exact sub
    have rad : Coeff s 1 2 := by simpa using Coeff.small (s:=s) (n:=2) (by omega)
    rw [List.length_cons,show 2+7*(is.length+1) = 2+7*is.length+4+1+2 by omega,pick]
    exact selected_group _ _ prev cur space hr (by omega) rad

end Arms

section Mount

variable (F : Plan n)

theorem input_ok (i : Fin 484) : Form s 0 (inputRow F i) := by
  simp only [inputRow,put]
  split_ifs <;> first | exact Form.basis _ | exact Form.zero

theorem pull_ok (size : 484 ≤ 2^s.b) {w : Row 484} (hw : Form s k w) :
    Form s (k+1) (pull F w) := by
  unfold pull
  apply Form.sumFin size
  exact fun i => Form.smul (hw i) (input_ok F i)

/-- The ambient row may merge several template columns. The sum
estimate uses all 484 template coordinates, not just the live ones. -/
theorem mount_ok {g : Group 484 r} (size : 484 ≤ 2^s.b) (ok : GroupOK s k g) :
    GroupOK s (k+1) (mount F g) := by
  constructor
  · intro i
    simp only [mount,write,setCells]
    split
    · exact pull_ok F size (ok.A _)
    · exact Form.basis _
  · intro j
    exact pull_ok F size (ok.C j)
  · intro i
    simp only [mount,write,setCells]
    split
    · exact (ok.D _).mono (Nat.le_succ _)
    · exact Form.zero

/-- The inactive inner alternative on the decode branch. The outer
completion selector already dispatches to the actual active program. -/
def unused (n : ℕ) : Block n := ⟨0,⟨0,0,0⟩⟩
def exitBlock (F : Plan n) (m : ℕ) := route F m (unused n) (request F)

theorem fork_size (u v : Fin n) (R : ℚ) (x y : Block n) :
    (fork u v R x y).1 = x.1+y.1+2*n :=
  neuron_count ..

theorem counter_size (P : Pins n) (R : ℚ) : (program P R).1 = 36+10*n := by
  simp only [program,fork,neuron_count]
  omega

def placed (F : Plan n) (g : Block 484) : Block n := ⟨g.1,mount F g.2⟩

theorem installed_placed (m : ℕ) : installed F m = placed F (pick ports m 2 ops) := rfl

theorem placed_size (g : Block 484) : (placed F g).1 = g.1 := rfl

theorem installed_size (m : ℕ) : (installed F m).1 = 8748 := by
  rw [installed_placed,placed_size,pick_size]
  decide

theorem decoder_size (m : ℕ) : (decoder F m).1 = 8784+16*n := by
  simp only [decoder,fork_size,counter_size,installed_size,launch,release]
  omega

/-- Neither side of this equality has an input-length bound. -/
def width (n : ℕ) := 8784+20*n

theorem exit_size (m : ℕ) : (exitBlock F m).1 = width n := by
  simp only [exitBlock,route,fork_size,decoder_size,unused,request,width]
  omega

end Mount

/-- A fixed arm pays for all its rows when the actual width is large
enough. A selector consumes the condition for both children at once. -/
def Bound (s : Scale) (k : ℕ) (b : Block n) : Prop :=
  b.1 ≤ 2^s.b → GroupOK s k b.2

namespace Bound

variable {x y : Block n}

theorem mono (h : Bound s k x) (le : k ≤ l) : Bound s l x :=
  fun size => (h size).mono le

theorem fixed (ok : GroupOK s k x.2) : Bound s k x := fun _ => ok

theorem pair (h : Bound s k x) (g : Bound s k y) (u v : Fin n) :
    Bound s (k+6) (fork u v 1 x y) := by
  intro cap
  rw [fork_size] at cap
  have hx : x.1 ≤ 2^s.b := by omega
  have hy : y.1 ≤ 2^s.b := by omega
  have hn : n ≤ 2^s.b := by omega
  exact selected_group u v (h hx) (g hy) hn hx hy (Coeff.one s 0)

end Bound

section Resident

variable (F : Plan n)

/-- The arm templates, unary count program, launch and release flags
and the request to commit. All are fixed before choosing the alphabet. -/
def originals := ops.map (arm ports 0)
def linear (F : Plan n) : List (Group n 0) := [(launch F).2,(release F).2,(request F).2]
def coefficients (F : Plan n) :=
  Bank.pool originals ∪ Bank.coeffs (program (pins F) 1).2 ∪ Bank.pool (linear F)

structure Context (s : Scale) (F : Plan n) (m : ℕ) : Prop where
  fixed : ∀ x ∈ coefficients F, Coeff s 1 x
  factor : m+1 ∣ s.D
  large : width n ≤ 2^s.b

variable {F}

theorem Context.original (c : Context s F m) (i : PC) (hi : i ∈ ops) :
    GroupOK s 1 (arm ports 0 i) := by
  have h : Rows s 1 originals := Bank.rows fun _ e =>
    c.fixed _ (Finset.mem_union_left _ (Finset.mem_union_left _ e))
  exact h _ (List.mem_map.mpr ⟨i,hi,rfl⟩)

theorem Context.counter (c : Context s F m) : Bound s 1 (program (pins F) 1) :=
  Bound.fixed (Bank.group fun _ e =>
    c.fixed _ (Finset.mem_union_left _ (Finset.mem_union_right _ e)))

theorem Context.operations (c : Context s F m) :
    Bound s 1 (launch F) ∧ Bound s 1 (release F) ∧ Bound s 1 (request F) := by
  have list : Rows s 1 (linear F) := Bank.rows fun _ e =>
    c.fixed _ (Finset.mem_union_right _ e)
  exact ⟨Bound.fixed (list _ List.mem_cons_self),
    Bound.fixed (list _ (List.mem_cons_of_mem _ List.mem_cons_self)),
    Bound.fixed (list _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))⟩

theorem mounted (F : Plan n) (x : Block 484)
    (h : 484 ≤ 2^s.b) (u : GroupOK s k x.2) : Bound s (k+1) (placed F x) :=
  Bound.fixed (mount_ok F h u)

/-- The bound includes all nine internal selectors over the 484-slot
template, followed by the pullback to the caller. -/
theorem Context.embedded (c : Context s F m) : Bound s 66 (installed F m) := by
  have hi : 8748 ≤ 2^s.b :=
    (show 8748 ≤ width n by unfold width;omega).trans c.large
  have h : 484 ≤ 2^s.b := (by decide : 484 ≤ 8748).trans hi
  have sel := pick_ok m ops c.original c.factor h hi
  rw [installed_placed]
  exact mounted F (pick ports m 2 ops) h sel

theorem Context.decoding (c : Context s F m) : Bound s 78 (decoder F m) := by
  obtain ⟨init,done,_⟩ := c.operations
  unfold decoder
  exact ((c.counter.mono (by decide : 1 ≤ 66)).pair (init.mono (by decide)) _ _).pair
    (c.embedded.pair (done.mono (by decide)) _ _) _ _

theorem inactive (n : ℕ) (s : Scale) (k : ℕ) : Bound s k (unused n) :=
  Bound.fixed ⟨ArrayOK.zero,ArrayOK.zero,ArrayOK.zero⟩

theorem Context.selected (c : Context s F m) : Bound s 90 (exitBlock F m) := by
  have ask := c.operations.2.2
  unfold exitBlock route
  exact (inactive n s 84).pair (c.decoding.pair (ask.mono (by decide)) _ _) _ _

theorem Context.group (c : Context s F m) : GroupOK s 90 (exitBlock F m).2 :=
  c.selected ((exit_size F m).le.trans c.large)

end Resident

section Price
variable (F : Plan n)

def grid (F : Plan n) (m : ℕ) := Bank.denom (coefficients F) * (m+1)
def rate (F : Plan n) := Nat.clog 2 (Bank.denom (coefficients F)) + 1
def mag (F : Plan n) := Bank.width (coefficients F) + Nat.clog 2 (width n)

/-- The variable cost of clearing the updated right-stack entries is
one extra factor m+1. It is charged once for the common denominator. -/
theorem grid_price (G : ℕ) (hm : m+1 ≤ p) :
    grid F m ≤ 2^(rate F * bits p G) := by
  have hc : m+1 ≤ 2^bits p G := hm.trans
    ((show p ≤ 2*p by omega).trans (Bill.twice p G))
  unfold grid rate
  rw [Nat.succ_mul,pow_add]
  exact Nat.mul_le_mul ((Nat.le_pow_clog (by decide : 1<2) _).trans
    (Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_right _ (Bill.oneW p G)))) hc

theorem context (hd : grid F m ∣ s.D) (hb : mag F * bits p G ≤ s.b) :
    Context s F m := by
  have a : mag F ≤ s.b := (Nat.le_mul_of_pos_right _ (Bill.oneW p G)).trans hb
  unfold grid at hd
  unfold mag at a
  refine ⟨fun _ e => Bank.from_fixed (dvd_trans (dvd_mul_right ..) hd) (by omega) e,
    dvd_trans (dvd_mul_left ..) hd,?_⟩
  exact (Nat.le_pow_clog (by decide : 1<2) _).trans
    (Nat.pow_le_pow_right (by decide) (by omega))

def armBudget (F : Plan n) : Arm := ⟨width n,mag F,90⟩

theorem exit_caller (G : ℕ) (hm : m+1 ≤ p) :
    Bill.Caller p G (grid F m) (armBudget F).mag (rate F) (armBudget F).degree
      [(exitBlock F m).2] := by
  refine ⟨Nat.mul_pos (Bank.positive _) (Nat.succ_pos _),by change 9 ≤ 90; decide,grid_price F G hm,?_⟩
  intro s hd hb
  exact Rows.cons (context F hd hb).group Rows.nil

end Price

section Engine

open C7R9Tap (base)
open C7SameNetworkBoot (readerWidth)
open C7DeployedLayout (Fits Shape)
open F4UniformMomentRun
open G3SetupTape (a)
open G2DeployedParameters (gain)
open NoPEPostload145 NoPEPostloadRoundedRun
open MachineCircuit (branches)

variable {P : Caller.Plan d a} (Q : Caller.PulseSpace P)

/-- Reuse the exact source slots of the query caller, including its
unary round counter. The decoder borrows no pulse or target cell. -/
def layout (Q : Caller.PulseSpace P) : Plan (base d) where
  B := Successor.B
  a := a
  U := Q.U
  tail := readerWidth d
  Q := Caller.source P (Caller.roundSlot P)
  budget := by unfold Successor.B; omega
  arity := P.lo
  high := by
    have hs := P.separate
    have hl := Q.low
    have hh := Q.high
    unfold Successor.C at hs
    omega
  before := (Q.source_lt _).trans_le (by have := Q.high; omega)
  fit := Q.fit
  width := Nat.le_add_right _ _

theorem slots_agree :
    enable (layout Q) = Caller.phase P 7 ∧
    (pins (layout Q)).src = Caller.source P ⟨16,by omega⟩ ∧
    low (layout Q) 187 (by decide) = Caller.source P ⟨6,by omega⟩ ∧
    (layout Q).Q = Caller.source P (Caller.roundSlot P) ∧
    (layout Q).Q.val = Successor.C a+10 ∧
    (layout Q).U = Q.U := by
  exact ⟨Fin.ext (by change Successor.C a + 9 = Successor.C a + 2 + 7; omega),
    rfl,rfl,rfl,(Caller.request_positions P).2.2.1,rfl⟩

/-- The machine-independent lower program determines the only
remaining budget. No symbol count occurs in this choice. -/
def budget (Q : Caller.PulseSpace P) (lo : Arm) (depth cost search : ℕ) : Budget :=
  ⟨lo,armBudget (layout Q),depth,cost,search⟩

def leaf (Q : Caller.PulseSpace P) (m : ℕ) := (exitBlock (layout Q) m).2

theorem room (hq : 1 ≤ q) (hm : 2 ≤ m)
    (square : p = G6DecoderSize.half d
      (G2WaitCommit.readyShape (Shape.forStates (max 1 q) (le_max_left _ _))
        (MachineCircuit.width q m))) :
    4 ≤ p ∧ 1 ≤ branches q m ∧ branches q m ≤ p ∧ m+1 ≤ p := by
  have h := (G6DecoderSize.effective_square d m hq).1.trans_eq square.symm
  have ub := G6DecoderSize.lower_bounds hq m
  have lo : 4 ≤ branches q m := by
    rw [G6DecoderSize.branch_count]
    exact (show 4 ≤ 1*2^2 by decide).trans
      (Nat.mul_le_mul hq (Nat.pow_le_pow_left (by omega) _))
  exact ⟨lo.trans h,ub.1,h,ub.2.2.trans h⟩

variable (size : Q.w = 28) (R : ReadySlots.Layout p) (fit : Fits d R.base.base)
  (old : List (Group (base d) r)) (lo : Arm) (depth cost search : ℕ)
  {eps : ℚ} {D e : ℕ}

local notation "c₀" => budget Q lo depth cost search
local notation "z₀" => Budget.freeze c₀ Q size
local notation "net₀" => Q.engine size R fit G eps (gain eps) old (leaf Q m)
local notation "pool₀" => G6CallerWeights.fixed P (Q.layout size)

/-- The assembled caller already contains the real F.6 branch. Only
the lower continuation is supplied by its caller. In particular the
denominator, column charge and group count refer to this same list. -/
theorem assembled (hq : 1 ≤ q) (hm : 2 ≤ m) (he : 0 < eps)
    (square : p = G6DecoderSize.half d
      (G2WaitCommit.readyShape (Shape.forStates (max 1 q) (le_max_left _ _))
        (MachineCircuit.width q m)))
    (len : max 10 old.length = max 10 depth)
    (left : r ≤ lo.width*branches q m)
    (lower : Bill.Caller p G D lo.mag e lo.degree old) :
    (net₀).length = max 10 (z₀).after ∧
    columns net₀ ≤ (z₀).hidden * branches q m ∧
    Bill.Caller p G (denominator (D*grid (layout Q) m) pool₀ p G eps)
      (z₀).mag (bitRate (e+rate (layout Q)) pool₀ G eps) (z₀).degree net₀ := by
  obtain ⟨hp,pos,cap,mcap⟩ := room hq hm square
  have right : (exitBlock (layout Q) m).1 ≤ (c₀).exit.width*branches q m := by
    rw [exit_size]
    exact Nat.le_mul_of_pos_right _ pos
  exact assembly Q size R fit old (leaf Q m) c₀ hp he pos cap len left right lower
    (exit_caller (layout Q) G mcap)

end Engine

end
end Coconut.G6DecodeWeights
