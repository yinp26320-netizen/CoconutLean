import Coconut.F4UniformCycle

/-! Fields needed each time the common coefficient program restarts.
The extra invariant is carried alongside Producing. There is no second
setup, clock, feed from the verifier, or change to the physical table. -/
namespace Coconut.F4UniformMomentRun.Caller.PulseSpace.Published
noncomputable section
open C7R9Tap (base)
open G5DeployedSetup (localAt)
open G3SetupTape (fields resultPort)
open D3MomentRecordTape.Configured (Bank Inputs)
open F3CoefficientRun
open F4ReciprocalBitStream (frame)
open ConstantParserPrefixCost (binary)
open DecodePrecisionSchedule (coefficientBits)
set_option maxRecDepth 10000
set_option maxHeartbeats 1200000
set_option autoImplicit false
variable {d a p n σ r : ℕ} {P : Plan d a} {x y : Vec (base d)}

def pos (P : Plan d a) (i : Fin 8) : Idx P := ⟨12+i.val,by omega⟩

def Saved (P : Plan d a) (p n σ : ℕ) (x : Vec (base d)) : Prop :=
  ∀ i : Fin 8, x (source P (pos P i)) = Stack.encode (fields p n σ i)

theorem from_setup {P : Plan d G3SetupTape.a}
    (h : ∀ i, x (localAt (Successor.capacity (space P)) (resultPort i)) =
      Stack.encode (fields p n σ i)) : Saved P p n σ x := by
  intro i
  have e : source P (pos P i) =
      localAt (Successor.capacity (space P)) (resultPort i) := by
    fin_cases i <;> exact Fin.ext rfl
  rw [e]
  exact h i

theorem Saved.next_round (h : Saved P p n σ x)
    (hold : ∀ i : Idx P, 7 ≤ i.val → i.val < 20 → y (source P i) = x (source P i)) :
    Saved P p n σ y :=
  fun i => (hold (pos P i) (by unfold pos; simp; omega) (by unfold pos; simp; omega)).trans (h i)

theorem Saved.transfer_keep (h : Saved P p n σ x)
    (hold : ∀ i : Idx P, i.val≠24 → i.val≠25 → y (source P i) = x (source P i)) :
    Saved P p n σ y :=
  h.next_round (fun i _ hi => hold i (by omega) (by omega))

theorem Saved.private_keep (h : Saved P p n σ x)
    (hold : ∀ i : Fin (base d), i.val < P.Z+P.extra → y i=x i) : Saved P p n σ y :=
  fun i => (hold _ (((ordered P) (pos P i).isLt).trans_eq (by
    simp (disch := omega) only [index,if_neg];omega))).trans (h i)

variable {j : Idx P}
  {acc : ℝ} {stack : List (Fin 4)}

theorem Saved.after_transfer {Q : PulseSpace P} {size : Q.w = 28} (h : Saved P p n σ x) (z : Q.Available size x)
    (l : F3CoefficientRun.Install.Bank (base d)) :
    Saved P p n σ (Groups.eval (transfer (P:=P) l) x) :=
  h.transfer_keep (Q.transferred size l z).2.2.2.2.2.2

/-- The first four positions are D.3 c0, node, weight and grid.
The last three are F.3 coefficient precision, accumulator precision and
the current unary round. This index function is independent of p,n,σ,r. -/
def addr (P : Plan d a) : Fin 7 → Fin (base d) :=
  fun i => source P (![⟨20,by omega⟩,pos P 5,pos P 6,pos P 7,pos P 3,pos P 4,⟨21,by omega⟩] i)

def bank (p n σ : ℕ) : Bank :=
  ⟨frame n.bits.reverse,fun i => if h : 8 ≤ i.val then fields p n σ ⟨i.val-8,by omega⟩ else []⟩

def words (b : Bank) (r : ℕ) : Fin 7 → List (Fin 4) :=
  ![b.c0,b.setup 13,b.setup 14,b.setup 15,b.setup 11,b.setup 12,ReadDepth.tally r]

theorem read (t : Tapes j p σ n r acc stack x) (h : Saved P p n σ x) :
    let b := bank p n σ
    Inputs b p n ∧ b.setup 11 = frame (binary (coefficientBits n)) ∧
    b.setup 12 = Supply.accFrame p n ∧
    Resident.layout (ReadDepth.tally r) b = FactorLoop.constants n (ReadDepth.tally r) ∧
    ∀ i : Fin 7, x (addr P i) = Stack.encode (words b r i) := by
  refine ⟨⟨rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,?_⟩
  intro i
  fin_cases i
  · exact t.length
  · exact h 5
  · exact h 6
  · exact h 7
  · exact h 3
  · exact t.precision
  · exact t.request.counter

end
end Coconut.F4UniformMomentRun.Caller.PulseSpace.Published



namespace Coconut.F4UniformMomentRun.Caller.PulseSpace.Published
noncomputable section
open C7R9Tap (base)
open C7R9ReadyLayout (fixedSlot)
open FiniteCircuit (basis dot dot_zero dot_basis)
open ScaleBounds (Bounded)
open C7R6StackTable (Reg Config regIndex pack values width carrier)
set_option maxRecDepth 8000
set_option maxHeartbeats 1300000
set_option autoImplicit false
variable {d a q k : ℕ} {P : Plan d a}

/-- Only addresses, not a tape, value, precision or initial answer, are
    part of the loader. Source lanes can feed several stack locations. -/
structure Loader (P : Plan d a) (q k : ℕ) where
  pc : Fin q
  wire : Fin k → Option (Fin 7)
  bus : Fin (C7R6StackTable.width q 4 k) ↪ Fin (base d)

namespace Loader
variable (L : Loader P q k) {p n σ r : ℕ} {stack : List (Fin 4)} {acc : ℝ}
  {j : Idx P} {x : Vec (base d)}

def dst := (regIndex q 4 k).toEmbedding.trans L.bus

def start (b : D3MomentRecordTape.Configured.Bank) (r : ℕ) : Config q 4 k :=
  ⟨L.pc,fun i => match L.wire i with
    | none => []
    | some u => words b r u⟩

def row : Reg q 4 k → Fin (base d) → ℚ
  | .inl _ => basis (fixedSlot d 0)
  | .inr (.inl (.inl i)) => if i=L.pc then basis (fixedSlot d 0) else 0
  | .inr (.inl (.inr (.inl i))) => match L.wire i with
    | none => 0
    | some u => basis (addr P u)
  | _ => 0

def load : Groups.Group (base d) 0 where
  A := Function.extend L.dst L.row basis
  C := 0
  D := 0

theorem inside (i : Reg q 4 k) : L.load.A (L.dst i) = L.row i :=
  L.dst.injective.extend_apply _ _ _

theorem outside (i : Fin (base d)) (h : ∀ z, L.dst z ≠ i) : L.load.A i = basis i :=
  Function.extend_apply' _ _ _ (not_exists.mpr h)

theorem simple (i : Fin (base d)) : L.load.A i = 0 ∨ ∃ z, L.load.A i = basis z := by
  by_cases h : ∃ z, L.dst z = i
  · obtain ⟨z,rfl⟩ := h
    rw [inside]
    rcases z with u|((c|(s|f))|g)
    · exact .inr ⟨_,rfl⟩
    · rw [row]; split <;> first | exact .inr ⟨_,rfl⟩ | exact .inl rfl
    · cases h : L.wire s <;> rw [row,h]
      · exact .inl rfl
      · exact .inr ⟨_,rfl⟩
    · exact .inl rfl
    · exact .inl rfl
  exact .inr ⟨i,L.outside _ (not_exists.mp h)⟩

theorem bound (box : Bounded 1 x) : Bounded 1 (Groups.eval L.load x) := by
  intro i
  rw [linear]
  rcases L.simple i with z|⟨j,h⟩
  · simp [z,dot_zero]
  rw [h,dot_basis]
  exact box _

theorem same (i : Fin (base d)) (out : ∀ z, L.dst z ≠ i) :
    Groups.eval L.load x i = x i := by rw [linear,L.outside i out,dot_basis]

theorem copy (t : Tapes j p σ n r acc stack x) (h : Saved P p n σ x)
    (hu : x (fixedSlot d 0) = 1) :
    (Groups.eval L.load x) ∘ L.bus = C7R6StackTable.pack (L.start (bank p n σ) r) 0 := by
  have e := (read t h).2.2.2.2
  funext i
  obtain ⟨z,rfl⟩ := (regIndex q 4 k).surjective i
  change Groups.eval L.load x (L.dst z) = _
  rw [linear,inside]
  simp only [C7R6StackTable.pack,FiniteCircuit.encode,Equiv.symm_apply_apply]
  rcases z with u|((c|(s|f))|g)
  · rw [row,dot_basis,hu]; rfl
  · by_cases eq : c=L.pc
    · simp [row,eq,dot_basis,hu,C7R6StackTable.frame,values,Machine.oneHot,start]
    · simp [row,eq,dot_zero,C7R6StackTable.frame,values,Machine.oneHot,start]
  · cases he : L.wire s with
    | none =>
      rw [row,he]
      simp only [dot_zero,C7R6StackTable.frame,Sum.elim_inr,Sum.elim_inl,values,start,he]
      rfl
    | some u =>
      rw [row,he]
      simp only [dot_basis,C7R6StackTable.frame,Sum.elim_inr,Sum.elim_inl,values,start,he]
      exact e u
  · change dot (0 : Fin (base d) → ℚ) x = _
    rw [dot_zero]; rfl
  · change dot (0 : Fin (base d) → ℚ) x = _
    rw [dot_zero]
    cases g <;> rfl


/-- Reuse the carrier of the common stack controller as selector.
Only the first pass starts at zero. Every stack-table instruction
preserves one on all its strict prefixes. -/
def gate := L.dst C7R6StackTable.carrier
def rows {b : ℕ} (body : List (Groups.Group (base d) b)) :=
  Router.combine (fixedSlot d 0) L.gate [L.load] body

def Fits (last : ℕ) := ∀ z, P.Z+P.extra ≤ (L.dst z).val ∧ (L.dst z).val < last

theorem hold {last : ℕ} (fit : L.Fits last) (i : Fin (base d))
    (h : i.val < P.Z+P.extra ∨ last ≤ i.val) :
    Groups.eval L.load x i = x i := by
  apply L.same
  intro z eq
  have hz := fit z
  rw [eq] at hz
  omega

theorem from_zero {Q : PulseSpace P} {size : Q.w=28}
    (fit : L.Fits Q.E) (t : Q.Producing size j p σ n r acc stack x)
    (h : Saved P p n σ x) (fresh : ∀ i : Fin (base d), P.Z+P.extra ≤ i.val → x i=0)
    {b : ℕ} (body : List (Groups.Group (base d) b)) :
    let y := Groups.eval L.load x
    Protected (Q.productionGuard size) (L.rows body) x y ∧
    Bounded 1 y ∧ (∀ i : Fin (base d), i.val < P.Z+P.extra ∨ Q.E ≤ i.val → y i=x i) ∧
    Saved P p n σ y ∧ y ∘ L.bus = C7R6StackTable.pack (L.start (bank p n σ) r) 0 ∧
    y L.gate = 1 := by
  intro y
  have one := t.available.ready.route.one
  have box := t.available.ready.route.box
  let U := fun i => Q.productionGuard size i ∨ i=L.gate
  have g := (Protected.single (ctrl:=U) L.load x).left body
    (.inl (Q.production_unit size)) (.inr rfl) one (fresh _ (fit _).1) box
  refine ⟨⟨fun i hi => g.prior i (.inl hi),g.out⟩,L.bound box,L.hold fit,
    h.private_keep (fun i hi => L.hold fit i (.inl hi)),L.copy t.tapes h one,?_⟩
  unfold y gate
  rw [linear,inside]
  change dot (basis (fixedSlot d 0)) x = 1
  rw [dot_basis,one]

theorem from_one {Q : PulseSpace P} {size : Q.w=28} {y : Vec (base d)}
    (t : Q.Producing size j p σ n r acc stack x)
    {b : ℕ} {body : List (Groups.Group (base d) b)}
    (on₀ : x L.gate=1)
    (part : Protected (Q.productionGuard size) body x y)
    (guard : ∀ i<body.length, Groups.run (body.take i) x L.gate=x L.gate) :
    Protected (Q.productionGuard size) (L.rows body) x y := by
  have v : Protected (fun i => Q.productionGuard size i ∨ i=L.gate) body x y := by
    refine ⟨?_,part.out⟩
    intro i hi
    rcases hi with u|rfl
    · exact part.prior _ u
    exact guard
  have g := v.right [L.load] (.inl (Q.production_unit size)) (.inr rfl)
    t.available.ready.route.one on₀ t.available.ready.route.box
  exact ⟨fun i hi => g.prior i (.inl hi),g.out⟩

end Loader

namespace Physical
open C7R9Tap (base)
open F3CoefficientRun.FrontSpace
open Successor (C)
/-- The four D.3 inputs are absolute lanes 0..3. The shared product
code may choose its own destinations or read a duplicate word. -/
def taps (other : Fin 185 → Option (Fin 7)) (i : Fin 185) : Option (Fin 7) :=
  if h : i.val<4 then some ⟨i.val,by omega⟩ else other i

variable {D a₀ : ℕ}
  (space₀ : C a+2+(602+J D a₀) ≤ base d)
  (startPC : Fin (F3CoefficientRun.FrontSpace.q D))

def placed (P : Plan d a) (other : Fin 185 → Option (Fin 7)) :=
  (⟨startPC,taps other,(regs D a₀).trans (embed space₀)⟩ :
    Loader P (F3CoefficientRun.FrontSpace.q D) 185)

variable (other : Fin 185 → Option (Fin 7))

theorem inputs (b : D3MomentRecordTape.Configured.Bank) (r : ℕ) :
    let initial := (placed space₀ startPC P other).start b r
    initial.pc=startPC ∧ initial.stacks 0 = b.c0 ∧ initial.stacks 1 = b.setup 13 ∧
    initial.stacks 2 = b.setup 14 ∧ initial.stacks 3 = b.setup 15 :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem room {Q : PulseSpace P} (low : P.Z+P.extra ≤ C a+31)
    (hi : Q.E = F3CoefficientRun.FrontSpace.E (C a) D a₀) :
    (placed space₀ startPC P other).Fits Q.E := by
  intro z
  let u := regIndex (F3CoefficientRun.FrontSpace.q D) 4 185 z
  have ub : u.val < C7R6StackTable.width (F3CoefficientRun.FrontSpace.q D) 4 185 := u.isLt
  change P.Z+P.extra ≤ C a+31+(F3CoefficientRun.FrontSpace.R a₀+u.val) ∧
    C a+31+(F3CoefficientRun.FrontSpace.R a₀+u.val) < Q.E
  rw [hi]
  unfold F3CoefficientRun.FrontSpace.E J
  exact ⟨low.trans (Nat.le_add_right _ _),Nat.add_lt_add_left
    ((Nat.add_lt_add_left ub _).trans_le (Nat.le_add_right _ _)) _⟩

theorem not_latch {Q : PulseSpace P}
    (hi : Q.E = F3CoefficientRun.FrontSpace.E (C a) D a₀)
    (i : Reg (F3CoefficientRun.FrontSpace.q D) 4 185) :
    ((placed space₀ startPC P other).dst i).val < Q.latch.val := by
  rw [← Layout.last_cell Q space₀ hi]
  let u := regIndex (F3CoefficientRun.FrontSpace.q D) 4 185 i
  change C a+31+(F3CoefficientRun.FrontSpace.R a₀+u.val) <
    C a+31+(F3CoefficientRun.FrontSpace.R a₀+C7R6StackTable.width
      (F3CoefficientRun.FrontSpace.q D) 4 185+63)
  exact Nat.add_lt_add_left ((Nat.add_lt_add_left u.isLt _).trans_le (Nat.le_add_right _ _)) _

theorem stays_low {Q : PulseSpace P}
    (hi : Q.E = F3CoefficientRun.FrontSpace.E (C a) D a₀) {v : Vec (base d)}
    (lo : v Q.latch = 0) :
    Groups.eval (placed space₀ startPC P other).load v Q.latch = 0 := by
  rw [Loader.same,lo]
  exact fun z eq => (ne_of_lt (not_latch space₀ startPC other hi z)) (congrArg Fin.val eq)

end Physical

/-- One real initialization pass is included before the node trace.
The actual product-start time and the rest of the clock are untouched. -/
theorem charge {t B j₀ j₁ : ℕ} {ts : List ℕ}
    (time : j₁ = (j₀+1)+t) (price : t ≤ B*(1+ts.sum)) :
    j₁ = j₀+(1+t) ∧ 0 < 1+t ∧ 1+t ≤ (B+1)*(1+ts.sum) := by
  rw [Nat.add_mul,one_mul]
  omega


end
end Coconut.F4UniformMomentRun.Caller.PulseSpace.Published

/-!
The preceding published loader and its local proofs are the work of
Codex …47c8, package 22, source SHA-256
5128ba5c7469684a79bed3560321e92642266cc2599b86340f02e884d09bbd0b.
Codex …7d53 (N-G3-SETUP-TAPE) connects the seven physical destinations
to the installed caller, including every nonterminal re-entry.
-/
namespace Coconut.F4UniformMomentRun.Caller.PulseSpace.Published.Physical
noncomputable section
open C7R9Tap (base)
open F3CoefficientRun
open Successor (C)
open Groups (Group)
open C7DeployedLayout (Fits)
open G2WaitCommit (fullRows frontRows Before Passive)
open G2ExitCarrierBound (Legal)
open C7R9Network (HighRow)
open Relaxation
set_option maxRecDepth 12000
set_option maxHeartbeats 1600000
set_option autoImplicit false
set_option quotPrecheck false

/-- Absolute F.3 lanes in the common bank. The D.3 lanes are handled by taps. -/
def other (i : Fin 185) : Option (Fin 7) :=
  if i.val=133 then some 4 else if i.val=134 then some 5 else
  if i.val=135 then some 6 else none

variable {d D a₀ : ℕ} {P : Plan d G3SetupTape.a}
  (space₀ : C G3SetupTape.a+2+(602+FrontSpace.J D a₀) ≤ base d)
  (pc : Fin 16 ↪ Fin (FrontSpace.q D))
local notation "load₀" => placed space₀ (pc 0) P other

/-- At every restart the initial PC is the image of the first instruction
under the installed embedding. The round is reloaded from the current tally. -/
theorem start_spec (P : Plan d G3SetupTape.a)
    (b : D3MomentRecordTape.Configured.Bank) (r : ℕ) :
    let z := (placed space₀ (pc 0) P other).start b r
    z.pc=pc 0 ∧ z.stacks 0=b.c0 ∧ z.stacks 1=b.setup 13 ∧ z.stacks 2=b.setup 14 ∧
    z.stacks 3=b.setup 15 ∧ z.stacks 133=b.setup 11 ∧ z.stacks 134=b.setup 12 ∧
    z.stacks 135=ReadDepth.tally r ∧
    ∀ i : Fin 185, 4 ≤ i.val → i.val ≠ 133 → i.val ≠ 134 → i.val ≠ 135 →
      z.stacks i=[] := by
  intro z
  refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,?_⟩
  intro i lo a b₁ c
  have h : taps other i = none := by
    rw [taps,dif_neg (Nat.not_lt.mpr lo),other,if_neg a,if_neg b₁,if_neg c]
  change (match taps other i with
    | none => []
    | some u => words b r u) = []
  rw [h]

variable (Q : PulseSpace P) (size : Q.w=28)
  {p n r₀ s₀ k₀ h₀ : ℕ} (R : ReadySlots.Layout p) (fit : Fits d R.base.base)
  (eps K : ℚ) (he : 0<eps) (fs : List (List Bool)) (ts : List (Group p h₀))
  (M : C7R9Network.Program d r₀ s₀) (res : G2WaitCommit.Room d k₀ R.base.base)
  (seed : Phys p) (word : Fin n → Bool)
  {g s m f g₁ g₂ : ℕ} (stop : Fin G3SetupTape.a) (core : List (Group G3SetupTape.a g))
  (leaf : Group (base d) s) (slot : Fin m ↪ Fin (base d))
  (arithmetic : List (Group m f)) (done initial : Fin m) (j : Idx P)
  (setup₀ : List (Group (base d) g₁)) (body : List (Group (base d) g₂))
  (l : F3CoefficientRun.Install.Bank (base d))
  {σ r t : ℕ} {stack : List (Fin 4)} {acc : ℝ} {x : Vec (base d)}
local notation "here" => Location R fit eps K he fs (fullRows ts fit M res) seed word
local notation "pre" => Before ts res fit M eps K he fs seed word
local notation "domain" => Legal R.base.base (frontRows ts fit M res)
    (G2WaitCommit.commit h₀ fit M res) eps K he fs seed word
local notation "coeff₁" => Q.coefficientRows ((load₀).rows body) l
local notation "front₁" => Q.frontRows₀ j setup₀ coeff₁
local notation "old₁" => Q.ordinary slot arithmetic done initial front₁ j
local notation "G₀" => (ts.length+G2DeployedParameters.groups M)
local notation "installed₁" => Q.Installed size M stop core old₁
    (Q.attachGate size p) (Q.firstGate p G₀ eps K) (Q.secondGate p G₀ eps K)
    (PrivatePC.finish R fit Q.cell) leaf

/-- One physical invocation on the installed coefficient arm, both for
round zero and after a return. The carrier becomes high in this step.
The distinct commit latch and all scratch cells outside the bus stay low. -/
theorem load_step (silent : Passive res ts) (high : HighRow M) (hk : BosBounds.GainBudget eps K)
    (inst : installed₁) (reserve : 26 ≤ j.val)
    (low : P.Z+P.extra ≤ C G3SetupTape.a+31)
    (hi : Q.E=FrontSpace.E (C G3SetupTape.a) D a₀)
    (state : Q.Producing size j p σ n r acc stack x) (frames : Frames P p n σ x)
    (fresh : ∀ i : Fin (base d), P.Z+P.extra ≤ i.val → x i=0)
    (at₀ : here t x) (before : pre t) :
    let y := Groups.eval (load₀).load x
    Groups.run M.next x=y ∧ domain 5 t ∧ here (t+1) y ∧ pre (t+1) ∧
      Q.Producing size j p σ n r acc stack y ∧ Frames P p n σ y ∧
      y ∘ (load₀).bus = C7R6StackTable.pack ((load₀).start (bank p n σ) r) 0 ∧
      y (load₀).gate=1 ∧ y Q.latch=0 ∧
      (∀ i : Fin (base d), i.val < P.Z+P.extra ∨ Q.E ≤ i.val → y i=x i) ∧
      ∀ i : Fin (base d), P.Z+P.extra ≤ i.val → (∀ z, (load₀).dst z ≠ i) → y i=0 := by
  intro y
  have fits₀ := room space₀ (pc 0) other low hi
  have cold : x Q.latch=0 :=
    fresh _ (le_trans (fits₀ C7R6StackTable.carrier).1
      (not_latch space₀ (pc 0) other hi C7R6StackTable.carrier).le)
  obtain ⟨path,box,hold,_,packed,gate⟩ :=
    (load₀).from_zero fits₀ state (from_setup frames) fresh body
  obtain ⟨step,legal,hit,prior,active⟩ :=
    Q.produce size R fit eps K he fs ts M res seed word stop core leaf slot arithmetic
      done initial j setup₀ ((load₀).rows body) l silent high hk inst reserve state cold
      path box hold at₀ before
  exact ⟨step,legal,hit,prior,active,frames.across (same_production Q hold),packed,gate,
    stays_low space₀ (pc 0) other hi cold,hold,fun i h outside =>
      ((load₀).same i outside).trans (fresh i h)⟩

end
end Coconut.F4UniformMomentRun.Caller.PulseSpace.Published.Physical
