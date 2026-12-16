import Coconut.G5NodeArrival
import Coconut.F3ProductProgram
import Coconut.F3RowChain
import Coconut.F3SupplyExit

/-!
# The same coefficient program from the populated input to the signed release

145-page version, F.3–5 and G.4–5. The exit lemmas below are due to
the second mathematical lead (Codex …47c8). They read the final
publication in the order width, accumulator, counter.
-/

namespace Coconut.F3RowChain
open F3CoefficientRun
open ExecutedPrice.RealClock
open ProductCell (Word)
open Inlet (Tape)
open ComputedMomentAccumulator (Records)
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

open F3CoefficientRun.FrontSpace (Host k)
open F3CoefficientRun.SupplyExit (State)
open C7R6StackTable (halted)
open F4ReciprocalBitStream (frame)
variable {D p m : ℕ} {R : Records (m+1)}
  {d : Site (State D)} {P : Host D} {q : Tape} {cells : List Word}
  {S : FactorLoop.Spelling R}

def packed (D p n : ℕ) (z : Bool) (x k : Word) (b : State D) :=
  PackedExit.call (FrontSpace.exit D) b (List.replicate (slots p n) false) x k z

/-- The wrapper leaves ownership of the one empty-head instruction
with the caller. Every subsequent instruction is furnished by first_return. -/
theorem close_of_jump (hp : SupplyExit.Installed P)
    (same : d.next = ParallelStore.next P)
    (stable : State D → Prop)
    (safe : ∀ b c : State D, stable b →
      (∀ i, SupplyExit.Outside i → c.stacks i = b.stacks i) →
      SupplyExit.Inside D c.pc → ¬halted P.control c →
      (∀ z, c.pc ≠ (FrontSpace.exit D).tag z) → d.safe c)
    (jump : ∀ z x k b, List.length k=2*(m+1) →
      d.matchesRow (last S q cells) z x k b →
      d.safe b ∧ stable (d.next b) ∧ SupplyExit.Entry z (FactorLoop.constants (m+1) q)
        (Supply.accFrame p (m+1)) (frame R.nodeBits.bits.reverse) (original S)
        (ProductSweep.tape cells) k x (d.next b)) :
    Close d p S q cells (packed D p (m+1)) := by
  intro z x k b len match₀
  obtain ⟨before,hold,entry⟩ := jump z x k b len match₀
  obtain ⟨i,τ,w,_,ret,_,_,_,le⟩ := SupplyExit.first_return hp entry
  refine ⟨i,τ i,w,le,?_,before,?_⟩
  · rw [same]
    rw [same] at ret
    exact ret.call
  · intro j hj
    obtain ⟨inside,active,off⟩ := ret.before hj
    have eq : d.next^[j] (d.next b) = SupplyExit.atStep P (d.next b) j := by rw [same]; rfl
    rw [eq]
    exact safe _ _ hold (fun _ h => ret.protected hj.le h) inside active off

/-- Convert the strict prefix and the real endpoint into the proof used
by the feedback implementation. The two nonempty sign labels are read
only at the last endpoint. -/
theorem Reached.physical {eps K : ℚ} {u₀ : FactorLoop.PC} {b₀ : State D}
    {A l e n : ℕ} {z : Bool} {x marks : Word}
    (r : Reached d p n eps K q u₀ b₀ (packed D p n) A l e z x marks)
    (same : d.next = ParallelStore.next P)
    (guard : ∀ b, d.safe b → ¬halted P.control b ∧
      ∀ sign, b.pc ≠ (FrontSpace.exit D).tag sign) :
    let b := fun i => (ParallelStore.next P)^[i] b₀
    ParallelStore.Walk P b e ∧
      (∀ j < e, ∀ sign, (b j).pc ≠ (FrontSpace.exit D).tag sign) ∧
      PackedExit.call (FrontSpace.exit D) (b e) (List.replicate (slots p n) false) x marks z ∧
      (ParallelStore.steps P e).length = 3*e ∧
      Groups.run (ParallelStore.steps P e) (C7R6StackTable.pack b₀ 0) =
        C7R6StackTable.pack (b e) 0 := by
  intro b
  have pre := r.earlier
  have endp := r.result
  rw [same] at pre endp
  have path : ParallelStore.Walk P b e := fun j hj =>
    ⟨(Function.iterate_succ_apply' _ _ _).symm,(guard _ (pre j hj)).1⟩
  exact ⟨path,fun j hj => (guard _ (pre j hj)).2,endp,
    ParallelStore.length _ _,(ParallelStore.physical path).1⟩

abbrev FrozenLow (base : ParallelStore.Bank 4 FrontSpace.k) (c : State D) :=
  ∀ i : Fin FrontSpace.k, i.val ≤ 7 → c.stacks i = base i

variable {base : ParallelStore.Bank 4 FrontSpace.k}

/-- The low stacks do not meet any private exit stack. -/
theorem low_outside {i : Fin FrontSpace.k} (le : i.val ≤ 7) : SupplyExit.Outside i := by
  have ne (j : Fin FrontSpace.k) (lt : 7 < j.val) : i ≠ j :=
    fun eq => (Nat.not_lt_of_ge le) (eq.symm ▸ lt)
  exact ⟨ne _ (by decide),ne _ (by decide),ne _ (by decide),ne _ (by decide),
    ne _ (by decide),ne _ (by decide),ne _ (by decide),ne _ (by decide),
    ne _ (by decide),ne _ (by decide),ne _ (by decide)⟩

theorem call_away {c : State D} (off : ∀ z, c.pc ≠ (FrontSpace.exit D).tag z) :
    c.pc.val ≠ D+2 ∧ c.pc.val ≠ D+3 := by
  constructor
  · exact fun e => off false (Fin.ext e)
  · exact fun e => off true (Fin.ext e)

theorem call_off {c : State D} (a : c.pc.val ≠ D+2) (b : c.pc.val ≠ D+3) :
    ∀ z, c.pc ≠ (FrontSpace.exit D).tag z := by
  rintro (_|_) eq
  · exact a (congrArg Fin.val eq)
  · exact b (congrArg Fin.val eq)

/-- Specialize to the row controller's actual safety invariant. Nothing
about the head state is required while executing the clear loop. -/
theorem close_low (hp : SupplyExit.Installed P)
    (same : d.next = ParallelStore.next P)
    (safe : ∀ c, d.safe c ↔ ¬halted P.control c ∧ c.pc.val ≠ D+2 ∧
      c.pc.val ≠ D+3 ∧ FrozenLow base c)
    (jump : ∀ z x k b, List.length k=2*(m+1) →
      d.matchesRow (last S q cells) z x k b →
      d.safe b ∧ FrozenLow base (ParallelStore.next P b) ∧
        SupplyExit.Entry z (FactorLoop.constants (m+1) q)
          (Supply.accFrame p (m+1)) (frame R.nodeBits.bits.reverse) (original S)
          (ProductSweep.tape cells) k x (ParallelStore.next P b)) :
    Close d p S q cells (packed D p (m+1)) := by
  apply close_of_jump hp same (FrozenLow base)
  · intro b c held keep _ active off
    exact (safe c).2 ⟨active,(call_away off).1,(call_away off).2,
      fun i hi => (keep i (low_outside hi)).trans (held i hi)⟩
  intro z x k b h hit
  rw [same]
  exact jump z x k b h hit

/-- A separate endpoint projection, since strict-prefix safety by itself
does not say anything about the last instant. -/
theorem low_on_call {z : Bool} {b : State D} {t : ℕ} {k x w : Word}
    (out : SupplyExit.Return P z b t k x w) (keep : FrozenLow base b) :
    FrozenLow base (SupplyExit.atStep P b t) ∧
    PackedExit.call (FrontSpace.exit D) (SupplyExit.atStep P b t) w x k z := by
  exact ⟨fun i hi => (out.protected (le_refl _) (low_outside hi)).trans (keep _ hi),out.call⟩

end
end Coconut.F3RowChain


namespace Coconut.ExecutedPrice.RealClock.ResidentFront
noncomputable section
open F3CoefficientRun
open F3CoefficientRun.FrontSpace (q k Host Aux entry handoff)
open GeneratedLoaderMomentRecords (records)
open F1ReturnToNextRequest (coefficientInteger magnitudeBits)
open ProductSweep (tape Mirrors Width)
open IntegerProductTable (execute)
open ProductCell (Word)
open Inlet (Tape)
open F4UniformMomentRun F4UniformMomentRun.Caller
open PulseSpace.Published.Physical (placed other)
open Successor (C)
open D3MomentRecordTape.Configured (Inputs)
open D3PhysicalControl
open ReferenceLoaderCost (tableWrites elapsed)
open NodeArrival (port)
open C7R6StackTable (halted)
open ParallelStore (next)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2400000

variable {D p m d a₀ A σ j : ℕ} {eps K : ℚ} {U T : Host D}
  {x y z : Scan.Cfg D} {n t : ℕ}

abbrev untilExit (U : Host D) (x : Scan.Cfg D) :=
  ¬ halted U.control x ∧ ∀ b, x.pc ≠ (FrontSpace.exit D).tag b

/-- The last state can be an exit. No preceding state is one. -/
structure Leg (U : Host D) (x y : Scan.Cfg D) (n : ℕ) : Prop where
  last : (next U)^[n] x = y
  before : ∀ i < n, untilExit U ((next U)^[i] x)

namespace Leg

theorem of_walk {trace : ℕ → Scan.Cfg D}
    (run : ParallelStore.Walk U trace n) (start : trace 0=x)
    (early : ∀ i < n, ∀ b, (trace i).pc ≠ (FrontSpace.exit D).tag b)
    (last : trace n=y) : Leg U x y n := by
  have eq (i : ℕ) (h : i ≤ n) : (next U)^[i] x = trace i := by
    induction i with
    | zero => exact start.symm
    | succ i hi =>
      rw [Function.iterate_succ_apply',hi (by omega)]
      exact (run _ h).1
  refine ⟨(eq n le_rfl).trans last,?_⟩
  intro i hi
  rw [eq i hi.le]
  exact ⟨(run i hi).2,early i hi⟩

theorem join (a : Leg U x y n) (b : Leg U y z t) : Leg U x z (n+t) := by
  have add (s : ℕ) : (next U)^[n+s] x=(next U)^[s] y := by
    rw [Nat.add_comm,Function.iterate_add_apply,a.last]
  refine ⟨(add _).trans b.last,?_⟩
  intro i hi
  by_cases h : i < n
  · exact a.before _ h
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt h)
  rw [add]
  exact b.before _ (by omega)

theorem product {v : Inlet.Port} {tab : ProductSweep.Tape} {τ : ℕ → ℕ}
    (g : F3ProductProgram.Product U x v tab n τ) :
    Leg U x (F3ProductProgram.head D x.stacks tab) (1+τ n+1) := by
  apply of_walk g.path rfl _ g.reached
  intro i hi
  exact F3RowChain.call_off (g.first i hi).2.1 (g.first i hi).2.2

theorem walk (g : Leg U x y n) :
    ParallelStore.Walk U (fun i => (next U)^[i] x) n :=
  fun i hi => ⟨(Function.iterate_succ_apply' _ _ _).symm,(g.before i hi).1⟩

end Leg

/-- Hardware obligations at one head of the already constructed table.
The bank is the one left by the node driver and observed after the
product writes. The source of the row walk is supplied by the proof. -/
abbrev Bank₀ := PulseSpace.Published.bank
abbrev input (p : ℕ) (eps K : ℚ) (m σ : ℕ) := port p eps K (m+1) (Bank₀ p (m+1) σ)
abbrev row₀ (p : ℕ) (eps K : ℚ) (m σ : ℕ) (r : Fin (m+1)) (cells : List Word) :=
  FactorLoop.load (FactorLoop.constants (m+1) (ReadDepth.tally r))
    (input p eps K m σ) (tape cells)

variable {r : Fin (m+1)} {cells : List Word}

def RowCode (U : Host D) (x : Scan.Cfg D)
    (p : ℕ) (eps K : ℚ) (m σ : ℕ) (r : Fin (m+1)) (A : ℕ)
    (L : BosRead.Layout p) (he : 0 < eps) (hk : BosBounds.GainBudget eps K) :=
  ∀ (ts : List ℕ) (d₀ : ℕ) (trace : ℕ → Scan.Cfg D),
    NodeArrival.Reached U x (Bank₀ p (m+1) σ) r.val (input p eps K m σ) ts d₀ trace →
    ∀ cells : List Word, cells.length=m+1+1 →
    Width (ProductPass.span ((records p eps K m).nodeBits+1) (m+1)) cells →
    Mirrors cells (execute (records p eps K m).nodeBits
      (Array.ofFn (records p eps K m).nodes)).2.1 →
    let tab := F3ProductProgram.head D (trace d₀).stacks (tape cells)
    let S := Supply.spelling L he hk m
    let w := Supply.width p (m+1) ((records p eps K m).nodeBits+1) r
    ∃ (site : F3RowChain.Site (Scan.Cfg D)) (B : ℕ),
      site.next = next U ∧
      (∀ b, site.safe b → untilExit U b) ∧
      site.matchesRow (row₀ p eps K m σ r cells) false [] [] tab ∧
      F3RowChain.One site p eps K S (ReadDepth.tally r) cells B r w A ∧
      F3RowChain.Close site p S (ReadDepth.tally r) cells (F3RowChain.packed D p (m+1))

/-- Public numerical and tape projections from a single physical invocation.
The final table-write clock includes the transition to the first row.
No position or capture budget is assumed. -/
structure Receipt (U : Host D) (x : Scan.Cfg D) (p : ℕ) (eps K : ℚ)
    (m σ : ℕ) (r : Fin (m+1)) (A j : ℕ) where
  ts : List ℕ
  cells : List Word
  i : ℕ
  t : ℕ
  d : ℕ
  node : ℕ
  w : ℕ → ℕ
  τ : ℕ → ℕ
  neg : Bool
  raw : Word
  len : ℕ
  trace : ℕ → Scan.Cfg D
  seg : Resident.Segment p eps K (m+1) (Bank₀ p (m+1) σ) (ReadDepth.tally r) ts
  actual : Delivered (Resident.fetch p eps K)
    (.rows (Supply.startRows (m+1) p (ReadDepth.tally r)
      (input p eps K m σ) (tape cells)))
    (.rows (Supply.final p (m+1) (ReadDepth.tally r)))
    (List.replicate (slots p (m+1)) false) t (padTicks (slots p (m+1)) raw.length) neg raw
    (magnitudeBits (slots p (m+1)) (coefficientInteger (records p eps K m) r.val).natAbs)
  sign : neg = decide (coefficientInteger (records p eps K m) r.val < 0)
  origin : τ 0 = j+d
  d_eq : d=1+node
  positive : 0<d
  node_cost : node ≤ 35*(1+ts.sum)
  fee : d ≤ 36*(1+ts.sum)
  marks : Marks τ (1+i) A
  time : elapsed (tableWrites (records p eps K m).nodeBits
    (Array.ofFn (records p eps K m).nodes) w)=i
  native : ∀ unit : ℕ, 512*(Supply.envelope p (m+1)
    ((records p eps K m).nodeBits+1)+1)^2 ≤ unit →
    i+(t+padTicks (slots p (m+1)) raw.length) ≤ macros (records p eps K m) r * unit
  start : trace 0 = x
  walk : ParallelStore.Walk U trace len
  early : ∀ k < len, ∀ b, (trace k).pc ≠ (FrontSpace.exit D).tag b
  cut : ∀ (l : ℕ) (s : Bool) (bits count : Word),
    (F3RowChain.drive p eps K)^[l] (F3RowChain.call p eps K (Supply.accFrame p (m+1))
      (row₀ p eps K m σ r cells) false [] []) =
      F3RowChain.ready p (m+1) eps K (ReadDepth.tally r) s bits count →
    PackedExit.call (FrontSpace.exit D) (trace len) (List.replicate (slots p (m+1)) false)
      bits count s ∧ τ (1+i) ≤ j+1+len ∧ j+1+len ≤ τ (1+i)+A*l


variable {host : Host D}

theorem inherited (cell : F3SignedCell.Installed host)
    (wire : F3ProductProgram.Wired host)
    (high : ∀ j : Fin (q D), D ≤ j.val → T.code j=host.code j) :
    F3SignedCell.Installed T ∧ F3ProductProgram.Wired T := by
  constructor
  · refine cell.inherit_rows (fun h _ => ?_) (fun i lo _ => high _ (by omega))
    exact congrFun (high _ (Nat.le_trans (by omega : D ≤ D+23) (F3SignedCell.out_range D).1)) h
  · exact (high _ (by change D ≤ D+10008; omega)).trans wire

theorem view (aux : Aux D)
    (run : Driver.Runs T (by decide) ((entry D).tag false) p eps K) :
    Driver.Runs (Scan.table T aux) (by decide) ((entry D).tag false) p eps K := by
  intro W h
  exact run (fun j hj => (h j hj).trans (Scan.earlier T aux j hj))

/-- The initial loader and the product program run on the same table.
The physical row implementation depends only on the terminal tapes and
the just-written cells, and is applied once to this particular run. -/
theorem run (room : C G3SetupTape.a+2+(602+FrontSpace.J D a₀) ≤ C7R9Tap.base d)
    (pc : Fin 16 ↪ Fin (q D)) (P : Plan d G3SetupTape.a)
    (zero : (pc 0).val = 0) (aux : Aux D)
    (active : Driver.Runs T (by decide) ((entry D).tag false) p eps K)
    (cell : F3SignedCell.Installed T) (wire : F3ProductProgram.Wired T)
    (L : BosRead.Layout p) (he : 0 < eps) (hk : BosBounds.GainBudget eps K)
    (rate : 17 ≤ A) (r : Fin (m+1)) (σ j : ℕ) :
    let U := Scan.table T aux
    let x := (placed room (pc 0) P other).start (Bank₀ p (m+1) σ) r.val
    RowCode U x p eps K m σ r A L he hk →
    Nonempty (Receipt U x p eps K m σ r A j) := by
  intro U x code
  let b := Bank₀ p (m+1) σ
  let q₁ := ReadDepth.tally r.val
  have hv : Inputs b p (m+1) := ⟨rfl,rfl,rfl,rfl⟩
  obtain ⟨ts,i,t,neg,raw,seg,_,rows,_,sgn,_,_,elapsed₀,_,_,native⟩ :=
    Resident.on_bank L he hk hv rfl rfl r q₁ rfl
  obtain ⟨cells,walk,corr,len,wide,delivery⟩ := rows
  obtain ⟨d₀,trace,path⟩ := NodeArrival.published room pc P zero (view aux active) seg
  let h₀ := j+(1+d₀)
  obtain ⟨i₀,τ,rfl,_,_,prod,c₀,_,cf,marks⟩ :=
    F3ProductProgram.from_resident T aux cell wire path.terminal path.free walk h₀
  obtain ⟨site,B,same,guard,beginRow,one,close⟩ :=
    code ts d₀ trace path cells len wide corr
  obtain ⟨logical,physical,all⟩ :=
    F3RowChain.from_table L he hk hv r (q:=q₁) rfl len wide corr one beginRow
  obtain ⟨_,_,s,bits,k₀,_,finish⟩ := all.finish (by omega) close
  obtain ⟨rest,early,last,_,_⟩ := finish.physical same guard
  have a := Leg.of_walk path.walk path.start path.early rfl
  have p₁ := a.join (Leg.product prod)
  have total := p₁.join (Leg.of_walk rest rfl early rfl)
  let v := input p eps K m σ
  refine ⟨⟨ts,cells,i₀+1,t,1+d₀,d₀,WriteClock.charges v.nodes (i₀+1),
    F3ProductProgram.clock h₀ τ i₀,neg,raw,_,fun i => (next U)^[i] x,seg,delivery,sgn,
    c₀,rfl,Nat.zero_lt_one.trans_le (Nat.le_add_right 1 d₀),path.cost,path.charge,F3RowChain.marks_of_table marks (by omega),elapsed₀,native,
    rfl,total.walk,fun k h => (total.before k h).2,?_⟩⟩
  intro l' s' bits' k' eq
  obtain ⟨rfl,rfl,rfl,rfl⟩ := finish.agree eq
  refine ⟨?_,?_,?_⟩
  · exact (congrArg (fun c => PackedExit.call (FrontSpace.exit D) c
        (List.replicate (slots p (m+1)) false) bits k₀ s) total.last).mpr last
  · rw [cf]
    unfold h₀
    omega
  · rw [cf]
    unfold h₀
    have pay := finish.elapsed.2
    omega

end
end Coconut.ExecutedPrice.RealClock.ResidentFront
