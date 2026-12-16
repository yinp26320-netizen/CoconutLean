import Coconut.D3TreePort

/-!
# D.3 product and directed quotient on a single installed table

145-page draft e882d36c, D.1 and D.3. The arithmetic rows are the
existing native multiplier and divider. We install their actual rules,
including both transfer loops, next to the one-row input fanout and
a width-controlled return. Only the latter two use parallel edits.
A return does not assume that the continuation halts.
-/

namespace Coconut.ParallelStore.Tree.PQ

open C7R6StackTable
open D3MomentRecordTape (digits)
open D3MomentRecordTape.Configured
open D3MomentRecordTape.Configured.Routed D3MomentRecordTape.Configured.Routed.Digital
open Floor.Physical
open NativeStackCompiler (boolCodec symCodec wire store store_at store_away)
open NoPECoefficientMultiplyOuter (outer)
open NoPECoefficientMultiplyCarry (Reg)
open F4ReciprocalBitStream (valueLE)

set_option maxHeartbeats 1500000
set_option maxRecDepth 8000
noncomputable section
variable {k q : ℕ}

structure Scratch (D : Ports k) where
  port : Fin 13 ↪ Fin k
  left : ∀ i, port i ≠ D.L
  right : ∀ i, port i ≠ D.R
  free : ∀ i, ¬ D.protect (port i)

variable {D : Ports k} (S : Scratch D)

def mp := Standalone.mulPort.trans S.port
def dp := Standalone.divPort.trans S.port

/-- Both programs reserve the same finite address space. The product
bypasses the feeder and the divider. No cardinal depends on the host. -/
abbrev Old := Standalone.M ⊕ Standalone.D ⊕ Bool ⊕ Bool
abbrev Tag := Bool ⊕ Old
abbrev count := Fintype.card Tag
def num := Fintype.equivFin Tag
abbrev Labels (q : ℕ) := Fin count ↪ Fin q
abbrev pcAt (pc : Labels q) (a : Tag) := pc (num a)
abbrev start (pc : Labels q) := pcAt pc (.inl false)
abbrev widthPC (pc : Labels q) := pcAt pc (.inl true)
def oldPC (pc : Labels q) : Old ↪ Fin q where
  toFun a := pcAt pc (.inr a)
  inj' _ _ h := Sum.inr.inj (num.injective (pc.injective h))

def mc (pc : Labels q) : Standalone.M ↪ Fin q :=
  Function.Embedding.inl.trans (oldPC pc)

def dc (pc : Labels q) : Standalone.D ↪ Fin q where
  toFun a := oldPC pc (.inr (.inl a))
  inj' _ _ h := Sum.inl.inj (Sum.inr.inj ((oldPC pc).injective h))

abbrev feedPC (pc : Labels q) (b : Bool) := oldPC pc (.inr (.inr (.inl b)))
abbrev revPC (pc : Labels q) (b : Bool) := oldPC pc (.inr (.inr (.inr b)))
def bus (pc : Labels q) : Bus q k := ⟨S.port 10,S.port 11,S.port 12,feedPC pc true⟩

/-- none means multiplication, some u means quotient in direction u. -/
def mr (op : Option Bool) (pc : Labels q) (_ : Reg) : Fin q :=
  if op.isSome then feedPC pc false else revPC pc true

def dr (pc : Labels q) (_ : Standalone.DR) := widthPC pc

def beginPC (pc : Labels q) :=
  let a := Floor.Mul.enter (outer false false [] [] [])
  NativeStackCompiler.label Floor.Mul.table (mc pc) (mr none pc) a.l a.var

def outPort (op : Option Bool) := if op.isSome then S.port 0 else S.port 3

def oldRow (op : Option Bool) (pc : Labels q) (ret : Fin q) :
    Old → Tops k → Rule q 4 k
  | .inl i => NativeStackCompiler.rule boolCodec Floor.Mul.table (mp S) (mc pc) (mr op pc) i
  | .inr (.inl i) => NativeStackCompiler.rule symCodec Floor.Div.code (dp S) (dc pc) (dr pc) i
  | .inr (.inr (.inl false)) =>
    shiftRule (S.port 10) (dp S .ql) (feedPC pc false) (fun _ => feedPC pc true)
  | .inr (.inr (.inl true)) =>
    shiftRule (S.port 11) (dp S .ql) (feedPC pc true) (target (bus S pc) (dp S) (dc pc))
  | .inr (.inr (.inr false)) =>
    shiftRule D.L (S.port 4) (revPC pc false) (fun _ => beginPC pc)
  | .inr (.inr (.inr true)) =>
    shiftRule (outPort S op) D.L (revPC pc true) (fun _ => ret)

/-- Fan out operands directly from the old frame. In the quotient call
the multiplier leaves x on its y port, which subsequently counts bits. -/
def initEdit (op : Option Bool) (j : Fin k) : Edit 4 k :=
  if j = S.port 1 then ⟨[], .copy (if op.isSome then D.L else D.R)⟩
  else if op.isSome && decide (j = S.port 4) then ⟨[1], .empty⟩
  else if op.isSome && decide (j = S.port 11) then ⟨[], .copy D.R⟩
  else if op.getD false && decide (j = S.port 12) then ⟨[1], .empty⟩
  else if op.isSome && decide (j = D.L) then ⟨[], .empty⟩
  else ⟨[], .copy j⟩

def fitEdit (a : Fin 4) (j : Fin k) : Edit 4 k :=
  if j = S.port 1 then ⟨[], .tail j⟩
  else if j = S.port 9 then ⟨[], .tail j⟩
  else if j = S.port 0 then ⟨[a], .copy j⟩
  else ⟨[], .copy j⟩

def row (op : Option Bool) (pc : Labels q) (ret : Fin q) (a : Tag)
    (h : Tops k) : RuleX q 4 k :=
  match a with
  | .inl false => ⟨if op.isSome then beginPC pc else revPC pc false, initEdit S op⟩
  | .inl true =>
    match h (S.port 1) with
    | none => ⟨revPC pc true,fun j => ⟨[],.copy j⟩⟩
    | some _ => ⟨widthPC pc,fitEdit S ((h (S.port 9)).getD 0)⟩
  | .inr i =>
    let r := oldRow S op pc ret i h
    ⟨r.pc,fun j => Edit.old j (r.actions j)⟩

def code (op : Option Bool) (q : ℕ) : Piece q k :=
  ⟨count,num (.inl false),fun pc ret i => row S op pc ret (num.symm i)⟩

theorem code_small (op : Option Bool) : (code S op q).Small 1 := by
  intro pc ret i h j
  change ((row S op pc ret (num.symm i) h).write j).front.length ≤ 1
  cases num.symm i with
  | inl b =>
    cases b
    · simp only [row,initEdit]
      split_ifs <;> simp
    · simp only [row]
      split
      · exact Nat.zero_le _
      · simp only [fitEdit]
        split_ifs <;> simp
  | inr a =>
    simp only [row]
    cases (oldRow S op pc ret a h).actions j <;> simp [Edit.old]

def baseProgram (op : Option Bool) (pc : Labels q) (ret : Fin q) : Program q 4 k :=
  ⟨Function.extend (oldPC pc) (fun a h => some (oldRow S op pc ret a h)) (fun _ _ => none)⟩

variable {S} {op : Option Bool} {pc : Labels q} {ret : Fin q} {P : Code q k}
abbrev Mounted (S : Scratch D) (op : Option Bool) (pc : Labels q) (ret : Fin q)
    (P : Code q k) := ((code S op q).block pc ret).Installed P

theorem row_at (put : Mounted S op pc ret P) (a : Tag) (h : Tops k) :
    P.code (pcAt pc a) h = some (row S op pc ret a h) := by
  simpa only [Piece.block,code,Equiv.symm_apply_apply] using! put (num a) h

theorem run_one (put : Mounted S op pc ret P) (a : Tag) (b : Bits k) :
    let r := row S op pc ret a (tops b)
    next P ⟨pcAt pc a,b⟩ = ⟨r.pc,fun j => (r.write j).read b⟩ ∧
      ¬ halted P.control ⟨pcAt pc a,b⟩ := by
  simpa only [Piece.block,code,Equiv.symm_apply_apply] using!
    Block.execute _ put (num a) b

theorem old_at (S : Scratch D) (op : Option Bool) (pc : Labels q)
    (ret : Fin q) (i : Old) (h : Tops k) :
    (baseProgram S op pc ret).table (oldPC pc i) h = some (oldRow S op pc ret i h) := by
  simp only [baseProgram,(oldPC pc).injective.extend_apply]

theorem transfer {x y : State q k} {t : ℕ}
    (put : Mounted S op pc ret P)
    (last : run (baseProgram S op pc ret) x t = y)
    (mid : ∀ i < t, (run (baseProgram S op pc ret) x i).pc ∈ Set.range (oldPC pc))
    (save : ∀ i ≤ t, ∀ j, D.protect j →
      (run (baseProgram S op pc ret) x i).stacks j = x.stacks j) :
    Trace P (Set.range pc) D.protect x y t := by
  let Q := baseProgram S op pc ret
  have onP : On P Q (Set.range (oldPC pc)) := by
    rintro _ ⟨a,rfl⟩ h
    simp only [legacy,Q,old_at]
    exact row_at put (.inr a) h
  have eq : ∀ i ≤ t, (next P)^[i] x = run Q x i := by
    intro i hi
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [Function.iterate_succ_apply',ih (by omega),run_succ]
      exact (one_step onP _ (mid _ hi)).1
  refine ⟨(eq t le_rfl).trans last,?_,fun i hi j hj => by rw [eq _ hi]; exact save i hi j hj⟩
  intro i hi
  rw [eq i hi.le]
  obtain ⟨a,h⟩ := mid i hi
  change oldPC pc a = (run Q x i).pc at h
  generalize run Q x i = u at h ⊢
  rcases u with ⟨l,b⟩
  change oldPC pc a = l at h
  subst l
  exact ⟨⟨num (.inr a),rfl⟩,(run_one put (.inr a) b).2⟩

/-! ## The mounted multiplier and the unmodified floor path -/

theorem layout (S : Scratch D) (pc : Labels q) : Layout (bus S pc) (mp S) (dp S) where
  aliasOut := rfl
  other i hi j e := Standalone.layout.other i hi j (S.port.injective e)
  sz e := Standalone.layout.sz (S.port.injective e)
  sc e := Standalone.layout.sc (S.port.injective e)
  zc e := Standalone.layout.zc (S.port.injective e)
  mulAway j :=
    ⟨fun e => (Standalone.layout.mulAway j).1 (S.port.injective e),
     fun e => (Standalone.layout.mulAway j).2.1 (S.port.injective e),
     fun e => (Standalone.layout.mulAway j).2.2 (S.port.injective e)⟩
  divAway j :=
    ⟨fun e => (Standalone.layout.divAway j).1 (S.port.injective e),
     fun e => (Standalone.layout.divAway j).2.1 (S.port.injective e),
     fun e => (Standalone.layout.divAway j).2.2 (S.port.injective e)⟩

theorem mul_inst (S : Scratch D) (op : Option Bool) (pc : Labels q) (ret : Fin q) :
    NativeStackCompiler.Installed boolCodec Floor.Mul.table (mp S) (mc pc)
      (mr op pc) (baseProgram S op pc ret) :=
  fun i h => old_at S op pc ret (.inl i) h

theorem mul_sep (op : Option Bool) (pc : Labels q) :
    NativeStackCompiler.Separate Floor.Mul.table (mc pc) (mr op pc) := by
  intro i v e
  change oldPC pc (.inl i) = _ at e
  cases op with
  | none => cases (oldPC pc).injective (show oldPC pc (.inl i) = revPC pc true from e)
  | some u => cases (oldPC pc).injective (show oldPC pc (.inl i) = feedPC pc false from e)

theorem div_inst (S : Scratch D) (op : Option Bool) (pc : Labels q) (ret : Fin q) :
    NativeStackCompiler.Installed symCodec Floor.Div.code (dp S) (dc pc)
      (dr pc) (baseProgram S op pc ret) :=
  fun i h => old_at S op pc ret (.inr (.inl i)) h

theorem div_sep (pc : Labels q) :
    NativeStackCompiler.Separate Floor.Div.code (dc pc) (dr pc) := by
  intro i v e
  cases num.injective (pc.injective
    (show pcAt pc (.inr (.inr (.inl i))) = pcAt pc (.inl true) from e))

theorem feed_inst (S : Scratch D) (up : Bool) (pc : Labels q) (ret : Fin q) :
    Loaded (baseProgram S (some up) pc ret) (bus S pc) (dp S) (dc pc) (feedPC pc false) :=
  ⟨old_at S (some up) pc ret (.inr (.inr (.inl false))),
   old_at S (some up) pc ret (.inr (.inr (.inl true)))⟩

theorem old_active (S : Scratch D) (up : Bool) (pc : Labels q) {i : Fin q}
    (a : Active (bus S pc) (mc pc) (mr (some up) pc) (dc pc) i) :
    i ∈ Set.range (oldPC pc) := by
  rcases a with ⟨j,rfl⟩|rfl|rfl|⟨j,rfl⟩
  · exact ⟨.inl j,rfl⟩
  · exact ⟨.inr (.inr (.inl false)),rfl⟩
  · exact ⟨.inr (.inr (.inl true)),rfl⟩
  · exact ⟨.inr (.inl j),rfl⟩

theorem outside {j : Fin k} (hj : D.protect j) (S : Scratch D) (i) :
    j ≠ S.port i := fun e => S.free i (e ▸ hj)

theorem outsideL {j : Fin k} (hj : D.protect j) : j ≠ D.L :=
  fun e => D.left_free (e ▸ hj)

def boot (S : Scratch D) (op : Option Bool) (b : Bits k) : Bits k :=
  fun j => (initEdit S op j).read b

theorem boot_run (put : Mounted S op pc ret P) (b : Bits k) :
    Trace P (Set.range pc) D.protect ⟨start pc,b⟩
      ⟨if op.isSome then beginPC pc else revPC pc false,boot S op b⟩ 1 := by
  obtain ⟨e,h⟩ := run_one put (.inl false) b
  refine Trace.one e h ⟨num (.inl false),rfl⟩ ?_
  intro j hj
  change (initEdit S op j).read b = b j
  simp [initEdit,outside hj S,outsideL hj,Edit.read,Origin.read]

theorem wire_enc (x : Word) : wire boolCodec x = enc x := wire_bits x

theorem reencode (S : Scratch D) (pc : Labels q) (op : Option Bool)
    (b : Bits k) (x m : Word)
    (hx : b (S.port 0) = []) (hy : b (S.port 1) = enc x)
    (hs : b (S.port 2) = []) (ho : b (S.port 3) = [])
    (hm : b (S.port 4) = enc m) :
    NativeStackCompiler.encode boolCodec Floor.Mul.table (mp S) (mc pc) (mr op pc)
      b (Floor.Mul.enter (outer false false [] x m)) = ⟨beginPC pc,b⟩ := by
  unfold NativeStackCompiler.encode
  congr 1
  funext j
  by_cases hit : ∃ i, mp S i = j
  · obtain ⟨i,rfl⟩ := hit
    rw [store_at,wire_enc]
    cases i
    · exact hx.symm
    · exact hy.symm
    · exact hs.symm
    · exact ho.symm
    · exact hm.symm
  · exact store_away _ _ _ _ _ (not_exists.mp hit)

theorem last_shift (put : Mounted S op pc ret P) (b : Bits k) (x : Word)
    (h : b (outPort S op) = enc x) (l : b D.L = []) :
    ∃ w, w D.L = enc x.reverse ∧ Trace P (Set.range pc) D.protect
      ⟨revPC pc true,b⟩ ⟨ret,w⟩ (x.length+1) := by
  have ne : outPort S op ≠ D.L := by cases op <;> exact S.left _
  have run₁ := shift_run (P := baseProgram S op pc ret) (here := revPC pc true)
    (exit := fun _ => ret) ne (old_at S op pc ret (.inr (.inr (.inr true)))) b
  dsimp only at run₁
  have len : (b (outPort S op)).length = x.length := by simp [h,enc]
  rw [len] at run₁
  refine ⟨shifted b (outPort S op) D.L,by simp [shifted,h,l,enc,List.map_reverse],
    transfer put run₁.1 ?_ ?_⟩
  · exact fun i hi => ⟨.inr (.inr (.inr true)),(run₁.2.1 i hi).symm⟩
  · intro i hi j hj
    exact run₁.2.2 i hi j (by cases op <;> exact outside hj S _) (outsideL hj)

theorem determined {X Y : Type} {f : Box X Y} {x : X} {y z : Y} {t u : ℕ}
    (a : f.Runs x t y) (b : f.Runs x u z) : t = u ∧ y = z := by
  obtain ⟨v,h,rfl⟩ := a
  obtain ⟨w,g,rfl⟩ := b
  have e : t = u := le_antisymm (h.lower (by rw [g.1,g.2.1])) (g.lower (by rw [h.1,h.2.1]))
  subst u
  exact ⟨rfl,congrArg f.out (h.1.symm.trans g.1)⟩

/-! ## Product: two reversals surround the actual five-port call. -/

theorem product_core (D : Ports k) (S : Scratch D) (q : ℕ) :
    D.Core .product (code S none q) 32 := by
  intro x y z t _ runs P pc ret _ put b fresh hl hr
  let w := Floor.product x.reverse y
  have mul : rawMul.Runs (x.reverse,y) (Floor.Mul.clockTotal x.reverse y) w :=
    ⟨_,Floor.mul_first x.reverse y,rfl⟩
  obtain ⟨rfl,rfl⟩ := determined ((((reversed x).left y).chain mul).chain (reversed w))
    (show times.Runs (x,y) t z from runs)
  have empty (i) := fresh (S.port i) (S.free i) (S.left i) (S.right i)
  let a := boot S none b
  have aL : a D.L = enc x := by
    simp [a,boot,initEdit,(S.left 1).symm,Edit.read,Origin.read,hl]
  have ae (i) : a (S.port i) = if i = 1 then enc y else [] := by
    by_cases h : i = 1 <;>
      simp [a,boot,initEdit,S.port.injective.eq_iff,h,Edit.read,Origin.read,hr,empty]
  let c := shifted a D.L (S.port 4)
  have first := shift_run (P := baseProgram S none pc ret)
    (here := revPC pc false) (exit := fun _ => beginPC pc)
    (S.left 4).symm (old_at S none pc ret (.inr (.inr (.inr false)))) a
  dsimp only at first
  rw [show (a D.L).length = x.length by simp [aL,enc]] at first
  have pre : Trace P (Set.range pc) D.protect ⟨start pc,b⟩
      ⟨beginPC pc,c⟩ (1+(x.length+1)) := by
    refine (boot_run put b).cat (transfer put first.1 ?_ ?_)
    · exact fun j hj => ⟨.inr (.inr (.inr false)),(first.2.1 j hj).symm⟩
    · exact fun j hj i hi => first.2.2 j hj i (outsideL hi) (outside hi S 4)
  have cL : c D.L = [] := by simp [c,shifted,(S.left 4).symm]
  have ce := reencode S pc none c y x.reverse
    (by simp [c,shifted,S.left,S.port.injective.eq_iff,ae])
    (by simp [c,shifted,S.left,S.port.injective.eq_iff,ae])
    (by simp [c,shifted,S.left,S.port.injective.eq_iff,ae])
    (by simp [c,shifted,S.left,S.port.injective.eq_iff,ae])
    (by simp [c,shifted,aL,ae,enc,List.map_reverse])
  obtain ⟨u,_,hu,seg,_⟩ := product_return (mul_inst S none pc ret) (mul_sep none pc)
    c x.reverse y
  rw [ce] at seg
  let a' := afterMul (mp S) c y w
  have mid : Trace P (Set.range pc) D.protect ⟨beginPC pc,c⟩
      ⟨revPC pc true,a'⟩ u := by
    refine transfer put seg.1 ?_ ?_
    · intro i hi
      obtain ⟨v,hv⟩ := (seg.2.1 i hi).1
      exact ⟨.inl v,hv.symm⟩
    · exact fun j hj i hi => seg.2.2 j hj i (fun _ => (outside hi S _).symm)
  have out : a' (mp S .out) = enc w := by
    unfold a' afterMul
    rw [store_at,wire_enc]
    rfl
  have left : a' D.L = [] :=
    (store_away _ _ _ _ _ (fun i => S.left (Standalone.mulPort i))).trans cL
  obtain ⟨e,he,g⟩ := last_shift put a' w out left
  exact ⟨_,e,by omega,by omega,he,(pre.cat mid).cat g⟩

/-! ## Logical observations used to size the physical quotient. -/

theorem div_time {x y z : Word} {t : ℕ} {up : Bool} {d : Floor.Div.Cfg}
    (full : First Floor.tick Floor.done (TapeDiv.init up x y)
      (Floor.time [true] x y []) (.div d))
    (runs : (TapeDiv.quotient up).Runs (x,y) t z) :
    Floor.time [true] x y [] ≤ t ∧ x.length ≤ t := by
  have a : Floor.time [true] x y [] ≤ t := by
    by_contra! lt
    have eq (i : ℕ) (hi : i ≤ t) :
        TapeDiv.tickLane^[i] (.run x (TapeDiv.init up x y)) =
          .run x (Floor.tick^[i] (TapeDiv.init up x y)) := by
      induction i with
      | zero => rfl
      | succ i ih =>
        rw [Function.iterate_succ_apply',ih (by omega),Function.iterate_succ_apply']
        simp [TapeDiv.tickLane,full.2.2 i (by omega)]
    obtain ⟨v,h,_⟩ := runs
    have stop : TapeDiv.finished (TapeDiv.tickLane^[t] (.run x (TapeDiv.init up x y))) = true :=
      h.1.symm ▸ h.2.1
    rw [eq t le_rfl] at stop
    contradiction
  refine ⟨a,le_trans ?_ a⟩
  simp only [Floor.time,Floor.Mul.clockTotal,NoPECoefficientMultiplyOuter.clock,
    NoPECoefficientMultiplyOuter.oneClock]
  omega

theorem digits_step (n : ℕ) (w : Word) :
    digits (n+1) (valueLE w) =
      w.head?.getD false :: digits n (valueLE w.tail) := by
  cases w with
  | nil => simp [digits,valueLE]
  | cons b t =>
    have h : decide (valueLE (b::t) % 2 = 1) = b ∧ valueLE (b::t)/2 = valueLE t := by
      cases b <;> simp [valueLE]
      omega
    rw [digits,h.1,h.2]
    rfl

theorem fit_run (put : Mounted S op pc ret P) (b : Bits k) (x w rev : Word)
    (hx : b (S.port 1) = enc x) (hw : b (S.port 9) = enc w)
    (hr : b (S.port 0) = enc rev) (hl : b D.L = []) :
    ∃ e, e (S.port 0) = enc ((digits x.length (valueLE w)).reverse ++ rev) ∧
      e D.L = [] ∧ Trace P (Set.range pc) D.protect ⟨widthPC pc,b⟩
        ⟨revPC pc true,e⟩ (x.length+1) := by
  induction x generalizing b w rev with
  | nil =>
    refine ⟨b,hr,hl,?_⟩
    obtain ⟨eq,live⟩ := run_one put (.inl true) b
    refine Trace.one ?_ live ⟨num (.inl true),rfl⟩ (fun _ _ => rfl)
    rw [eq]
    simp only [row,tops,hx,enc,List.map_nil,List.head?_nil]
    rfl
  | cons a x ih =>
    let bit := w.head?.getD false
    let c : Bits k := fun i => (fitEdit S (NativeStackCompiler.low bit) i).read b
    have tick : Trace P (Set.range pc) D.protect ⟨widthPC pc,b⟩ ⟨widthPC pc,c⟩ 1 := by
      obtain ⟨eq,live⟩ := run_one put (.inl true) b
      refine Trace.one ?_ live ⟨num (.inl true),rfl⟩ ?_
      · rw [eq]
        have top : (tops b (S.port 9)).getD 0 = NativeStackCompiler.low bit := by
          unfold tops bit
          rw [hw]
          cases w <;> rfl
        have used : tops b (S.port 1) = some (NativeStackCompiler.low a) := by
          unfold tops
          rw [hx]
          rfl
        simp only [row,used,top]
        rfl
      · intro j hj
        change c j = b j
        simp [c,fitEdit,outside hj S,Edit.read,Origin.read]
    have cx : c (S.port 1) = enc x := by
      simp [c,fitEdit,Edit.read,Origin.read,hx,enc]
    have cw : c (S.port 9) = enc w.tail := by
      simp [c,fitEdit,Edit.read,Origin.read,hw,S.port.injective.eq_iff,enc]
    have cr : c (S.port 0) = enc (bit::rev) := by
      simp [c,fitEdit,Edit.read,Origin.read,hr,S.port.injective.eq_iff,enc,
        NativeStackCompiler.low]
    have cl : c D.L = [] := by
      simp [c,fitEdit,Edit.read,Origin.read,hl,fun i => (S.left i).symm]
    obtain ⟨e,r,l,g⟩ := ih c w.tail (bit::rev) cx cw cr cl
    refine ⟨e,?_,l,?_⟩
    · rw [List.length_cons,digits_step,List.reverse_cons,List.append_assoc]
      exact r
    · rw [List.length_cons,show x.length + 1 + 1 = 1 + (x.length+1) by omega]
      exact tick.cat g

theorem div_setup (S : Scratch D) (pc : Labels q) (up : Bool)
    (x y : Word) (b : Bits k) (fresh : D.fresh b)
    (hl : b D.L = enc x) (hr : b D.R = enc y) :
    let c := boot S (some up) b
    c D.L = [] ∧ Arguments (bus S pc) (dp S) c y [] (xor up false) ∧
    NativeStackCompiler.encode boolCodec Floor.Mul.table (mp S) (mc pc) (mr (some up) pc)
      c (Floor.Mul.enter (outer false false [] x [true])) = ⟨beginPC pc,c⟩ := by
  have empty (i) := fresh (S.port i) (S.free i) (S.left i) (S.right i)
  refine ⟨?_,⟨?_,?_,?_,?_⟩,reencode _ _ _ _ _ _ ?_ ?_ ?_ ?_ ?_⟩
  · simp [boot,initEdit,fun i => (S.left i).symm,Edit.read,Origin.read]
  · change boot S (some up) b (S.port 10) = []
    simp [boot,initEdit,S.left,S.port.injective.eq_iff,Edit.read,Origin.read,empty]
  · change boot S (some up) b (S.port 11) = _
    simp [boot,initEdit,S.port.injective.eq_iff,Edit.read,Origin.read,hr,wire_enc]
  · change (boot S (some up) b (S.port 12)).head?.isSome = _
    cases up <;> simp [boot,initEdit,S.left,S.port.injective.eq_iff,Edit.read,Origin.read,empty]
  · intro i hi
    cases i <;> first | contradiction | simp +decide [dp,boot,initEdit,S.left,
      S.port.injective.eq_iff,Edit.read,Origin.read,empty]
  all_goals simp [boot,initEdit,S.left,S.port.injective.eq_iff,Edit.read,Origin.read,empty,hl,enc]

theorem passed {j : Fin k} (S : Scratch D) (pc : Labels q) (c : Bits k)
    (x : Word) (d : Floor.Div.Cfg) (h : ∀ i, dp S i ≠ j)
    (s : j ≠ S.port 10) (v : j ≠ S.port 11) :
    let a := afterMul (mp S) c x (Floor.product [true] x)
    store symCodec (dp S) (fed (bus S pc) (dp S) a) d.stk j = a j := by
  dsimp only
  rw [store_away _ _ _ _ _ h]
  simp [fed,shifted,bus,s,v,(h .ql).symm]

theorem divide_path {up : Bool} (put : Mounted S (some up) pc ret P)
    (x y w : Word) (b : Bits k) (fresh : D.fresh b)
    (hl : b D.L = enc x) (hr : b D.R = enc y)
    {d : Floor.Div.Cfg} (actual : First Floor.tick Floor.done
      (TapeDiv.init up x y) (Floor.time [true] x y []) (.div d))
    (qr : d.stk .qr = w.map NoPECoefficientDivisionTM2Writeback.Sym.digit) :
    ∃ t e, t ≤ 16 * Floor.time [true] x y [] ∧
      e (S.port 0) = [] ∧ e (S.port 1) = enc x ∧ e (S.port 9) = enc w ∧ e D.L = [] ∧
      Trace P (Set.range pc) D.protect ⟨start pc,b⟩ ⟨widthPC pc,e⟩ (1+t) := by
  let c := boot S (some up) b
  let a := afterMul (mp S) c x (Floor.product [true] x)
  let e := store symCodec (dp S) (fed (bus S pc) (dp S) a) d.stk
  obtain ⟨cl,args,ce⟩ := div_setup S pc up x y b fresh hl hr
  obtain ⟨t,ht,endRun,mid,save⟩ := floor_path (layout S pc)
    (mul_inst S (some up) pc ret) (mul_sep (some up) pc) (feed_inst S up pc ret)
    (div_inst S (some up) pc ret) (div_sep pc) (sm := up) (sx := false) args actual
  rw [ce] at endRun mid save
  refine ⟨t,e,ht,?_,?_,?_,?_,?_⟩
  · have pass : e (S.port 0) = a (S.port 0) := passed S pc c x d
      (by intro i; apply S.port.injective.ne; cases i <;> decide)
      (by simp [S.port.injective.eq_iff]) (by simp [S.port.injective.eq_iff])
    rw [pass]
    change a (mp S .x) = []
    unfold a afterMul
    rw [store_at]
    rfl
  · have pass : e (S.port 1) = a (S.port 1) := passed S pc c x d
      (by intro i; apply S.port.injective.ne; cases i <;> decide)
      (by simp [S.port.injective.eq_iff]) (by simp [S.port.injective.eq_iff])
    rw [pass]
    change a (mp S .y) = enc x
    unfold a afterMul
    rw [store_at,wire_enc]
    rfl
  · change e (dp S .qr) = _
    unfold e
    rw [store_at,qr,wire_digits,wire_enc]
  · exact (passed S pc c x d (fun i => S.left (Standalone.divPort i))
      (S.left 10).symm (S.left 11).symm).trans
      ((store_away boolCodec (mp S) c _ D.L (fun i => S.left (Standalone.mulPort i))).trans cl)
  · refine (boot_run put b).cat (transfer put endRun ?_ ?_)
    · exact fun j hj => old_active S up pc (mid j hj)
    · exact fun j hj i hi => save j hj i
        (fun _ => (outside hi S _).symm) (fun _ => (outside hi S _).symm)
        (outside hi S 10) (outside hi S 11)

theorem divide_core (D : Ports k) (S : Scratch D) (q : ℕ) (up : Bool) :
    D.Core (.divide up) (code S (some up) q) 32 := by
  intro x y z t valid runs P pc ret _ put b fresh hl hr
  have hy : 0 < valueLE y := valid
  have hrun : (TapeDiv.quotient up).Runs (x,y) t z := runs
  obtain ⟨d,w,actual,qr,hv,_⟩ := TapeDiv.computed up x y hy
  obtain ⟨hF,hX⟩ := div_time actual hrun
  obtain ⟨u,v,_,same,len,value⟩ := TapeDiv.quotient_runs up x y hy
  obtain ⟨_,rfl⟩ := determined hrun same
  have exactWord : digits x.length (valueLE w) = z := by
    rw [← len,hv,← value]
    exact Endpoint.full_digits z
  obtain ⟨n,e,hn,e0,e1,e9,el,g⟩ := divide_path put x y w b fresh hl hr actual qr
  obtain ⟨f,fe,fl,h⟩ := fit_run put e x w [] e1 e9 e0 el
  rw [exactWord,List.append_nil] at fe
  obtain ⟨a,ha,r⟩ := last_shift put f z.reverse fe fl
  rw [List.reverse_reverse] at ha
  rw [List.length_reverse,len] at r
  exact ⟨_,a,by omega,by omega,ha,(g.cat h).cat r⟩

/-- The left stack returns the exact raw product word, including its
representation of zero. Each of the two reversals pays for dispatch. -/
def product (D : Ports k) (S : Scratch D) (q : ℕ) : Ports.Primitive D q .product 32 1 :=
  ⟨code S none q,code_small S none,product_core D S q⟩

/-- False for floor, true for ceiling. The divider supplies the sign
correction. The post-pass restores the width of the input, even for zero. -/
def divide (D : Ports k) (S : Scratch D) (q : ℕ) (up : Bool) :
    Ports.Primitive D q (.divide up) 32 1 :=
  ⟨code S (some up) q,code_small S (some up),divide_core D S q up⟩

def productCount := count
def divideCount := count

theorem product_count (D : Ports k) (S : Scratch D) (q : ℕ) :
    (product D S q).code.count = productCount := rfl

theorem divide_count (D : Ports k) (S : Scratch D) (q : ℕ) (up : Bool) :
    (divide D S q up).code.count = divideCount := rfl

/-- At any disjoint continuation the strict control prefix has not yet
returned. The same execution gives the three-group clock, stack equality
on the protected lanes and the terminal carrier frame. -/
theorem first_return (S : Scratch D) (op : Option Bool)
    (x y z : Word) (t : ℕ)
    (valid : (op.elim Gate.product Gate.divide).valid (valueLE y))
    (runs : (op.elim Gate.product Gate.divide).apply.Runs (x,y) t z)
    (pc : Labels q) (ret : Fin q) (away : ∀ i, pc i ≠ ret)
    (put : Mounted S op pc ret P) (b : Bits k) (fresh : D.fresh b)
    (hl : b D.L = enc x) (hr : b D.R = enc y) :
    let init : State q k := ⟨start pc,b⟩
    ∃ (d : ℕ) (w : Bits k), 0 < d ∧ d ≤ 32*(t+1) ∧ w D.L = enc z ∧
      Trace P (Set.range pc) D.protect init ⟨ret,w⟩ d ∧
      (∀ i < d, ((next P)^[i] init).pc ≠ ret) ∧
      Groups.run (steps P d) (pack init 0) = pack ⟨ret,w⟩ 0 ∧
      ∀ j ≤ 3*d, ∀ i, D.protect i →
        Groups.run ((steps P d).take j) (pack init 0)
          (regIndex q 4 k (data (stack i))) = Stack.encode (b i) := by
  have core : D.Core (op.elim Gate.product Gate.divide) (code S op q) 32 := by
    cases op with
    | none => exact product_core D S q
    | some up => exact divide_core D S q up
  obtain ⟨d,w,lo,hi,e,tr⟩ := core x y z t valid runs P pc ret away put b fresh hl hr
  refine ⟨d,w,lo,hi,e,tr,?_,tr.groups.1,fun j hj => (tr.groups.2 j hj).2.2.1⟩
  intro i hi
  obtain ⟨a,ha⟩ := (tr.mid i hi).1
  exact fun h => away a (ha.trans h)

end
end Coconut.ParallelStore.Tree.PQ
