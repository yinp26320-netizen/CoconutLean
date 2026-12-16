import Coconut.F3CoefficientRun

/-!
# The signed shift, division and accumulation interval of F.3

145-page draft e882d36c, pp. 104–105 and 116–117. The local clocks
below count table instructions. One instruction is three groups. Neither
number includes entering the row or executing the caller's continuation.

The eight lanes are rl, rr, il, ir, ql, qr, the sign-extended accumulator
and the row marks. The divider uses its existing two-cell encoding for
packed symbols. During alignment rl holds the reversed marks; once they
have moved back to the marks lane, rl receives the reversed sum.
-/

namespace Coconut.F3ShiftRow
open C7R6StackTable ParallelStore F3CoefficientRun
open NativeStackCompiler (symCodec boolCodec wire low high pair)
open NoPECoefficientDivisionTM2Cursor (Port Reg)
open NoPECoefficientDivisionTM2Writeback (Sym)
open NoPECoefficientMultiplyCarry (digit carry)
open NoPECoefficientDivisionWriteback (decode)
open Turing

noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 8192
variable {q k : ℕ}

abbrev W := List Bool
abbrev Cells := List (Fin 4)
abbrev Local := Fin 8 → Cells
abbrev View := Fin 8 → Option (Fin 4)
abbrev Bank8 (k : ℕ) := ParallelStore.Bank 4 k
abbrev Host (q k : ℕ) := ParallelStore.Table q 4 k
abbrev Frame (q k : ℕ) := C7R6StackTable.Config q 4 k
abbrev Micro := NativeStackCompiler.PC Shift.code

structure Site (q k : ℕ) where
  p : Fin 8 ↪ Fin k
  pc : Fin (2^23) ↪ Fin q
  ret : Bool ↪ Fin q
  apart : ∀ i z, pc i ≠ ret z

inductive Aux where
  | dispatch (s b : Bool)
  | clean (s b : Bool)
  | half (s b : Bool) (i : Fin 8)
  | align (s b : Bool)
  | second (s b : Bool)
  | scan (s b c : Bool)
  | skip (s b c : Bool)
  | rewind (s : Bool)
  deriving Fintype

abbrev Address := (Bool × Micro) ⊕ Aux

theorem bound (l : Shift.PC) : NativeStackCompiler.primitiveCount (Shift.code l) ≤ 6 := by
  have eq (a : NoPECoefficientNumeratorShift.Stmt) :
      NativeStackCompiler.primitiveCount a = NoPECoefficientNumeratorShift.primitiveCount a := by
    induction a <;> simp_all only [NativeStackCompiler.primitiveCount,
      NoPECoefficientNumeratorShift.primitiveCount]
  rw [eq]
  exact NoPECoefficientNumeratorShift.bounded_code l

theorem span_le (a : NoPECoefficientNumeratorShift.Stmt) :
    NativeStackCompiler.span a + 1 ≤ 2 ^ NativeStackCompiler.primitiveCount a := by
  induction a with
  | push _ _ _ ih | pop _ _ _ ih | peek _ _ _ ih | load _ _ ih =>
    simp only [NativeStackCompiler.span,NativeStackCompiler.primitiveCount,pow_add,pow_one]
    omega
  | branch _ x y hx hy =>
    have a := Nat.pow_le_pow_right (by decide : (0:ℕ) < 2)
      (le_max_left (NativeStackCompiler.primitiveCount x) (NativeStackCompiler.primitiveCount y))
    have b := Nat.pow_le_pow_right (by decide : (0:ℕ) < 2)
      (le_max_right (NativeStackCompiler.primitiveCount x) (NativeStackCompiler.primitiveCount y))
    simp only [NativeStackCompiler.span,NativeStackCompiler.primitiveCount,pow_add,pow_one]
    omega
  | goto | halt => exact le_rfl

theorem capacity : Fintype.card Address ≤ 2^23 := by
  have n : Fintype.card Shift.PC = 14 := by decide
  have r : Fintype.card Reg = 176 := by decide
  have aux : Fintype.card Aux ≤ 128 := by decide
  have len (i : Shift.PC) : NativeStackCompiler.span (Shift.code i) ≤ 63 := by
    have := (span_le (Shift.code i)).trans (Nat.pow_le_pow_right (by decide) (bound i))
    omega
  have total : Fintype.card ((i : Shift.PC) × Fin (NativeStackCompiler.span (Shift.code i))) ≤
      14 * 63 := by
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    exact (Finset.sum_le_sum (s := Finset.univ) (fun i _ => len i)).trans
      (by simp [n])
  simp only [Address,Micro,NativeStackCompiler.PC,Fintype.card_sum,Fintype.card_prod,
    Fintype.card_option,Fintype.card_bool,r]
  omega

def reserve : Address ↪ Fin (2^23) :=
  (Fintype.equivFin Address).toEmbedding.trans (Fin.castLEEmb capacity)

def number : Port ↪ Fin 8 where
  toFun
    | .rl => 0
    | .rr => 1
    | .il => 2
    | .ir => 3
    | .ql => 4
    | .qr => 5
  inj' := by intro a b; cases a <;> cases b <;> decide

variable (d : Site q k)
def lane := number.trans d.p
def addr := reserve.trans d.pc
def callPC (s : Bool) : Micro ↪ Fin q where
  toFun a := addr d (.inl (s,a))
  inj' _ _ h := (Prod.mk.inj (Sum.inl.inj ((addr d).injective h))).2

def loc (a : Aux) := addr d (.inr a)
def returned (s : Bool) (v : Reg) := loc d (.dispatch s v.a)

def file (base : Bank8 k) (v : Local) : Bank8 k := Function.extend d.p v base

@[simp] theorem file_at (base : Bank8 k) (v : Local) (i : Fin 8) :
    file d base v (d.p i) = v i := d.p.injective.extend_apply _ _ _

def external (i : Fin k) := ∀ a, d.p a ≠ i
theorem file_off (base : Bank8 k) (v : Local) {i : Fin k} (away : external d i) :
    file d base v i = base i := Function.extend_apply' _ _ _ (not_exists.mpr away)

def bits (w : W) := wire boolCodec w
def syms (a : List Sym) := wire symCodec a

def b8 (l r i j u v x m : Cells) : Local := ![l,r,i,j,u,v,x,m]
def clear8 (x m : W) (v l r i j u : List Sym) :=
  b8 (syms l) (syms r) (syms i) (syms j) (syms u) (syms v) (bits x) (bits m)

def add8 (m : W) : Add → Local
  | .scan _ _ _ x v tmp => b8 (bits tmp) [] [] [] [] (syms v) (bits x) (bits m)
  | .rewind _ tmp x => b8 (bits tmp) [] [] [] [] [] (bits x) (bits m)
  | .done _ x => b8 [] [] [] [] [] [] (bits x) (bits m)

def addPC : Add → Fin q
  | .scan s b c _ _ _ => loc d (.scan s b c)
  | .rewind s _ _ => loc d (.rewind s)
  | .done s _ => d.ret s

def pos (base : Bank8 k) (l : Fin q) (v : Local) : Frame q k := ⟨l,file d base v⟩

def nativeBase (base : Bank8 k) (x m : W) := file d base (b8 [] [] [] [] [] [] (bits x) (bits m))

def position (base : Bank8 k) : Row → Frame q k
  | .native a s x m => NativeStackCompiler.encode symCodec Shift.code (lane d)
      (callPC d s) (returned d s) (nativeBase d base x m) a
  | .clear s b x m v l r i j u => pos d base (loc d (.clean s b)) (clear8 x m v l r i j u)
  | .align s b x m t v => pos d base (loc d (.align s b))
      (b8 (bits t) [] [] [] [] (syms v) (bits x) (bits m))
  | .add m a => pos d base (addPC d a) (add8 m a)

theorem stored (base : Bank8 k) (a : Shift.Cfg) (x m : W) :
    NativeStackCompiler.store symCodec (lane d) (nativeBase d base x m) a.stk =
      file d base (clear8 x m (a.stk .qr) (a.stk .rl) (a.stk .rr) (a.stk .il)
        (a.stk .ir) (a.stk .ql)) := by
  funext i
  by_cases h : ∃ j, lane d j = i
  · obtain ⟨j,rfl⟩ := h
    rw [NativeStackCompiler.store_at]
    change _ = file d _ _ (d.p (number j))
    rw [file_at]
    cases j <;> rfl
  rw [NativeStackCompiler.store_away _ _ _ _ _ (not_exists.mp h)]
  unfold nativeBase
  by_cases g : ∃ j, d.p j = i
  · obtain ⟨j,rfl⟩ := g
    rw [file_at,file_at]
    have away (v : Port) : number v ≠ j := fun e => h ⟨v,congrArg d.p e⟩
    fin_cases j
    · exact (away .rl rfl).elim
    · exact (away .rr rfl).elim
    · exact (away .il rfl).elim
    · exact (away .ir rfl).elim
    · exact (away .ql rfl).elim
    · exact (away .qr rfl).elim
    · rfl
    · rfl
  rw [file_off d _ _ (not_exists.mp g),file_off d _ _ (not_exists.mp g)]

/-! ## Finite dispatch on the observed heads -/

inductive Put where
  | stay | pop | push (a : Fin 4) | clear | fromLane (a : Fin 4) (i : Fin 8)

def putAt (j : Fin k) : Put → Edit 4 k
  | .stay => ⟨[],.copy j⟩
  | .pop => ⟨[],.tail j⟩
  | .push a => ⟨[a],.copy j⟩
  | .clear => ⟨[],.empty⟩
  | .fromLane a i => ⟨[a],.copy (d.p i)⟩

def written (v : Local) (i : Fin 8) : Put → Cells
  | .stay => v i
  | .pop => (v i).tail
  | .push a => a :: v i
  | .clear => []
  | .fromLane a j => a :: v j

abbrev Ops := Fin 8 → Put
def none8 : Ops := fun _ => .stay
def pop8 (i : Fin 8) : Ops := fun j => if j = i then .pop else .stay
def op8 (l r i j u v x m : Put) : Ops := ![l,r,i,j,u,v,x,m]
def heads (v : Local) : View := fun i => (v i).head?
def packed (a : Fin 4) : Bool := decide (2 ≤ a.val)
def bitOf (a : Fin 4) : Bool := decide (a.val = 1)

def dropOne (s b : Bool) (i : Fin 8) (a : Fin 4) : Fin q × Ops :=
  (loc d (if packed a then .half s b i else .clean s b),pop8 i)

def clean (s b : Bool) (h : View) : Fin q × Ops :=
  match h 0 with
  | some a => dropOne d s b 0 a
  | none => match h 1 with
    | some a => dropOne d s b 1 a
    | none => match h 2 with
      | some a => dropOne d s b 2 a
      | none => match h 3 with
        | some a => dropOne d s b 3 a
        | none => match h 4 with
          | some a => dropOne d s b 4 a
          | none => (loc d (.align s b),none8)

def command : Aux → View → Fin q × Ops
  | .dispatch s b, _ => (loc d (.clean s b),none8)
  | .clean s b, h => clean d s b h
  | .half s b i, _ => (loc d (.clean s b),pop8 i)
  | .align s b, h =>
    match h 7 with
    | some a => (loc d (.align s b),op8 (.push a) .stay .stay .stay .stay (.push 0) .stay .pop)
    | none => (loc d (.second s b),op8 (.push 0) .stay .stay .stay .stay .stay .stay .stay)
  | .second s b, _ =>
    (loc d (.scan s b b),op8 .clear .stay .stay .stay .stay .stay .stay (.fromLane 0 0))
  | .scan s b c, h =>
    let a := ((h 6).map bitOf).getD s
    let z := xor (bitOf ((h 5).getD 0)) b
    let nextCarry := carry a z c
    let nextLabel := if (h 6).isNone && (h 5).isNone then Aux.rewind (highSign s b c)
      else if packed ((h 5).getD 0) then .skip s b nextCarry else .scan s b nextCarry
    (loc d nextLabel,op8 (.push (low (digit a z c))) .stay .stay .stay .stay .pop .pop .stay)
  | .skip s b c, _ => (loc d (.scan s b c),pop8 5)
  | .rewind s, h =>
    match h 0 with
    | some a => (loc d (.rewind s),op8 .pop .stay .stay .stay .stay .stay (.push a) .stay)
    | none => (d.ret s,none8)

def writes (o : Ops) : Fin k → Edit 4 k :=
  Function.extend d.p (fun i => putAt d (d.p i) (o i)) (fun j => ⟨[],.copy j⟩)

def rule : Address → (Fin k → Option (Fin 4)) → RuleX q 4 k
  | .inl (s,a), h =>
    let r := NativeStackCompiler.rule symCodec Shift.code (lane d) (callPC d s) (returned d s) a h
    ⟨r.pc,fun i => Edit.old i (r.actions i)⟩
  | .inr a, h =>
    let v := command d a (h ∘ d.p)
    ⟨v.1,writes d v.2⟩

def Installed (P : Host q k) := ∀ a h, P.code (addr d a) h = some (rule d a h)

def attach (P : Host q k) : Host q k :=
  ⟨Function.extend (addr d) (fun a h => some (rule d a h)) P.code⟩

theorem installed (P : Host q k) : Installed d (attach d P) := by
  intro a h
  simp only [attach,(addr d).injective.extend_apply]

theorem untouched (P : Host q k) {l : Fin q} (h : ∀ i, d.pc i ≠ l) :
    (attach d P).code l = P.code l :=
  by
    have off : ¬∃ a, addr d a = l := by rintro ⟨a,e⟩; exact h (reserve a) e
    simp only [attach,Function.extend_apply' _ _ _ off]

theorem leaves_return (P : Host q k) (s : Bool) :
    (attach d P).code (d.ret s) = P.code (d.ret s) :=
  untouched d P (fun i => d.apart i s)

theorem small (a : Address) (h : (Fin k → Option (Fin 4))) (i : Fin k) :
    ((rule d a h).write i).front.length ≤ 1 := by
  rcases a with ⟨s,u⟩|a
  · simp only [rule]
    cases (NativeStackCompiler.rule symCodec Shift.code (lane d) (callPC d s)
      (returned d s) u h).actions i <;> simp [Edit.old]
  · simp only [rule]
    by_cases hit : ∃ j, d.p j = i
    · obtain ⟨j,rfl⟩ := hit
      simp only [writes,d.p.injective.extend_apply]
      cases (command d a (h ∘ d.p)).2 j <;> simp [putAt]
    · simp only [writes,Function.extend_apply' _ _ _ hit]
      exact Nat.zero_le _

theorem short {P : Host q k} {H : ℕ} (old : Short P H) :
    Short (attach d P) (max 1 H) := by
  intro b i
  by_cases hit : ∃ a, addr d a = b.1
  · obtain ⟨a,ha⟩ := hit
    simp only [edit,ParallelStore.decode,← ha,installed d P a]
    exact le_trans (small d a _ i) (le_max_left _ _)
  · apply le_trans _ (le_max_right _ _)
    have h : (attach d P).code b.1 = P.code b.1 := by
      simp only [attach,Function.extend_apply' _ _ _ hit]
    simp only [edit,ParallelStore.decode,h]
    exact old b i

/-! ## One logical step and its actual interval -/

structure Interval (P : Host q k) (x y : Frame q k) (t : ℕ) : Prop where
  last : (next P)^[t] x = y
  live : ∀ i < t, ((next P)^[i] x).pc ∈ Set.range d.pc ∧ ¬ halted P.control ((next P)^[i] x)
  save : ∀ i ≤ t, ∀ j, external d j → ((next P)^[i] x).stacks j = x.stacks j

def Pulse (P : Host q k) (x y : Frame q k) :=
  ∃ t, 0 < t ∧ t ≤ 12 ∧ Interval d P x y t

variable {d} {P : Host q k} {x y z : Frame q k} {n t u : ℕ}

theorem Interval.cat (a : Interval d P x y t) (b : Interval d P y z u) :
    Interval d P x z (t+u) := by
  refine ⟨by rw [Nat.add_comm,Function.iterate_add_apply,a.last,b.last],?_,?_⟩
  · intro i hi
    by_cases h : i < t
    · exact a.live i h
    rw [← Nat.sub_add_cancel (le_of_not_gt h),Function.iterate_add_apply,a.last]
    exact b.live _ (by omega)
  · intro i hi j hj
    by_cases h : i ≤ t
    · exact a.save i h j hj
    rw [← Nat.sub_add_cancel (by omega : t ≤ i),Function.iterate_add_apply,a.last]
    have eq := a.save t le_rfl j hj
    rw [a.last] at eq
    exact (b.save _ (by omega) j hj).trans eq

theorem Interval.one (a : Interval d P x y 1) : Pulse d P x y :=
  ⟨1,by decide,by decide,a⟩

theorem Interval.two (a : Interval d P x y 1) (b : Interval d P y z 1) :
    Pulse d P x z := ⟨2,by decide,by decide,a.cat b⟩

theorem write_read (d : Site q k) (base : Bank8 k) (v : Local) (o : Ops) :
    (fun j => (writes d o j).read (file d base v)) =
      file d base (fun i => written v i (o i)) := by
  funext j
  by_cases hit : ∃ i, d.p i = j
  · obtain ⟨i,rfl⟩ := hit
    simp only [writes,d.p.injective.extend_apply,file_at]
    cases o i <;> simp [putAt,Edit.read,Origin.read,written]
  · have h := not_exists.mp hit
    rw [file_off _ _ _ h]
    simp only [writes,Function.extend_apply' _ _ _ hit,Edit.read,Origin.read,List.nil_append]
    exact file_off d base v h

theorem issue (put : Installed d P) (base : Bank8 k) (a : Aux) (v : Local)
    (r : Fin q) (o : Ops) (w : Local) (cmd : command d a (heads v) = (r,o))
    (out : ∀ i, written v i (o i) = w i) :
    Interval d P (pos d base (loc d a) v) (pos d base r w) 1 := by
  have eq : next P (pos d base (loc d a) v) = pos d base r w := by
    have eye : ((fun j => (file d base v j).head?) ∘ d.p) = heads v := by
      funext i
      simp [heads]
    rw [ParallelStore.apply_next]
    simp only [pos,loc,put (.inr a) (fun i => (file d base v i).head?),rule,eye,cmd,write_read,funext out]
  refine ⟨eq,?_,?_⟩
  · intro i hi
    obtain rfl : i = 0 := by omega
    refine ⟨⟨reserve (.inr a),rfl⟩,?_⟩
    simp [pos,loc,halted,instruction,ParallelStore.Table.control,put (.inr a) (fun i => (file d base v i).head?)]
  · intro i hi j hj
    rcases show i = 0 ∨ i = 1 by omega with rfl|rfl
    · rfl
    · rw [Function.iterate_one,eq]
      exact (file_off d base w hj).trans (file_off d base v hj).symm

theorem native (put : Installed d P) (base : Bank8 k) (s : Bool) (b m : W)
    {a v : Shift.Cfg} (h : TM2.step Shift.code a = some v) :
    Pulse d P (position d base (.native a s b m)) (position d base (.native v s b m)) := by
  let Q := NativeStackCompiler.program symCodec Shift.code (lane d) (callPC d s) (returned d s)
  have inst : NativeStackCompiler.Installed symCodec Shift.code (lane d) (callPC d s)
      (returned d s) Q := NativeStackCompiler.program_installed symCodec Shift.code (lane d) (callPC d s) (returned d s)
  have onP : On P Q (Set.range (callPC d s)) := by
    rintro _ ⟨i,rfl⟩ f
    simp only [legacy,inst i f]
    exact put (.inl (s,i)) f
  let start := position d base (.native a s b m)
  obtain ⟨t,lo,hi,seg⟩ := NativeStackCompiler.step_sim symCodec (returned d s) inst
    bound (nativeBase d base b m) h
  have stay : ∀ i < t, (run Q start i).pc ∈ Set.range (callPC d s) ∧
      ¬ halted Q (run Q start i) := by
    intro i hi
    obtain ⟨⟨u,e⟩,ok⟩ := seg.2.1 i hi
    exact ⟨⟨u,e.symm⟩,ok⟩
  have w := inherited onP start t stay
  have eq (i) (hi : i ≤ t) : (next P)^[i] start = run Q start i := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [Function.iterate_succ_apply',ih (by omega)]
      exact (w i hi).1
  refine ⟨t,lo,hi,(eq t le_rfl).trans seg.1,?_,?_⟩
  · intro i hi
    rw [eq i hi.le]
    obtain ⟨u,e⟩ := (stay i hi).1
    exact ⟨⟨reserve (.inl (s,u)),e⟩,(w i hi).2⟩
  · intro i hi j hj
    rw [eq i hi]
    exact seg.2.2 i hi j (fun z => hj (number z))

/-! ## Clearance, alignment and the two's-complement accumulator -/

def symHead : Sym → Fin 4
  | .digit a => low a
  | .packed a _ _ => high a

def popLocal (i : Fin 8) (v : Local) : Local := fun j => written v j (pop8 i j)
def remove (i : Fin 8) (v : Local) : Sym → Local
  | .digit _ => popLocal i v
  | .packed _ _ _ => popLocal i (popLocal i v)

theorem clean_cell (put : Installed d P) (base : Bank8 k) (s b : Bool)
    (v w : Local) (i : Fin 8) (t : Sym)
    (sel : clean d s b (heads v) = dropOne d s b i (symHead t))
    (fin : remove i v t = w) :
    Pulse d P (pos d base (loc d (.clean s b)) v) (pos d base (loc d (.clean s b)) w) := by
  subst w
  have a := issue put base (.clean s b) v
    (loc d (if packed (symHead t) then .half s b i else .clean s b))
    (pop8 i) (popLocal i v) sel (fun _ => rfl)
  cases t with
  | digit u => cases u <;> exact a.one
  | packed u e f =>
    have h := issue put base (.half s b i) (popLocal i v)
      (loc d (.clean s b)) (pop8 i) (popLocal i (popLocal i v)) rfl (fun _ => rfl)
    cases u <;> exact a.two h

theorem clear_step (put : Installed d P) (base : Bank8 k) (s b : Bool)
    (x m : W) (v l r i j u : List Sym) :
    let a := Row.clear s b x m v l r i j u
    Pulse d P (position d base a) (position d base (rowStep a)) := by
  dsimp only
  cases l
  case cons t l =>
    rw [rowStep,position,position]
    apply clean_cell put base s b _ _ 0 t
    · cases t <;> rfl
    · funext h
      cases t <;> fin_cases h <;> rfl
  cases r
  case cons t r =>
    rw [rowStep,position,position]
    apply clean_cell put base s b _ _ 1 t
    · cases t <;> rfl
    · funext h
      cases t <;> fin_cases h <;> rfl
  cases i
  case cons t i =>
    rw [rowStep,position,position]
    apply clean_cell put base s b _ _ 2 t
    · cases t <;> rfl
    · funext h
      cases t <;> fin_cases h <;> rfl
  cases j
  case cons t j =>
    rw [rowStep,position,position]
    apply clean_cell put base s b _ _ 3 t
    · cases t <;> rfl
    · funext h
      cases t <;> fin_cases h <;> rfl
  cases u
  case cons t u =>
    rw [rowStep,position,position]
    apply clean_cell put base s b _ _ 4 t
    · cases t <;> rfl
    · funext h
      cases t <;> fin_cases h <;> rfl
  exact (issue put base (.clean s b) (clear8 x m v [] [] [] [] []) (loc d (.align s b))
    none8 (clear8 x m v [] [] [] [] []) rfl (fun _ => rfl)).one

theorem align_step (put : Installed d P) (base : Bank8 k) (s b : Bool)
    (x m t : W) (v : List Sym) :
    let a := Row.align s b x m t v
    Pulse d P (position d base a) (position d base (rowStep a)) := by
  dsimp only
  cases m with
  | cons a m =>
    refine Interval.one (issue put base (.align s b)
      (b8 (bits t) [] [] [] [] (syms v) (bits x) (bits (a::m))) (loc d (.align s b))
      (op8 (.push (low a)) .stay .stay .stay .stay (.push 0) .stay .pop)
      (b8 (bits (a::t)) [] [] [] [] (syms (.digit false::v)) (bits x) (bits m)) rfl ?_)
    intro i
    fin_cases i <;> rfl
  | nil =>
    let h := b8 (0 :: bits t) [] [] [] [] (syms v) (bits x) []
    refine Interval.two (issue put base (.align s b)
      (b8 (bits t) [] [] [] [] (syms v) (bits x) []) (loc d (.second s b))
      (op8 (.push 0) .stay .stay .stay .stay .stay .stay .stay) h rfl ?_)
      (issue put base (.second s b) h (loc d (.scan s b b))
        (op8 .clear .stay .stay .stay .stay .stay .stay (.fromLane 0 0))
        (b8 [] [] [] [] [] (syms v) (bits x) (bits (false::false::t))) rfl ?_)
    all_goals intro i; fin_cases i <;> rfl

def sumOps (a : Bool) :=
  op8 (.push (low a)) .stay .stay .stay .stay .pop .pop .stay

def doubled : List Sym → Bool
  | .packed _ _ _ :: _ => true
  | _ => false

theorem scan_cmd (d : Site q k) (s b c : Bool) (x m tmp : W) (v : List Sym) :
    let a := top s x
    let z := xor (qbit v) b
    let t := carry a z c
    command d (.scan s b c) (heads (add8 m (.scan s b c x v tmp))) =
      (loc d (if x.isEmpty && v.isEmpty then Aux.rewind (highSign s b c)
        else if doubled v then .skip s b t else .scan s b t), sumOps (digit a z c)) := by
  let h := heads (add8 m (.scan s b c x v tmp))
  have ex : ((h 6).map bitOf).getD s = top s x ∧ (h 6).isNone = x.isEmpty := by
    cases x with
    | nil => exact ⟨rfl,rfl⟩
    | cons a x => cases a <;> exact ⟨rfl,rfl⟩
  have ev : bitOf ((h 5).getD 0) = qbit v ∧ (h 5).isNone = v.isEmpty ∧
      packed ((h 5).getD 0) = doubled v := by
    cases v with
    | nil => exact ⟨rfl,rfl,rfl⟩
    | cons a v =>
      cases a with
      | digit a => cases a <;> exact ⟨rfl,rfl,rfl⟩
      | packed a _ _ => cases a <;> exact ⟨rfl,rfl,rfl⟩
  dsimp only
  change command d _ h = _
  simp only [command,ex.1,ex.2,ev.1,ev.2.1,ev.2.2,sumOps]

theorem scan_step (put : Installed d P) (base : Bank8 k) (s b c : Bool)
    (x m tmp : W) (v : List Sym) :
    let a := Add.scan s b c x v tmp
    Pulse d P (position d base (.add m a)) (position d base (.add m (addStep a))) := by
  let a := top s x
  let z := xor (qbit v) b
  let t := carry a z c
  let y := digit a z c :: tmp
  let u := add8 m (.scan s b c x v tmp)
  let w := b8 (bits y) [] [] [] [] (syms v).tail (bits x.tail) (bits m)
  have cmd := scan_cmd d s b c x m tmp v
  have move (i) : written u i (sumOps (digit a z c) i) = w i := by
    fin_cases i <;> first | rfl | cases x <;> rfl
  dsimp only
  rw [addStep]
  by_cases empty : (x.isEmpty && v.isEmpty) = true
  · have emptyV : v = [] := by simpa using (Bool.and_eq_true _ _ |>.mp empty).2
    have emptyX : x = [] := by simpa using (Bool.and_eq_true _ _ |>.mp empty).1
    simp only [if_pos empty] at cmd ⊢
    have e := issue put base (.scan s b c) u _ _ w cmd move
    have hw : w = add8 m (.rewind (highSign s b c) y []) := by
      unfold w
      rw [emptyV,emptyX]
      rfl
    rw [hw] at e
    exact e.one
  simp only [if_neg empty] at cmd ⊢
  by_cases h : doubled v = true
  · simp only [if_pos h] at cmd
    have e := issue put base (.scan s b c) u _ _ w cmd move
    refine e.two (issue put base (.skip s b t) w (loc d (.scan s b t))
      (pop8 5) (add8 m (.scan s b t x.tail v.tail y)) rfl ?_)
    have eq : (syms v).tail.tail = syms v.tail := by
      cases v with
      | nil => contradiction
      | cons g vs => cases g <;> first | rfl | contradiction
    intro i
    fin_cases i <;> first | rfl | exact eq
  · simp only [if_neg h] at cmd
    have e := issue put base (.scan s b c) u _ _ w cmd move
    have eq : (syms v).tail = syms v.tail := by
      cases v with
      | nil => rfl
      | cons g vs => cases g <;> first | rfl | contradiction
    unfold w at e
    rw [eq] at e
    exact e.one

theorem rewind_step (put : Installed d P) (base : Bank8 k) (s : Bool) (t x m : W) :
    let a := Add.rewind s t x
    Pulse d P (position d base (.add m a)) (position d base (.add m (addStep a))) := by
  cases t with
  | nil =>
    exact (issue put base (.rewind s) (add8 m (.rewind s [] x)) (d.ret s)
      none8 (add8 m (.done s x)) rfl (fun _ => rfl)).one
  | cons a t =>
    refine Interval.one (issue put base (.rewind s) (add8 m (.rewind s (a::t) x))
      (loc d (.rewind s)) (op8 .pop .stay .stay .stay .stay .stay (.push (low a)) .stay)
      (add8 m (.rewind s t (a::x))) rfl ?_)
    intro i
    fin_cases i <;> rfl

/-! ## Synchronization with the actual row trace -/

def finished : Row → Prop
  | .add _ (.done _ _) => True
  | _ => False

theorem pulse (put : Installed d P) (base : Bank8 k) (a : Row) (ha : ¬ finished a) :
    Pulse d P (position d base a) (position d base (rowStep a)) := by
  cases a with
  | native a s x m =>
    rw [rowStep]
    cases h : TM2.step Shift.code a with
    | some v => exact native put base s x m h
    | none =>
      rcases a with ⟨_|l,v,st⟩
      · let a : Shift.Cfg := ⟨none,v,st⟩
        let z := clear8 x m (st .qr) (st .rl) (st .rr) (st .il) (st .ir) (st .ql)
        change Pulse d P (position d base (.native a s x m)) (pos d base (loc d (.clean s v.a)) z)
        rw [position,NativeStackCompiler.encode,stored]
        exact (issue put base (.dispatch s v.a) z (loc d (.clean s v.a)) none8 z rfl
          (fun _ => rfl)).one
      · cases h
  | clear s b x m v l r i j u => exact clear_step put base s b x m v l r i j u
  | align s b x m t v => exact align_step put base s b x m t v
  | add m a =>
    cases a with
    | scan s b c x v t => exact scan_step put base s b c x m t v
    | rewind s t x => exact rewind_step put base s t x m
    | done => exact (ha trivial).elim

/-- After the divider, this potential counts remaining logical steps.
It certifies that a fixed point is never charged as another step. -/
def left : Row → ℕ
  | .native .. => 0
  | .clear _ _ x m v l r i j u =>
    l.length+r.length+i.length+j.length+u.length+1 +
      (m.length+1+(2*max x.length (m.length+v.length)+3))
  | .align _ _ x m _ v => m.length+1+(2*max x.length (m.length+v.length)+3)
  | .add _ (.scan _ _ _ x v t) => 2*max x.length v.length+t.length+3
  | .add _ (.rewind _ t _) => t.length+1
  | .add _ (.done ..) => 0

theorem left_step (a : Row) : left a ≤ left (rowStep a)+1 := by
  cases a with
  | native => exact Nat.zero_le _
  | clear s b x m v l r i j u =>
    cases l
    · cases r
      · cases i
        · cases j
          · cases u
            all_goals simp only [rowStep,left,List.length_nil,List.length_cons]; omega
          · simp only [rowStep,left,List.length_nil,List.length_cons]; omega
        · simp only [rowStep,left,List.length_nil,List.length_cons]; omega
      · simp only [rowStep,left,List.length_nil,List.length_cons]; omega
    · simp only [rowStep,left,List.length_cons]; omega
  | align s b x m t v =>
    cases m <;> simp only [rowStep,left,List.length_nil,List.length_cons] <;> omega
  | add m a =>
    cases a with
    | done => exact Nat.zero_le _
    | rewind s t x => cases t <;> simp [rowStep,addStep,left]
    | scan s b c x v t =>
      cases x <;> cases v <;>
        simp only [rowStep,addStep,List.isEmpty,List.length_cons,List.length_nil,
          Bool.false_and,Bool.true_and,Bool.false_eq_true,if_false,if_true,left,List.tail_cons,
          List.tail_nil] <;> omega

theorem left_run (a : Row) (i : ℕ) : left a ≤ left (rowStep^[i] a) + i := by
  induction i with
  | zero => exact le_rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    have := left_step (rowStep^[i] a)
    omega

theorem active {a out : Shift.Cfg} (hn : Shift.runs n a = some out)
    (stop : out.l = none) (s : Bool) (x m : W) (i : ℕ)
    (hi : i < rowTicks n x.length m.length out) :
    ¬ finished (rowStep^[i] (.native a s x m)) := by
  let f := Row.native a s x m
  have e : rowStep^[n] f = .native out s x m := native_run s x m a out n hn
  by_cases h : i ≤ n
  · intro bad
    have fix : rowStep (rowStep^[i] f) = rowStep^[i] f := by
      change finished (rowStep^[i] f) at bad
      generalize rowStep^[i] f = g at bad ⊢
      cases g with
      | add m a => cases a <;> first | rfl | contradiction
      | _ => contradiction
    have g : rowStep^[n] f = rowStep^[i] f := by
      nth_rw 1 [← Nat.sub_add_cancel h]
      rw [Function.iterate_add_apply,Function.iterate_fixed fix]
    change finished (rowStep^[i] f) at bad
    rw [← g,e] at bad
    exact bad
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show n+1 ≤ i by omega)
  have st : TM2.step Shift.code out = none := by
    rcases out with ⟨l,v,t⟩
    change l = none at stop
    subst l
    rfl
  have steps := left_run (rowStep^[n+1] f) j
  have size : left (rowStep^[n+1] f) + (n+1) = rowTicks n x.length m.length out := by
    rw [Function.iterate_succ_apply',e,rowStep,st]
    simp only [left,rowTicks,scratch]
    omega
  rw [← Function.iterate_add_apply, Nat.add_comm j] at steps
  intro bad
  have zero : left (rowStep^[n+1+j] f) = 0 := by
    change finished (rowStep^[n+1+j] f) at bad
    generalize rowStep^[n+1+j] f = g at bad ⊢
    cases g with
    | add _ a => cases a <;> first | rfl | contradiction
    | _ => contradiction
  omega

/-! ## Clock indexed by the original row, including all strict prefixes -/

structure Schedule (d : Site q k) (P : Host q k) (base : Bank8 k)
    (a : Row) (N : ℕ) (τ : ℕ → ℕ) : Prop where
  zero : τ 0 = 0
  inc : ∀ i < N, τ i < τ (i+1) ∧ τ (i+1) ≤ τ i + 12
  actual : ∀ i < N,
    Interval d P (position d base (rowStep^[i] a))
      (position d base (rowStep^[i+1] a)) (τ (i+1)-τ i)

theorem schedule (put : Installed d P) (base : Bank8 k) (a : Row)
    (early : ∀ i < n, ¬ finished (rowStep^[i] a)) :
    ∃ τ, Schedule d P base a n τ := by
  induction n with
  | zero => exact ⟨fun _ => 0,rfl,by simp,by simp⟩
  | succ n ih =>
    obtain ⟨τ,h⟩ := ih (fun i hi => early i (by omega))
    obtain ⟨u,hu,up,g⟩ := pulse put base _ (early n (by omega))
    let σ (i : ℕ) := if i ≤ n then τ i else τ n + u
    refine ⟨σ,by simp [σ,h.zero],?_,?_⟩
    · intro i hi
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with lt|rfl
      · simpa only [σ,if_pos lt.le,if_pos (Nat.succ_le_of_lt lt)] using h.inc i lt
      · simp only [σ,if_pos le_rfl,if_neg (Nat.not_succ_le_self _)]
        omega
    · intro i hi
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with lt|rfl
      · simp only [σ,if_pos lt.le,if_pos (Nat.succ_le_of_lt lt)]
        exact h.actual i lt
      · simp only [σ,if_pos le_rfl,if_neg (Nat.not_succ_le_self _),Nat.add_sub_cancel_left]
        rw [Function.iterate_succ_apply']
        exact g

variable {base : Bank8 k} {a : Row} {τ : ℕ → ℕ}

theorem Schedule.prefix_run (g : Schedule d P base a n τ) (i : ℕ) (hi : i ≤ n) :
    i ≤ τ i ∧ τ i ≤ 12*i ∧
    Interval d P (position d base a) (position d base (rowStep^[i] a)) (τ i) := by
  induction i with
  | zero =>
    rw [g.zero]
    refine ⟨le_rfl,le_rfl,rfl,by simp,?_⟩
    intro i hi
    obtain rfl : i = 0 := by omega
    intros
    rfl
  | succ i ih =>
    obtain ⟨lo,up,pre⟩ := ih (by omega)
    obtain ⟨lt,le⟩ := g.inc i hi
    refine ⟨by omega,by omega,?_⟩
    have h := pre.cat (g.actual i hi)
    rwa [Nat.add_sub_of_le lt.le] at h

theorem Interval.first (g : Interval d P x y t) (i : ℕ) (hi : i < t) (b : Bool) :
    ((next P)^[i] x).pc ≠ d.ret b := by
  obtain ⟨j,hj⟩ := (g.live i hi).1
  exact fun h => d.apart j b (hj.trans h)

theorem Interval.walk (g : Interval d P x y t) :
    ParallelStore.Walk P (fun i => (next P)^[i] x) t :=
  fun i hi => ⟨(Function.iterate_succ_apply' _ _ _).symm,(g.live i hi).2⟩

/-- Values and protected ports are tracked even between the three
groups of an instruction, including the final physical frame. -/
def Physical (d : Site q k) (P : Host q k) (x y : Frame q k) (t : ℕ) :=
  (steps P t).length = 3*t ∧
  Groups.run (steps P t) (pack x 0) = pack y 0 ∧
  ∀ j ≤ 3*t, let w := Groups.run ((steps P t).take j) (pack x 0)
    ScaleBounds.Bounded 1 w ∧ w (regIndex q 4 k carrier) = 1 ∧
    (∀ i, w (regIndex q 4 k (data i)) = values ((next P)^[j/3] x) 0 i) ∧
    (∀ i, external d i → w (regIndex q 4 k (data (stack i))) = Stack.encode (x.stacks i)) ∧
    (j < 3*t → ∀ b, ((next P)^[j/3] x).pc ≠ d.ret b)

theorem Interval.groups (g : Interval d P x y t) : Physical d P x y t := by
  obtain ⟨e,m⟩ := ParallelStore.physical g.walk
  refine ⟨ParallelStore.length P _,e.trans (congrArg (fun z => pack z 0) g.last),?_⟩
  intro j hj
  obtain ⟨size,c,v⟩ := m j hj
  refine ⟨size,c,v,?_,fun h b => g.first _ (by omega) b⟩
  intro i hi
  exact (v (stack i)).trans (congrArg Stack.encode (g.save (j/3) (by omega) i hi))

theorem Schedule.each (g : Schedule d P base a n τ) (i : ℕ) (hi : i < n) :
    let u := τ (i+1) - τ i
    1 ≤ u ∧ u ≤ 12 ∧ 3 ≤ 3*u ∧ 3*u ≤ 36 ∧
    Physical d P (position d base (rowStep^[i] a))
      (position d base (rowStep^[i+1] a)) u := by
  have h := g.inc i hi
  dsimp only
  exact ⟨by omega,by omega,by omega,by omega,(g.actual i hi).groups⟩

/-! ## Entry and return frames and the row price -/

def entry (d : Site q k) (s sn sd : Bool) :=
  callPC d s (NativeStackCompiler.entry Shift.code (.inl .start)
    ⟨false,false,sn,sd,none⟩)

theorem entry_eq (d : Site q k) (base : Bank8 k) (s sn sd : Bool)
    (l ctr den x m : W) :
    position d base (.native (Shift.atPC .start l ctr [] den sn sd) s x m) =
    pos d base (entry d s sn sd) (b8 (bits l) [] (bits ctr) [] (bits den) [] (bits x) (bits m)) := by
  rw [position,NativeStackCompiler.encode,stored]
  have e (v : W) : syms (v.map Sym.digit) = bits v :=
    D3MomentRecordTape.Configured.Floor.Physical.wire_digits v
  change pos d base (entry d s sn sd)
    (b8 (syms (l.map Sym.digit)) [] (syms (ctr.map Sym.digit)) []
      (syms (den.map Sym.digit)) [] (bits x) (bits m)) = _
  rw [e,e,e]

def exitFile (m : W) (z : Bool) (y : W) (d : Site q k) (base : Bank8 k) :=
  pos d base (d.ret z) (b8 [] [] [] [] [] [] (bits y) (bits (nextMarks m)))

theorem exit_at (d : Site q k) (base : Bank8 k) (m : W) (z : Bool) (y : W) :
    let w := exitFile m z y d base
    w.pc = d.ret z ∧
    (∀ i : Fin 8, i.val < 6 → w.stacks (d.p i) = []) ∧
    w.stacks (d.p 6) = bits y ∧ w.stacks (d.p 7) = bits (nextMarks m) ∧
    ∀ i, external d i → w.stacks i = base i := by
  refine ⟨rfl,?_,file_at _ _ _ _,file_at _ _ _ _,fun i h => file_off _ _ _ h⟩
  intro i h
  simp only [exitFile,pos,file_at]
  fin_cases i <;> first | rfl | exact (by simp at h)

/-- The cut points are at the actual row states, not just between
blocks of arithmetic. The continuation is entered but not executed. -/
structure Return (d : Site q k) (P : Host q k) (base : Bank8 k) (a : Row)
    (N : ℕ) (m : W) (z : Bool) (y : W) (τ : ℕ → ℕ) : Prop where
  logical : rowStep^[N] a = .add (nextMarks m) (.done z y)
  cuts : Schedule d P base a N τ
  lower : N ≤ τ N
  upper : τ N ≤ 12*N
  groups_le : (steps P (τ N)).length ≤ 36*N
  run : Interval d P (position d base a) (exitFile m z y d base) (τ N)
  first : ∀ i < τ N, ∀ b, ((next P)^[i] (position d base a)).pc ≠ d.ret b
  groups : Physical d P (position d base a) (exitFile m z y d base) (τ N)

theorem row_parallel (put : Installed d P) (base : Bank8 k)
    {a out : Shift.Cfg} (hn : Shift.runs n a = some out)
    (stop : out.l = none) (v : W) (hq : out.stk .qr = v.map Sym.digit)
    (s : Bool) (x m : W) :
    let N := rowTicks n x.length m.length out
    ∃ z y τ, Return d P base (.native a s x m) N m z y τ ∧
      y.length = max x.length (m.length + v.length) + 1 ∧
      signed z y = signed s x + 2^m.length * decode out.var.a v := by
  intro N
  obtain ⟨z,y,e,l,val⟩ := row_join a out n hn stop v hq s x m
  obtain ⟨τ,h⟩ := schedule put base (.native a s x m) (active hn stop s x m)
  obtain ⟨lo,hi,u⟩ := h.prefix_run N le_rfl
  unfold N at u
  rw [e] at u
  exact ⟨z,y,τ,⟨e,h,lo,hi,by rw [ParallelStore.length]; omega,u,u.first,u.groups⟩,l,val⟩

/-- Discharge the divider premises for the actual operand stacks. The
logical row bound can be used even if its endpoint is specified only
at a later iterate, since the charged prefix ends at first return. -/
theorem row_value (put : Installed d P) (base : Bank8 k)
    {m : ℕ} (R : ComputedMomentAccumulator.Records (m+1)) (ell r : ℕ) (j : Fin (m+1))
    (inj : Function.Injective R.nodes) (pos : 0 < R.weightNumerators j)
    (a : Shift.Cfg) (ha : Operands R ell r j a)
    (s : Bool) (x marks : W) (hk : marks.length = 2*j.val)
    (b : ℕ) (hspace : space a ≤ b) (hw : x.length ≤ b + 3*j.val) :
    ∃ N z y τ, Return d P base (.native a s x marks) N marks z y τ ∧
      signed z y = signed s x + 4^j.val * rowTerm R ell r j ∧
      y.length ≤ b + 3*(j.val+1) ∧ N ≤ rowCap b (m+1) ∧
      τ N ≤ 12*rowCap b (m+1) ∧ (steps P (τ N)).length ≤ 36*rowCap b (m+1) := by
  obtain ⟨t,z,y,run,value,width,cost⟩ := row_run R ell r j inj pos a ha s x marks hk b hspace hw
  obtain ⟨l,u,den,rfl,hu,hl,hd,hz⟩ := ha
  obtain ⟨out,v,h,stop,hq,_⟩ :=
    Shift.f3_row R.nodeBits ell r R.nodes inj R.weightNumerators R.weightBits j pos l u den hu hl hd hz
  obtain ⟨z',y',τ,ret,_,_⟩ := row_parallel put base h stop v hq s x marks
  have le : rowTicks (Shift.wholeClock l u den) x.length marks.length out ≤ t := by
    by_contra! lt
    exact active h stop s x marks t lt (by rw [run]; trivial)
  nth_rw 1 [← Nat.sub_add_cancel le] at run
  rw [Function.iterate_add_apply,ret.logical,
    Function.iterate_fixed (show rowStep (.add (nextMarks marks) (.done z' y')) =
      .add (nextMarks marks) (.done z' y') from rfl)] at run
  cases run
  have cap := le.trans cost
  exact ⟨_,_,_,τ,ret,value,width,cap,ret.upper.trans (Nat.mul_le_mul_left 12 cap),
    ret.groups_le.trans (Nat.mul_le_mul_left 36 cap)⟩

end
end Coconut.F3ShiftRow
