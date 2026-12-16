import Coconut.NoPECoefficientDivisionTM2Signed

/-! Native divider input adapter. At the boundary the divisor occupies
the otherwise empty ql stack in MSB order; numerator is on ir in MSB
order. Sign bits are finite control, not whole-number host arithmetic.
ql is consumed, while the numerator is not touched by the adapter. -/
namespace Coconut.NoPECoefficientDivisionTM2Prep
open Turing
open NoPECoefficientDivisionTM2Cursor (Port Reg A)
open NoPECoefficientDivisionTM2Writeback (Sym pack)
open NoPECoefficientDivisionSweep (Cell number)
open NoPECoefficientDivisionBank (Ready rem divisor bank)
namespace S
export NoPECoefficientDivisionTM2Signed (PC Cfg Stmt code runs magCfg native_signed)
end S

set_option backward.isDefEq.respectTransparency.types false in
inductive PrepPC where | boot | scan
deriving DecidableEq, Fintype, Repr

abbrev PC := Sum PrepPC S.PC
abbrev Cfg := TM2.Cfg A PC Reg
abbrev Stmt := TM2.Stmt A PC Reg

def lift : S.Stmt → Stmt
  | .push k f q => .push k f (lift q)
  | .pop k f q => .pop k f (lift q)
  | .peek k f q => .peek k f (lift q)
  | .load f q => .load f (lift q)
  | .branch f q r => .branch f (lift q) (lift r)
  | .goto f => .goto (Sum.inr ∘ f)
  | .halt => .halt

def embed (s : S.Cfg) : Cfg := ⟨s.l.map Sum.inr,s.var,s.stk⟩

theorem lift_aux (q : S.Stmt) (v : Reg) (s : ∀ k, List (A k)) :
    TM2.stepAux (lift q) v s = embed (TM2.stepAux q v s) := by
  induction q generalizing v s with
  | branch f q r hq hr => cases hf : f v <;> simp [lift,hq,hr,hf]
  | push k f q ih | peek k f q ih | pop k f q ih | load f q ih => simp [lift,ih]
  | goto f => rfl
  | halt => rfl

def code : PC → Stmt
  | .inl .boot => .push .rr (fun _ => .packed false false false)
      (.peek .ir (fun s h => ⟨false,h.isSome && xor s.a s.b,false,false,none⟩)
        (.goto (fun _ => .inl .scan)))
  | .inl .scan => .pop .ql (fun s v => {s with cell := v})
      (.branch (fun s => s.cell.isSome)
        (.push .rr (fun s => .packed false (NoPECoefficientDivisionTM2Cursor.cellBit s) false)
          (.load (fun s => {s with cell := none}) (.goto (fun _ => .inl .scan))))
        (.goto (fun _ => .inr (.inl .ready))))
  | .inr p => lift (S.code p)

def runs : ℕ → Cfg → Option Cfg
  | 0,s => some s
  | i+1,s => (TM2.step code s).bind (runs i)

theorem runs_add (a b : ℕ) (s : Cfg) :
    runs (a+b) s = (runs a s).bind (runs b) := by
  induction a generalizing s with
  | zero => simp [runs]
  | succ a ih =>
    rw [Nat.succ_add,runs,runs]
    cases TM2.step code s <;> simp [ih]

theorem joined_runs (i : ℕ) (s t : S.Cfg) (h : S.runs i s = some t) :
    runs i (embed s) = some (embed t) := by
  induction i generalizing s with
  | zero => cases Option.some.inj h; rfl
  | succ i ih =>
    rcases s with ⟨l,v,r⟩
    cases l with
    | none => simp [S.runs, TM2.step] at h
    | some p =>
      change S.runs i (TM2.stepAux (S.code p) v r) = some t at h
      change runs i (TM2.stepAux (lift (S.code p)) v r) = some (embed t)
      rw [lift_aux]
      exact ih _ h

def cell (b : Bool) : Cell := ⟨false,b,false⟩
def ports (a b : List Bool) (r : List Cell) (k : Port) : List (A k) :=
  match k with
  | .ir => a.map NoPECoefficientDivisionTM2Writeback.Sym.digit
  | .ql => b.map NoPECoefficientDivisionTM2Writeback.Sym.digit
  | .rr => r.map pack
  | _ => []

def boot (a b : List Bool) (sa sb : Bool) : Cfg :=
  ⟨some (.inl .boot),⟨false,false,sa,sb,none⟩,ports a b []⟩

def scan (a b : List Bool) (r : List Cell) (o : Bool) : Cfg :=
  ⟨some (.inl .scan),⟨false,o,false,false,none⟩,ports a b r⟩

def ready (a : List Bool) (r : List Cell) (o : Bool) : Cfg :=
  embed (S.magCfg (NoPECoefficientDivisionTM2Cursor.encode o ⟨.ready ⟨false,r⟩,a,[],[]⟩))

theorem stack_rr (a b : List Bool) (r : List Cell) (d : Cell) :
    Function.update (ports a b r) .rr (pack d :: r.map pack) = ports a b (d::r) := by
  funext k
  cases k <;> rfl

theorem stack_ql (a b : List Bool) (r : List Cell) (d : Bool) :
    Function.update (ports a (d::b) r) .ql (b.map NoPECoefficientDivisionTM2Writeback.Sym.digit) = ports a b r := by
  funext k
  cases k <;> rfl

theorem boot_step (a b : List Bool) (sa sb : Bool) :
    TM2.step code (boot a b sa sb) = some (scan a b [cell false] (!a.isEmpty && xor sa sb)) := by
  simp [TM2.step,TM2.stepAux,code,boot,scan,ports,cell,Function.update]
  exact ⟨by cases a <;> rfl, stack_rr a b [] (cell false)⟩

theorem scan_step (a b : List Bool) (r : List Cell) (o d : Bool) :
    TM2.step code (scan a (d::b) r o) = some (scan a b (cell d::r) o) := by
  change some (TM2.stepAux (code (.inl .scan)) ⟨false,o,false,false,none⟩ (ports a (d::b) r)) = _
  simp only [code, TM2.stepAux, List.map_cons, ports, List.head?_cons, List.tail_cons]
  simp only [Option.isSome_some, cond_true, stack_ql]
  change some (⟨_,_,Function.update (ports a b r) .rr (pack (cell d)::r.map pack)⟩ : Cfg) = _
  rw [stack_rr]
  rfl

theorem scan_end (a : List Bool) (r : List Cell) (o : Bool) :
    TM2.step code (scan a [] r o) = some (ready a r o) := by
  simp [TM2.step,TM2.stepAux,code,ready,scan,ports,embed,S.magCfg,
    NoPECoefficientDivisionTM2Signed.magPC,NoPECoefficientDivisionTM2Cursor.encode,
    NoPECoefficientDivisionTM2Cursor.rowReg,NoPECoefficientDivisionTM2Cursor.label,Function.update]
  funext k
  cases k <;> rfl

theorem scan_runs (a b : List Bool) (r : List Cell) (o : Bool) :
    runs (b.length+1) (scan a b r o) = some (ready a (b.reverse.map cell ++ r) o) := by
  induction b generalizing r with
  | nil => simp [runs,scan_end]
  | cons d b ih =>
    simpa [runs, scan_step, List.reverse_cons, List.map_append, List.append_assoc]
      using ih (cell d::r)

theorem prep (a b : List Bool) (sa sb : Bool) :
    runs (b.length+2) (boot a b sa sb) =
      some (ready a (b.reverse.map cell ++ [cell false]) (!a.isEmpty && xor sa sb)) := by
  simp only [runs,boot_step,Option.bind_some]
  exact scan_runs _ _ _ _

open NoPECoefficientDivisionSweep (bit number_lt)
open NoPECoefficientDivisionWriteback (num decode)

def frame (b : List Bool) : Ready := ⟨false,b.reverse.map cell ++ [cell false]⟩

theorem number_sentinel (b : List Bool) :
    number Cell.divisor (b.map cell ++ [cell false]) = num b := by
  induction b with
  | nil => rfl
  | cons d b ih =>
    change bit d + 2 * number Cell.divisor (b.map cell ++ [cell false]) = _
    rw [ih]
    rfl

theorem frame_rem (b : List Bool) : rem (frame b) = 0 := by
  have aux (l : List Bool) : number Cell.active (l.map cell ++ [cell false]) = 0 := by
    induction l with
    | nil => rfl
    | cons d l ih =>
      change 0 + 2 * number Cell.active (l.map cell ++ [cell false]) = 0
      rw [ih]
  simpa [rem,frame,bank] using! aux b.reverse

theorem frame_divisor (b : List Bool) : divisor (frame b) = num b.reverse := number_sentinel _

theorem frame_length (b : List Bool) : (frame b).tape.length = b.length + 1 := by
  simp [frame]

theorem frame_bound (b : List Bool) : divisor (frame b) < 2 ^ b.length := by
  have aux (l : List Bool) : number Cell.divisor (l.map cell) = num l := by
    induction l with
    | nil => rfl
    | cons d l ih =>
      change bit d + 2 * number Cell.divisor (l.map cell) = _
      rw [ih]
      rfl
  have h := number_lt Cell.divisor (b.reverse.map cell)
  rw [aux,List.length_map,List.length_reverse] at h
  exact (frame_divisor b).symm ▸ h

theorem adapter_sign (x : List Bool) (a b : ℤ) (ax : num x.reverse = a.natAbs)
    (hz : a = 0 → x = []) :
    (!x.isEmpty && xor (decide (a < 0)) (decide (b < 0))) =
       decide ((if b < 0 then -a else a) < 0) := by
  by_cases ha : a = 0
  · have hx := hz ha
    subst x
    subst a
    by_cases hb : b < 0 <;> simp [hb]
  have hn : (!x.isEmpty) = true := by
    cases x with
    | nil =>
      have hh : a.natAbs = 0 := ax.symm
      exact (ha (Int.natAbs_eq_zero.mp hh)).elim
    | cons => rfl
  rw [hn, Bool.true_and]
  by_cases hb : b < 0
  · rw [if_pos hb]
    by_cases hp : a < 0
    · have hg : ¬ -a < 0 := by omega
      simp only [decide_eq_true hp,decide_eq_true hb,decide_eq_false hg]
      rfl
    · have hg : -a < 0 := by omega
      simp only [decide_eq_false hp,decide_eq_true hb,decide_eq_true hg]
      rfl
  · rw [if_neg hb,decide_eq_false hb]
    cases (decide (a < 0)) <;> rfl

def prepClock (a b : List Bool) : ℕ :=
  (b.length+2) + (a.length*(2*(b.length+1)+4)+1 + (2*(b.length+1)+2*a.length+4))

theorem live_of_endpoint (s t : Cfg) (k : ℕ) (ht : runs k s = some t) :
    ∀ i < k, ∃ live, runs i s = some live ∧ live.l ≠ none := by
  intro i hi
  have hk : k = i+((k-i-1)+1) := by omega
  rw [hk,runs_add] at ht
  cases hr : runs i s with
  | none => simp [hr] at ht
  | some live =>
    refine ⟨live,rfl,?_⟩
    rcases live with ⟨pc,v,p⟩
    intro hl
    change pc = none at hl
    subst pc
    simp [hr,runs,TM2.step] at ht

theorem native_prepared (x y : List Bool) (a b : ℤ)
    (hb : b ≠ 0) (ax : num x.reverse = a.natAbs) (byy : num y.reverse = b.natAbs) (hz : a = 0 → x = []) :
    let start := boot x y (decide (a < 0)) (decide (b < 0))
    ∃ (out : Cfg) (q : List Bool) (neg : Bool),
      runs (prepClock x y) start = some out ∧ out.l = none ∧
      (∀ i < prepClock x y, ∃ live, runs i start = some live ∧ live.l ≠ none) ∧
      out.stk .qr = q.map NoPECoefficientDivisionTM2Writeback.Sym.digit ∧
      out.stk .il = x.reverse.map NoPECoefficientDivisionTM2Writeback.Sym.digit ∧
      out.stk .ql = [] ∧ out.var.a = neg ∧ decode neg q = a.fdiv b := by
  dsimp only
  obtain ⟨d,q,neg,hend,_,hv⟩ := S.native_signed (frame y) x y.length a b
    (frame_rem y) hb (frame_length y) (frame_bound y) ((frame_divisor y).trans byy) ax
  let out := embed (NoPECoefficientDivisionTM2Signed.signCfg
    (x.reverse.map NoPECoefficientDivisionTM2Writeback.Sym.digit) []
    (NoPECoefficientDivisionTM2Writeback.encode
      ⟨.done neg false,d.polarity,decide ((if b < 0 then -a else a) < 0),[],d.tape,[],q⟩))
  have hf : runs (prepClock x y) (boot x y (decide (a < 0)) (decide (b < 0))) = some out := by
    rw [prepClock, runs_add, prep, adapter_sign x a b ax hz]
    simp only [Option.bind_some, ← frame_length y]
    exact joined_runs _ _ _ hend
  exact ⟨out,q,neg,hf,rfl,live_of_endpoint _ _ _ hf,rfl,rfl,rfl,rfl,hv⟩

def primitiveCount : Stmt → ℕ
  | .push _ _ q | .peek _ _ q | .pop _ _ q | .load _ q => 1 + primitiveCount q
  | .branch _ l r => 1 + max (primitiveCount l) (primitiveCount r)
  | .goto _ | .halt => 1

theorem lift_count (q : S.Stmt) :
    primitiveCount (lift q) = NoPECoefficientDivisionTM2Signed.primitiveBound q := by
  induction q with
  | push _ _ _ ih | pop _ _ _ ih | peek _ _ _ ih | load _ _ ih =>
    simp [lift,primitiveCount,NoPECoefficientDivisionTM2Signed.primitiveBound,ih]
  | branch _ _ _ ih jh =>
    simp [lift,primitiveCount,NoPECoefficientDivisionTM2Signed.primitiveBound,ih,jh]
  | goto _ | halt => rfl

theorem bounded_code (p : PC) : primitiveCount (code p) ≤ 6 := by
  cases p with
  | inl p => cases p <;> decide
  | inr p =>
    simpa only [code,lift_count] using NoPECoefficientDivisionTM2Signed.primitive_bound p

theorem clock_formula (a b : List Bool) :
    prepClock a b = 2 * a.length * b.length + 8 * a.length + 3 * b.length + 9 := by
  unfold prepClock
  ring

/-- Representation of an exact signed integer on the native MSB stack.
This function specifies the upstream interface and is not called by the
machine. A later compilation must establish these actual stack bytes. -/
def word (z : ℤ) : List Bool :=
  ((NoPECoefficientSignedDivision.digits z.natAbs).map (fun d => d != 0)).reverse

theorem word_value (z : ℤ) : num (word z).reverse = z.natAbs := by
  have h (l : List ℕ) (hl : ∀ d ∈ l, d = 0 ∨ d = 1) :
      (l.map (fun d => bit (d != 0))) = l := by
    induction l with
    | nil => rfl
    | cons d l ih =>
      have ht : ∀ a ∈ l, a = 0 ∨ a = 1 := by
        intro a ha
        exact hl a (List.mem_cons_of_mem d ha)
      have hd := hl d (List.mem_cons_self)
      rcases hd with hd | hd <;> subst d <;> rw [List.map_cons,ih ht] <;> rfl
  unfold word num
  rw [List.reverse_reverse, List.map_map]
  change NoPECoefficientSignedDivision.value
    ((NoPECoefficientSignedDivision.digits z.natAbs).map (fun d => bit (d != 0))) = _
  rw [h _ (fun d hd => by have hv := NoPECoefficientSignedDivision.digits_bit z.natAbs d hd; omega)]
  exact NoPECoefficientSignedDivision.value_digits _

theorem word_zero : word 0 = [] := by
  simp [word,NoPECoefficientSignedDivision.digits]

theorem word_length {z : ℤ} {cap : ℕ} (h : z.natAbs < 2^cap) : (word z).length ≤ cap := by
  simpa only [word,List.length_reverse,List.length_map] using
    NoPECoefficientSignedDivision.digits_length_le h

theorem row_clock_cap {x y : List Bool} {l u : ℕ} (hx : x.length ≤ l) (hy : y.length ≤ u) :
    prepClock x y ≤ 2*l*u+8*l+3*u+9 := by
  rw [clock_formula]
  gcongr

/-- Exact floor term of the executed coefficient table, with the bit-length
bounds supplied by the same arithmetic row. Only the stack adapter and
division are charged here; generating the input stack bytes is upstream. -/
theorem counted_row {m s ell r w bNum : ℕ} (nodes : Fin (m+1) → ℤ)
    (grid : ∀ i, 0 ≤ nodes i ∧ nodes i ≤ (2 : ℤ)^s)
    (distinct : Function.Injective nodes) (ns bs : Fin (m+1) → ℕ)
    (j : Fin (m+1)) (hr : r < m+1) (hnum : 0 < ns j) (cap : ns j < 2^bNum)
    (countWidth : m+1 < 2^w) :
    let table := IntegerProductTable.read (IntegerProductTable.execute s (Array.ofFn nodes)).2.1
    let q := MomentSyntheticQuotient.quotientCoeff table s (nodes j) (m+1) r
    let a := (2 : ℤ)^(ell + bs j) * ((m+1 : ℕ) : ℤ) * q
    let b := MomentSyntheticQuotient.denominator nodes j * (ns j : ℤ)
    let x := word a
    let y := word b
    let start := boot x y (decide (a < 0)) (decide (b < 0))
    let L := ell + bs j + w + (m*(s+1)+1)
    let U := s*m + bNum
    ∃ t out qbits, t ≤ 2*L*U+8*L+3*U+9 ∧ runs t start = some out ∧ out.l = none ∧
      (∀ i < t, ∃ live, runs i start = some live ∧ live.l ≠ none) ∧
      out.stk .qr = qbits.map NoPECoefficientDivisionTM2Writeback.Sym.digit ∧
      decode out.var.a qbits = NoPECoefficientAccumulatorWidth.executedTerm s ell r nodes ns bs j := by
  dsimp only
  let table := IntegerProductTable.read (IntegerProductTable.execute s (Array.ofFn nodes)).2.1
  let q := MomentSyntheticQuotient.quotientCoeff table s (nodes j) (m+1) r
  let a := (2 : ℤ)^(ell + bs j) * ((m+1 : ℕ) : ℤ) * q
  let b := MomentSyntheticQuotient.denominator nodes j * (ns j : ℤ)
  obtain ⟨hx, hb, hy⟩ := NoPECoefficientDenominatorWidth.executedRowFloorOperands
    nodes grid distinct j r (ns j) hr hnum cap countWidth
  obtain ⟨out,d,neg,he,hs,hl,hq,_,_,hn,hval⟩ := native_prepared (word a) (word b) a b hb
    (word_value a) (word_value b) (fun h => h.symm ▸ word_zero)
  have hterm := congrArg Prod.fst
    (NoPECoefficientSignedDivision.executedRow_refines s ell r nodes distinct ns bs j hnum)
  change (NoPECoefficientSignedDivision.binaryFloor a b).1 =
    NoPECoefficientAccumulatorWidth.executedTerm s ell r nodes ns bs j at hterm
  have hfloor := congrArg Prod.fst (NoPECoefficientSignedDivision.binaryFloor_spec a b hb)
  change (NoPECoefficientSignedDivision.binaryFloor a b).1 = a.fdiv b at hfloor
  exact ⟨_,out,d,row_clock_cap (word_length hx) (word_length hy),he,hs,hl,hq,
    hn.symm ▸ (hval.trans (hfloor.symm.trans hterm))⟩

/-- Diagnostic observes both actual output ports and the two adjacent clocks. -/
def check (x y : List Bool) (sa sb : Bool) (ans : ℤ) : Bool :=
  let c := boot x y sa sb
  let t := prepClock x y
  match runs t c, runs (t-1) c, runs (t+1) c with
  | some s, some before, none =>
    s.l.isNone && before.l.isSome &&
    (s.stk .ql).isEmpty &&
    decide (s.stk .il = x.reverse.map NoPECoefficientDivisionTM2Writeback.Sym.digit) &&
    let q := (s.stk .qr).map fun d => match d with | .digit b => b | _ => false
    decide (decode s.var.a q = ans)
  | _,_,_ => false

#guard check [] [true] false true 0
#guard check [true,false,true] [true,true] false false 1
#guard check [true,false,true] [true,true] true false (-2)
#guard check [true,false,true] [true,true] false true (-2)
#guard check [true,false,true] [true,true] true true 1
#guard check [true,false,false] [true,false] true false (-2)
#guard check [true] [false,true,false] false true (-1)

end Coconut.NoPECoefficientDivisionTM2Prep
