import Coconut.NoPECoefficientDivisionTM2Prep

/-! Physical F.3 numerator shift. Shift markers and the prior product's
LSB-first word are consumed; the signed divisor already in ql is untouched.
No word-to-integer arithmetic occurs in the machine. -/
namespace Coconut.NoPECoefficientNumeratorShift
open Turing
open NoPECoefficientDivisionTM2Cursor (Port Reg A)
open NoPECoefficientDivisionTM2Writeback (Sym)
open NoPECoefficientDivisionWriteback (num decode)
namespace P
export NoPECoefficientDivisionTM2Prep (PC Cfg Stmt boot code runs prepClock native_prepared)
end P

inductive ShiftPC where | start | pad (nonzero : Bool) | copy
deriving DecidableEq, Fintype

abbrev PC := Sum ShiftPC P.PC
abbrev Cfg := TM2.Cfg A PC Reg
abbrev Stmt := TM2.Stmt A PC Reg

def lift : P.Stmt → Stmt
  | .push k f q => .push k f (lift q)
  | .pop k f q => .pop k f (lift q)
  | .peek k f q => .peek k f (lift q)
  | .load f q => .load f (lift q)
  | .branch f q r => .branch f (lift q) (lift r)
  | .goto f => .goto (Sum.inr ∘ f)
  | .halt => .halt

def embed (s : P.Cfg) : Cfg := ⟨s.l.map Sum.inr,s.var,s.stk⟩

theorem lift_aux (q : P.Stmt) (v : Reg) (s : ∀ k, List (A k)) :
    TM2.stepAux (lift q) v s = embed (TM2.stepAux q v s) := by
  induction q generalizing v s with
  | branch f q r hq hr => cases hf : f v <;> simp [lift,hq,hr,hf]
  | push k f q ih | peek k f q ih | pop k f q ih | load f q ih => simp [lift,ih]
  | goto f | halt => rfl

def clear (p : PC) : Stmt := .load (fun s => {s with cell := none}) (.goto (fun _ => p))

def code : PC → Stmt
  | .inl .start => .peek .rl (fun s x => {s with cell := x})
      (.branch (fun s => s.cell.isSome) (clear (.inl (.pad true))) (clear (.inl (.pad false))))
  | .inl (.pad nz) => .pop .il (fun s x => {s with cell := x})
      (.branch (fun s => s.cell.isSome)
        (if nz then .push .ir (fun _ => .digit false) (clear (.inl (.pad nz)))
          else clear (.inl (.pad nz)))
        (.goto (fun _ => .inl .copy)))
  | .inl .copy => .pop .rl (fun s x => {s with cell := x})
      (.branch (fun s => s.cell.isSome)
        (.push .ir (fun s => s.cell.getD (.digit false)) (clear (.inl .copy)))
        (.goto (fun _ => .inr (.inl .boot))))
  | .inr p => lift (P.code p)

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

theorem joined_runs (i : ℕ) (s t : P.Cfg) (h : P.runs i s = some t) :
    runs i (embed s) = some (embed t) := by
  induction i generalizing s with
  | zero => cases Option.some.inj h; rfl
  | succ i ih =>
    rcases s with ⟨l,v,r⟩
    cases l with
    | none => simp [P.runs,TM2.step] at h
    | some p =>
      change P.runs i (TM2.stepAux (P.code p) v r) = some t at h
      change runs i (TM2.stepAux (lift (P.code p)) v r) = some (embed t)
      rw [lift_aux]
      exact ih _ h

abbrev digit : Bool → Sym := NoPECoefficientDivisionTM2Writeback.Sym.digit

def ports (left ctr dst den : List Bool) (k : Port) : List (A k) :=
  match k with
  | .rl => left.map digit
  | .il => ctr.map digit
  | .ir => dst.map digit
  | .ql => den.map digit
  | _ => []

def atPC (p : ShiftPC) (left ctr dst den : List Bool) (sa sb : Bool) : Cfg :=
  ⟨some (.inl p),⟨false,false,sa,sb,none⟩,ports left ctr dst den⟩

theorem popCtr (l k x y : List Bool) (d : Bool) :
    Function.update (ports l (d::k) x y) .il (k.map digit) = ports l k x y := by
  funext p; cases p <;> rfl

theorem popLeft (l x y : List Bool) (d : Bool) :
    Function.update (ports (d::l) [] x y) .rl (l.map digit) = ports l [] x y := by
  funext p; cases p <;> rfl

theorem pushDst (l k x y : List Bool) (d : Bool) :
    Function.update (ports l k x y) .ir (digit d :: x.map digit) = ports l k (d::x) y := by
  funext p; cases p <;> rfl

theorem start_step (l k y : List Bool) (a b : Bool) :
    TM2.step code (atPC .start l k [] y a b) =
      some (atPC (.pad (!l.isEmpty)) l k [] y a b) := by cases l <;> rfl

theorem pad_step (l k x y : List Bool) (a b nz d : Bool) :
    TM2.step code (atPC (.pad nz) l (d::k) x y a b) =
      some (atPC (.pad nz) l k (if nz then false::x else x) y a b) := by
  cases nz
  · change some (⟨_,_,Function.update (ports l (d::k) x y) .il (k.map digit)⟩ : Cfg) = _
    rw [popCtr]; rfl
  · change some (TM2.stepAux (.push .ir (fun _ => digit false) (clear (.inl (.pad true))))
      ⟨false,false,a,b,some (digit d)⟩ (Function.update (ports l (d::k) x y) .il (k.map digit))) = _
    rw [popCtr]
    change some (⟨_,_,Function.update (ports l k x y) .ir (digit false::x.map digit)⟩ : Cfg) = _
    rw [pushDst]; rfl

theorem pad_end (l x y : List Bool) (a b nz : Bool) :
    TM2.step code (atPC (.pad nz) l [] x y a b) = some (atPC .copy l [] x y a b) := by
  simp [TM2.step,TM2.stepAux,atPC,ports,code]

theorem copy_step (l x y : List Bool) (a b d : Bool) :
    TM2.step code (atPC .copy (d::l) [] x y a b) =
      some (atPC .copy l [] (d::x) y a b) := by
  change some (TM2.stepAux (.push .ir (fun s => s.cell.getD (digit false)) (clear (.inl .copy)))
    ⟨false,false,a,b,some (digit d)⟩ (Function.update (ports (d::l) [] x y) .rl (l.map digit))) = _
  rw [popLeft]
  change some (⟨_,_,Function.update (ports l [] x y) .ir (digit d::x.map digit)⟩ : Cfg) = _
  rw [pushDst]; rfl

theorem copy_end (x y : List Bool) (a b : Bool) :
    TM2.step code (atPC .copy [] [] x y a b) = some (embed (P.boot x y a b)) := by
  simp [TM2.step,TM2.stepAux,atPC,ports,code,embed,P.boot]
  funext p
  cases p <;> rfl

def padBits (nz : Bool) (k : ℕ) : List Bool := if nz then List.replicate k false else []

theorem pad_runs (l k x y : List Bool) (a b nz : Bool) :
    runs (k.length+1) (atPC (.pad nz) l k x y a b) =
      some (atPC .copy l [] (padBits nz k.length ++ x) y a b) := by
  induction k generalizing x with
  | nil => simp [runs,pad_end,padBits]
  | cons d k ih =>
    cases nz
    · simpa [runs,pad_step,padBits] using ih x
    · change (TM2.step code (atPC (.pad true) l (d::k) x y a b)).bind (runs (k.length+1)) = _
      rw [pad_step,Option.bind_some,if_pos rfl,ih]
      simp [padBits,List.replicate_succ',List.append_assoc]

theorem copy_runs (l x y : List Bool) (a b : Bool) :
    runs (l.length+1) (atPC .copy l [] x y a b) =
      some (embed (P.boot (l.reverse ++ x) y a b)) := by
  induction l generalizing x with
  | nil => simp [runs,copy_end]
  | cons d l ih =>
    simpa [runs,copy_step,List.reverse_cons,List.append_assoc] using ih (d::x)

def numerator (l : List Bool) (k : ℕ) : List Bool := l.reverse ++ padBits (!l.isEmpty) k

theorem numerator_shift (l k y : List Bool) (a b : Bool) :
    runs ((k.length+1)+(l.length+1)+1) (atPC .start l k [] y a b) =
      some (embed (P.boot (numerator l k.length) y a b)) := by
  change (TM2.step code (atPC .start l k [] y a b)).bind
    (runs ((k.length+1)+(l.length+1))) = _
  rw [start_step,Option.bind_some,runs_add,pad_runs,Option.bind_some,List.append_nil]
  exact copy_runs _ _ _ _ _

theorem num_pad (k : ℕ) (l : List Bool) :
    num (List.replicate k false ++ l) = 2^k * num l := by
  induction k with
  | zero => simp
  | succ k ih =>
    change 0 + 2 * num (List.replicate k false ++ l) = _
    rw [ih,pow_succ]
    ring

theorem shifted_mag (l : List Bool) (k : ℕ) :
    num (numerator l k).reverse = 2^k * num l := by
  cases l with
  | nil =>
    change 0 = 2^k * 0
    simp
  | cons d l =>
    simp only [numerator,padBits,List.isEmpty_cons,Bool.not_false,if_true,
      List.reverse_append,List.reverse_reverse,List.reverse_replicate]
    exact num_pad _ _

theorem shifted_length (l : List Bool) (k : ℕ) :
    (numerator l k).length = l.length + if l.isEmpty then 0 else k := by
  cases l with
  | nil => simp [numerator,padBits]
  | cons => simp [numerator,padBits]; omega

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

theorem shifted_sign (k : ℕ) (a : ℤ) :
    ((2 : ℤ)^k * a < 0) ↔ a < 0 :=
  by
    have h : (0 : ℤ) < (2 : ℤ)^k := by positivity
    constructor
    · intro hn
      by_contra ha
      exact (not_lt_of_ge (mul_nonneg h.le (le_of_not_gt ha))) hn
    · exact mul_neg_of_pos_of_neg h

def wholeClock (l k y : List Bool) : ℕ :=
  ((k.length+1)+(l.length+1)+1) + P.prepClock (numerator l k.length) y

/-- The producer of the LSB product and the producer of shift markers are
upstream. Once present, one table shifts the word and divides it. -/
theorem shift_divide (l k y : List Bool) (a b : ℤ) (hb : b ≠ 0)
    (al : num l = a.natAbs) (byy : num y.reverse = b.natAbs) (hz : a = 0 → l = []) :
    let entry := atPC .start l k [] y (decide (a < 0)) (decide (b < 0))
    ∃ (out : Cfg) (q : List Bool),
      runs (wholeClock l k y) entry = some out ∧ out.l = none ∧
      (∀ i < wholeClock l k y, ∃ live, runs i entry = some live ∧ live.l ≠ none) ∧
      out.stk .qr = q.map digit ∧ out.stk .ql = [] ∧
      decode out.var.a q = ((2 : ℤ)^k.length * a).fdiv b := by
  dsimp only
  let z : ℤ := (2 : ℤ)^k.length * a
  let x := numerator l k.length
  have hza : num x.reverse = z.natAbs := by
    rw [shifted_mag,al]
    simp [z,Int.natAbs_mul,Int.natAbs_pow]
  have hz0 (e : z = 0) : x = [] := by
    have e' := (mul_eq_zero.mp e).resolve_left (by positivity)
    simp [x,numerator,hz e',padBits]
  obtain ⟨out,q,neg,he,hs,_,hq,_,hqL,hn,hval⟩ :=
    P.native_prepared x y z b hb hza byy hz0
  have hsg : decide (z < 0) = decide (a < 0) := by
    have h : z < 0 ↔ a < 0 := shifted_sign _ _
    by_cases ha : a < 0
    · simp [ha,h.mpr ha]
    · have hz : ¬ z < 0 := fun v => ha (h.mp v)
      simp only [decide_eq_false ha,decide_eq_false hz]
  rw [hsg] at he
  have hf : runs (wholeClock l k y)
      (atPC .start l k [] y (decide (a < 0)) (decide (b < 0))) = some (embed out) := by
    rw [wholeClock,runs_add,numerator_shift,Option.bind_some]
    exact joined_runs _ _ _ he
  exact ⟨embed out,q,hf,by simp [embed,hs],live_of_endpoint _ _ _ hf,hq,hqL,hn.symm ▸ hval⟩

theorem clock_cap (l k y : List Bool) :
    wholeClock l k y ≤ k.length+l.length+3 +
       (2*(l.length+k.length)*y.length + 8*(l.length+k.length)+3*y.length+9) := by
  unfold wholeClock
  rw [NoPECoefficientDivisionTM2Prep.clock_formula]
  have h : (numerator l k.length).length ≤ l.length+k.length := by
    rw [shifted_length]
    split <;> omega
  have e : (k.length + 1) + (l.length + 1) + 1 = k.length+l.length+3 := by omega
  rw [e]
  gcongr

/-- Endpoint of the native shift and divider agrees with the row summand of
the existing logical coefficient algorithm. Preproduct, denominator and
markers must be the actual words at the stated ports before entry. -/
theorem f3_row {m : ℕ} (s ell r : ℕ) (nodes : Fin (m+1) → ℤ)
    (distinct : Function.Injective nodes) (ns bs : Fin (m+1) → ℕ)
    (j : Fin (m+1)) (npos : 0 < ns j) (l k y : List Bool) :
    let table := IntegerProductTable.read (IntegerProductTable.execute s (Array.ofFn nodes)).2.1
    let coefficient := MomentSyntheticQuotient.quotientCoeff table s (nodes j) (m+1) r
    let a := ((m+1 : ℕ) : ℤ) * coefficient
    let b := MomentSyntheticQuotient.denominator nodes j * (ns j : ℤ)
    k.length = ell+bs j → num l = a.natAbs → num y.reverse = b.natAbs → (a=0 → l=[]) →
    ∃ (out : Cfg) (q : List Bool),
      runs (wholeClock l k y) (atPC .start l k [] y (decide (a<0)) (decide (b<0))) = some out ∧
      out.l = none ∧ out.stk .qr = q.map digit ∧
      decode out.var.a q = NoPECoefficientAccumulatorWidth.executedTerm s ell r nodes ns bs j := by
  dsimp only
  let table := IntegerProductTable.read (IntegerProductTable.execute s (Array.ofFn nodes)).2.1
  let coefficient := MomentSyntheticQuotient.quotientCoeff table s (nodes j) (m+1) r
  let a := ((m+1 : ℕ) : ℤ) * coefficient
  let b := MomentSyntheticQuotient.denominator nodes j * (ns j : ℤ)
  intro hk ha hv hz
  have hd : b ≠ 0 := mul_ne_zero (MomentSyntheticQuotient.denominator_spec s nodes distinct j).2
    (by exact_mod_cast npos.ne')
  obtain ⟨out,q,he,hs,_,hq,_,hval⟩ := shift_divide l k y a b hd ha hv hz
  have hf := congrArg Prod.fst
    (NoPECoefficientSignedDivision.executedRow_refines s ell r nodes distinct ns bs j npos)
  rw [hk] at hval
  have f := congrArg Prod.fst
    (NoPECoefficientSignedDivision.binaryFloor_spec ((2 : ℤ)^(ell+bs j)*a) b hd)
  change (NoPECoefficientSignedDivision.binaryFloor ((2 : ℤ)^(ell+bs j)*a) b).1 =
    ((2 : ℤ)^(ell+bs j)*a).fdiv b at f
  rw [← f] at hval
  exact ⟨out,q,he,hs,hq,hval.trans (by simpa [a,coefficient,table,b,mul_assoc] using hf)⟩

def primitiveCount : Stmt → ℕ
  | .push _ _ q | .peek _ _ q | .pop _ _ q | .load _ q => 1 + primitiveCount q
  | .branch _ l r => 1 + max (primitiveCount l) (primitiveCount r)
  | .goto _ | .halt => 1

theorem lift_count (q : P.Stmt) :
    primitiveCount (lift q) = NoPECoefficientDivisionTM2Prep.primitiveCount q := by
  induction q with
  | push _ _ _ ih | pop _ _ _ ih | peek _ _ _ ih | load _ _ ih =>
    simp [lift,primitiveCount,NoPECoefficientDivisionTM2Prep.primitiveCount,ih]
  | branch _ _ _ ih jh =>
    simp [lift,primitiveCount,NoPECoefficientDivisionTM2Prep.primitiveCount,ih,jh]
  | goto _ | halt => rfl

theorem bounded_code (p : PC) : primitiveCount (code p) ≤ 6 := by
  cases p with
  | inl p => cases p with
    | start | copy => decide
    | pad nz => cases nz <;> decide
  | inr p =>
    simpa only [code,lift_count] using NoPECoefficientDivisionTM2Prep.bounded_code p

def check (l k y : List Bool) (a b : Bool) (ans : ℤ) : Bool :=
  let s := atPC .start l k [] y a b
  let t := wholeClock l k y
  match runs t s, runs (t-1) s, runs (t+1) s with
  | some s, some before, none =>
    s.l.isNone && before.l.isSome && (s.stk .ql).isEmpty &&
    decide (s.stk .il = (numerator l k.length).reverse.map digit) &&
    let q := (s.stk .qr).map fun d => match d with | .digit b => b | _ => false
    decide (decode s.var.a q = ans)
  | _,_,_ => false

#guard check [] [true,true,true] [true,true] false true 0
#guard check [true,false,true] [] [true,true] false false 1
#guard check [true,false,true] [true,true] [true,true] true false (-7)
#guard check [false,true] [false,true] [true,false] false true (-4)
#guard check [true,false] [false] [true,true] true true 0

end Coconut.NoPECoefficientNumeratorShift
