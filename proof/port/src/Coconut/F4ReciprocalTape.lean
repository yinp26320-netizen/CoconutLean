import Coconut.G5SharpLoadTime
import Coconut.F4EncodedPopGate
import Coconut.EncodedConstantParser
import Coconut.FiniteCircuit
import Coconut.ScaleBounds
import Mathlib.Tactic.DeriveFintype

/-!
# The reciprocal input tape of F.4 (145 pages, D.1.1, F.4, G.4.4 and G.5)

A fixed table examines the PC and two stack tops. Two rational groups
compute the top tags and perform the selected writes. The input records,
rather than the group matrices, determine the number of division passes.
Each new bit is pushed onto the quotient, including a zero bit.
-/
namespace Coconut.F4ReciprocalTape

open F4ReciprocalBitStream
open ConstantParserPrefixCost (binary)
open FiniteCircuit (basis dot)
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 900000

inductive Reg
  | len | prec | saved | count | tmp | den | rem | back | keep | diff | out
  deriving DecidableEq, Fintype

inductive PC
  | start | test | collect | restoreN | readU | twice (bit : Bool) | merge | restoreU
  | loop | sub (borrow : Bool) | rewind (borrow : Bool) | done
  deriving DecidableEq, Fintype

inductive Op
  | stay | clear | push (b : Bool) | pop | two
  deriving Inhabited

structure Bank (α : Type) [Inhabited α] where
  len : α := default
  prec : α := default
  saved : α := default
  count : α := default
  tmp : α := default
  den : α := default
  rem : α := default
  back : α := default
  keep : α := default
  diff : α := default
  out : α := default

def Bank.atReg {α} [Inhabited α] (s : Bank α) : Reg → α
  | .len => s.len
  | .prec => s.prec
  | .saved => s.saved
  | .count => s.count
  | .tmp => s.tmp
  | .den => s.den
  | .rem => s.rem
  | .back => s.back
  | .keep => s.keep
  | .diff => s.diff
  | .out => s.out

abbrev Word := List Bool
abbrev Store := Bank Word
abbrev State := PC × Store

def Op.act (xs : Word) : Op → Word
  | .stay => xs
  | .clear => []
  | .push b => b :: xs
  | .pop => xs.tail
  | .two => false :: false :: xs

def write (s : Store) (w : Bank Op) : Store :=
  ⟨w.len.act s.len, w.prec.act s.prec, w.saved.act s.saved, w.count.act s.count,
   w.tmp.act s.tmp, w.den.act s.den, w.rem.act s.rem, w.back.act s.back,
   w.keep.act s.keep, w.diff.act s.diff, w.out.act s.out⟩

theorem write_at (s : Store) (w : Bank Op) (r : Reg) :
    (write s w).atReg r = (w.atReg r).act (s.atReg r) := by cases r <;> rfl

def first : PC → Reg
  | .start | .test | .collect => .len
  | .restoreN | .rewind _ => .back
  | .readU => .prec
  | .twice _ | .loop => .count
  | .merge => .tmp
  | .restoreU => .saved
  | .sub _ => .den
  | .done => .out

def second : PC → Reg
  | .rewind true => .keep
  | .rewind false => .diff
  | _ => .rem

def minusBit (x y c : Bool) : Bool × Bool :=
  ((!x && (y || c)) || (y && c), Bool.xor (Bool.xor x y) c)

abbrev Row := PC × Option Bool × Option Bool

/-- The length head moves inside the two frame delimiters. The source
stacks are restored before the first division step. -/
def rule : Row → PC × Bank Op
  | (.start, some b, _) => (.test, {len := .pop, den := .push b, back := .push b})
  | (.test, none, _) => (.done, {len := .push true, den := .clear, back := .clear})
  | (.test, some _, _) => (.collect, {})
  | (.collect, some b, _) =>
    (.collect, {len := .pop, den := .push b, back := .push b, rem := .push false})
  | (.collect, none, _) => (.restoreN, {rem := .push true})
  | (.restoreN, some b, _) => (.restoreN, {back := .pop, len := .push b})
  | (.restoreN, none, _) => (.readU, {})
  | (.readU, some b, _) => (.twice b, {prec := .pop, saved := .push b})
  | (.readU, none, _) => (.restoreU, {})
  | (.twice b, some _, _) => (.twice b, {count := .pop, tmp := .two})
  | (.twice b, none, _) => (.merge, {count := if b then .push false else .stay})
  | (.merge, some _, _) => (.merge, {count := .push false, tmp := .pop})
  | (.merge, none, _) => (.readU, {})
  | (.restoreU, some b, _) => (.restoreU, {prec := .push b, saved := .pop})
  | (.restoreU, none, _) => (.loop, {})
  | (.loop, some _, _) => (.sub false, {count := .pop, rem := .push false})
  | (.loop, none, _) => (.done, {den := .clear, rem := .clear})
  | (.sub c, some y, some x) =>
    let a := minusBit x y c
    (.sub a.1, {den := .pop, rem := .pop, back := .push y, keep := .push x, diff := .push a.2})
  | (.sub c, none, some x) =>
    let b := (minusBit x false c).1
    (.rewind b, {rem := .pop, out := .push (!b)})
  | (.rewind c, some y, some x) =>
    (.rewind c, {den := .push y, rem := .push x, back := .pop, keep := .pop, diff := .pop})
  | (.rewind _, none, _) => (.loop, {})
  | _ => (.done, {})

def observe (s : State) : Row :=
  (s.1, (s.2.atReg (first s.1)).head?, (s.2.atReg (second s.1)).head?)

def step (s : State) : State :=
  let a := rule (observe s)
  (a.1, write s.2 a.2)

/-- The number counts actual rule firings, with no earlier done. -/
inductive Path : ℕ → State → State → Prop
  | nil (s : State) : Path 0 s s
  | more {k s t} : s.1 ≠ PC.done → Path k (step s) t → Path (k+1) s t

theorem Path.thenRun {i j s t w} (a : Path i s t) (b : Path j t w) : Path (i+j) s w := by
  induction a with
  | nil => simpa using b
  | @more k s t ne _ ih =>
    rw [Nat.succ_add]
    exact .more ne (ih b)

theorem Path.time {i j s t} (a : Path i s t) (h : i = j) : Path j s t := h ▸ a

def start (n u : ℕ) : State := (.start, {len := n.bits.reverse, prec := binary u})
def stop (n u : ℕ) (ds : Word) : State :=
  (.done, {len := n.bits.reverse, prec := binary u, out := ds})

private def zeros (k : ℕ) : Word := List.replicate k false

private def scanning (xs u ds rs : Word) : State :=
  (.collect, {len := xs,prec := u,den := ds,back := ds,rem := rs})

private def restoringN (xs u ds rs bs : Word) : State :=
  (.restoreN, {len := xs,prec := u,den := ds,back := bs,rem := rs})

private def reading (pc : PC) (n u saved den rem : Word) (k l : ℕ) : State :=
  (pc, {len := n,prec := u,saved := saved,count := zeros k,tmp := zeros l,den := den,rem := rem})

private theorem scan_len (xs u ds : Word) (r : ℕ) :
    Path (xs.length+1) (scanning xs u ds (zeros r))
      (restoringN [] u (xs.reverse ++ ds) (true :: zeros (xs.length+r)) (xs.reverse ++ ds)) := by
  induction xs generalizing ds r with
  | nil => rw [List.length_nil,Nat.zero_add r]; exact .more (by intro h; cases h) (.nil _)
  | cons b xs ih =>
    rw [List.length_cons, List.reverse_cons, List.append_assoc, show xs.length + 1 + r = xs.length + (r+1) by omega]
    exact .more (by intro h; cases h) (ih (b::ds) (r+1))

private theorem rewind_len (xs u ds rs bs : Word) :
    Path (bs.length+1) (restoringN xs u ds rs bs)
      (reading .readU (bs.reverse ++ xs) u [] ds rs 0 0) := by
  induction bs generalizing xs with
  | nil => exact .more (by intro h; cases h) (.nil _)
  | cons b bs ih =>
    rw [List.length_cons,List.reverse_cons,List.append_assoc]
    exact .more (by intro h; cases h) (ih (b::xs))

private theorem twice_go (n u s d r : Word) (b : Bool) (k l : ℕ) :
    Path (k+1) (reading (.twice b) n u s d r k l)
      (reading .merge n u s d r (if b then 1 else 0) (l + 2*k)) := by
  induction k generalizing l with
  | zero =>
    rw [Nat.mul_zero, Nat.add_zero]
    cases b <;> exact .more (by intro h; cases h) (.nil _)
  | succ k ih =>
    rw [show l + 2*(k+1) = l+2 + 2*k by omega]
    exact .more (by intro h; cases h) (ih (l+2))

private theorem merge_go (n u s d r : Word) (k l : ℕ) :
    Path (l+1) (reading .merge n u s d r k l) (reading .readU n u s d r (k+l) 0) := by
  induction l generalizing k with
  | zero => exact .more (by intro h; cases h) (.nil _)
  | succ l ih =>
    rw [show k+(l+1) = k+1+l by omega]
    exact .more (by intro h; cases h) (ih (k+1))

private theorem append_le (xs ys : Word) : valueLE ys ≤ valueLE (xs ++ ys) := by
  induction xs with
  | nil => exact le_rfl
  | cons b xs ih =>
    rw [List.cons_append,valueLE]
    omega

private theorem read_go (n u s d r : Word) :
    let total := valueLE (u.reverse ++ s)
    ∃ t, t ≤ u.length * (3*total+3) ∧
      Path t (reading .readU n u s d r (valueLE s) 0)
        (reading .readU n [] (u.reverse ++ s) d r total 0) := by
  induction u generalizing s with
  | nil => exact ⟨0,Nat.zero_le _,.nil _⟩
  | cons b u ih =>
    dsimp only
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons]
    obtain ⟨t,ht,path⟩ := ih (b::s)
    let k := valueLE s
    have bound : k ≤ valueLE (u.reverse ++ b :: s) :=
      (append_le [b] s).trans (append_le u.reverse (b::s))
    have trans := twice_go n u (b::s) d r b k 0
    rw [Nat.zero_add] at trans
    have merged := merge_go n u (b::s) d r (if b then 1 else 0) (2*k)
    refine ⟨_,?_,.more (by intro h; cases h) ((trans.thenRun merged).thenRun path)⟩
    rw [Nat.succ_mul u.length]
    omega

private def divide (n u den rem out : Word) (k : ℕ) : State :=
  (.loop, {len := n,prec := u,count := zeros k,den := den,rem := rem,out := out})

private theorem restore_go (n u s d r : Word) (k : ℕ) :
    Path (s.length+1) (reading .restoreU n u s d r k 0)
      (divide n (s.reverse ++ u) d r [] k) := by
  induction s generalizing u with
  | nil => exact .more (by intro h; cases h) (.nil _)
  | cons b s ih =>
    rw [List.length_cons,List.reverse_cons,List.append_assoc]
    exact .more (by intro h; cases h) (ih (b::u))

private theorem precision_go (n u d r : Word) :
    ∃ t, t ≤ u.length * (3 * valueLE u.reverse + 4) + 2 ∧
      Path t (reading .readU n u [] d r 0 0) (divide n u d r [] (valueLE u.reverse)) := by
  obtain ⟨t,ht,h⟩ := read_go n u [] d r
  rw [List.append_nil] at h ht
  have back := restore_go n [] u.reverse d r (valueLE u.reverse)
  rw [List.reverse_reverse,List.append_nil,List.length_reverse] at back
  refine ⟨_,?_,h.thenRun (.more (by intro e; cases e) back)⟩
  rw [show 3 * valueLE u.reverse + 4 = (3 * valueLE u.reverse + 3)+1 by omega,
    Nat.mul_succ]
  omega

private theorem bits_value (n : ℕ) : valueLE n.bits = n := by
  induction n using Nat.binaryRec' with
  | zero => simp [valueLE]
  | bit b m h ih =>
    rw [Nat.bits_append_bit m b h, valueLE, ih]
    cases b <;> simp [Nat.bit, Nat.add_comm]

private theorem binary_value (n : ℕ) : valueLE (binary n).reverse = n := by
  by_cases hn : n = 0
  · subst n; rfl
  simp [binary,hn,bits_value]

/-- Use the public subtraction operation also for a nonzero incoming
borrow: 0 minus 1 produces that borrow and its low result is discarded. -/
private def trial (xs ys : Word) (c : Bool) : Bool × Word :=
  if c then
    let t := subtract (false::xs) (true::ys)
    (t.1,t.2.tail)
  else subtract xs ys

private theorem trial_bit (x y c : Bool) (xs ys : Word) :
    trial (x::xs) (y::ys) c =
      let a := minusBit x y c
      let t := trial xs ys a.1
      (t.1, a.2::t.2) := by
  cases x <;> cases y <;> cases c <;> rfl

private def sweep (pc : PC) (n u : Word) (k : ℕ) (ds rs bs saved delta q : Word) : State :=
  (pc, {len := n,prec := u,count := zeros k,den := ds,rem := rs,
        back := bs,keep := saved,diff := delta,out := q})

private theorem subtract_go (n u : Word) (k : ℕ) (q ds rs bs saved delta : Word) (c : Bool)
    (size : rs.length = ds.length + 1) :
    let t := trial rs (ds ++ [false]) c
    Path (ds.length+1) (sweep (.sub c) n u k ds rs bs saved delta q)
      (sweep (.rewind t.1) n u k [] [] (ds.reverse ++ bs)
        ((rs.take ds.length).reverse ++ saved) ((t.2.take ds.length).reverse ++ delta)
        ((!t.1)::q)) := by
  induction ds generalizing rs bs saved delta c with
  | nil =>
    obtain ⟨x,rfl⟩ := List.length_eq_one_iff.mp size
    dsimp only
    rw [List.nil_append,trial_bit]
    cases c <;> cases x <;> exact .more (by intro h; cases h) (.nil _)
  | cons y ds ih =>
    cases rs with
    | nil => simp at size
    | cons x xs =>
      have e := Nat.succ.inj size
      simp only [List.cons_append,trial_bit,List.reverse_cons,List.append_assoc,
        List.length_cons,List.take_succ_cons]
      exact .more (by intro h; cases h)
        (ih xs (y::bs) (x::saved) ((minusBit x y c).2::delta) (minusBit x y c).1 e)

private theorem rewind_go (n u : Word) (k : ℕ) (q bs ds rs saved delta : Word) (b : Bool)
    (hs : saved.length = bs.length) (hd : delta.length = bs.length) :
    Path (bs.length+1) (sweep (.rewind b) n u k ds rs bs saved delta q)
      (divide n u (bs.reverse ++ ds) ((if b then saved else delta).reverse ++ rs) q k) := by
  induction bs generalizing ds rs saved delta with
  | nil =>
    have s : saved = [] := List.length_eq_zero_iff.mp hs
    have d : delta = [] := List.length_eq_zero_iff.mp hd
    subst saved delta
    cases b <;> exact .more (by intro h; cases h) (.nil _)
  | cons y bs ih =>
    obtain ⟨x,xs,rfl⟩ := List.exists_cons_of_ne_nil (show saved ≠ [] by intro e; simp [e] at hs)
    obtain ⟨z,zs,rfl⟩ := List.exists_cons_of_ne_nil (show delta ≠ [] by intro e; simp [e] at hd)
    have back := ih (y::ds) ((if b then x else z)::rs) xs zs (Nat.succ.inj hs) (Nat.succ.inj hd)
    cases b <;> simp only [Bool.false_eq_true,if_false,if_true,List.reverse_cons,
      List.append_assoc,List.singleton_append,List.length_cons] at back ⊢ <;>
        exact .more (by intro h; cases h) back

/-- The extra high bit decides the comparison. Only the low w bits go
back on the remainder tape. The tapes used for the trial are emptied. -/
private theorem one_round (n u : Word) (k : ℕ) (ds rs q : Word)
    (size : rs.length = ds.length) (lt : valueLE rs < valueLE ds) :
    let t := bitRestoreStep ds rs
    Path (2*ds.length+3) (divide n u ds rs q (k+1))
      (divide n u ds t.2 (t.1::q) k) := by
  let x := false::rs
  let a := subtract x (ds ++ [false])
  let s := x.take ds.length
  let d := a.2.take ds.length
  have buffers := bitRestoreStep_buffers ds rs size lt
  have forward := subtract_go n u k q ds x [] [] [] false buffers.1
  change Path _ _ (sweep (.rewind a.1) n u k [] [] (ds.reverse ++ [])
    (s.reverse ++ []) (d.reverse ++ []) ((!a.1)::q)) at forward
  simp only [List.append_nil] at forward
  have hs : s.reverse.length = ds.reverse.length := by
    simp only [s,x,List.length_reverse,List.length_take,buffers.1]
    omega
  have hd : d.reverse.length = ds.reverse.length := by
    have len : a.2.length = ds.length + 1 := buffers.2.2.1
    simp only [d,List.length_reverse,List.length_take,len]
    omega
  have back := rewind_go n u k ((!a.1)::q) ds.reverse [] [] s.reverse d.reverse a.1 hs hd
  rw [List.length_reverse,List.reverse_reverse,List.append_nil,List.append_nil] at back
  have pick : (if a.1 then s.reverse else d.reverse).reverse =
      (bitRestoreStep ds rs).2 := by
    change _ = (if a.1 then x else a.2).take ds.length
    split <;> simp [s,d]
  rw [pick] at back
  have seg := forward.thenRun back
  rw [show 2 * ds.length + 3 = (ds.length+1+(ds.length+1))+1 by omega]
  exact .more (by intro h; cases h) seg

private theorem loop_go (n u : Word) (fuel : ℕ) (ds rs q : Word)
    (size : rs.length = ds.length) (lt : valueLE rs < valueLE ds) :
    Path (fuel*(2*ds.length+3)+1) (divide n u ds rs q fuel)
      (.done, {len := n,prec := u,out := (bitRestore fuel ds rs q).2}) := by
  induction fuel generalizing rs q with
  | zero =>
    rw [Nat.zero_mul]
    exact .more (by intro h; cases h) (.nil _)
  | succ k ih =>
    have spec := bitRestoreStep_spec ds rs size lt
    have le : valueLE (bitRestoreStep ds rs).2 < valueLE ds := by
      rw [spec.2.2]
      exact (restoreStep_spec _ _ lt).2.1
    rw [bitRestore,Nat.succ_mul,add_comm (k * _),add_assoc]
    exact (one_round n u k ds rs q size lt).thenRun
      (ih _ _ spec.1 le)

def digits (n u : ℕ) : Word :=
  if n = 1 then [] else (restoringBits n.bits u).2

theorem digits_spec (n u : ℕ) (hn : 0 < n) :
    if n = 1 then digits n u = []
    else (digits n u).length = u ∧ valueLE (digits n u) = 2^u/n := by
  split
  · simp [digits, *]
  · have spec := divisionBits_value n.bits u (by rw [bits_value]; omega)
    dsimp only at spec
    rw [bits_value] at spec
    simp only [digits, if_neg (by omega : n ≠ 1)]
    exact ⟨spec.2.1,spec.2.2.1⟩

def budget (n u : ℕ) := (u+1)*(2*(n+1)+3) + ((u+1)*(3*u+4)+2) + 3

private theorem width (z : ℕ) : (binary z).length ≤ z+1 := by
  rw [ConstantParserPrefixCost.binary_length]
  exact Nat.add_le_add_right (Nat.log2_le_self _) _

private theorem long (n : ℕ) (hn : 1 < n) :
    ∃ x y xs, n.bits.reverse = x :: y :: xs := by
  have h := valueLE_lt_pow n.bits
  rw [bits_value,← List.length_reverse] at h
  generalize n.bits.reverse = a at h ⊢
  cases a with
  | nil => simp at h; omega
  | cons x xs =>
    cases xs with
    | nil => simp at h; omega
    | cons y ys => exact ⟨x,y,ys,rfl⟩

private theorem value_zeros (k : ℕ) : valueLE (zeros k) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => change valueLE (false::zeros k) = _; simp [valueLE,ih]

theorem execution (n u : ℕ) (hn : 0 < n) :
    ∃ k, k+2 ≤ budget n u ∧ Path k (start n u) (stop n u (digits n u)) := by
  by_cases one : n = 1
  · subst n
    refine ⟨2,by unfold budget; omega,?_⟩
    unfold start stop
    rw [Nat.one_bits, digits, if_pos rfl]
    exact .more (by intro h; cases h) (.more (by intro h; cases h) (.nil _))
  have gt : 1 < n := by omega
  obtain ⟨x,y,xs,eq⟩ := long n gt
  have rev : (y::xs).reverse ++ [x] = n.bits := by
    rw [← List.reverse_cons,← eq,List.reverse_reverse]
  have len := congrArg List.length eq
  rw [List.length_reverse, List.length_cons] at len
  let rs := true :: zeros (n.bits.length-1)
  have scan := scan_len (y::xs) (binary u) [x] 0
  rw [rev, Nat.add_zero, show (y::xs).length = n.bits.length-1 by omega] at scan
  have back := rewind_len [] (binary u) n.bits rs n.bits
  rw [List.append_nil] at back
  have pref : Path (2*n.bits.length+3) (start n u)
      (reading .readU n.bits.reverse (binary u) [] n.bits rs 0 0) := by
    unfold start
    have go := scan.thenRun back
    rw [show 2*n.bits.length+3 = (n.bits.length-1+1+(n.bits.length+1))+1+1 by omega]
    conv => arg 2; rw [eq]
    exact .more (by intro h; cases h) (.more (by intro h; cases h) go)
  obtain ⟨t,ht,h⟩ := precision_go n.bits.reverse (binary u) n.bits rs
  rw [binary_value] at ht h
  have size : rs.length = n.bits.length := by
    simp only [rs,zeros,List.length_cons,List.length_replicate]; omega
  have lt : valueLE rs < valueLE n.bits := by
    simp [rs,valueLE,value_zeros,bits_value,gt]
  have go := loop_go n.bits.reverse (binary u) u n.bits rs [] size lt
  rw [digits,if_neg one]
  refine ⟨_,?_,(pref.thenRun h).thenRun go⟩
  have wn : n.bits.length ≤ n+1 := by simpa [binary,hn.ne'] using width n
  have wt := ht.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ (width u)) _)
  have wu := Nat.mul_le_mul_left u (show 2*n.bits.length+3 ≤ 2*(n+1)+3 by omega)
  unfold budget
  rw [Nat.succ_mul u]
  omega

open G5SharpLoadTime F4FixedFeedbackSchedule

/-- One rate is chosen before the input. The Horner pops and their
empty-stack test are charged in addition to the rule firings. -/
def rate (p σ : ℕ) : ℕ := 3 * workFactor p σ + 20

theorem division_overhead (p σ n k : ℕ) (hn : 0 < n)
    (hk : k ≤ budget n (ratioBits p σ n)) :
    let u := ratioBits p σ n
    k + (digits n u).length + 1 ≤
      (ratioRounds p σ n+1)*(u+1)*(rate p σ * (n+2)^4 * logN n) := by
  let u := ratioBits p σ n
  have hw : u+1 ≤ workFactor p σ * ((n+2)*logN n) := (ratio_widths p σ n hn).2
  have hd : (digits n u).length ≤ u := by
    have s := digits_spec n u hn
    split at s
    · simp [s]
    · exact s.1.le
  have hlog : 1 ≤ logN n :=
    Nat.clog_pos (by decide : 1 < 2) (by omega : 2 ≤ n+2)
  have hx : n+2 ≤ (n+2)^4 * logN n := by
    have pow : n+2 ≤ (n+2)^4 := Nat.le_self_pow (by decide) _
    exact pow.trans (Nat.le_mul_of_pos_right _ hlog)
  have hu : u+1 ≤ workFactor p σ * ((n+2)^4*logN n) :=
    hw.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.le_self_pow (by decide) _)))
  have bound : 2*n+3*u+16 ≤ rate p σ*(n+2)^4*logN n := by
    unfold rate
    rw [Nat.mul_assoc,Nat.add_mul,Nat.mul_assoc]
    omega
  change k ≤ budget n u at hk
  unfold budget at hk
  calc
    k + (digits n u).length + 1 ≤ (u+1)*(2*n+3*u+16) := by nlinarith
    _ ≤ (u+1)*(rate p σ*(n+2)^4*logN n) := Nat.mul_le_mul_left _ bound
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))

theorem division_clock (P : Program) (p n k : ℕ) (hn : 0 < n)
    (hr : rate p P.sigma ≤ P.rate) (hk : k ≤ budget n (ratioBits p P.sigma n)) :
    let u := ratioBits p P.sigma n
    let L := ratioRounds p P.sigma n
    ∃ overhead, k + (digits n u).length + 1 + Joined.totalPasses u L =
      overhead + Joined.totalPasses u L ∧ overhead ≤ (L+1)*(u+1)*scan P n :=
  ⟨_,rfl,(division_overhead p P.sigma n k hn hk).trans
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hr)))⟩

/-! ## Encoding the machine on logical coordinates -/

inductive Cell
  | h | pc (q : PC) | data (r : Reg) | tag (r : Reg) (b : Bool)
  deriving DecidableEq, Fintype

abbrev Layout (p : ℕ) := Cell ↪ Fin p

variable {p : ℕ}

def stored (r : Reg) (xs : Word) : ℝ :=
  if r = .len then Stack.encode (frame xs) else F4EncodedPopGate.encode xs

def flag (xs : Word) (b : Bool) : ℝ := if xs.head? = some b then 1 else 0

def raw (s : State) (tags : Bool) : Cell → ℝ
  | .h => 1
  | .pc q => if s.1 = q then 1 else 0
  | .data r => stored r (s.2.atReg r)
  | .tag r b => if tags then flag (s.2.atReg r) b else 0

private theorem raw_bounds (s : State) (tags : Bool) (c : Cell) :
    0 ≤ raw s tags c ∧ raw s tags c ≤ 1 := by
  have ok (xs : List (Fin 4)) : 0 ≤ Stack.encode xs ∧ Stack.encode xs ≤ 1 :=
    ⟨(Stack.encode_bounds xs).1,(Stack.encode_bounds xs).2.trans
      ((Stack.cap_lt_half _).le.trans (by norm_num))⟩
  cases c with
  | data r => simp only [raw,stored,F4EncodedPopGate.encode]; split <;> exact ok _
  | h => norm_num [raw]
  | _ => simp only [raw,flag]; split_ifs <;> norm_num

def put {α : Type} (e : Layout p) (f : Cell → α) (v : Fin p → α) (i : Fin p) : α := by
  classical
  exact if h : ∃ c, e c = i then f h.choose else v i

@[simp] theorem put_in {α : Type} (e : Layout p) (f : Cell → α) (v : Fin p → α) (c : Cell) :
    put e f v (e c) = f c := by
  have h : ∃ d, e d = e c := ⟨c,rfl⟩
  rw [put,dif_pos h,e.injective h.choose_spec]

theorem put_out {α : Type} (e : Layout p) (f : Cell → α) (v : Fin p → α)
    {i : Fin p} (hi : i ∉ Set.range e) : put e f v i = v i := dif_neg hi

def image (e : Layout p) (v : Vec p) (s : State) (t : Bool) := put e (raw s t) v

open ScaleBounds (Bounded)

theorem image_bound (e : Layout p) {v : Vec p} (hv : Bounded 1 v) (s : State) (t : Bool) :
    Bounded 1 (image e v s t) := by
  intro i
  by_cases hi : i ∈ Set.range e
  · obtain ⟨c,rfl⟩ := hi
    rw [image,put_in,abs_of_nonneg (raw_bounds s t c).1]
    exact (raw_bounds s t c).2
  · rw [image,put_out _ _ _ hi]
    exact hv i

private def payload (r : Reg) (xs : Word) : List (Fin 4) :=
  xs.map recordBit ++ (if r = .len then [3] else [])

private def code (r : Reg) (xs : Word) : ℝ := Stack.encode (payload r xs)

private theorem unframe (r : Reg) (xs : Word) :
    stored r xs = if r = .len then (3 + code r xs)/10 else code r xs := by
  by_cases h : r = .len
  · subst r
    simp only [stored, if_true, frame, code, payload]
    rw [Stack.encode]
    norm_num [Stack.base,Stack.digit]
  · simp only [stored, code, payload, if_neg h, List.append_nil]
    rfl

private theorem code_cons (r : Reg) (b : Bool) (xs : Word) :
    code r (b::xs) = ((if b then 2 else 1) + code r xs)/10 := by
  cases b <;> norm_num [code,payload,Stack.encode,Stack.digit,Stack.base,recordBit]

private def blank (r : Reg) : ℚ := if r = .len then 2/5 else 0

private theorem code_nil (r : Reg) : code r [] = (blank r : ℝ) := by
  by_cases h : r = .len <;>
    norm_num [code,payload,blank,h,Stack.encode,Stack.digit,Stack.base,show (3 : Fin 4).val = 3 by rfl]

private theorem code_tag (r : Reg) (xs : Word) (b : Bool) :
    Stack.detector 4 (if b then 2 else 1) (code r xs) = flag xs b := by
  unfold code
  rw [Stack.detector_encode]
  cases xs with
  | nil => by_cases h : r = .len <;> cases b <;> simp [payload,h,Stack.top,flag]
  | cons a xs => cases a <;> cases b <;> norm_num [payload,recordBit,Stack.top,flag]

abbrev Lin (p : ℕ) := Fin p → ℚ

def inner (e : Layout p) (r : Reg) : Lin p :=
  if r = .len then (10 : ℚ) • basis (e (.data r)) - (3 : ℚ) • basis (e .h)
  else basis (e (.data r))

private theorem inner_eq (e : Layout p) (v : Vec p) (s : State) (t : Bool) (r : Reg) :
    dot (inner e r) (image e v s t) = code r (s.2.atReg r) := by
  by_cases h : r = .len <;> norm_num [inner,h,image,raw,unframe]
  ring

abbrev Neuron := (Reg × Fin 3 × Bool) ⊕ (Row × Cell)
def widthFF := Fintype.card Neuron

private def group {ι : Type} [Fintype ι] (A : Fin p → Lin p)
    (C : ι → Lin p) (D : Fin p → ι → ℚ) : Groups.Group p (Fintype.card ι) :=
  let f := Fintype.equivFin ι
  ⟨A,fun i => C (f.symm i),fun i j => D i (f.symm j)⟩

private theorem group_eq {ι : Type} [Fintype ι] (A : Fin p → Lin p)
    (C : ι → Lin p) (D : Fin p → ι → ℚ) (v : Vec p) (i : Fin p) :
    Groups.eval (group A C D) v i = dot (A i) v +
      dot (D i) (fun j => relu (dot (C j) v)) := by
  exact congrArg (dot (A i) v + ·) (FiniteCircuit.dot_reindex (Fintype.equivFin ι)
    (D i) (fun j => relu (dot (C j) v)))

private def scoreRow (e : Layout p) (r : Reg) (i : Fin 3) : Lin p :=
  (1/5 : ℚ) • ((90 : ℚ) • inner e r - (9*(i.val : ℚ)+4) • basis (e .h))

private def readC (e : Layout p) : Neuron → Lin p
  | .inl (r,i,b) => scoreRow e r i - (if b then basis (e .h) else 0)
  | .inr _ => 0

private def clipRow (r : Reg) (i : Fin 3) : Neuron → ℚ :=
  basis (.inl (r,i,false)) - basis (.inl (r,i,true))

private def readD : Cell → Neuron → ℚ
  | .tag r b => clipRow r (if b then 1 else 0) - clipRow r (if b then 2 else 1)
  | _ => 0

def detect (e : Layout p) : Groups.Group p widthFF :=
  group basis (readC e) (put e readD 0)

private theorem score_eq (e : Layout p) (v : Vec p) (s : State) (r : Reg) (i : Fin 3) :
    dot (scoreRow e r i) (image e v s false) =
      F4EncodedPopGate.score (i.val+1) (code r (s.2.atReg r)) := by
  simp only [scoreRow,FiniteCircuit.dot_smul,FiniteCircuit.dot_sub,
    FiniteCircuit.dot_basis,inner_eq,F4EncodedPopGate.score]
  norm_num [image,raw]
  ring

private theorem clip_eq (e : Layout p) (v : Vec p) (s : State) (r : Reg) (i : Fin 3) :
    dot (clipRow r i) (fun j => relu (dot (readC e j) (image e v s false))) =
      Stack.threshold 4 (i.val+1) (code r (s.2.atReg r)) := by
  rw [F4EncodedPopGate.threshold_score]
  simp only [clipRow,FiniteCircuit.dot_sub,FiniteCircuit.dot_basis,readC,
    Bool.false_eq_true,if_false,if_true,score_eq,sub_zero]
  rw [image,put_in]; rfl

private theorem read_tag (e : Layout p) (v : Vec p) (s : State) (r : Reg) (b : Bool) :
    dot (readD (.tag r b)) (fun j => relu (dot (readC e j) (image e v s false))) =
      flag (s.2.atReg r) b := by
  rw [readD,FiniteCircuit.dot_sub,clip_eq,clip_eq,← code_tag]
  cases b <;> rfl

theorem detect_eq (e : Layout p) (v : Vec p) (s : State) :
    Groups.eval (detect e) (image e v s false) = image e v s true := by
  funext i
  rw [detect,group_eq,FiniteCircuit.dot_basis]
  by_cases hi : i ∈ Set.range e
  · obtain ⟨c,rfl⟩ := hi
    rw [put_in]
    cases c with
    | tag r b => rw [read_tag]; simp [image,raw]
    | _ => simp [readD,image,raw]
  · rw [put_out _ _ _ hi]
    simp only [image,put_out _ _ _ hi,Pi.zero_apply,FiniteCircuit.dot_zero,add_zero]

/-- Test for emptiness uses both flags. On the length tape this sees
the right delimiter, which is retained by a pop of the empty payload. -/
private def testRow (e : Layout p) (r : Reg) : Option Bool → Lin p
  | some b => basis (e (.tag r b))
  | none => basis (e .h) - basis (e (.tag r false)) - basis (e (.tag r true))

private theorem test_eq (e : Layout p) (v : Vec p) (s : State) (r : Reg) (b : Option Bool) :
    dot (testRow e r b) (image e v s true) =
      if (s.2.atReg r).head? = b then 1 else 0 := by
  cases b with
  | some b => simp [testRow,image,raw,flag]
  | none =>
    cases h : (s.2.atReg r).head? with
    | none => simp [testRow,image,raw,flag,h]
    | some b => cases b <;> simp [testRow,image,raw,flag,h]

private def offset (e : Layout p) (a : Row) : Lin p :=
  basis (e (.pc a.1)) + testRow e (first a.1) a.2.1 + testRow e (second a.1) a.2.2 -
    (3 : ℚ) • basis (e .h)

private theorem offset_eq (e : Layout p) (v : Vec p) (s : State) (a : Row) :
    let w := dot (offset e a) (image e v s true)
    (a = observe s → w = 0) ∧ (a ≠ observe s → w ≤ -1) := by
  rcases a with ⟨q,b,c⟩
  simp only [offset,FiniteCircuit.dot_sub,FiniteCircuit.dot_add,FiniteCircuit.dot_basis,
    FiniteCircuit.dot_smul,test_eq]
  simp only [image,put_in,raw,observe,ne_eq,Prod.mk.injEq]
  constructor
  · rintro ⟨rfl,rfl,rfl⟩
    norm_num
  · intro h
    split_ifs with hq hb hc
    · exact (h ⟨hq.symm, by rw [hq]; exact hb.symm, by rw [hq]; exact hc.symm⟩).elim
    all_goals norm_num

private def action (e : Layout p) (r : Reg) : Op → Lin p
  | .stay => inner e r
  | .clear => blank r • basis (e .h)
  | .push b => (1/10 : ℚ) • ((if b then 2 else 1 : ℚ) • basis (e .h) + inner e r)
  | .two => (1/100 : ℚ) • ((11 : ℚ) • basis (e .h) + inner e r)
  | .pop => (10 : ℚ) • inner e r - testRow e r (some false) -
      (2 : ℚ) • testRow e r (some true) - (9 * blank r) • testRow e r none

private theorem action_eq (e : Layout p) (v : Vec p) (s : State) (r : Reg) (op : Op) :
    dot (action e r op) (image e v s true) =
      code r (op.act (s.2.atReg r)) := by
  have one : image e v s true (e .h) = 1 := by rw [image,put_in]; rfl
  cases op with
  | stay => exact inner_eq _ _ _ _ _
  | clear => simp [action,one,Op.act,code_nil]
  | push b => cases b <;> norm_num [action,one,inner_eq,Op.act,code_cons] <;> ring
  | two => norm_num [action,one,inner_eq,Op.act,code_cons]; ring
  | pop =>
    simp only [action,FiniteCircuit.dot_sub,FiniteCircuit.dot_smul,inner_eq,test_eq,Op.act]
    cases s.2.atReg r with
    | nil => simp [code_nil]; ring
    | cons b xs => cases b <;> simp [code_cons] <;> ring

private def candidate (e : Layout p) (a : Row) : Cell → Lin p
  | .h => basis (e .h)
  | .tag _ _ => 0
  | .pc q => if (rule a).1 = q then basis (e .h) else 0
  | .data r =>
    let x := action e r ((rule a).2.atReg r)
    if r = .len then (1/10 : ℚ) • ((3 : ℚ) • basis (e .h) + x) else x

private def next (s : State) (a : Row) : State :=
  ((rule a).1,write s.2 (rule a).2)

private theorem candidate_eq (e : Layout p) (v : Vec p) (s : State) (a : Row) (c : Cell) :
    dot (candidate e a c) (image e v s true) = raw (next s a) false c := by
  have one : image e v s true (e .h) = 1 := by rw [image,put_in]; rfl
  cases c with
  | h => simp [candidate,one,raw]
  | tag => simp [candidate,raw]
  | pc q => by_cases h : (rule a).1 = q <;> simp [candidate,one,raw,next,h]
  | data r =>
    by_cases h : r = .len <;> norm_num [candidate,one,action_eq,raw,next,write_at,unframe,h]
    ring

private def writeC (e : Layout p) : Neuron → Lin p
  | .inl _ => 0
  | .inr (a,c) => candidate e a c + offset e a

private def writeD (c : Cell) : Neuron → ℚ :=
  ∑ a : Row, basis (.inr (a,c))

def commit (e : Layout p) : Groups.Group p widthFF :=
  group (put e 0 basis) (writeC e) (put e writeD 0)

private theorem active (e : Layout p) (v : Vec p) (s : State) (c : Cell) :
    dot (writeD c) (fun j => relu (dot (writeC e j) (image e v s true))) =
      raw (step s) false c := by
  simp only [writeD,FiniteCircuit.dot_sum,FiniteCircuit.dot_basis,writeC,
    FiniteCircuit.dot_add,candidate_eq]
  rw [Finset.sum_eq_single (observe s)]
  · rw [(offset_eq e v s _).1 rfl,add_zero,relu_of_nonneg (raw_bounds _ _ _).1]
    rfl
  · intro a _ ne
    have low := (offset_eq e v s a).2 ne
    exact relu_of_nonpos ((add_le_add (raw_bounds (next s a) false c).2 low).trans (by norm_num))
  · simp

theorem commit_eq (e : Layout p) (v : Vec p) (s : State) :
    Groups.eval (commit e) (image e v s true) = image e v (step s) false := by
  funext i
  rw [commit,group_eq]
  by_cases hi : i ∈ Set.range e
  · obtain ⟨c,rfl⟩ := hi
    rw [put_in,put_in,Pi.zero_apply,FiniteCircuit.dot_zero,zero_add,active,image,put_in]
  · rw [put_out _ _ _ hi,put_out _ _ _ hi]
    simp only [FiniteCircuit.dot_basis,Pi.zero_apply,FiniteCircuit.dot_zero,add_zero,
      image,put_out _ _ _ hi]

def program (e : Layout p) : List (Groups.Group p widthFF) := [detect e,commit e]

theorem pass (e : Layout p) (v : Vec p) (s : State) :
    Groups.run (program e) (image e v s false) = image e v (step s) false := by
  rw [program,Groups.run,detect_eq,Groups.run,commit_eq,Groups.run]

def orbit (e : Layout p) (v : Vec p) (j : ℕ) := (Groups.run (program e))^[j] v

private theorem path_end (e : Layout p) (v : Vec p) {k s t} (a : Path k s t) :
    orbit e (image e v s false) k = image e v t false := by
  induction a with
  | nil => rfl
  | more _ _ ih =>
    rw [orbit,Function.iterate_succ_apply,pass]
    exact ih

private theorem path_at (e : Layout p) (v : Vec p) {k s t} (a : Path k s t)
    (j : ℕ) (hj : j ≤ k) :
    ∃ x, orbit e (image e v s false) j = image e v x false ∧
      (j < k → x.1 ≠ .done) := by
  induction a generalizing j with
  | nil =>
    obtain rfl := Nat.eq_zero_of_le_zero hj
    exact ⟨_,rfl,by omega⟩
  | @more k s t ne _ ih =>
    cases j with
    | zero => exact ⟨s,rfl,fun _ => ne⟩
    | succ j =>
      obtain ⟨x,h,hx⟩ := ih j (by omega)
      rw [orbit,Function.iterate_succ_apply,pass]
      exact ⟨x,h,fun hlt => hx (by omega)⟩

/-- Exact call convention. All scratch coordinates and the output
must start at zero. The two record heads point to their first symbols. -/
structure Entry (e : Layout p) (n u : ℕ) (v : Vec p) : Prop where
  box : Bounded 1 v
  carrier : v (e .h) = 1
  control : ∀ q, v (e (.pc q)) = if PC.start = q then 1 else 0
  len : v (e (.data .len)) = Stack.encode (frame n.bits.reverse)
  prec : v (e (.data .prec)) = EncodedConstantParser.bitStack (binary u)
  empty : ∀ r : Reg, r ≠ .len → r ≠ .prec → v (e (.data r)) = 0
  tags : ∀ r b, v (e (.tag r b)) = 0

variable {e : Layout p} {n u k : ℕ} {v : Vec p}

theorem Entry.init (h : Entry e n u v) : image e v (start n u) false = v := by
  funext i
  by_cases hi : i ∈ Set.range e
  · obtain ⟨c,rfl⟩ := hi
    rw [image,put_in]
    symm
    cases c with
    | h => exact h.carrier
    | pc q => exact h.control q
    | tag r b => exact h.tags r b
    | data r =>
      cases r with
      | len => exact h.len
      | prec => exact h.prec
      | _ => exact h.empty _ (by decide) (by decide)
  · exact put_out _ _ _ hi

/-- End-of-pass observations on the same vector orbit. -/
structure Result (e : Layout p) (n u : ℕ) (v : Vec p) (k : ℕ) : Prop where
  cost : k ≤ budget n u
  reserve : k+2 ≤ budget n u
  trace : ∀ j, j ≤ k → Bounded 1 (orbit e v j) ∧
    orbit e v j (e .h) = 1 ∧
    (∀ i, i ∉ Set.range e → orbit e v j i = v i) ∧
    (j < k → orbit e v j (e (.pc .done)) = 0)
  inside : ∀ j, j < k → ∀ l,
    let w := Groups.run ((program e).take l) (orbit e v j)
    Bounded 1 w ∧ w (e .h) = 1 ∧ ∀ i, i ∉ Set.range e → w i = v i
  terminal : orbit e v k = image e v (stop n u (digits n u)) false
  done : orbit e v k (e (.pc .done)) = 1
  len : orbit e v k (e (.data .len)) = v (e (.data .len))
  prec : orbit e v k (e (.data .prec)) = v (e (.data .prec))
  output : orbit e v k (e (.data .out)) = F4EncodedPopGate.encode (digits n u)
  spec : if n = 1 then digits n u = []
    else (digits n u).length = u ∧ valueLE (digits n u) = 2^u/n

private theorem clean_image (e : Layout p) (hv : Bounded 1 v) (s : State) (t : Bool) :
    let w := image e v s t
    Bounded 1 w ∧ w (e .h) = 1 ∧ ∀ i, i ∉ Set.range e → w i = v i :=
  ⟨image_bound e hv _ _,put_in _ _ _ _,fun _ hi => put_out _ _ _ hi⟩

theorem run_spec (hn : 0 < n) (entry : Entry e n u v) : ∃ k, Result e n u v k := by
  obtain ⟨k,hk,path⟩ := execution n u hn
  have last := path_end e v path
  rw [entry.init] at last
  refine ⟨k,by omega,hk,?_,?_,last,?_,?_,?_,?_,digits_spec n u hn⟩
  · intro j hj
    obtain ⟨x,atj,early⟩ := path_at e v path j hj
    rw [entry.init] at atj
    rw [atj]
    obtain ⟨bd,one,out⟩ := clean_image e entry.box x false
    refine ⟨bd,one,out,fun h => ?_⟩
    simp [image,raw,early h]
  · intro j hj l
    obtain ⟨x,atj,_⟩ := path_at e v path j hj.le
    rw [entry.init] at atj
    rw [atj]
    match l with
    | 0 => exact clean_image e entry.box x false
    | 1 =>
      rw [show (program e).take 1 = [detect e] by rfl,Groups.run,detect_eq,Groups.run]
      exact clean_image e entry.box x true
    | l+2 =>
      have full : (program e).take (l+2) = program e :=
        List.take_of_length_le (by simp [program])
      rw [full,pass]
      exact clean_image e entry.box _ false
  · simp [last,image,raw,stop]
  · rw [last,image,put_in,entry.len]; rfl
  · rw [last,image,put_in,entry.prec]; rfl
  · rw [last,image,put_in]; rfl

theorem Result.empty (h : Result e n u v k) (r : Reg)
    (a : r ≠ .len) (b : r ≠ .prec) (c : r ≠ .out) :
    orbit e v k (e (.data r)) = 0 := by
  rw [h.terminal,image,put_in]
  cases r <;> first | rfl | contradiction

theorem Result.tags (h : Result e n u v k) (r : Reg) (b : Bool) :
    orbit e v k (e (.tag r b)) = 0 := by
  rw [h.terminal,image,put_in]; rfl

theorem Result.pc (h : Result e n u v k) (q : PC) :
    orbit e v k (e (.pc q)) = if PC.done = q then 1 else 0 := by
  rw [h.terminal,image,put_in]; rfl

/-- Additional entry and cleanup groups for callers with immutable
source records. The two original cells lie outside the write set. -/
structure Sources (e : Layout p) where
  len : Fin p
  prec : Fin p
  len_ext : len ∉ Set.range e
  prec_ext : prec ∉ Set.range e

variable (a : Sources e)

def ports (e : Layout p) (x y : Lin p) : Groups.Group p widthFF :=
  ⟨fun i => if i = e (.data .len) then x else if i = e (.data .prec) then y else basis i,
    0,0⟩

theorem ports_eq (e : Layout p) (x y : Lin p) (w : Vec p) (i : Fin p) :
    Groups.eval (ports e x y) w i =
      if i = e (.data .len) then dot x w else
        if i = e (.data .prec) then dot y w else w i := by
  change dot (if i = e (.data .len) then x else if i = e (.data .prec) then y else basis i) w +
    dot (0 : Fin widthFF → ℚ) (fun j => relu (dot ((ports e x y).C j) w)) = _
  rw [FiniteCircuit.dot_zero,add_zero]
  split_ifs <;> simp

def prepare (a : Sources e) := ports e (basis a.len) (basis a.prec)
def release (e : Layout p) := ports e 0 0

structure Fresh (a : Sources e) (n u : ℕ) (v : Vec p) : Prop where
  box : Bounded 1 v
  carrier : v (e .h) = 1
  control : ∀ q, v (e (.pc q)) = if PC.start = q then 1 else 0
  len : v a.len = Stack.encode (frame n.bits.reverse)
  prec : v a.prec = EncodedConstantParser.bitStack (binary u)
  empty : ∀ r, v (e (.data r)) = 0
  tags : ∀ r b, v (e (.tag r b)) = 0

theorem ports_out (e : Layout p) (x y : Lin p) (w : Vec p) {i : Fin p} (hi : i ∉ Set.range e) :
    Groups.eval (ports e x y) w i = w i := by
  have ne (r) : i ≠ e (.data r) := fun h => hi ⟨_,h.symm⟩
  rw [ports_eq,if_neg (ne _),if_neg (ne _)]

theorem prepare_entry (h : Fresh a n u v) : Entry e n u (Groups.eval (prepare a) v) := by
  constructor
  · intro i
    rw [prepare,ports_eq,FiniteCircuit.dot_basis,FiniteCircuit.dot_basis]
    split_ifs <;> exact h.box _
  · simp [prepare,ports_eq,h.carrier]
  · intro q; simp [prepare,ports_eq,h.control]
  · simp [prepare,ports_eq,h.len]
  · simp [prepare,ports_eq,h.prec]
  · intro r hr hp; simp [prepare,ports_eq,hr,hp,h.empty]
  · intro r b; simp [prepare,ports_eq,h.tags]

def released (a : Sources e) (v : Vec p) (k : ℕ) :=
  Groups.eval (release e) (orbit e (Groups.eval (prepare a) v) k)

/-- The read-only version includes both additional groups in its
budget, even if each is charged a separate pass. -/
theorem readonly_spec (hn : 0 < n) (h : Fresh a n u v) :
    ∃ k, let w := Groups.eval (prepare a) v
         let z := released a v k
         Result e n u w k ∧ k+2 ≤ budget n u ∧
         (∀ j, j ≤ k → ∀ i, i ∉ Set.range e → orbit e w j i = v i) ∧
         Bounded 1 z ∧ (∀ i, i ∉ Set.range e → z i = v i) ∧
         z (e .h) = 1 ∧ (∀ q, z (e (.pc q)) = if PC.done = q then 1 else 0) ∧
         (∀ r b, z (e (.tag r b)) = 0) ∧
         (∀ r, r ≠ Reg.out → z (e (.data r)) = 0) ∧
         z (e (.data .out)) = F4EncodedPopGate.encode (digits n u) := by
  obtain ⟨k,hk⟩ := run_spec hn (prepare_entry a h)
  have keep (j : ℕ) (hj : j ≤ k) (i : Fin p) (hi : i ∉ Set.range e) :
      orbit e (Groups.eval (prepare a) v) j i = v i :=
    ((hk.trace j hj).2.2.1 _ hi).trans (ports_out _ _ _ _ hi)
  have last := hk.trace k le_rfl
  refine ⟨k,hk,hk.reserve,keep,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i
    rw [released,release,ports_eq,FiniteCircuit.dot_zero]
    split_ifs <;> first | exact last.1 _ | norm_num
  · intro i hi
    exact (ports_out _ _ _ _ hi).trans (keep k le_rfl i hi)
  · simp [released,release,ports_eq,last.2.1]
  · intro q; simp [released,release,ports_eq,hk.pc]
  · intro r b; simp [released,release,ports_eq,hk.tags]
  · intro r hr
    rw [released,release,ports_eq]
    simp only [e.injective.eq_iff,Cell.data.injEq,FiniteCircuit.dot_zero]
    split_ifs <;> first | rfl | exact hk.empty _ (by assumption) (by assumption) hr
  · simp [released,release,ports_eq,hk.output]

/-! ## The low-first port -/

theorem Result.pop_bit (h : Result e n u v k) (hn : 1 < n) (j : ℕ) (hj : j < u) :
    pop (popPrefix j (digits n u)).2 =
      some ((2^u/n : ℕ).testBit j,(digits n u).drop (j+1)) := by
  have spec := h.spec
  rw [if_neg (by omega : n ≠ 1)] at spec
  rw [← spec.2]
  exact popPrefix_digit _ _ (by omega)

theorem Result.exit_iff (h : Result e n u v k) (hn : 1 < n) (j : ℕ) :
    pop (popPrefix j (digits n u)).2 = none ↔ u ≤ j := by
  have spec := h.spec
  rw [if_neg (by omega : n ≠ 1)] at spec
  rw [pop_exit_iff,spec.1]

/-- A call of the native Horner gate at the actual output coordinate.
The enclosing bus, scheduling and the n = 1 direct-A branch belong to
the caller. -/
theorem Result.horner (h : Result e n u v k) (hn : 1 < n) {A : ℝ}
    (hA : 0 ≤ A ∧ A ≤ 1) :
    F4EncodedPopGate.iterateGate A u (orbit e v k (e (.data .out))) 0 =
      (0, A * ((2^u/n : ℕ) : ℝ) / ((2^u : ℕ) : ℝ)) := by
  have spec := h.spec
  rw [if_neg (by omega : n ≠ 1)] at spec
  have gate := (F4EncodedPopGate.repeat_full (digits n u) hA
    (show 0 ≤ (0 : ℝ) ∧ (0 : ℝ) ≤ 1 by norm_num)).1
  rw [spec.1] at gate
  rw [h.output,gate]
  have read := F4EncodedPopGate.amount_consume A (digits n u) ⟨0,1,0⟩ (by decide)
  rw [F4HornerReplay.consume_spec] at read
  simp [F4EncodedPopGate.amount,spec.1,spec.2] at read
  simp [← read]

end
end Coconut.F4ReciprocalTape
