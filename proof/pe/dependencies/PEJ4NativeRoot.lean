import PEJ5NativeLayerTail

/-! Native J.4 normalization. Words keep *all* their high padding.
    Commands depend only on finite tape names, the dimension, and the last-layer switch. -/
namespace CoconutDecember.PEJ4NativeRoot

open PEJ5NativeLayerTail PEJ5WindowMachineTime ScaleRoot
open PEJ3BitSubtract (value)
open PEJ3BitAdd (add add_length_le)
open PEJ3BitMultiply (mul mul_length_le)
open PEJ3BirthValueTape (SignedWord)
open PEJ3CacheRoundCodes (RationalWord)
open PEJ3FramedHeadBitTime.Precision
open Function (update)
open Arithmetic (Port)
open Static (signed)
open private plusSigned from PEJ3AffineToBirthCache
open private diff align align_spec borrows_iff from PEJ3SignedSubtract

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

def pos (x : Word) : Tape := signed (false,x)
def marks (n : ℕ) : Tape := List.replicate n (some true)
def high (x : Option Cell) := x == some (some true)

@[simp] theorem pos_len (x : Word) : (pos x).length = x.length+2 := by
  simp [pos,signed,field]

@[simp] theorem marks_len (n : ℕ) : (marks n).length = n := List.length_replicate

namespace Work

variable {R : Type}
abbrev Key (R : Type) := R ⊕ Port
abbrev Code (R : Type) := Cmd (Key R)
def bank (m : Mem R) (a : Mem Port) : Mem (Key R) := Sum.elim m a
def ready (m : Mem R) := bank m (fun _ => [])
def arg (k : R) : Key R := .inl k
def tmp (i : Port) : Key R := .inr i

variable [DecidableEq R]

def Run (c : Code R) (m n : Mem R) (b : ℕ) : Prop :=
  ∃ t ≤ b, Exec c (ready m) (ready n) t

theorem Run.seq {c d : Code R} {m n z : Mem R} {s t : ℕ}
    (a : Run c m n s) (b : Run d n z t) : Run (.seq c d) m z (s+t) := by
  obtain ⟨i,hi,ei⟩ := a
  obtain ⟨j,hj,ej⟩ := b
  exact ⟨_,Nat.add_le_add hi hj,.seq ei ej⟩

theorem Run.bound {c : Code R} {m n z : Mem R} {s t : ℕ}
    (a : Run c m n s) (out : n = z) (b : s ≤ t) : Run c m z t := by
  subst z
  obtain ⟨i,hi,ei⟩ := a
  exact ⟨i,hi.trans b,ei⟩

theorem Run.yes {c d : Code R} {m n : Mem R} {s : ℕ} {k : R} {p : Option Cell → Bool}
    (test : p (m k).head? = true) (e : Run c m n s) :
    Run (.test (arg k) p c d) m n (1+s) := by
  obtain ⟨i,h,u⟩ := e
  exact ⟨_,Nat.add_le_add_left h _,.yes test u⟩

theorem Run.no {c d : Code R} {m n : Mem R} {s : ℕ} {k : R} {p : Option Cell → Bool}
    (test : p (m k).head? = false) (e : Run d m n s) :
    Run (.test (arg k) p c d) m n (1+s) := by
  obtain ⟨i,h,u⟩ := e
  exact ⟨_,Nat.add_le_add_left h _,.no test u⟩

theorem Run.more {c : Code R} {m n z : Mem R} {s t : ℕ} {k : R} {p : Option Cell → Bool}
    (test : p (m k).head? = true) (e : Run c m n s)
    (f : Run (.loop (arg k) p c) n z t) : Run (.loop (arg k) p c) m z (1+s+t) := by
  obtain ⟨i,h,u⟩ := e
  obtain ⟨j,l,v⟩ := f
  exact ⟨_,by omega,.more test u v⟩

theorem Run.stop {c : Code R} {m : Mem R} {k : R} {p : Option Cell → Bool}
    (test : p (m k).head? = false) : Run (.loop (arg k) p c) m m 1 :=
  ⟨1,le_rfl,.stop test⟩

theorem skip (m : Mem R) : Run .skip m m 1 := ⟨1,le_rfl,.skip _⟩

@[simp] theorem bank_write (m : Mem R) (a : Mem Port) (k : R) (w : Tape) :
    update (bank m a) (arg k) w = bank (update m k w) a := by
  funext i
  cases i with
  | inr => simp [arg,bank]
  | inl j => by_cases h : j = k <;> simp [arg,bank,h]

@[simp] theorem aux_write (m : Mem R) (a : Mem Port) (k : Port) (w : Tape) :
    update (bank m a) (tmp k) w = bank m (update a k w) := by
  funext i
  cases i with
  | inl => simp [tmp,bank]
  | inr j => by_cases h : j = k <;> simp [tmp,bank,h]

theorem pop (k : R) (m : Mem R) : Run (.pop (arg k)) m (update m k (m k).tail) 1 := by
  refine ⟨1,le_rfl,?_⟩
  rw [ready,ready,← bank_write]
  exact .pop _ _

theorem push (k : R) (v : Cell) (m : Mem R) :
    Run (.push (arg k) v) m (update m k (v :: m k)) 1 := by
  refine ⟨1,le_rfl,?_⟩
  rw [ready,ready,← bank_write]
  exact .push _ _ _

def clear (k : R) : Code R := Static.erase (arg k)

theorem clear_run (k : R) (m : Mem R) :
    Run (clear k) m (update m k []) (2*(m k).length+1) := by
  refine ⟨_,le_rfl,?_⟩
  rw [ready,ready,← bank_write]
  exact Static.erase_exec _ _

def copy (a b : R) : Code R := Static.copy (arg a) (tmp .carry) (arg b)

theorem copy_run (a b : R) (ab : a ≠ b) (x : SignedWord) (m : Mem R)
    (ha : m a = signed x) (hb : m b = []) :
    Run (copy a b) m (update m b (signed x)) (9*x.2.length+12) := by
  refine ⟨_,le_rfl,?_⟩
  rw [ready,ready,← bank_write]
  exact Static.copy_exec _ _ _ (by simp [arg,tmp]) (by simp [arg,ab]) (by simp [arg,tmp])
    x _ ha rfl hb

def unaryCopy (a b : R) : Code R :=
  .seq (Read.flip (arg a) (tmp .carry)) (Static.restore (tmp .carry) (arg a) (arg b))

theorem unaryCopy_run (a b : R) (ab : a ≠ b) (n : ℕ) (m : Mem R)
    (ha : m a = marks n) (hb : m b = []) :
    Run (unaryCopy a b) m (update m b (marks n)) (9*n+2) := by
  let w := List.replicate n true
  have e : w.map some = marks n := by simp [w,marks]
  have rev : w.reverse = w := by simp [w]
  have f := Read.flip_exec (arg a) (tmp .carry) (by simp [arg,tmp]) w (ready m) [] rfl
    (by rw [List.append_nil,e]; exact ha)
  change Exec _ _ (update (update (ready m) _ _) _ (w.reverse.map some ++ [])) _ at f
  rw [rev,List.append_nil] at f
  have g := Static.restore_exec (a := tmp .carry) (b := arg a) (c := arg b)
    (by simp [tmp,arg]) (by simp [tmp,arg]) (by simp [arg,ab])
    (update (update (ready m) (arg a) []) (tmp .carry) (w.map some)) w (by simp)
  have eq : (4*w.length+1)+(5*w.length+1) = 9*n+2 := by simp [w]; omega
  have h := Exec.seq f g
  rw [eq,rev,e] at h
  refine ⟨_,le_rfl,?_⟩
  rw [Function.update_idem] at h
  have d : (update (update (ready m) (arg a) []) (tmp .carry) (marks n)) (arg a) = [] := by
    rw [Function.update_of_ne (by simp [arg,tmp]),Function.update_self]
  have d' : (update (update (ready m) (arg a) []) (tmp .carry) (marks n)) (arg b) = [] := by
    rw [Function.update_of_ne (by simp [arg,tmp]),Function.update_of_ne (by simp [arg,ab.symm])]
    exact hb
  rw [d,d',List.append_nil] at h
  have q : update (update (ready m) (arg a) []) (tmp .carry) [] =
      update (ready m) (arg a) [] := by
    apply Function.update_eq_self_iff.mpr
    rw [Function.update_of_ne (by simp [arg,tmp])]
    rfl
  rw [q,Function.update_idem] at h
  have q' : update (ready m) (arg a) (marks n) = ready m := by
    rw [← show ready m (arg a) = marks n from ha,Function.update_eq_self]
  rw [q'] at h
  rw [ready,ready,← bank_write]
  exact h

def ports : Port ↪ Key R := ⟨tmp,fun _ _ h => Sum.inr.inj h⟩

theorem embedded {c : Cmd Port} {x y : Mem Port} {t : ℕ}
    (h : Exec c x y t) (m : Mem R) : Exec (c.rename ports) (bank m x) (bank m y) t := by
  have eq (a : Mem Port) : overlay ports (ready m) a = bank m a := by
    funext i
    cases i with
    | inr j => exact overlay_at ports (ready m) a j
    | inl j => exact overlay_away ports (ready m) a (fun k => by change (Sum.inr k : Key R) ≠ Sum.inl j; simp)
  rw [← eq,← eq]
  exact h.rename _ _

def feed (a b : R) : Code R :=
  .seq (Static.copy (arg a) (tmp .carry) (tmp .x))
    (Static.copy (arg b) (tmp .carry) (tmp .y))

theorem feed_run (a b : R) (x y : SignedWord) (m : Mem R)
    (ha : m a = signed x) (hb : m b = signed y) :
    Exec (feed a b) (ready m) (bank m (Arithmetic.frames x y []))
      ((9*x.2.length+12)+(9*y.2.length+12)) := by
  have u := Static.copy_exec (arg a) (tmp .carry) (tmp .x)
    (by simp [arg,tmp]) (by simp [arg,tmp]) (by simp [tmp])
    x (ready m) ha rfl rfl
  have v := Static.copy_exec (arg b) (tmp .carry) (tmp .y)
    (by simp [arg,tmp]) (by simp [arg,tmp]) (by simp [tmp])
    y (update (ready m) (tmp .x) (signed x))
    (by simp [ready,bank,arg,tmp,hb]) (by rfl) (by rfl)
  convert Exec.seq u v using 1 <;> try rfl
  funext k
  rcases k with j | j
  · rfl
  · cases j <;> rfl

def drain (c : R) : Code R :=
  .seq (clear c) (.seq (Static.copy (tmp .z) (tmp .carry) (arg c))
    (.seq (Static.erase (tmp .x)) (.seq (Static.erase (tmp .y)) (Static.erase (tmp .z)))))

theorem drain_run (c : R) (x y z : SignedWord) (m : Mem R) :
    Exec (drain c) (bank m (Arithmetic.frames x y (signed z))) (ready (update m c (signed z)))
      (2*(m c).length+1+(9*z.2.length+12+(2*(signed x).length+1+
        (2*(signed y).length+1+(2*(signed z).length+1))))) := by
  let f := Arithmetic.frames x y (signed z)
  have h := Static.erase_exec (bank m f) (arg c)
  rw [bank_write] at h
  have j := Static.copy_exec (tmp .z) (tmp .carry) (arg c)
    (by simp [tmp]) (by simp [arg,tmp]) (by simp [arg,tmp])
    z (bank (update m c []) f) rfl rfl (by change update m c [] c = _; simp)
  rw [bank_write,Function.update_idem] at j
  let n := bank (update m c (signed z)) f
  let n₁ := update n (tmp .x) []
  let n₂ := update n₁ (tmp .y) []
  have u := Static.erase_exec n (tmp .x)
  have v := Static.erase_exec n₁ (tmp .y)
  have w := Static.erase_exec n₂ (tmp .z)
  have eq : update n₂ (tmp .z) [] = ready (update m c (signed z)) := by
    funext k
    rcases k with i | i
    · rfl
    · cases i <;> rfl
  rw [eq] at w
  exact .seq h (.seq j (.seq u (.seq v w)))

def binary (a b c : R) (op : Cmd Port) : Code R :=
  .seq (feed a b) (.seq (op.rename ports) (drain c))

theorem binary_run (a b c : R) (x y z : SignedWord) (m : Mem R)
    (ha : m a = signed x) (hb : m b = signed y) {op : Cmd Port} {t : ℕ}
    (h : Exec op (Arithmetic.frames x y []) (Arithmetic.frames x y (signed z)) t) :
    Run (binary a b c op) m (update m c (signed z))
      (t + 11*(x.2.length+y.2.length+z.2.length) + 2*(m c).length+52) := by
  refine ⟨_,?_,.seq (feed_run a b x y m ha hb) (.seq (embedded h m) (drain_run c x y z m))⟩
  simp only [signed,field,List.length_append,List.length_map,List.length_cons,List.length_nil]
  omega

def sum (a b c : R) := binary a b c Arithmetic.signedAdd
def product (a b c : R) := binary a b c Arithmetic.signedMul

theorem sum_run (a b c : R) (x y : Word) (m : Mem R) (ha : m a = pos x) (hb : m b = pos y) :
    Run (sum a b c) m (update m c (pos (add x y)))
      (100*(x.length+y.length+1)+2*(m c).length+20) := by
  obtain ⟨t,ht,h⟩ := Arithmetic.signedAdd_run (false,x) (false,y)
  refine (binary_run a b c (false,x) (false,y) (false,add x y) m ha hb h).bound rfl ?_
  have := add_length_le x y
  simp only [Arithmetic.addClock] at ht
  dsimp only
  omega

theorem product_run (a b c : R) (x y : Word) (m : Mem R) (ha : m a = pos x) (hb : m b = pos y) :
    Run (product a b c) m (update m c (pos (mul x y)))
      (100*(x.length+y.length+1)^2+2*(m c).length+20) := by
  obtain ⟨t,ht,h⟩ := Arithmetic.signedMul_run (false,x) (false,y)
  refine (binary_run a b c (false,x) (false,y) (false,mul x y) m ha hb h).bound rfl ?_
  have := mul_length_le x y
  simp only [Arithmetic.mulClock] at ht
  dsimp only
  ring_nf at ht ⊢
  omega

def probe : Cmd Port :=
  .seq (.pop .y) (.seq (.push .y (some true)) Arithmetic.signedAdd)

def wipe : Cmd Port :=
  .seq (Static.erase .x) (.seq (Static.erase .y) (Static.erase .z))

def lt (a b : R) (yes no : Code R) : Code R :=
  .seq (feed a b) (.seq (probe.rename ports)
    (.test (tmp .z) high (.seq (wipe.rename ports) yes) (.seq (wipe.rename ports) no)))

theorem sign (x y : Word) : (diff x y).1 = true ↔ value x < value y := by
  obtain ⟨hx,hy,h₁,h₂,_⟩ := align_spec x y
  have h := borrows_iff (align x y).1 (align x y).2 (hx.trans hy.symm)
  rw [h₁,h₂] at h
  unfold diff
  dsimp only
  split
  · exact iff_of_true rfl (h.mp (by assumption))
  · exact iff_of_false (by simp) (mt h.mpr (by assumption))

def probed (x y : Word) : Mem Port := Arithmetic.frames (false,x) (true,y) (signed (diff x y))

theorem probe_run (x y : Word) :
    ∃ t ≤ 48 * max x.length y.length + 47,
      Exec probe (Arithmetic.frames (false,x) (false,y) []) (probed x y) t := by
  obtain ⟨t,ht,h⟩ := Arithmetic.signedAdd_run (false,x) (true,y)
  refine ⟨1+(1+t),by simp only [Arithmetic.addClock] at ht; omega,
    .seq (.pop _ _) (.seq ?_ h)⟩
  convert Exec.push _ Port.y (some true) using 1
  funext k; cases k <;> rfl

theorem wipe_run (x y : Word) :
    ∃ t ≤ 4*(x.length+y.length)+17, Exec wipe (probed x y) (fun _ => []) t := by
  let m := probed x y
  let n := update m Port.x []
  let v := update n Port.y []
  have h := Static.erase_exec m .x
  have j := Static.erase_exec n .y
  have k := Static.erase_exec v .z
  have e : update v Port.z [] = fun _ => [] := by funext a; cases a <;> rfl
  rw [e] at k
  refine ⟨_,?_,.seq h (.seq j k)⟩
  change 2*(pos x).length+1+(2*(signed (true,y)).length+1+(2*(signed (diff x y)).length+1)) ≤ _
  have l : (diff x y).2.length ≤ max x.length y.length+1 :=
    (PEJ3SignedSubtract.sub_spec false x false y).2.1
  simp only [pos_len,signed,field,List.length_append,List.length_map,List.length_cons,List.length_nil]
  omega

theorem lt_run (a b : R) (x y : Word) (m n : Mem R) (ha : m a = pos x) (hb : m b = pos y)
    (yes no : Code R) (budget : ℕ)
    (h : Run (if value x < value y then yes else no) m n budget) :
    Run (lt a b yes no) m n (64*(x.length+y.length)+90+budget) := by
  obtain ⟨i,hi,u⟩ := probe_run x y
  obtain ⟨j,hj,v⟩ := wipe_run x y
  obtain ⟨k,hk,w⟩ := h
  have f := feed_run a b (false,x) (false,y) m ha hb
  have endp := Exec.seq (embedded v m) w
  refine ⟨_,?_,.seq f (.seq (embedded u m) (s := i) (t := 1+(j+k)) ?_)⟩
  · dsimp only; omega
  by_cases hxy : value x < value y
  · rw [if_pos hxy] at endp
    refine .yes ?_ endp
    exact (show high (some (some (diff x y).1)) = true by rw [(sign _ _).2 hxy]; rfl)
  · rw [if_neg hxy] at endp
    refine .no ?_ endp
    have he : (diff x y).1 = false := Bool.eq_false_iff.mpr (mt (sign _ _).1 hxy)
    exact (show high (some (some (diff x y).1)) = false by rw [he]; rfl)

def twiceAt (a : R) : Code R :=
  .seq (.pop (arg a)) (.seq (.push (arg a) (some false)) (.push (arg a) (some false)))

theorem twice_run (a : R) (x : Word) (m : Mem R) (h : m a = pos x) :
    Run (twiceAt a) m (update m a (pos (twice x))) 3 := by
  refine ((pop a m).seq ((push a (some false) _).seq (push a (some false) _))).bound ?_ le_rfl
  simp [h,pos,signed,field,twice]


def replaceAt (a b : R) : Code R := .seq (clear b) (copy a b)

theorem replace_run (a b : R) (ab : a ≠ b) (x : Word) (m : Mem R) (ha : m a = pos x) :
    Run (replaceAt a b) m (update m b (pos x)) (2*(m b).length+1+(9*x.length+12)) := by
  have c := copy_run a b ab (false,x) (update m b []) (by rw [Function.update_of_ne ab]; exact ha)
    (Function.update_self ..)
  rw [Function.update_idem] at c
  exact (clear_run _ _).seq c

end Work

namespace Bisection

open Work
open RationalRoot (Seed)

inductive Reg
  | lo | hi | grid | target | fuel
  | low | den | num | rad | left | mid | square
  deriving DecidableEq

instance : Fintype Reg :=
  ⟨{.lo,.hi,.grid,.target,.fuel,.low,.den,.num,.rad,.left,.mid,.square},by
    intro k; cases k <;> simp⟩

abbrev Key := Work.Key Reg
open Reg

def initial (s : Seed) : Mem Reg
  | lo => pos s.lo
  | hi => pos s.hi
  | grid => pos s.grid
  | target => pos s.target
  | fuel => marks s.fuel.length
  | _ => []

def atStep (s : Seed) (n : ℕ) (l u g r : Word) : Mem Reg
  | low => pos l
  | den => pos u
  | num => pos g
  | rad => pos r
  | left => marks n
  | k => initial s k

def final (s : Seed) (a : Endpoint) : Mem Reg
  | num => pos a.grid
  | den => pos a.top
  | k => initial s k

def start (s : Seed) : Mem Key := ready (initial s)
def finish (s : Seed) : Mem Key := ready (final s s.answer)

infixr:55 " ;;ᵣ " => Cmd.seq

def beginCode : Code Reg :=
  copy lo low ;;ᵣ copy hi den ;;ᵣ copy grid num ;;ᵣ copy target rad ;;ᵣ unaryCopy fuel left

theorem begin_run (s : Seed) :
    Run beginCode (initial s) (atStep s s.fuel.length s.lo s.hi s.grid s.target)
      (50*(s.width+s.fuel.length+1)) := by
  have z : s.lo.length ≤ s.width ∧ s.hi.length ≤ s.width ∧ s.grid.length ≤ s.width ∧
      s.target.length ≤ s.width := by unfold Seed.width; omega
  refine ((copy_run lo low (by decide) (false,s.lo) (initial s) rfl rfl).seq
    ((copy_run hi den (by decide) (false,s.hi) _ rfl rfl).seq
    ((copy_run grid num (by decide) (false,s.grid) _ rfl rfl).seq
    ((copy_run target rad (by decide) (false,s.target) _ rfl rfl).seq
    (unaryCopy_run fuel left (by decide) s.fuel.length _ rfl rfl))))).bound ?_ ?_
  · funext k; cases k <;> rfl
  · dsimp only; omega

def endCode : Code Reg := clear low ;;ᵣ clear rad

theorem end_run (s : Seed) (l u g r : Word) :
    Run endCode (atStep s 0 l u g r) (final s ⟨u,g⟩) (2*(l.length+r.length)+10) := by
  refine ((clear_run low _).seq (clear_run rad _)).bound ?_ ?_
  · funext k; cases k <;> rfl
  · change 2*(pos l).length+1+(2*(pos r).length+1) ≤ _
    rw [pos_len,pos_len]; omega

def testState (s : Seed) (n : ℕ) (l u g r z w : Word) : Mem Reg
  | mid => pos z
  | square => pos w
  | k => atStep s n l u g r k

def prepare : Code Reg :=
  .pop (arg left) ;;ᵣ twiceAt num ;;ᵣ twiceAt rad ;;ᵣ twiceAt rad ;;ᵣ
  sum low den mid ;;ᵣ product mid mid square

theorem prepare_run (s : Seed) (n : ℕ) (l u g r : Word) (B : ℕ)
    (hl : l.length ≤ B) (hu : u.length ≤ B) :
    Run prepare (atStep s (n+1) l u g r)
      (testState s n l u (twice g) (twice (twice r)) (add l u) (mul (add l u) (add l u)))
      (1500*(B+1)^2) := by
  refine ((pop left (atStep s (n+1) l u g r)).seq
    ((twice_run num g _ rfl).seq ((twice_run rad r _ rfl).seq
      ((twice_run rad (twice r) _ rfl).seq ((sum_run low den mid l u _ rfl rfl).seq
        (product_run mid mid square (add l u) (add l u) _ rfl rfl)))))).bound ?_ ?_
  · funext k; cases k <;> rfl
  · simp only [Function.update_apply, reduceCtorEq, if_false, atStep, initial,List.length_nil]
    have h := add_length_le l u
    have b := Nat.pow_le_pow_left (by omega :
      (add l u).length+(add l u).length+1 ≤ 3*(B+1)) 2
    ring_nf at b ⊢
    omega

def discard : Code Reg := clear mid ;;ᵣ clear square
def below : Code Reg := replaceAt mid low ;;ᵣ twiceAt den ;;ᵣ discard
def above : Code Reg := replaceAt mid den ;;ᵣ twiceAt low ;;ᵣ discard
def equal : Code Reg := replaceAt mid den ;;ᵣ clear left ;;ᵣ discard

def select : Code Reg := lt square rad below (lt rad square above equal)

def successor (s : Seed) (n : ℕ) (l u g r z : Word) : Ordering → Mem Reg
  | .lt => atStep s n z (twice u) g r
  | .gt => atStep s n (twice l) z g r
  | .eq => atStep s 0 l z g r

theorem select_run (s : Seed) (n : ℕ) (l u g r z w : Word) :
    Run select (testState s n l u g r z w)
      (successor s n l u g r z (order w r))
      (64*(w.length+r.length)+90+(64*(r.length+w.length)+90+
        (20*(l.length+u.length+z.length+w.length+n)+40))) := by
  let m := testState s n l u g r z w
  refine lt_run square rad w r m _ rfl rfl _ _ _ ?_
  split
  next h =>
    rw [order_lt w r h]
    refine ((replace_run mid low (by decide) z m rfl).seq
      ((twice_run den u _ rfl).seq ((clear_run mid _).seq (clear_run square _)))).bound ?_ ?_
    · funext k; cases k <;> rfl
    · change 2*(pos l).length+1+(9*z.length+12)+(3+(2*(pos z).length+1+
          (2*(pos w).length+1))) ≤ _
      simp only [pos_len]; omega
  next h =>
    refine lt_run rad square r w m _ rfl rfl _ _ _ ?_
    split
    next h' =>
      rw [order_gt w r h']
      refine ((replace_run mid den (by decide) z m rfl).seq
        ((twice_run low l _ rfl).seq ((clear_run mid _).seq (clear_run square _)))).bound ?_ ?_
      · funext k; cases k <;> rfl
      · change 2*(pos u).length+1+(9*z.length+12)+(3+(2*(pos z).length+1+
            (2*(pos w).length+1))) ≤ _
        simp only [pos_len]; omega
    next h' =>
      rw [order_eq w r (by omega)]
      refine ((replace_run mid den (by decide) z m rfl).seq
        ((clear_run left _).seq ((clear_run mid _).seq (clear_run square _)))).bound ?_ ?_
      · funext k; cases k <;> rfl
      · change 2*(pos u).length+1+(9*z.length+12)+(2*(marks n).length+1+
          (2*(pos z).length+1+(2*(pos w).length+1))) ≤ _
        simp only [pos_len,marks_len]; omega

def body : Code Reg := prepare ;;ᵣ select
def loopCode : Code Reg := .loop (arg left) Option.isSome body
def code : Cmd Key := beginCode ;;ᵣ loopCode ;;ᵣ endCode

def stepCost (B : ℕ) := 3000*(B+1)^2

theorem body_run (s : Seed) (n : ℕ) (l u g r : Word) (B : ℕ)
    (hl : l.length ≤ B) (hu : u.length ≤ B) (hr : r.length+2 ≤ B) (hn : n ≤ B) :
    let z := add l u
    let t := twice (twice r)
    Run body (atStep s (n+1) l u g r)
      (successor s n l u (twice g) t z (order (mul z z) t)) (stepCost B) := by
  dsimp only
  refine ((prepare_run s n l u g r B hl hu).seq
    (select_run s n l u (twice g) (twice (twice r)) (add l u) (mul (add l u) (add l u)))).bound rfl ?_
  have h := add_length_le l u
  have w := mul_length_le (add l u) (add l u)
  simp only [twice,List.length_cons,stepCost]
  ring_nf
  omega

def budget (n B : ℕ) := n*(1+stepCost B)+1+(4*B+10)

theorem stop_run (s : Seed) (l u g r : Word) (B : ℕ)
    (hl : l.length ≤ B) (hr : r.length ≤ B) :
    Run (loopCode ;;ᵣ endCode) (atStep s 0 l u g r) (final s ⟨u,g⟩) (budget 0 B) := by
  have h : Run loopCode (atStep s 0 l u g r) (atStep s 0 l u g r) 1 := .stop rfl
  exact (h.seq (end_run s l u g r)).bound rfl (by unfold budget; omega)

theorem proceed {m n v : Mem Reg} {B f : ℕ} (ht : (m left).head?.isSome = true)
    (h : Run body m n (stepCost B)) (q : Run (loopCode ;;ᵣ endCode) n v (budget f B)) :
    Run (loopCode ;;ᵣ endCode) m v (budget (f+1) B) := by
  obtain ⟨i,hi,u⟩ := h
  obtain ⟨j,hj,w⟩ := q
  cases w with
  | seq first last =>
    refine ⟨_,?_,.seq (.more ht u first) last⟩
    simp only [budget,add_mul,one_mul] at hj ⊢
    omega

theorem walk_run (s : Seed) (f : List Unit) (l u g r : Word) (B : ℕ)
    (hl : l.length+2*f.length ≤ B) (hu : u.length+2*f.length ≤ B)
    (hr : r.length+2*f.length ≤ B) :
    Run (loopCode ;;ᵣ endCode) (atStep s f.length l u g r)
      (final s (bisect f l u g r)) (budget f.length B) := by
  induction f generalizing l u g r with
  | nil => exact stop_run s l u g r B (by simpa using hl) (by simpa using hr)
  | cons a f ih =>
    simp only [List.length_cons] at hl hu hr ⊢
    have h := body_run s f.length l u g r B (by omega) (by omega) (by omega) (by omega)
    have hm := add_length_le l u
    refine proceed rfl h ?_
    simp only [bisect]
    cases e : order (mul (add l u) (add l u)) (twice (twice r)) with
    | lt =>
      exact ih _ _ _ _ (by omega) (by simp only [twice,List.length_cons]; omega)
        (by simp only [twice,List.length_cons]; omega)
    | gt =>
      exact ih _ _ _ _ (by simp only [twice,List.length_cons]; omega) (by omega)
        (by simp only [twice,List.length_cons]; omega)
    | eq =>
      refine (stop_run s l (add l u) (twice g) (twice (twice r)) B
        (by omega) (by simp only [twice,List.length_cons]; omega)).bound rfl ?_
      unfold budget
      omega

def C := 13000

/-- The two answer fields are produced together. A successful comparison
annuls all remaining markers before another midpoint can be formed. -/
theorem bisect_exec (s : Seed) :
    ∃ t ≤ C * (s.width+s.fuel.length+1)^3, Exec code (start s) (finish s) t := by
  let B := s.width+2*s.fuel.length
  have w : max (max s.lo.length s.hi.length) (max s.grid.length s.target.length) ≤ s.width :=
    le_refl _
  have h := walk_run s s.fuel s.lo s.hi s.grid s.target B
    (by unfold B; omega) (by unfold B; omega) (by unfold B; omega)
  refine ((begin_run s).seq h).bound rfl ?_
  unfold C budget stepCost B
  ring_nf
  omega

end Bisection

namespace Work

open PEJ5WindowMachineTime.RationalRoot (count count_spec)
variable {R : Type} [DecidableEq R]

def countBody (a b o go : R) : Code R :=
  lt b a (.seq (twiceAt b) (.push (arg o) (some true))) (.pop (arg go))

def searchCode (a b o go : R) : Code R :=
  .loop (arg go) Option.isSome (countBody a b o go)

def counting (m : Mem R) (b o go : R) (y : Word) (n : ℕ) : Mem R :=
  update (update (update m b (pos y)) o (marks n)) go [some true]

def searchCost (x y k : ℕ) := (k+1)*(64*(x+y+k)+96)+1

theorem search_run (a b o go : R) (ab : a ≠ b) (ao : a ≠ o) (ag : a ≠ go)
    (bo : b ≠ o) (bg : b ≠ go) (og : o ≠ go)
    (m : Mem R) (x : Word) (hx : m a = pos x) (hg : m go = [])
    (k : ℕ) (y : Word) (n : ℕ) (out : SearchResult) (h : search x 1 k y = some out) :
    Run (searchCode a b o go) (counting m b o go y n)
      (update (update m b (pos (shift out.markers.length y))) o (marks (n+out.markers.length)))
      (searchCost x.length y.length k) := by
  induction k generalizing y n out
  all_goals
    let v := counting m b o go y n
    have readA : v a = pos x := by simp [v,counting,ab,ao,ag,hx]
    have readB : v b = pos y := by simp [v,counting,bo,bg]
    have test : (v go).head?.isSome = true := by simp [v,counting]
    by_cases fit : fits x y = true
    · rw [search,if_pos fit] at h
      cases h
      have hit : Run (countBody a b o go) v (update (update m b (pos y)) o (marks n))
          (64*(y.length+x.length)+90+1) := by
        refine lt_run b a y x v _ readB readA _ _ _ ?_
        rw [if_neg (not_lt_of_ge ((fits_iff _ _).mp fit))]
        refine (pop go v).bound ?_ le_rfl
        simp only [v,counting,Function.update_self,List.tail_cons,Function.update_idem]
        rw [← show update (update m b (pos y)) o (marks n) go = [] by simp [og.symm,bg.symm,hg],
          Function.update_eq_self]
      have stop : Run (searchCode a b o go) (update (update m b (pos y)) o (marks n))
          (update (update m b (pos y)) o (marks n)) 1 :=
        .stop (by simp [og.symm,bg.symm,hg])
      exact (Run.more test hit stop).bound rfl (by unfold searchCost; ring_nf; omega)
    try simp [search,fit] at h; done
  · rename_i k ih
    rw [search,if_neg fit] at h
    cases e : search x 1 k (shift 1 y) with
    | none => simp [e] at h
    | some r =>
      rw [e] at h
      cases h
      have step : Run (countBody a b o go) v (counting m b o go (shift 1 y) (n+1))
          (64*(y.length+x.length)+90+(3+1)) := by
        refine lt_run b a y x v _ readB readA _ _ _ ?_
        rw [if_pos (lt_of_not_ge (mt (fits_iff _ _).mpr fit))]
        refine ((twice_run b y v readB).seq (push o (some true) _)).bound ?_ le_rfl
        funext j
        by_cases jb : j = b
        · subst j; simp [counting,bo,bg]; rfl
        by_cases jo : j = o
        · subst j; simp [v,counting,bo.symm,og]; rfl
        by_cases jg : j = go
        · subst j; simp [v,counting,og.symm,bg.symm]
        simp [v,counting,jb,jo,jg]
      refine (Run.more test step (ih _ (n+1) r e)).bound ?_ ?_
      · dsimp only [List.length_cons]
        rw [show n+1+r.markers.length = n+(r.markers.length+1) by omega]
        have hs : shift r.markers.length (shift 1 y) = shift (r.markers.length+1) y := by
          simp only [shift,List.replicate_add,List.append_assoc]
        rw [hs]
      · rw [shift_length]
        unfold searchCost
        ring_nf
        omega

/-- The work copy of the denominator is consumed. The source numerator
is unchanged. Only a first successful inclusive comparison exits. -/
def countCode (a b o go : R) : Code R :=
  .seq (.push (arg go) (some true)) (.seq (searchCode a b o go) (clear b))

theorem count_run (a b o go : R) (ab : a ≠ b) (ao : a ≠ o) (ag : a ≠ go)
    (bo : b ≠ o) (bg : b ≠ go) (og : o ≠ go) (m : Mem R) (x y : Word)
    (hx : m a = pos x) (hy : m b = pos y) (ho : m o = []) (hg : m go = [])
    (py : 0 < value y) :
    Run (countCode a b o go) m (update (update m b []) o (marks (count x y).markers.length))
      (200*(x.length+y.length+1)^2) := by
  have hp : 0 < number y := by unfold number; exact_mod_cast py
  have h := search_run a b o go ab ao ag bo bg og m x hx hg x.length y 0 (count x y)
    (count_spec _ _ hp).1
  have e : counting m b o go y 0 = update m go (some true :: m go) := by
    unfold counting
    rw [← hy,Function.update_eq_self,show marks 0 = m o by rw [ho]; rfl,Function.update_eq_self,hg]
  rw [e,zero_add] at h
  refine ((push go (some true) m).seq (h.seq (clear_run b _))).bound ?_ ?_
  · rw [Function.update_comm bo.symm,Function.update_idem]
  · rw [Function.update_of_ne bo,Function.update_self,pos_len,shift_length]
    have := Width.count_length x y
    unfold searchCost
    ring_nf
    omega

end Work

namespace Work
variable {R : Type} [DecidableEq R]

def fill (a b : R) (v : Cell) : Code R :=
  .loop (arg a) Option.isSome (.seq (.pop (arg a)) (.push (arg b) v))

theorem fill_run (a b : R) (ab : a ≠ b) (v : Cell) (m : Mem R) (n : ℕ)
    (ha : m a = marks n) :
    Run (fill a b v) m (update (update m a []) b (List.replicate n v ++ m b)) (3*n+1) := by
  induction n generalizing m with
  | zero =>
    have e : update (update m a []) b (List.replicate 0 v ++ m b) = m := by
      rw [show ([] : Tape) = m a from ha.symm,Function.update_eq_self]
      exact Function.update_eq_self b m
    rw [e]
    exact .stop (by rw [ha]; rfl)
  | succ n ih =>
    let u := update m a (m a).tail
    let w := update u b (v :: u b)
    have step : Run (.seq (.pop (arg a)) (.push (arg b) v)) m w (1+1) :=
      (pop a m).seq (push b v _)
    have q := ih w (by simp [w,u,ab,ha,marks,List.replicate_succ])
    refine (Run.more (p := Option.isSome) (k := a) (by rw [ha]; rfl) step q).bound ?_ (by omega)
    have h : w b = v :: m b := by simp [w,u,ab.symm]
    rw [h,show List.replicate (n+1) v = List.replicate n v ++ [v] from List.replicate_add ..,
      List.append_assoc,List.singleton_append]
    funext k
    by_cases e : k = b
    · subst k; simp
    by_cases e' : k = a
    · subst k; simp [ab]
    simp [w,u,e,e']

def extend (a b : R) (v : Bool) : Code R :=
  .seq (.pop (arg b)) (.seq (fill a b (some v)) (.push (arg b) (some false)))

theorem extend_run (a b : R) (ab : a ≠ b) (v : Bool) (m : Mem R) (n : ℕ) (x : Word)
    (ha : m a = marks n) (hb : m b = pos x) :
    Run (extend a b v) m (update (update m a []) b (pos (List.replicate n v ++ x))) (3*n+3) := by
  have h := fill_run a b ab (some v) (update m b (m b).tail) n
    ((Function.update_of_ne ab _ _).trans ha)
  refine ((pop b m).seq (h.seq (push b (some false) _))).bound ?_ (by omega)
  funext k
  by_cases e : k = b
  · subst k; simp [hb,pos,signed,field]
  by_cases e' : k = a
  · subst k; simp [ab]
  simp [e,e']

def half (a b : R) : Code R :=
  .loop (arg a) Option.isSome (.seq (.pop (arg a))
    (.seq (.pop (arg a)) (.push (arg b) (some true))))

theorem half_run (a b : R) (ab : a ≠ b) (m : Mem R) (n k : ℕ)
    (ha : m a = marks n) (hb : m b = marks k) :
    Run (half a b) m (update (update m a []) b (marks (k+(n+1)/2))) (4*n+1) := by
  induction n using Nat.strong_induction_on generalizing k m with
  | h n ih =>
    cases n with
    | zero =>
      rw [show k+(0+1)/2 = k by omega,← hb,show ([] : Tape) = m a from ha.symm,
        Function.update_eq_self, Function.update_eq_self]
      exact .stop (by rw [ha]; rfl)
    | succ n =>
      let u := update m a (m a).tail
      let v := update u a (u a).tail
      let w := update v b (some true :: v b)
      have step : Run (.seq (.pop (arg a)) (.seq (.pop (arg a)) (.push (arg b) (some true))))
          m w (1+(1+1)) :=
        (pop a m).seq ((pop a _).seq (push b (some true) _))
      have q := ih (n-1) (by omega) w (k+1)
        (by simp [w,v,u,ab,ha,marks,List.tail_replicate])
        (by simp [w,v,u,ab.symm,hb,marks,List.replicate_succ])
      refine (Run.more (p := Option.isSome) (k := a) (by rw [ha]; rfl) step q).bound ?_ (by omega)
      rw [show k+1+(n-1+1)/2 = k+(n+1+1)/2 by omega]
      funext i
      by_cases e : i = b
      · subst i; simp
      by_cases e' : i = a
      · subst i; simp [ab]
      simp [w,v,u,e,e']

end Work
namespace Work

variable {R : Type} [DecidableEq R]

def magnitude (a b : R) : Code R :=
  .seq (copy a b) (.seq (.pop (arg b)) (.push (arg b) (some false)))

theorem mag_run (a b : R) (ab : a ≠ b) (x : SignedWord) (m : Mem R)
    (ha : m a = signed x) (hb : m b = []) :
    Run (magnitude a b) m (update m b (pos x.2)) (9*x.2.length+14) := by
  refine ((copy_run a b ab x m ha hb).seq ((pop b _).seq (push b (some false) _))).bound ?_ le_rfl
  simp [pos,signed,field]

theorem prod (a b c : R) (x y : Word) (m : Mem R)
    (ha : m a = pos x) (hb : m b = pos y) (hc : m c = []) :
    Run (product a b c) m (update m c (pos (mul x y))) (100*(x.length+y.length+1)^2+20) := by
  exact (product_run a b c x y m ha hb).bound rfl (by rw [hc]; simp)

theorem plus (a b c : R) (x y : Word) (m : Mem R)
    (ha : m a = pos x) (hb : m b = pos y) (hc : m c = []) :
    Run (sum a b c) m (update m c (pos (add x y))) (100*(x.length+y.length+1)+20) := by
  exact (sum_run a b c x y m ha hb).bound rfl (by rw [hc]; simp)

theorem dropWord (a : R) (x : Word) (m : Mem R) (ha : m a = pos x) :
    Run (clear a) m (update m a []) (2*x.length+5) :=
  (clear_run a m).bound rfl (by rw [ha,pos_len]; omega)

theorem dropMarks (a : R) (n : ℕ) (m : Mem R) (ha : m a = marks n) :
    Run (clear a) m (update m a []) (2*n+1) :=
  (clear_run a m).bound rfl (by rw [ha,marks_len])

def put (a : R) (x : Word) : Code R := Active.literal (arg a) (pos x)

theorem put_run (a : R) (x : Word) (m : Mem R) (ha : m a = []) :
    Run (put a x) m (update m a (pos x)) (x.length+3) := by
  have e := Active.literal_exec (arg a) (pos x) (ready m)
  rw [show ready m (arg a) = [] from ha,List.append_nil,pos_len] at e
  refine ⟨_,le_rfl,?_⟩
  rw [ready,ready,← bank_write]
  exact e

theorem append_run (a b : R) (ab : a ≠ b) (m : Mem R) (n k : ℕ)
    (ha : m a = marks n) (hb : m b = marks k) :
    Run (fill a b (some true)) m (update (update m a []) b (marks (n+k))) (3*n+1) := by
  have e := fill_run a b ab (some true) m n ha
  rw [hb,marks,← List.replicate_add] at e
  exact e

def setMax (a b c : R) : Code R := lt b a (copy a c) (copy b c)

theorem max_run (a b c : R) (ac : a ≠ c) (bc : b ≠ c) (x y : Word)
    (m : Mem R) (ha : m a = pos x) (hb : m b = pos y) (hc : m c = []) :
    Run (setMax a b c) m (update m c (pos (if fits x y then y else x)))
       (64*(y.length+x.length)+90+(9*(x.length+y.length)+12)) := by
  refine lt_run b a y x m _ hb ha _ _ _ ?_
  split
  next h =>
    rw [if_neg (mt (fits_iff _ _).mp (not_le_of_gt h))]
    exact (copy_run _ _ ac (false,x) _ ha hc).bound rfl (by dsimp only; omega)
  next h =>
    rw [if_pos ((fits_iff _ _).mpr (le_of_not_gt h))]
    exact (copy_run _ _ bc (false,y) _ hb hc).bound rfl (by dsimp only; omega)

def range (a b src dst : R) : Code R :=
  .test (arg src) high (copy a dst) (setMax a b dst)

theorem range_run (a b src dst : R) (ad : a ≠ dst) (bd : b ≠ dst) (w : RationalWord)
    (m : Mem R) (ha : m a = pos w.denominator) (hb : m b = pos w.numerator.2)
    (hs : m src = signed w.numerator) (hd : m dst = []) (hp : 0 < value w.denominator) :
    Run (range a b src dst) m (update m dst (pos (rangeTop w)))
      (1+(64*(w.numerator.2.length+w.denominator.length)+90+
        (9*(w.denominator.length+w.numerator.2.length)+12))) := by
  have h : rangeSelect w = true ↔
      PEJ3SignedSubtract.decode false w.denominator ≤
        PEJ3SignedSubtract.decode w.numerator.1 w.numerator.2 :=
    PEJ3SignedCompare.le_iff _ _
  unfold rangeTop
  cases e : w.numerator.1 with
  | true =>
    rw [e] at h
    simp only [PEJ3SignedSubtract.decode,if_true,Bool.false_eq_true,if_false] at h
    rw [if_neg (show ¬rangeSelect w = true by rw [h]; omega)]
    refine Run.yes (by rw [hs]; change high (some (some w.numerator.1)) = true; rw [e]; rfl) ?_
    exact (copy_run _ _ ad (false,w.denominator) _ ha hd).bound rfl (by dsimp only; omega)
  | false =>
    have eq : rangeSelect w = fits w.denominator w.numerator.2 := by
      apply Bool.eq_iff_iff.mpr
      rw [h,e,fits_iff]
      simp [PEJ3SignedSubtract.decode]
    rw [eq]
    refine Run.no (by rw [hs]; change high (some (some w.numerator.1)) = false; rw [e]; rfl) ?_
    exact max_run a b dst ad bd _ _ m ha hb hd

end Work

open Work
open RationalRoot (Seed setup level upperCount toleranceCount stops seed laneBits raised)
open PEJ3WeightEncode (encode)

structure Input where
  e : RationalWord
  b : RationalWord
  t : RationalWord
  a : RationalWord
  storage : ℕ

structure Valid (p : Input) : Prop where
  de : 0 < value p.e.denominator
  db : 0 < value p.b.denominator
  dt : 0 < value p.t.denominator
  da : 0 < value p.a.denominator
  eps : 0 < p.e.getValue
  tol : 0 < p.t.getValue
  rad : 0 ≤ p.a.getValue

structure Size (p : Input) (d B : ℕ) : Prop where
  ne : p.e.numerator.2.length ≤ B
  de : p.e.denominator.length ≤ B
  nb : p.b.numerator.2.length ≤ B
  db : p.b.denominator.length ≤ B
  nt : p.t.numerator.2.length ≤ B
  dt : p.t.denominator.length ≤ B
  na : p.a.numerator.2.length ≤ B
  da : p.a.denominator.length ≤ B
  dim : (encode d).length ≤ B
  storage : p.storage ≤ B

def Input.level (p : Input) := (RationalRoot.level p.e).markers.length
def Input.upper (p : Input) := (upperCount p.e p.b).markers.length
def Input.delta (p : Input) := (toleranceCount p.level p.b p.t).markers.length
def Input.seed (p : Input) := setup p.e p.b p.t p.a
def Input.grid (p : Input) (d : ℕ) (last : Bool) := RationalRoot.grid last d p.storage p.t

theorem num_pos (w : RationalWord) (hd : 0 < value w.denominator) (hp : 0 < w.getValue) :
    0 < value w.numerator.2 := by
  have h : 0 < number w.numerator.2 / number w.denominator := by
    rw [RationalRoot.magnitude,abs_of_pos hp]; exact hp
  have q : 0 < number w.denominator := by unfold number; exact_mod_cast hd
  have hn := (div_pos_iff_of_pos_right q).mp h
  unfold number at hn
  exact_mod_cast hn

theorem Size.level {p : Input} {d B : ℕ} (h : Size p d B) : p.level ≤ B :=
  (Width.count_length _ _).trans h.de

theorem Size.upper {p : Input} {d B : ℕ} (h : Size p d B) : p.upper ≤ 7*B+1 :=
  (Width.count_length _ _).trans (Width.raised_length ⟨h.ne,h.de⟩ ⟨h.nb,h.db⟩).1

theorem Size.delta {p : Input} {d B : ℕ} (h : Size p d B) : p.delta ≤ 5*B+1 :=
  Width.tolerance_length ⟨h.nb,h.db⟩ ⟨h.nt,h.dt⟩ h.level

theorem Size.seed {p : Input} {d B : ℕ} (h : Size p d B) :
    p.seed.width ≤ 9*B+1 ∧ p.seed.fuel.length ≤ 13*B+2 :=
  Width.setup_length ⟨h.ne,h.de⟩ ⟨h.nb,h.db⟩ ⟨h.nt,h.dt⟩ ⟨h.na,h.da⟩

inductive Slot
  | en | ed | bn | bd | tn | td | an | ad | storage
  | epsMag | bm | tm | am | l | u | z | out
  | v0 | v1 | v2 | v3 | v4 | v5 | v6 | v7 | v8 | go
  | root (i : Bisection.Reg)
  deriving DecidableEq

open Slot
abbrev Key := Work.Key Slot

def slots : List Slot :=
  [en,ed,bn,bd,tn,td,an,ad,storage,epsMag,bm,tm,am,l,u,z,out,v0,v1,v2,v3,v4,v5,v6,v7,v8,go] ++
    ([.lo,.hi,.grid,.target,.fuel,.low,.den,.num,.rad,.left,.mid,.square] : List Bisection.Reg).map root

instance : Fintype Slot := Fintype.ofList slots (by
  intro i
  cases i <;> simp [slots]
  rename_i r; cases r <;> simp)

def source (p : Input) : Mem Slot
  | en => signed p.e.numerator
  | ed => pos p.e.denominator
  | bn => signed p.b.numerator
  | bd => pos p.b.denominator
  | tn => signed p.t.numerator
  | td => pos p.t.denominator
  | an => signed p.a.numerator
  | ad => pos p.a.denominator
  | storage => marks p.storage
  | _ => []

def magnitudes (p : Input) : Mem Slot
  | epsMag => pos p.e.numerator.2
  | bm => pos p.b.numerator.2
  | tm => pos p.t.numerator.2
  | am => pos p.a.numerator.2
  | k => source p k

def withL (p : Input) : Mem Slot := update (magnitudes p) l (marks p.level)
def withU (p : Input) : Mem Slot := update (withL p) u (marks p.upper)
def withZ (p : Input) : Mem Slot := update (withU p) z (marks p.delta)
def withFuel (p : Input) : Mem Slot :=
  update (withU p) (root .fuel) (marks p.seed.fuel.length)

def withSeed (p : Input) : Mem Slot
  | root k => Bisection.initial p.seed k
  | k => magnitudes p k

def prepared (p : Input) (d : ℕ) (last : Bool) : Mem Slot
  | root k => Bisection.initial p.seed k
  | out => marks (p.grid d last)
  | k => source p k

def beginPrep : Code Slot :=
  magnitude en epsMag ;;ᵣ magnitude bn bm ;;ᵣ magnitude tn tm ;;ᵣ magnitude an am

theorem beginPrep_run (p : Input) {d B : ℕ} (h : Size p d B) :
    Run beginPrep (source p) (magnitudes p) (60*(B+1)) := by
  refine ((mag_run en epsMag (by decide) p.e.numerator (source p) rfl rfl).seq
    ((mag_run bn bm (by decide) p.b.numerator _ rfl rfl).seq
    ((mag_run tn tm (by decide) p.t.numerator _ rfl rfl).seq
      (mag_run an am (by decide) p.a.numerator _ rfl rfl)))).bound ?_ ?_
  · funext k; cases k <;> rfl
  · obtain ⟨_,_,_,_,_,_,_,_,_,_⟩ := h; omega

def levelCode : Code Slot := copy epsMag v0 ;;ᵣ countCode ed v0 l go

theorem level_run (p : Input) {d B : ℕ} (h : Size p d B) (v : Valid p) :
    Run levelCode (magnitudes p) (withL p) (1000*(B+1)^2) := by
  refine ((copy_run epsMag v0 (by decide) (false,p.e.numerator.2) (magnitudes p) rfl rfl).seq
    (count_run ed v0 l go (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      _ p.e.denominator p.e.numerator.2 rfl rfl rfl rfl (num_pos _ v.de v.eps))).bound ?_ ?_
  · funext k; cases k <;> rfl
  · have := h.ne
    have := h.de
    have cmp := Nat.pow_le_pow_left (by omega :
      p.e.denominator.length + p.e.numerator.2.length + 1 ≤ 2*(B+1)) 2
    dsimp only
    ring_nf at cmp ⊢
    omega

def upperCode : Code Slot :=
  product bd bd v0 ;;ᵣ
  product bm bm v1 ;;ᵣ
  product ed v0 v2 ;;ᵣ
  product epsMag v0 v3 ;;ᵣ
  product v1 ed v4 ;;ᵣ
  sum v3 v4 v5 ;;ᵣ
  copy v2 v6 ;;ᵣ
  twiceAt v6 ;;ᵣ
  setMax v6 v5 v7 ;;ᵣ
  countCode v7 v2 u go ;;ᵣ
  clear v0 ;;ᵣ
  clear v1 ;;ᵣ
  clear v3 ;;ᵣ
  clear v4 ;;ᵣ
  clear v5 ;;ᵣ
  clear v6 ;;ᵣ
  clear v7

theorem upper_run (p : Input) {d B : ℕ} (h : Size p d B) (v : Valid p) :
    Run upperCode (withL p) (withU p) (100000*(B+1)^2) := by
  let sqD := mul p.b.denominator p.b.denominator
  let sqN := mul p.b.numerator.2 p.b.numerator.2
  let bot := mul p.e.denominator sqD
  let x := mul p.e.numerator.2 sqD
  let y := mul sqN p.e.denominator
  let top := add x y
  let big := if fits (twice bot) top then top else twice bot
  have hp : 0 < value bot := by
    have := v.de
    have := v.db
    simp only [bot,sqD,PEJ3BitMultiply.mul_value]
    positivity
  refine ((prod bd bd v0 p.b.denominator p.b.denominator (withL p) rfl rfl rfl).seq
    ((prod bm bm v1 p.b.numerator.2 p.b.numerator.2 _ rfl rfl rfl).seq
    ((prod ed v0 v2 p.e.denominator sqD _ rfl rfl rfl).seq
    ((prod epsMag v0 v3 p.e.numerator.2 sqD _ rfl rfl rfl).seq
    ((prod v1 ed v4 sqN p.e.denominator _ rfl rfl rfl).seq
    ((plus v3 v4 v5 x y _ rfl rfl rfl).seq
    ((copy_run v2 v6 (by decide) (false,bot) _ rfl rfl).seq
    ((twice_run v6 bot _ rfl).seq
    ((max_run v6 v5 v7 (by decide) (by decide) (twice bot) top _ rfl rfl rfl).seq
    ((count_run v7 v2 u go
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      _ big bot rfl rfl rfl rfl hp).seq
    ((dropWord v0 sqD _ rfl).seq
    ((dropWord v1 sqN _ rfl).seq
    ((dropWord v3 x _ rfl).seq
    ((dropWord v4 y _ rfl).seq
    ((dropWord v5 top _ rfl).seq
    ((dropWord v6 (twice bot) _ rfl).seq
    ((dropWord v7 big _ rfl)))))))))))))))))).bound ?_ ?_
  · funext k; cases k <;> rfl
  · have wd : sqD.length ≤ 3*B := (mul_length_le _ _).trans (by have := h.db; omega)
    have wn : sqN.length ≤ 3*B := (mul_length_le _ _).trans (by have := h.nb; omega)
    have wb : bot.length ≤ 7*B := (mul_length_le _ _).trans (by have := h.de; omega)
    have wx : x.length ≤ 7*B := (mul_length_le _ _).trans (by have := h.ne; omega)
    have wy : y.length ≤ 7*B := (mul_length_le _ _).trans (by have := h.de; omega)
    have wt : top.length ≤ 7*B+1 := (add_length_le _ _).trans (by omega)
    have wm : big.length ≤ 7*B+1 :=
      (Width.raised_length ⟨h.ne,h.de⟩ ⟨h.nb,h.db⟩).1
    have hd := h.db
    have hn := h.nb
    have he := h.de
    have ha := h.ne
    have b₁ := Nat.pow_le_pow_left (by omega : p.b.denominator.length+p.b.denominator.length+1 ≤ 2*(B+1)) 2
    have b₂ := Nat.pow_le_pow_left (by omega : p.b.numerator.2.length+p.b.numerator.2.length+1 ≤ 2*(B+1)) 2
    have b₃ := Nat.pow_le_pow_left (by omega : p.e.denominator.length+sqD.length+1 ≤ 4*(B+1)) 2
    have b₄ := Nat.pow_le_pow_left (by omega : p.e.numerator.2.length+sqD.length+1 ≤ 4*(B+1)) 2
    have b₅ := Nat.pow_le_pow_left (by omega : sqN.length+p.e.denominator.length+1 ≤ 4*(B+1)) 2
    have b₆ := Nat.pow_le_pow_left (by omega : big.length+bot.length+1 ≤ 14*(B+1)) 2
    simp only [twice,List.length_cons]
    ring_nf at b₁ b₂ b₃ b₄ b₅ b₆ ⊢
    omega

def deltaCode : Code Slot :=
  range bd bm bn v0 ;;ᵣ
  product v0 td v1 ;;ᵣ
  product bd tm v2 ;;ᵣ
  unaryCopy l v3 ;;ᵣ
  extend v3 v1 false ;;ᵣ
  unaryCopy l v3 ;;ᵣ
  extend v3 v1 false ;;ᵣ
  twiceAt v1 ;;ᵣ
  countCode v1 v2 z go ;;ᵣ
  clear v1 ;;ᵣ
  clear v0

theorem delta_run (p : Input) {d B : ℕ} (h : Size p d B) (v : Valid p) :
    Run deltaCode (withU p) (withZ p) (30000*(B+1)^2) := by
  let x := mul (rangeTop p.b) p.t.denominator
  let bot := mul p.b.denominator p.t.numerator.2
  let big := twice (shift p.level (shift p.level x))
  have hp : 0 < value bot := by
    unfold bot
    rw [PEJ3BitMultiply.mul_value]
    exact Nat.mul_pos v.db (num_pos p.t v.dt v.tol)
  have hs : big = shift (2*p.level+1) x := by
    rw [two_mul,shift,List.replicate_succ,List.replicate_add,List.cons_append,List.append_assoc]
    rfl
  refine ((range_run bd bm bn v0 (by decide) (by decide) p.b (withU p) rfl rfl rfl rfl v.db).seq
    ((prod v0 td v1 (rangeTop p.b) p.t.denominator _ rfl rfl rfl).seq
    ((prod bd tm v2 p.b.denominator p.t.numerator.2 _ rfl rfl rfl).seq
    ((unaryCopy_run l v3 (by decide) p.level _ rfl rfl).seq
    ((extend_run v3 v1 (by decide) false _ p.level x rfl rfl).seq
    ((unaryCopy_run l v3 (by decide) p.level _ rfl rfl).seq
    ((extend_run v3 v1 (by decide) false _ p.level (shift p.level x) rfl rfl).seq
    ((twice_run v1 (shift p.level (shift p.level x)) _ rfl).seq
    ((count_run v1 v2 z go
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      _ big bot rfl rfl rfl rfl hp).seq
    ((dropWord v1 big _ rfl).seq
    ((dropWord v0 (rangeTop p.b) _ rfl)))))))))))).bound ?_ ?_
  · rw [hs]
    funext k; cases k <;> rfl
  · have wt := h.dt
    have wn := h.nt
    have wb := h.db
    have hl := h.level
    have wr := (rangeTop_width p.b).trans (max_le h.nb h.db)
    have nb := h.nb
    have wx : x.length ≤ 3*B := (mul_length_le _ _).trans (by omega)
    have wd : bot.length ≤ 3*B := (mul_length_le _ _).trans (by omega)
    have wg : big.length ≤ 5*B+1 := by rw [hs,shift_length]; omega
    have b₁ := Nat.pow_le_pow_left (by omega : (rangeTop p.b).length+p.t.denominator.length+1 ≤ 2*(B+1)) 2
    have b₂ := Nat.pow_le_pow_left (by omega : p.b.denominator.length+p.t.numerator.2.length+1 ≤ 2*(B+1)) 2
    have b₃ := Nat.pow_le_pow_left (by omega : big.length+bot.length+1 ≤ 8*(B+1)) 2
    ring_nf at b₁ b₂ b₃ ⊢
    omega

def fuelCode : Code Slot :=
  put v0 [] ;;ᵣ
  unaryCopy u v1 ;;ᵣ
  extend v1 v0 true ;;ᵣ
  unaryCopy l v1 ;;ᵣ
  extend v1 v0 true ;;ᵣ
  extend z v0 false ;;ᵣ
  put v2 [true] ;;ᵣ
  unaryCopy l v1 ;;ᵣ
  extend v1 v2 false ;;ᵣ
  countCode v0 v2 (root .fuel) go ;;ᵣ
  clear v0

theorem fuel_run (p : Input) {d B : ℕ} (h : Size p d B) :
    Run fuelCode (withZ p) (withFuel p) (50000*(B+1)^2) := by
  let ys := List.replicate p.upper true ++ []
  let ones := List.replicate p.level true ++ ys
  let big := shift p.delta ones
  let bot := shift p.level [true]
  have hp : 0 < value bot := by
    unfold bot
    rw [shift_value,show value [true] = 1 by decide]
    positivity
  have hs : big = shift p.delta (List.replicate (p.level+p.upper) true) := by
    simp only [big,ones,ys,List.replicate_add,List.append_nil]
  refine ((put_run v0 [] (withZ p) rfl).seq
    ((unaryCopy_run u v1 (by decide) p.upper _ rfl rfl).seq
    ((extend_run v1 v0 (by decide) true _ p.upper [] rfl rfl).seq
    ((unaryCopy_run l v1 (by decide) p.level _ rfl rfl).seq
    ((extend_run v1 v0 (by decide) true _ p.level ys rfl rfl).seq
    ((extend_run z v0 (by decide) false _ p.delta ones rfl rfl).seq
    ((put_run v2 [true] _ rfl).seq
    ((unaryCopy_run l v1 (by decide) p.level _ rfl rfl).seq
    ((extend_run v1 v2 (by decide) false _ p.level [true] rfl rfl).seq
    ((count_run v0 v2 (root .fuel) go
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      _ big bot rfl rfl rfl rfl hp).seq
    ((dropWord v0 big _ rfl)))))))))))).bound ?_ ?_
  · rw [hs]
    funext k; cases k <;> try rfl
  · have hl := h.level
    have hu := h.upper
    have hz := h.delta
    have w : big.length ≤ 13*B+2 := by rw [hs,shift_length,List.length_replicate]; omega
    have wb : bot.length ≤ B+1 := by unfold bot; rw [shift_length]; simp; omega
    have cmp := Nat.pow_le_pow_left (by omega : big.length+bot.length+1 ≤ 14*(B+1)) 2
    simp only [List.length_nil,List.length_cons]
    ring_nf at cmp ⊢
    omega

def seedCode : Code Slot :=
  copy ad (root .lo) ;;ᵣ
  copy ad (root .hi) ;;ᵣ
  extend u (root .hi) false ;;ᵣ
  unaryCopy l v0 ;;ᵣ
  extend v0 (root .hi) false ;;ᵣ
  copy ad (root .grid) ;;ᵣ
  unaryCopy l v0 ;;ᵣ
  extend v0 (root .grid) false ;;ᵣ
  product am ad (root .target) ;;ᵣ
  unaryCopy l v0 ;;ᵣ
  extend v0 (root .target) false ;;ᵣ
  extend l (root .target) false

theorem seed_run (p : Input) {d B : ℕ} (h : Size p d B) :
    Run seedCode (withFuel p) (withSeed p) (1000*(B+1)^2) := by
  let nd := mul p.a.numerator.2 p.a.denominator
  have hi : List.replicate p.level false ++ shift p.upper p.a.denominator =
      shift (p.level+p.upper) p.a.denominator := by simp only [shift,List.replicate_add,List.append_assoc]
  have ht : List.replicate p.level false ++ shift p.level nd = shift (2*p.level) nd := by
    simp only [shift,List.replicate_add,two_mul,List.append_assoc]
  refine ((copy_run ad (root .lo) (by decide) (false,p.a.denominator) (withFuel p) rfl rfl).seq
    ((copy_run ad (root .hi) (by decide) (false,p.a.denominator) _ rfl rfl).seq
    ((extend_run u (root .hi) (by decide) false _ p.upper p.a.denominator rfl rfl).seq
    ((unaryCopy_run l v0 (by decide) p.level _ rfl rfl).seq
    ((extend_run v0 (root .hi) (by decide) false _ p.level (shift p.upper p.a.denominator) rfl rfl).seq
    ((copy_run ad (root .grid) (by decide) (false,p.a.denominator) _ rfl rfl).seq
    ((unaryCopy_run l v0 (by decide) p.level _ rfl rfl).seq
    ((extend_run v0 (root .grid) (by decide) false _ p.level p.a.denominator rfl rfl).seq
    ((prod am ad (root .target) p.a.numerator.2 p.a.denominator _ rfl rfl rfl).seq
    ((unaryCopy_run l v0 (by decide) p.level _ rfl rfl).seq
    ((extend_run v0 (root .target) (by decide) false _ p.level nd rfl rfl).seq
    ((extend_run l (root .target) (by decide) false _ p.level (shift p.level nd) rfl rfl))))))))))))).bound ?_ ?_
  · rw [hi,ht]
    funext k; cases k <;> try rfl
    rename_i i; cases i <;> rfl
  · have hl := h.level
    have hu := h.upper
    have hn := h.na
    have hd := h.da
    have cmp := Nat.pow_le_pow_left (by omega : p.a.numerator.2.length+p.a.denominator.length+1 ≤ 2*(B+1)) 2
    dsimp only
    ring_nf at cmp ⊢
    omega

def withGrid (p : Input) (d : ℕ) (last : Bool) : Mem Slot :=
  update (withSeed p) out (marks (p.grid d last))

def internalGrid (d : ℕ) : Code Slot :=
  put v0 (encode d) ;;ᵣ
  product td td v1 ;;ᵣ
  product v0 v1 v2 ;;ᵣ
  twiceAt v2 ;;ᵣ
  twiceAt v2 ;;ᵣ
  product tm tm v3 ;;ᵣ
  countCode v2 v3 v4 go ;;ᵣ
  half v4 out ;;ᵣ
  clear v0 ;;ᵣ
  clear v1 ;;ᵣ
  clear v2

def gridCode (d : ℕ) (last : Bool) : Code Slot :=
  if last then unaryCopy storage out else internalGrid d

theorem internalGrid_run (p : Input) {d B : ℕ} (h : Size p d B) (v : Valid p) :
    Run (internalGrid d) (withSeed p) (withGrid p d false) (30000*(B+1)^2) := by
  let sqD := mul p.t.denominator p.t.denominator
  let x := mul (encode d) sqD
  let big := twice (twice x)
  let bot := mul p.t.numerator.2 p.t.numerator.2
  have hp : 0 < value bot := by
    unfold bot
    rw [PEJ3BitMultiply.mul_value]
    exact Nat.mul_pos (num_pos _ v.dt v.tol) (num_pos _ v.dt v.tol)
  refine ((put_run v0 (encode d) (withSeed p) rfl).seq
    ((prod td td v1 p.t.denominator p.t.denominator _ rfl rfl rfl).seq
    ((prod v0 v1 v2 (encode d) sqD _ rfl rfl rfl).seq
    ((twice_run v2 x _ rfl).seq
    ((twice_run v2 (twice x) _ rfl).seq
    ((prod tm tm v3 p.t.numerator.2 p.t.numerator.2 _ rfl rfl rfl).seq
    ((count_run v2 v3 v4 go
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      _ big bot rfl rfl rfl rfl hp).seq
    ((half_run v4 out (by decide) _ (RationalRoot.count big bot).markers.length 0 rfl rfl).seq
    ((dropWord v0 (encode d) _ rfl).seq
    ((dropWord v1 sqD _ rfl).seq
    ((dropWord v2 big _ rfl)))))))))))).bound ?_ ?_
  · rw [zero_add]
    funext k; cases k <;> rfl
  · have hd := h.dt
    have hn := h.nt
    have hw := h.dim
    have ws : sqD.length ≤ 3*B := (mul_length_le _ _).trans (by omega)
    have wx : x.length ≤ 7*B := (mul_length_le _ _).trans (by omega)
    have wb : bot.length ≤ 3*B := (mul_length_le _ _).trans (by omega)
    have wg : big.length ≤ 7*B+2 := by simp only [big,twice,List.length_cons]; omega
    have wc := Width.count_length big bot
    have b₁ := Nat.pow_le_pow_left (by omega : p.t.denominator.length+p.t.denominator.length+1 ≤ 2*(B+1)) 2
    have b₂ := Nat.pow_le_pow_left (by omega : (encode d).length+sqD.length+1 ≤ 4*(B+1)) 2
    have b₃ := Nat.pow_le_pow_left (by omega : p.t.numerator.2.length+p.t.numerator.2.length+1 ≤ 2*(B+1)) 2
    have b₄ := Nat.pow_le_pow_left (by omega : big.length+bot.length+1 ≤ 10*(B+1)) 2
    ring_nf at b₁ b₂ b₃ b₄ ⊢
    omega

theorem grid_run (p : Input) {d B : ℕ} (last : Bool) (h : Size p d B) (v : Valid p) :
    Run (gridCode d last) (withSeed p) (withGrid p d last) (30000*(B+1)^2) := by
  cases last with
  | false => exact internalGrid_run p h v
  | true =>
    refine (unaryCopy_run storage out (by decide) p.storage (withSeed p) rfl rfl).bound rfl ?_
    have := h.storage
    ring_nf
    omega

def cleanCode : Code Slot :=
  clear epsMag ;;ᵣ
  clear bm ;;ᵣ
  clear tm ;;ᵣ
  clear am

theorem clean_run (p : Input) {d B : ℕ} (last : Bool) (h : Size p d B) :
    Run cleanCode (withGrid p d last) (prepared p d last) (20*(B+1)) := by
  refine ((dropWord epsMag p.e.numerator.2 (withGrid p d last) rfl).seq
    ((dropWord bm p.b.numerator.2 _ rfl).seq
    ((dropWord tm p.t.numerator.2 _ rfl).seq
    ((dropWord am p.a.numerator.2 _ rfl))))).bound ?_ ?_
  · funext k; cases k <;> rfl
  · obtain ⟨_,_,_,_,_,_,_,_,_,_⟩ := h; omega

def setupCode (d : ℕ) (last : Bool) : Code Slot :=
  beginPrep ;;ᵣ levelCode ;;ᵣ upperCode ;;ᵣ deltaCode ;;ᵣ fuelCode ;;ᵣ seedCode ;;ᵣ
    gridCode d last ;;ᵣ cleanCode

theorem setup_exec (p : Input) {d B : ℕ} (last : Bool) (h : Size p d B) (v : Valid p) :
    Run (setupCode d last) (source p) (prepared p d last) (220000*(B+1)^2) := by
  refine ((beginPrep_run p h).seq ((level_run p h v).seq ((upper_run p h v).seq
    ((delta_run p h v).seq ((fuel_run p h).seq ((seed_run p h).seq
    ((grid_run p last h v).seq (clean_run p last h)))))))).bound rfl ?_
  ring_nf
  omega

def embed : Bisection.Key ↪ Key :=
  ⟨Sum.map root id,by
    intro i j h
    rcases i with i|i <;> rcases j with j|j <;> simp_all⟩

def returned (p : Input) (d : ℕ) (last : Bool) : Mem Slot
  | root k => Bisection.final p.seed p.seed.answer k
  | k => prepared p d last k

def result (p : Input) (d : ℕ) (last : Bool) : Mem Slot
  | root .num => pos p.seed.answer.grid
  | root .den => pos p.seed.answer.top
  | out => marks (p.grid d last)
  | k => source p k

theorem reply (p : Input) (d : ℕ) (last : Bool) :
    Run (Bisection.code.rename embed) (prepared p d last) (returned p d last)
      (Bisection.C * (p.seed.width+p.seed.fuel.length+1)^3) := by
  obtain ⟨t,ht,h⟩ := Bisection.bisect_exec p.seed
  let m := ready (prepared p d last)
  have first : m ∘ embed = Bisection.start p.seed := by
    funext i; cases i <;> rfl
  have e : overlay embed m (Bisection.finish p.seed) = ready (returned p d last) := by
    funext i
    rcases i with i|i
    · cases i with
      | root j => exact overlay_at embed m _ (.inl j)
      | _ => exact overlay_away embed m _ (by rintro (j|j) <;> intro eq <;> cases eq)
    · exact overlay_at embed m _ (.inr i)
  have run := h.rename embed m
  rw [← first,overlay_self,e] at run
  exact ⟨t,ht,run⟩

def release : Code Slot :=
  clear (root .lo) ;;ᵣ clear (root .hi) ;;ᵣ clear (root .grid) ;;ᵣ
  clear (root .target) ;;ᵣ clear (root .fuel)

theorem release_run (p : Input) (d : ℕ) (last : Bool) :
    Run release (returned p d last) (result p d last) (8*p.seed.width+2*p.seed.fuel.length+21) := by
  refine ((dropWord (root .lo) p.seed.lo (returned p d last) rfl).seq
    ((dropWord (root .hi) p.seed.hi _ rfl).seq
    ((dropWord (root .grid) p.seed.grid _ rfl).seq
    ((dropWord (root .target) p.seed.target _ rfl).seq
      (dropMarks (root .fuel) p.seed.fuel.length _ rfl))))).bound ?_ ?_
  · funext k; cases k <;> try rfl
    rename_i i; cases i <;> rfl
  · have w : max (max p.seed.lo.length p.seed.hi.length)
        (max p.seed.grid.length p.seed.target.length) ≤ p.seed.width := le_rfl
    omega

def code (d : ℕ) (last : Bool) : Cmd Key :=
  setupCode d last ;;ᵣ Bisection.code.rename embed ;;ᵣ release

def start (p : Input) : Mem Key := ready (source p)
def finish (p : Input) (d : ℕ) (last : Bool) : Mem Key := ready (result p d last)

theorem outputs (p : Input) (d : ℕ) (last : Bool) :
    finish p d last (arg (root .num)) = signed p.seed.inverse.numerator ∧
    finish p d last (arg (root .den)) = pos p.seed.inverse.denominator ∧
    finish p d last (arg out) = marks (RationalRoot.grid last d p.storage p.t) ∧
    ∀ k, k ≠ arg (root .num) → k ≠ arg (root .den) → k ≠ arg out →
      finish p d last k = start p k := by
  refine ⟨rfl,rfl,rfl,?_⟩
  rintro (i|i) n d' g
  · cases i <;> try rfl
    · exact (g rfl).elim
    rename_i j
    cases j <;> first | rfl | exact (n rfl).elim | exact (d' rfl).elim
  · rfl

def coefficient := 140000000

theorem root_exec (p : Input) {d B : ℕ} (last : Bool) (h : Size p d B) (v : Valid p) :
    ∃ (r : RationalRoot.Readback) (t : ℕ), RationalRoot.execute p.seed = some r ∧
      r.word = p.seed.inverse ∧ r.used ≤ p.seed.fuel.length ∧
      t ≤ coefficient*(B+1)^3 ∧ Exec (code d last) (start p) (finish p d last) t := by
  have hp : p.seed.Positive := RationalRoot.seed_positive _ _ _ p.a v.da
  obtain ⟨r,hr,hw,hu,_⟩ := RationalRoot.execute_spec p.seed hp
  obtain ⟨t,ht,he⟩ :=
    (setup_exec p last h v).seq ((reply p d last).seq (release_run p d last))
  refine ⟨r,t,hr,hw,hu,ht.trans ?_,he⟩
  obtain ⟨x,y⟩ := h.seed
  have h₃ := Nat.pow_le_pow_left (by omega :
      p.seed.width+p.seed.fuel.length+1 ≤ 22*(B+1)) 3
  unfold coefficient Bisection.C
  ring_nf at h₃ ⊢
  omega

/-- Actual stored lengths, including high zero padding. Both unary tapes
are charged. The constant d is compiled into the code. -/
def Input.width (p : Input) (d : ℕ) (last : Bool) : ℕ :=
  max (max p.e.numerator.2.length p.e.denominator.length)
    (max (max p.b.numerator.2.length p.b.denominator.length)
    (max (max p.t.numerator.2.length p.t.denominator.length)
    (max (max p.a.numerator.2.length p.a.denominator.length)
    (max (encode d).length (max p.storage (p.grid d last))))))

theorem Input.fits (p : Input) (d : ℕ) (last : Bool) : Size p d (p.width d last) := by
  unfold width
  constructor <;> omega

theorem Size.width {p : Input} {d B : ℕ} (h : Size p d B) (last : Bool) :
    p.width d last ≤ 7*B+3 := by
  have v : p.grid d last ≤ 7*B+3 := Width.grid_length last h.dim ⟨h.nt,h.dt⟩ h.storage
  unfold Input.width
  obtain ⟨_,_,_,_,_,_,_,_,_,_⟩ := h
  omega

open PEJ5WindowMachineTime.GeometricClock (bits localWork)

theorem local_bound {p : Input} {d B J Q C : ℕ} (h : Size p d B) (last : Bool)
    (hj : 0 < J) (hb : B ≤ C * bits J Q) :
    coefficient * (p.width d last + 1)^3 ≤
      coefficient * (7*C+3+1)^3 * localWork J Q := by
  apply Width.cubic_localWork _ hj
  have w := h.width last
  have b : 1 ≤ bits J Q := by unfold bits; omega
  rw [add_mul,mul_assoc]
  omega

section Installed

set_option synthInstance.maxSize 512
open Turing PEJ5WindowMachineTime MachineCost EntryMachine Schedule145

variable {d D : ℕ} {net : Fin D → I4.LayerWeights d}
variable {I W R Y C : Type}
variable [Fintype I] [Fintype W] [DecidableEq I] [DecidableEq W]
    [Fintype R] [Fintype Y] [Fintype C]

variable (cfg : Recognizer net) (entry : R) (resume : Option (Fin D) → Y)
    (init : Driver.CellStore C) (test : Driver.CellStore C → Bool)
    (position : R → Driver.Code (Bank.Aux net I W) (Driver.Loop (Plan.Stage D (R ⊕ Y))) (Driver.CellStore C))
    (layer : Y → Driver.Code (Bank.Aux net I W) (Driver.Loop (Plan.Stage D (R ⊕ Y))) (Driver.CellStore C))


theorem root_runs (p : Input) (last : Bool) (v : Valid p)
    (port : Key ↪ W) (tags : Fin (code d last).span ↪ Y)
    (ret : Driver.Addr (Driver.Loop (Plan.Stage D (R ⊕ Y))))
    (installed : ∀ j, layer (tags j) = Native.instructions port (code d last) tags ret j)
    (other : Mem (Ports (Bank.Aux net I W))) (saved : Driver.CellStore C) :
    ∃ (r : RationalRoot.Readback) (t : ℕ), RationalRoot.execute p.seed = some r ∧
      r.word = p.seed.inverse ∧ r.used ≤ p.seed.fuel.length ∧
      t ≤ coefficient * (p.width d last + 1)^3 ∧
      Runs (Driver.machine cfg (Plan.layout cfg (Bank.assemble entry resume init test position layer))).step
        (Cmd.atPC (A := Bank.Aux net I W) (Native.ports port) other saved
          (Bank.layer (D := D) (R := R) (tags ⟨0,(code d last).span_pos⟩)) (start p))
        (Cmd.atPC (A := Bank.Aux net I W) (Native.ports port) other saved ret (finish p d last)) t := by
  obtain ⟨r,t,hr,hw,hu,ht,he⟩ := root_exec p last (p.fits d last) v
  exact ⟨r,t,hr,hw,hu,ht,Native.installed_runs cfg entry resume init test position layer
    port (code d last) tags ret installed other saved he⟩

end Installed
end CoconutDecember.PEJ4NativeRoot

namespace CoconutDecember.PEJ4NativeRoot

open PEJ5NativeLayerTail PEJ5NativeLayerTail.Link Slot
open PEJ5WindowMachineTime I4 I10

/-- Install this very command at the layer tail's field and header ports.
No wrapper arithmetic is necessary, only a change of tape addresses. -/
def wire : Key → RootPins Key
  | .inl en => .inl (.inl (none,false))
  | .inl ed => .inl (.inl (none,true))
  | .inl bn => .inl (.inl (some false,false))
  | .inl bd => .inl (.inl (some false,true))
  | .inl an => .inl (.inl (some true,false))
  | .inl ad => .inl (.inl (some true,true))
  | .inl storage => .inl (.inr none)
  | .inl tn => .inl (.inr (some false))
  | .inl td => .inl (.inr (some true))
  | .inl (root .num) => .inr (.inl (.inl false))
  | .inl (root .den) => .inr (.inl (.inl true))
  | .inl out => .inr (.inl (.inr ()))
  | k => .inr (.inr k)

def externalPort : ((Option Bool × Bool) ⊕ Header) → Key
  | .inl (none,false) => .inl en
  | .inl (none,true) => .inl ed
  | .inl (some false,false) => .inl bn
  | .inl (some false,true) => .inl bd
  | .inl (some true,false) => .inl an
  | .inl (some true,true) => .inl ad
  | .inr none => .inl storage
  | .inr (some false) => .inl tn
  | .inr (some true) => .inl td

def outputPort : (Bool ⊕ Unit) → Key
  | .inl false => .inl (root .num)
  | .inl true => .inl (root .den)
  | .inr _ => .inl out

def pins : Key ↪ RootPins Key :=
  ⟨wire,Function.LeftInverse.injective
    (g := Sum.elim externalPort (Sum.elim outputPort (id : Key → Key))) (by
      rintro (i | i)
      · cases i <;> try rfl
        rename_i j; cases j <;> rfl
      · rfl)⟩

theorem pins_complete (k : RootPins Key) (h : ∀ i, pins i ≠ k) :
    ∃ q, k = .inr (.inr q) := by
  rcases k with a | (b | q)
  · refine (h (externalPort a) ?_).elim
    rcases a with ⟨_ | (_ | _),_ | _⟩ | (_ | (_ | _)) <;> rfl
  · refine (h (outputPort b) ?_).elim
    rcases b with (_ | _) | ⟨⟩ <;> rfl
  · exact ⟨q,rfl⟩

theorem as_entry (p : Input) :
    overlay pins (fun _ => []) (start p) = rootEntry Key p.e p.b p.t p.a p.storage := by
  apply RootWire.place
  · rintro (i | i)
    · cases i <;> try rfl
      rename_i j; cases j <;> rfl
    · rfl
  · intro i h
    obtain ⟨q,rfl⟩ := pins_complete i h
    rfl

theorem as_exit (p : Input) (d : ℕ) (last : Bool) :
    overlay pins (fun _ => []) (finish p d last) =
      rootExit Key d last p.e p.b p.t p.a p.storage := by
  apply RootWire.place
  · rintro (i | i)
    · cases i <;> try rfl
      rename_i j; cases j <;> rfl
    · rfl
  · intro i h
    obtain ⟨q,rfl⟩ := pins_complete i h
    rfl

def rootOp (d : ℕ) (last : Bool) : RootOp d last where
  T := Key
  code := (code d last).rename pins
  C := coefficient
  run := by
    intro e b t a s B he hb ht ha ep tp ap fe fb ft fa hs hd
    let p : Input := ⟨e,b,t,a,s⟩
    have h : Size p d B := ⟨fe.1,fe.2,fb.1,fb.2,ft.1,ft.2,fa.1,fa.2,hd,hs⟩
    obtain ⟨_,n,_,_,_,hn,run⟩ := root_exec p last h ⟨he,hb,ht,ha,ep,tp,ap⟩
    have r := run.rename pins (fun _ => [])
    rw [as_entry,as_exit] at r
    exact ⟨n,hn,r⟩

/-- Both normalizations have an installed native root, including the
last-layer choice of grid. Per-coordinate division is a separate worker. -/
theorem layer_of_round {d : ℕ} (W : I4.LayerWeights d) (b : LayerBiases W)
    (eps : ℚ) (last : Bool) (round : RoundOne) :
    Nonempty (Layer W b eps last) :=
  layer_of_native_exec W b eps last (rootOp d false) (rootOp d last) round

end CoconutDecember.PEJ4NativeRoot
