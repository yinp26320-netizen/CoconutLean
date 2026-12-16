import Coconut.F6PhysicalDecodeEntry
import Coconut.F4EncodedPopGate
import Coconut.SeedCounter
import Coconut.ExponentialMomentNodes

/-!
G.3 p.115 and E.3–4, G.4.3. Convert two *framed* binary records
and the live unary round tally into the query numerator and precision.
The two upstream parsers are used without modifying the original data.
The last bank consumes pairs of zero glyphs, then reverses the parity
stack so that the first Horner update reads the least significant bit.
-/
namespace Coconut.E3RequestWord
noncomputable section
open F4ReciprocalBitStream (frame valueLE)
open ConstantParserPrefixCost (binary)
open F4EncodedPopGate (encode reference)
open ExponentialMomentNodes (queryGrid queryGrid_bounds)
open F6PhysicalDecodeEntry.CounterTape
open SeedCounter (code code_zero code_bounds pop)
open FiniteCircuit (basis dot dot_smul dot_add dot_basis dot_sub dot_zero)

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

def padded (d j : ℕ) := j.bits ++ List.replicate (d - j.bits.length) false
def oddBit (j : ℕ) : Bool := decide (j % 2 = 1)

theorem peel (d j : ℕ) :
    padded (d+1) j = oddBit j :: padded d (j/2) := by
  induction j using Nat.binaryRec' with
  | zero => simp [padded,oddBit,List.replicate_succ]
  | bit b m h _ =>
    have half : Nat.bit b m / 2 = m := by
      cases b <;> simp [Nat.bit]
      omega
    have low : oddBit (Nat.bit b m) = b := by cases b <;> simp [oddBit,Nat.bit]
    simp [padded,Nat.bits_append_bit m b h,low,half]

theorem padded_spec (d j : ℕ) (h : j < 2^d) :
    (padded d j).length = d ∧ valueLE (padded d j) = j := by
  induction d generalizing j with
  | zero =>
    have e : j = 0 := by simpa using h
    subst j; simp [padded,valueLE]
  | succ d ih =>
    rw [pow_succ] at h
    obtain ⟨len,val⟩ := ih (j/2) (by omega)
    rw [peel,List.length_cons,len,valueLE,val]
    by_cases b : j % 2 = 1 <;> simp [oddBit,b] <;> omega

theorem value (d j : ℕ) (h : j < 2^d) :
    reference 1 (padded d j) 0 = (j:ℝ)/2^d := by
  obtain ⟨l,v⟩ := padded_spec d j h
  have hr := F4EncodedPopGate.amount_consume 1 (padded d j) ⟨0,1,0⟩ (by decide)
  rw [F4HornerReplay.consume_spec] at hr
  simpa [F4EncodedPopGate.amount,l,v] using hr.symm

def gridBits (n : ℕ) := 3 + Nat.clog 2 n

theorem grid_value (n : ℕ) : 2 ^ gridBits n = 8 * queryGrid n := by
  rw [gridBits,pow_add]
  rfl

theorem legal {n j : ℕ} (h : j < n) : j < 2 ^ gridBits n := by
  rw [grid_value]
  have := (queryGrid_bounds n).2.1
  omega

theorem singleton : gridBits 1 = 3 ∧ padded (gridBits 1) 0 = [false,false,false] := by
  have h : Nat.clog 2 1 = 0 := by simp
  simp [gridBits,h,padded,List.replicate_succ]

attribute [local simp] coord6_2 coord6_3 coord6_4 coord6_5 coord9_2 coord9_3 coord9_4
  coord9_5 coord9_6 coord9_7 coord9_8

variable {p : ℕ}

/-- The low eight slots contain either data or PC bits. Slot 8 is
reserved for completion. The caller-visible word is at slot 4. -/
inductive Q where
  | start
  | test (d j : ℕ) (a : List Bool)
  | pair (d x y : ℕ) (a : List Bool)
  | emit (d y : ℕ) (b : Bool) (a : List Bool)
  | rev (a z : List Bool)
  | done (z : List Bool)

def lamp (b : Bool) : ℝ := if b then 1 else 0

def cells : Q → Vec 9
  | .start => 0
  | .test d j a => ![code d,code j,0,encode a,0,1,0,0,0]
  | .pair d x y a => ![code d,code x,code y,encode a,0,0,1,0,0]
  | .emit d y b a => ![code d,lamp b,code (y+1),encode a,0,1,1,0,0]
  | .rev a z => ![0,0,0,encode a,encode z,0,0,1,0]
  | .done z => ![0,0,0,0,encode z,0,0,0,1]

def beginGroup (P : Pins p) (count : Fin p) : Groups.Group p 6 :=
  circuit P ![basis count,basis P.src,0,0,0,basis P.one,0,0,0] 0 0

def testGroup (P : Pins p) : Groups.Group p 6 :=
  let u := basis P.one
  let x := basis (P.aux 0)
  let l := (20:ℚ) • x
  let n : LocalRow := basis 0 - basis 1
  circuit P ![(10:ℚ) • x,basis (P.aux 1),0,basis (P.aux 3),0,0,0,u,0]
    ![l-u,l-(2:ℚ) • u,0,0,0,0] ![-n,0,0,0,0,0,n,-n,0]

/-- The same firing examines whether there are at least one and
at least two symbols. On a short tail the residue in slot 1 is a
Boolean, and an extra marker is popped by emitGroup. -/
def pairGroup (P : Pins p) : Groups.Group p 6 :=
  let u := basis P.one
  let x := basis (P.aux 1)
  let l := (20:ℚ) • x
  let m := (200:ℚ) • x
  let n : LocalRow := basis 0 - basis 1
  let k : LocalRow := basis 2 - basis 3
  circuit P ![basis (P.aux 0),(100:ℚ) • x,(1/10:ℚ) • (basis (P.aux 2)+u),
    basis (P.aux 3),0,u,u,0,0]
    ![l-u,l-(2:ℚ) • u,m-(21:ℚ) • u,m-(22:ℚ) • u,0,0]
    ![0,(-9:ℚ) • n - (2:ℚ) • k,0,0,0,-k,0,0,0]

def emitGroup (P : Pins p) : Groups.Group p 6 :=
  let u := basis P.one
  circuit P ![basis (P.aux 0),(10:ℚ) • basis (P.aux 2)-u,0,
    (1/10:ℚ) • (basis (P.aux 3)+u+basis (P.aux 1)),0,u,0,0,0] 0 0

/-- If the source is empty the fifth neuron returns the entire old
word, exactly cancelling the contraction. Otherwise it returns zero. -/
def reverseGroup (P : Pins p) : Groups.Group p 6 :=
  let u := basis P.one
  let x := basis (P.aux 3)
  let z := basis (P.aux 4)
  let l := (20:ℚ) • x
  let n : LocalRow := basis 0 - basis 1
  let b : LocalRow := basis 2 - basis 3
  circuit P ![0,0,0,(10:ℚ) • x,(1/10:ℚ) • z,0,0,0,u]
    ![l-u,l-(2:ℚ) • u,l-(3:ℚ) • u,l-(4:ℚ) • u,z-l,0]
    ![0,0,0,-(n+b),(1/10:ℚ) • (n+b)+(9/10:ℚ) • basis 4,0,0,n,-n]

def core (P : Pins p) (count : Fin p) (R : ℚ) : Block p :=
  fork P.one (P.aux 7) R
    (fork P.one (P.aux 6) R
      (fork P.one (P.aux 5) R ⟨_,beginGroup P count⟩ ⟨_,testGroup P⟩)
      (fork P.one (P.aux 5) R ⟨_,pairGroup P⟩ ⟨_,emitGroup P⟩))
    ⟨_,reverseGroup P⟩

theorem push (z : ℕ) : (1/10:ℝ)*(code z + 1) = code (z+1) := by
  linarith [pop z]

theorem enc_small (xs : List Bool) : 0 ≤ encode xs ∧ encode xs < 1/2 :=
  ⟨(Stack.encode_bounds _).1, ((Stack.encode_bounds _).2).trans_lt (Stack.cap_lt_half _)⟩

theorem enc_head (b : Bool) (a : List Bool) :
    10 * encode (b::a) - (1 + lamp b) = encode a := by
  have h := pop_glyph (F4EncodedPopGate.glyph b) (a.map F4EncodedPopGate.glyph)
  cases b <;> norm_num [encode,F4EncodedPopGate.glyph,lamp] at h ⊢ <;> linarith

theorem has_one (x : ℕ) :
    relu (20 * code (x+1) - 1) - relu (20 * code (x+1) - 2) = 1 := by
  have l : 0 ≤ 20 * code (x+1) - 2 := by linarith [pop x,(code_bounds x).1]
  have k : 0 ≤ 20 * code (x+1) - 1 := by linarith
  rw [relu,relu,max_eq_left k,max_eq_left l]
  ring

theorem has_two (x : ℕ) :
    relu (200 * code (x+2) - 21) - relu (200 * code (x+2) - 22) = 1 := by
  have l : 0 ≤ 200 * code (x+2) - 22 := by linarith [pop x,pop (x+1),(code_bounds x).1]
  have k : 0 ≤ 200 * code (x+2) - 21 := by linarith
  rw [relu,relu,max_eq_left k,max_eq_left l]
  ring

theorem rev_inputs (b : Bool) (a z : List Bool) :
    let x := encode (b::a)
    relu (20*x-1) - relu (20*x-2) = 1 ∧
    relu (20*x-3) - relu (20*x-4) = lamp b ∧ relu (encode z - 20*x) = 0 := by
  intro x
  have h : 10*x-(1+lamp b) = encode a := enc_head _ _
  obtain ⟨l,u⟩ := enc_small a
  have e := (enc_small z).2
  have lb : 0 ≤ lamp b := by cases b <;> norm_num [lamp]
  have h1 : 0 ≤ 20*x-1 := by linarith
  have h2 : 0 ≤ 20*x-2 := by linarith
  have hz : encode z - 20*x ≤ 0 := by linarith
  simp only [relu,max_eq_left h1,max_eq_left h2,max_eq_right hz,and_true]
  constructor
  · ring
  · cases b <;> norm_num [lamp] at h ⊢
    · rw [max_eq_right (by linarith : 20*x-3 ≤ 0),max_eq_right (by linarith : 20*x-4 ≤ 0)]
      norm_num
    · rw [max_eq_left (by linarith : 0 ≤ 20*x-3),max_eq_left (by linarith : 0 ≤ 20*x-4)]
      ring

variable (P : Pins p) (v : Vec p) (one : v P.one = 1)
include one

theorem begin_eval (count : Fin p) (d j : ℕ)
    (hd : v count = code d) (hj : v P.src = code j) :
    Groups.eval (beginGroup P count) v = fill P v (cells (.test d j [])) := by
  apply circuit_eq
  intro i
  fin_cases i <;> norm_num [cells,hd,hj,one,encode,Stack.encode]

theorem test_zero (a : List Bool) :
    Groups.eval (testGroup P) (fill P v (cells (.test 0 0 a))) =
      fill P v (cells (.rev a [])) := by
  conv_rhs => rw [← fill_twice P v (cells (.test 0 0 a)) (cells (.rev a []))]
  apply circuit_eq
  intro i
  fin_cases i <;> norm_num [cells,one,relu,encode,Stack.encode]

theorem test_more (d j : ℕ) (a : List Bool) :
    Groups.eval (testGroup P) (fill P v (cells (.test (d+1) j a))) =
      fill P v (cells (.pair d j 0 a)) := by
  conv_rhs => rw [← fill_twice P v (cells (.test (d+1) j a)) (cells (.pair d j 0 a))]
  apply circuit_eq
  intro i
  fin_cases i <;> norm_num [cells,one] <;> linarith only [has_one d,pop d]

theorem pair_more (d x y : ℕ) (a : List Bool) :
    Groups.eval (pairGroup P) (fill P v (cells (.pair d (x+2) y a))) =
      fill P v (cells (.pair d x (y+1) a)) := by
  conv_rhs => rw [← fill_twice P v (cells (.pair d (x+2) y a)) (cells (.pair d x (y+1) a))]
  apply circuit_eq
  intro i
  fin_cases i <;> norm_num [cells,one] <;>
    linarith only [has_one (x+1),has_two x,pop (x+1),pop x,push y]

theorem pair_last (d x y : ℕ) (a : List Bool) (hx : x < 2) :
    Groups.eval (pairGroup P) (fill P v (cells (.pair d x y a))) =
      fill P v (cells (.emit d y (oddBit x) a)) := by
  conv_rhs => rw [← fill_twice P v (cells (.pair d x y a)) (cells (.emit d y (oddBit x) a))]
  apply circuit_eq
  intro i
  have e : code 1 = 1/10 := by have := push 0; rw [code_zero] at this; linarith
  interval_cases x <;> fin_cases i <;>
    norm_num [cells,one,oddBit,e,lamp,relu] <;> linarith only [push y]

theorem emit_eval (d y : ℕ) (b : Bool) (a : List Bool) :
    Groups.eval (emitGroup P) (fill P v (cells (.emit d y b a))) =
      fill P v (cells (.test d y (b::a))) := by
  conv_rhs => rw [← fill_twice P v (cells (.emit d y b a)) (cells (.test d y (b::a)))]
  apply circuit_eq
  intro i
  fin_cases i <;> norm_num [cells,one] <;> linarith only [pop y,enc_head b a]

theorem reverse_more (b : Bool) (a z : List Bool) :
    Groups.eval (reverseGroup P) (fill P v (cells (.rev (b::a) z))) =
      fill P v (cells (.rev a (b::z))) := by
  conv_rhs => rw [← fill_twice P v (cells (.rev (b::a) z)) (cells (.rev a (b::z)))]
  apply circuit_eq
  intro i
  obtain ⟨l,k,g⟩ := rev_inputs b a z
  fin_cases i <;> norm_num [cells,one] <;> linarith only [l,k,g,enc_head b a,enc_head b z]

theorem reverse_done (z : List Bool) :
    Groups.eval (reverseGroup P) (fill P v (cells (.rev [] z))) =
      fill P v (cells (.done z)) := by
  conv_rhs => rw [← fill_twice P v (cells (.rev [] z)) (cells (.done z))]
  apply circuit_eq
  intro i
  have l := (enc_small z).1
  have emp : encode [] = 0 := rfl
  fin_cases i <;> norm_num [cells,one,emp,relu,l]
  ring

omit one in
theorem cells_box (s : Q) (i : Fin 9) : |cells s i| ≤ 1 := by
  have ec (a : List Bool) : |encode a| ≤ 1 := by
    rw [abs_of_nonneg (enc_small a).1]; linarith [(enc_small a).2]
  have cc (x : ℕ) : |code x| ≤ 1 := by
    rw [abs_of_nonneg (code_bounds x).1]; linarith [(code_bounds x).2]
  have bc (b : Bool) : |lamp b| ≤ 1 := by cases b <;> norm_num [lamp]
  cases s <;> fin_cases i <;> simp [cells,ec,cc,bc]

variable {R : ℚ} (hR : 1 ≤ R) (box : ScaleBounds.Bounded R v)
include hR box

omit one in
theorem fill_box (s : Q) : ScaleBounds.Bounded R (fill P v (cells s)) := by
  have le : (1:ℝ) ≤ R := by exact_mod_cast hR
  intro i
  unfold fill
  split
  · exact (cells_box s _).trans le
  · exact box i

def micro (P : Pins p) (count : Fin p) : Q → Groups.Group p 6
  | .start | .done _ => beginGroup P count
  | .test .. => testGroup P
  | .pair .. => pairGroup P
  | .emit .. => emitGroup P
  | .rev .. => reverseGroup P

theorem choose_core (count : Fin p) (s : Q) :
    act (core P count R) (fill P v (cells s)) =
      Groups.eval (micro P count s) (fill P v (cells s)) := by
  have bd := fill_box P v hR box s
  have hu : fill P v (cells s) P.one = 1 := by rw [fill_unit,one]
  have bits (i : Fin 9) (hi : 5 ≤ i.val) :
      fill P v (cells s) (P.aux i) = 0 ∨ fill P v (cells s) (P.aux i) = 1 := by
    rw [fill_aux]
    fin_cases i <;> norm_num at hi
    all_goals cases s <;> simp [cells]
  unfold core
  simp only [fork_eval _ hR bd hu (bits 5 (by decide)),fork_eval _ hR bd hu (bits 6 (by decide)),
    fork_eval _ hR bd hu (bits 7 (by decide))]
  cases s <;> simp [cells,micro,act]

/-- Induction certificate internal to the proof. It has no role in
choosing or scheduling a physical operation. -/
inductive Move : Q → Q → Prop where
  | empty (a) : Move (.test 0 0 a) (.rev a [])
  | test (d x a) : Move (.test (d+1) x a) (.pair d x 0 a)
  | pair (d x y a) : Move (.pair d (x+2) y a) (.pair d x (y+1) a)
  | short (d x y a) (h : x < 2) : Move (.pair d x y a) (.emit d y (oddBit x) a)
  | emit (d y b a) : Move (.emit d y b a) (.test d y (b::a))
  | rev (b a z) : Move (.rev (b::a) z) (.rev a (b::z))
  | done (z) : Move (.rev [] z) (.done z)

omit hR box in
theorem Move.eval {s t : Q} (h : Move s t) (count : Fin p) :
    Groups.eval (micro P count s) (fill P v (cells s)) = fill P v (cells t) := by
  cases h with
  | empty a => exact test_zero P v one a
  | test d j a => exact test_more P v one d j a
  | pair d x y a => exact pair_more P v one d x y a
  | short d x y a hx => exact pair_last P v one d x y a hx
  | emit d y b a => exact emit_eval P v one d y b a
  | rev b a z => exact reverse_more P v one b a z
  | done z => exact reverse_done P v one z

inductive Path : ℕ → Q → Q → Prop where
  | nil (s) : Path 0 s s
  | cons {s t z n} : Move s t → Path n t z → Path (n+1) s z

omit one hR box in
theorem Path.join {a b : ℕ} {s t z : Q} (h : Path a s t) (k : Path b t z) :
    Path (a+b) s z := by
  induction h with
  | nil => simpa using k
  | cons g _ ih => rw [Nat.succ_add]; exact .cons g (ih k)

omit one hR box in
theorem pairs (d x y : ℕ) (a : List Bool) :
    Path (x/2+1) (.pair d x y a) (.emit d (y+x/2) (oddBit x) a) := by
  induction x using Nat.strong_induction_on generalizing y with
  | h x ih =>
    by_cases l : x < 2
    · rw [show x/2 = 0 by omega,Nat.add_zero]
      exact .cons (.short _ _ _ _ l) (.nil _)
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show 2 ≤ x by omega)
    rw [Nat.add_comm 2 k,show (k+2)/2 = k/2+1 by omega,
      show y+(k/2+1) = y+1+k/2 by omega,
      show oddBit (k+2) = oddBit k by unfold oddBit; rw [show (k+2)%2 = k%2 by omega]]
    exact .cons (.pair _ _ _ _) (ih k (by omega) (y+1))

def scans : ℕ → ℕ → ℕ
  | 0,_ => 1
  | d+1,j => (j/2+2 + scans d (j/2)) + 1

omit one hR box in
theorem build_reverse (d j : ℕ) (hj : j < 2^d) (a : List Bool) :
    Path (scans d j) (.test d j a) (.rev ((padded d j).reverse ++ a) []) := by
  induction d generalizing j a with
  | zero =>
    have e : j = 0 := by simpa using hj
    subst j
    simpa [scans,padded] using (Path.cons (.empty a) (.nil _))
  | succ d ih =>
    have h := pairs d j 0 a
    rw [Nat.zero_add] at h
    rw [scans,peel,List.reverse_cons,List.append_assoc,List.singleton_append]
    rw [pow_succ] at hj
    exact .cons (.test _ _ _) ((h.join (.cons (.emit _ _ _ _) (.nil _))).join
      (ih (j/2) (by omega) _))

omit one hR box in
theorem unload (a z : List Bool) : Path (a.length+1) (.rev a z) (.done (a.reverse ++ z)) := by
  induction a generalizing z with
  | nil => exact .cons (.done _) (.nil _)
  | cons b a ih =>
    rw [List.length_cons,List.reverse_cons,List.append_assoc,List.singleton_append]
    exact .cons (.rev _ _ _) (ih _)

omit one hR box in
theorem scan_bound (d j : ℕ) : scans d j ≤ j + 3*d + 1 := by
  induction d generalizing j with
  | zero => simp [scans]
  | succ d ih =>
    have a := ih (j/2)
    rw [scans]
    omega

omit one hR box in
theorem produce (d j : ℕ) (h : j < 2^d) :
    Path (scans d j + (d+1)) (.test d j []) (.done (padded d j)) := by
  have a := build_reverse d j h []
  rw [List.append_nil] at a
  have g := unload (padded d j).reverse []
  rw [List.reverse_reverse,List.length_reverse,(padded_spec d j h).1,List.append_nil] at g
  exact a.join g

omit one hR box in
theorem Path.physical {n : ℕ} {s t : Q} (h : Path n s t) (count : Fin p)
    (unit : v P.one = 1) (rad : 1 ≤ R) (bd : ScaleBounds.Bounded R v) :
    let f := act (core P count R)
    f^[n] (fill P v (cells s)) = fill P v (cells t) ∧
    ∀ j < n, Live P v R (f^[j] (fill P v (cells s))) := by
  intro f
  induction h with
  | nil => exact ⟨rfl,by simp⟩
  | @cons s t z n g _ ih =>
    have row : f (fill P v (cells s)) = fill P v (cells t) :=
      (choose_core P v unit rad bd count s).trans (g.eval P v unit count)
    rw [Function.iterate_succ_apply,row]
    refine ⟨ih.1,?_⟩
    rintro (_|j) hj
    · refine ⟨fill_box P v rad bd s,?_,?_⟩
      · rw [Function.iterate_zero_apply,fill_aux]
        cases g <;> rfl
      · intro i hi; exact dif_neg (not_exists.mpr hi)
    · rw [Function.iterate_succ_apply,row]
      exact ih.2 j (by omega)

omit one hR box in
theorem begin_blank (blank : ∀ i, v (P.aux i) = 0) : fill P v (cells .start) = v := by
  funext j
  by_cases h : ∃ i, P.aux i = j
  · obtain ⟨i,rfl⟩ := h; rw [fill_aux,blank]; rfl
  · exact dif_neg h

theorem core_run (count : Fin p) (d j : ℕ) (hd : v count = code d) (hj : v P.src = code j)
    (legalWord : j < 2^d) (blank : ∀ i, v (P.aux i) = 0) :
    let f := act (core P count R)
    let n := scans d j + (d+1) + 1
    f^[n] v = fill P v (cells (.done (padded d j))) ∧
      ∀ i < n, Live P v R (f^[i] v) := by
  intro f n
  have start := choose_core P v one hR box count .start
  rw [begin_blank P v blank] at start
  have row : f v = fill P v (cells (.test d j [])) :=
    start.trans (begin_eval P v one count d j hd hj)
  have h := (produce d j legalWord).physical P v count one hR box
  dsimp only [n]
  rw [Function.iterate_succ_apply,row]
  refine ⟨h.1,?_⟩
  rintro (_|i) hi
  · exact ⟨box,blank _,fun _ _ => rfl⟩
  · rw [Function.iterate_succ_apply,row]
    exact h.2 i (by omega)

omit one hR box

/-- Relative E addresses. The reserved selector at E+28 and the
512 caller cells starting at E+29 are outside this image. -/
def width := 28
abbrev Addr := Fin 28
def posD : Fin 9 ↪ Addr :=
  ⟨![4,5,6,7,8,9,10,11,12],by
    intro i j
    exact (by decide : ∀ i j : Fin 9,
      (![4,5,6,7,8,9,10,11,12] : Fin 9 → Addr) i = ![4,5,6,7,8,9,10,11,12] j → i=j) i j⟩
def posT : Fin 9 ↪ Addr :=
  ⟨![13,2,14,15,16,17,18,19,20],by
    intro i j
    exact (by decide : ∀ i j : Fin 9,
      (![13,2,14,15,16,17,18,19,20] : Fin 9 → Addr) i = ![13,2,14,15,16,17,18,19,20] j → i=j) i j⟩
def posQ : Fin 9 ↪ Addr :=
  ⟨![21,22,23,24,3,25,26,27,1],by
    intro i j
    exact (by decide : ∀ i j : Fin 9,
      (![21,22,23,24,3,25,26,27,1] : Fin 9 → Addr) i = ![21,22,23,24,3,25,26,27,1] j → i=j) i j⟩

def Outside (e : Addr ↪ Fin p) (i : Fin p) := ∀ k, e k ≠ i

structure Layout (p : ℕ) where
  one : Fin p
  d : Fin p
  t : Fin p
  j : Fin p
  E : Addr ↪ Fin p
  unitFree : Outside E one
  dFree : Outside E d
  tFree : Outside E t
  jFree : Outside E j

variable (L : Layout p)

def Layout.bank (B : Fin 9 ↪ Addr) (src : Fin p) : Pins p where
  one := L.one
  src := src
  aux := B.trans L.E
  away i := L.unitFree (B i)

def Layout.D := L.bank posD L.d
def Layout.T := L.bank posT L.t
def Layout.Qp := L.bank posQ L.j

def request (R : ℚ) : Block p :=
  fork L.one (L.D.aux 8) R (program L.D R)
    (fork L.one (L.T.aux 8) R (program L.T R) (core L.Qp (L.D.aux 1) R))

def groups (R : ℚ) := [(request L R).2]
def step (R : ℚ) := Groups.run (groups L R)

theorem groups_length (R : ℚ) : (groups L R).length = 1 := rfl

/-- Points with a blank work region except for E+0. -/
structure Start (R : ℚ) (v : Vec p) (d t j : ℕ) : Prop where
  unit : v L.one = 1
  enabled : v (L.E 0) = 1
  box : ScaleBounds.Bounded R v
  shift : v L.d = Stack.encode (frame (binary d))
  precision : v L.t = Stack.encode (frame (binary t))
  tally : v L.j = code j
  blank : ∀ k : Addr, k ≠ 0 → v (L.E k) = 0

def Stable (v x : Vec p) :=
  x (L.E 0) = v (L.E 0) ∧ ∀ i, Outside L.E i → x i = v i

variable {L} {x y z : Vec p}

theorem Stable.trans {v : Vec p} (h : Stable L v x) (k : Stable L x y) : Stable L v y :=
  ⟨k.1.trans h.1, fun i f => (k.2 i f).trans (h.2 i f)⟩

def Fixed (P : Pins p) (x y : Vec p) := ∀ i, (∀ j, P.aux j ≠ i) → y i = x i

theorem fixed_fill (w : Vec 9) : Fixed P v (fill P v w) :=
  fun _ hi => dif_neg (not_exists.mpr hi)

theorem fixed_bank {B : Fin 9 ↪ Addr} {src : Fin p} (away : ∀ i, B i ≠ 0)
    (h : Fixed (L.bank B src) x y) : Stable L x y :=
  ⟨h _ (fun i => L.E.injective.ne (away i)),fun i f => h i (fun k => f (B k))⟩

theorem fixed_at {B : Fin 9 ↪ Addr} {src : Fin p} {k : Addr}
    (h : Fixed (L.bank B src) x y) (sep : ∀ i, B i ≠ k) : y (L.E k) = x (L.E k) :=
  h _ (fun i => L.E.injective.ne (sep i))

theorem fixed_other {B C : Fin 9 ↪ Addr} {src : Fin p}
    (h : Fixed (L.bank B src) x y) (sep : ∀ i k, B i ≠ C k) (k : Fin 9) :
    y (L.E (C k)) = x (L.E (C k)) := fixed_at h (fun i => sep i k)

def Good (L : Layout p) (R : ℚ) (v x : Vec p) :=
  ScaleBounds.Bounded R x ∧ x (L.E 1) = 0 ∧ Stable L v x

def Track (L : Layout p) (R : ℚ) (v x : Vec p) (n : ℕ) (y : Vec p) :=
  (step L R)^[n] x = y ∧ ∀ j < n, Good L R v ((step L R)^[j] x)

variable {n m : ℕ}

theorem Track.join {v : Vec p} (a : Track L R v x n y) (b : Track L R v y m z) :
    Track L R v x (m+n) z := by
  refine ⟨by rw [Function.iterate_add_apply,a.1,b.1],?_⟩
  intro i hi
  by_cases h : i < n
  · exact a.2 i h
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt h)
  rw [Nat.add_comm,Function.iterate_add_apply,a.1]
  exact b.2 j (by omega)

theorem follow {v : Vec p} {P : Pins p} {f : Vec p → Vec p}
    (h : f^[n] x = y ∧ ∀ j < n, Live P x R (f^[j] x))
    (select : ∀ a, Live P x R a → Good L R v a ∧ step L R a = f a) :
    Track L R v x n y := by
  have same (j : ℕ) (hj : j ≤ n) : (step L R)^[j] x = f^[j] x := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih (by omega)]
      exact (select _ (h.2 j hj)).2
  refine ⟨(same n le_rfl).trans h.1,?_⟩
  intro j hj; rw [same j hj.le]
  exact (select _ (h.2 j hj)).1

theorem d0 : ∀ i, posD i ≠ 0 := by decide
theorem t0 : ∀ i, posT i ≠ 0 := by decide
theorem q0 : ∀ i, posQ i ≠ 0 := by decide
theorem dt : ∀ i k, posD i ≠ posT k := by decide
theorem dq : ∀ i k, posD i ≠ posQ k := by decide
theorem tq : ∀ i k, posT i ≠ posQ k := by decide

theorem Fixed.keepD {L : Layout p} (h : Fixed L.D x y) : Stable L x y :=
  fixed_bank (L := L) (src := L.d) d0 h

theorem Fixed.keepT {L : Layout p} (h : Fixed L.T x y) : Stable L x y :=
  fixed_bank (L := L) (src := L.t) t0 h

theorem Fixed.keepQ {L : Layout p} (h : Fixed L.Qp x y) : Stable L x y :=
  fixed_bank (L := L) (src := L.j) q0 h

theorem Fixed.DT {L : Layout p} (h : Fixed L.D x y) (k) : y (L.T.aux k) = x (L.T.aux k) :=
  fixed_other (L := L) (src := L.d) h dt k

theorem Fixed.DQ {L : Layout p} (h : Fixed L.D x y) (k) : y (L.Qp.aux k) = x (L.Qp.aux k) :=
  fixed_other (L := L) (src := L.d) h dq k

theorem Fixed.TQ {L : Layout p} (h : Fixed L.T x y) (k) : y (L.Qp.aux k) = x (L.Qp.aux k) :=
  fixed_other (L := L) (src := L.t) h tq k

theorem Fixed.TD {L : Layout p} (h : Fixed L.T x y) (k) : y (L.D.aux k) = x (L.D.aux k) :=
  fixed_other (L := L) (src := L.t) (B := posT) (C := posD) h (fun i j => (dt j i).symm) k

theorem Fixed.QT {L : Layout p} (h : Fixed L.Qp x y) (k) : y (L.T.aux k) = x (L.T.aux k) :=
  fixed_other (L := L) (src := L.j) (B := posQ) (C := posT) h (fun i j => (tq j i).symm) k

theorem Fixed.QD {L : Layout p} (h : Fixed L.Qp x y) (k) : y (L.D.aux k) = x (L.D.aux k) :=
  fixed_other (L := L) (src := L.j) (B := posQ) (C := posD) h (fun i j => (dq j i).symm) k

variable {v : Vec p}

theorem d_step (rad : 1 ≤ R) (bd : ScaleBounds.Bounded R x) (hu : x L.one = 1)
    (hd : x (L.D.aux 8) = 0) : step L R x = act (program L.D R) x := by
  change act (request L R) x = _
  rw [request,fork_eval _ rad bd hu (Or.inl hd),if_neg (by simp [hd])]

theorem t_step (rad : 1 ≤ R) (bd : ScaleBounds.Bounded R x) (hu : x L.one = 1)
    (hd : x (L.D.aux 8) = 1) (ht : x (L.T.aux 8) = 0) :
    step L R x = act (program L.T R) x := by
  change act (request L R) x = _
  rw [request,fork_eval _ rad bd hu (Or.inr hd),if_pos hd,
    fork_eval _ rad bd hu (Or.inl ht),if_neg (by simp [ht])]

theorem q_step (rad : 1 ≤ R) (bd : ScaleBounds.Bounded R x) (hu : x L.one = 1)
    (hd : x (L.D.aux 8) = 1) (ht : x (L.T.aux 8) = 1) :
    step L R x = act (core L.Qp (L.D.aux 1) R) x := by
  change act (request L R) x = _
  rw [request,fork_eval _ rad bd hu (Or.inr hd),if_pos hd,
    fork_eval _ rad bd hu (Or.inr ht),if_pos ht]

theorem view_keeps (b : Pins p) (v : Vec p) (k : ℕ) :
    Fixed b v (view b v .done [] k 0) :=
  fixed_fill _ _ _

theorem view_code (b : Pins p) (v : Vec p) (k : ℕ) :
    view b v .done [] k 0 (b.aux 1) = code k ∧ view b v .done [] k 0 (b.aux 8) = 1 := by
  simp [view,rack]

variable {d t j : ℕ}

theorem readD (h : Start L R v d t j) (rad : 1 ≤ R) :
    ∃ a ≤ limit d, Track L R v v a (view L.D v .done [] d 0) := by
  have zeros (i) : v (L.D.aux i) = 0 := h.blank _ (d0 i)
  obtain ⟨a,ht,k⟩ := from_g3 L.D v h.unit rad h.box d h.shift zeros
  refine ⟨a,ht,follow (P := L.D) (f := act (program L.D R)) k ?_⟩
  intro y g
  have f : Fixed L.D v y := g.2.2
  have u := (f.keepD.2 _ L.unitFree).trans h.unit
  have low : y (L.E 1) = 0 := (f.DQ 8).trans (h.blank _ (q0 8))
  exact ⟨⟨g.1,low,f.keepD⟩,d_step rad g.1 u g.2.1⟩

theorem readT (h : Start L R v d t j) (rad : 1 ≤ R) :
    let v₁ := view L.D v .done [] d 0
    ∃ b ≤ limit t, Track L R v v₁ b (view L.T v₁ .done [] t 0) := by
  intro v₁
  have f : Fixed L.D v v₁ := view_keeps _ _ _
  have zeros (i) : v₁ (L.T.aux i) = 0 := (f.DT i).trans (h.blank _ (t0 i))
  have hu : v₁ L.T.one = 1 := (f.keepD.2 _ L.unitFree).trans h.unit
  have box₁ := view_box L.D v .done [] d 0 rad h.box
  have stored := (f.keepD.2 _ L.tFree).trans h.precision
  obtain ⟨b,ht,k⟩ := from_g3 L.T v₁ hu rad box₁ t stored zeros
  refine ⟨b,ht,follow (P := L.T) (f := act (program L.T R)) k ?_⟩
  intro y g
  have fy : Fixed L.T v₁ y := g.2.2
  have keep := f.keepD.trans fy.keepT
  have u := (keep.2 _ L.unitFree).trans h.unit
  have low : y (L.E 1) = 0 := (fy.TQ 8).trans ((f.DQ 8).trans (h.blank _ (q0 8)))
  have high := (fy.TD 8).trans (view_code L.D v d).2
  exact ⟨⟨g.1,low,keep⟩,t_step rad g.1 u high g.2.1⟩

def prepared (L : Layout p) (v : Vec p) (d t : ℕ) :=
  view L.T (view L.D v .done [] d 0) .done [] t 0

def wordCost (d j : ℕ) := scans d j + (d+1) + 1

theorem runQ (h : Start L R v d t j) (rad : 1 ≤ R) (ok : j < 2^d) :
    let u := prepared L v d t
    Track L R v u (wordCost d j) (fill L.Qp u (cells (.done (padded d j)))) := by
  intro u
  let v₁ := view L.D v .done [] d 0
  have f : Fixed L.D v v₁ := view_keeps _ _ _
  have g : Fixed L.T v₁ u := view_keeps _ _ _
  have st := f.keepD.trans g.keepT
  have hu : u L.Qp.one = 1 := (st.2 _ L.unitFree).trans h.unit
  have hd := (g.TD 1).trans (view_code L.D v d).1
  have hj := (st.2 _ L.jFree).trans h.tally
  have bd : ScaleBounds.Bounded R u := view_box _ _ _ _ _ _ rad
    (view_box L.D v .done [] d 0 rad h.box)
  have zero (i) : u (L.Qp.aux i) = 0 := (g.TQ i).trans ((f.DQ i).trans (h.blank _ (q0 i)))
  have path := core_run L.Qp u hu rad bd (L.D.aux 1) d j hd hj ok zero
  refine follow (P := L.Qp) (f := act (core L.Qp (L.D.aux 1) R)) path ?_
  intro y a
  have fy : Fixed L.Qp u y := a.2.2
  have keep := st.trans fy.keepQ
  have unit := (keep.2 _ L.unitFree).trans h.unit
  have highD := (fy.QD 8).trans ((g.TD 8).trans (view_code L.D v d).2)
  have highT := (fy.QT 8).trans (view_code L.T v₁ t).2
  exact ⟨⟨a.1,a.2.1,keep⟩,q_step rad a.1 unit highD highT⟩

/-- A count of actual positions through one fixed group. The first
two terms use the individual scans returned by the physical parsers. -/
def budget (d t j : ℕ) := limit d + limit t + (j+4*d+3)

theorem linear_cost (d t j : ℕ) : budget d t j ≤ 11*(j+d+t+1) := by
  have a := Nat.log2_le_self d
  have b := Nat.log2_le_self t
  unfold budget limit
  omega

theorem cost_bound (d t j : ℕ) : budget d t j ≤ 12*(j+d+t+1)^2 := by
  apply (linear_cost d t j).trans
  nlinarith

/-- A postcondition on the very first completion of the physical group.
No internal registers, choice of wait times or supplied digit list
occur in the entry conditions. -/
def Result (L : Layout p) (R : ℚ) (v : Vec p) (d t j k : ℕ) :=
  let y := (step L R)^[k] v
  0 < k ∧ k ≤ budget d t j ∧
  ScaleBounds.Bounded R y ∧ Stable L v y ∧
  y L.one = 1 ∧ y (L.E 0) = 1 ∧ y (L.E 1) = 1 ∧
  y (L.E 2) = code t ∧ y (L.E 3) = encode (padded d j) ∧
  (∀ a < k, Good L R v ((step L R)^[a] v)) ∧
  (∀ a ≤ k, let z := (step L R)^[a] v
    ScaleBounds.Bounded R z ∧ Stable L v z ∧ z L.one = 1 ∧ z (L.E 0) = 1)

theorem Result.first_stop {k : ℕ} (h : Result L R v d t j k) :
    (∀ a < k, (step L R)^[a] v (L.E 1) = 0) ∧ (step L R)^[k] v (L.E 1) = 1 :=
  ⟨fun a ha => (h.2.2.2.2.2.2.2.2.2.1 a ha).2.1,h.2.2.2.2.2.2.1⟩

theorem Result.outputs {k : ℕ} (h : Result L R v d t j k) :
    (step L R)^[k] v (L.E 2) = code t ∧
    (step L R)^[k] v (L.E 3) = encode (padded d j) :=
  ⟨h.2.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2.2.1⟩

theorem from_saved (h : Start L R v d t j) (rad : 1 ≤ R) (ok : j < 2^d) :
    ∃ a b, a ≤ limit d ∧ b ≤ limit t ∧
      Result L R v d t j (wordCost d j + (b+a)) ∧
      (padded d j).length = d ∧ valueLE (padded d j) = j ∧
      reference 1 (padded d j) 0 = (j:ℝ) / 2^d := by
  obtain ⟨a,ha,ra⟩ := readD h rad
  obtain ⟨b,hb,rb⟩ := readT h rad
  have r := (ra.join rb).join (runQ h rad ok)
  let v₁ := view L.D v .done [] d 0
  let u := prepared L v d t
  let y := fill L.Qp u (cells (.done (padded d j)))
  have f : Fixed L.D v v₁ := view_keeps _ _ _
  have g : Fixed L.T v₁ u := view_keeps _ _ _
  have q : Fixed L.Qp u y := fixed_fill _ _ _
  have keep : Stable L v y := (f.keepD.trans g.keepT).trans q.keepQ
  have one := (keep.2 _ L.unitFree).trans h.unit
  have en := keep.1.trans h.enabled
  have ht : y (L.E 2) = code t := (q.QT 1).trans (view_code L.T v₁ t).1
  have fin : y (L.E 1) = 1 := fill_aux L.Qp u (cells (.done (padded d j))) 8
  have wd : y (L.E 3) = encode (padded d j) := fill_aux L.Qp u (cells (.done (padded d j))) 4
  have by₁ := view_box L.D v .done [] d 0 rad h.box
  have bu := view_box L.T v₁ .done [] t 0 rad by₁
  have by₂ : ScaleBounds.Bounded R y := fill_box L.Qp u rad bu _
  obtain ⟨len,digits⟩ := padded_spec d j ok
  refine ⟨a,b,ha,hb,?_,len,digits,value d j ok⟩
  unfold Result
  dsimp only
  have eq : (step L R)^[wordCost d j + (b+a)] v = y := r.1
  rw [eq]
  refine ⟨by unfold wordCost; omega,?_,by₂,keep,one,en,fin,ht,wd,r.2,?_⟩
  · have z := scan_bound d j
    unfold wordCost budget
    omega
  · intro i hi
    rcases hi.eq_or_lt with hi|hi
    · subst i
      rw [eq]
      exact ⟨by₂,keep,one,en⟩
    · obtain ⟨bb,_,ss⟩ := r.2 i hi
      exact ⟨bb,ss,(ss.2 _ L.unitFree).trans h.unit,ss.1.trans h.enabled⟩

theorem grid_request {n : ℕ} (h : Start L R v (gridBits n) t j)
    (rad : 1 ≤ R) (hj : j < n) :
    ∃ k, Result L R v (gridBits n) t j k ∧
      k ≤ 12*(j+gridBits n+t+1)^2 ∧
      (padded (gridBits n) j).length = gridBits n ∧
      reference 1 (padded (gridBits n) j) 0 = (j:ℝ) / (8 * queryGrid n) := by
  obtain ⟨a,b,_,_,r,len,_,mag⟩ := from_saved h rad (legal hj)
  have g : (2:ℝ)^gridBits n = 8 * queryGrid n := by exact_mod_cast grid_value n
  rw [g] at mag
  exact ⟨_,r,r.2.1.trans (cost_bound _ _ _),len,mag⟩

theorem single_request (h : Start L R v (gridBits 1) t 0) (rad : 1 ≤ R) :
    ∃ k, Result L R v (gridBits 1) t 0 k ∧
      (step L R)^[k] v (L.E 3) = encode [false,false,false] := by
  obtain ⟨k,g,_⟩ := grid_request h rad (by decide)
  refine ⟨k,g,?_⟩
  rw [← singleton.2]
  exact g.outputs.2

theorem zero_request (h : Start L R v 0 0 0) (rad : 1 ≤ R) :
    ∃ k, Result L R v 0 0 0 k ∧
      (step L R)^[k] v (L.E 2) = 0 ∧ (step L R)^[k] v (L.E 3) = 0 := by
  obtain ⟨a,b,_,_,r,_⟩ := from_saved h rad (by decide)
  refine ⟨_,r,r.outputs.1,?_⟩
  have nil : padded 0 0 = [] := by simp [padded]
  exact r.outputs.2.trans ((congrArg encode nil).trans (show encode [] = 0 from rfl))

/-- Any cell below E or from E+28 onward, including the selector
and the caller's 512-cell block, is unchanged through completion. -/
theorem Result.preserved {k : ℕ} (h : Result L R v d t j k) (E : ℕ)
    (block : ∀ i, (L.E i).val = E+i.val) (r : Fin p)
    (ext : r.val < E ∨ E+width ≤ r.val) (a : ℕ) (ha : a ≤ k) :
    (step L R)^[a] v r = v r := by
  have frameAt := h.2.2.2.2.2.2.2.2.2.2 a ha
  apply frameAt.2.1.2 r
  intro i e
  have hi := block i
  rw [e] at hi
  unfold width at ext
  omega

/-- Seventeen fixed leaves and sixteen binary selectors.
This is the group width before the Groups residual embedding. -/
theorem request_width (L : Layout p) (R : ℚ) :
    (request L R).1 = 32*p+102 := by
  simp only [request,program,core,fork,F4FixedFeedbackSchedule.SelectGroup.neuron_count]
  omega

end
end Coconut.E3RequestWord
