import Coconut.PostC7BudgetSetup

/-! N-G3-SETUP-TAPE, 145-R9. §§D.1, F.4–5, G.3–5.
Caller interface for the post-C.7 continuation. The fixed width is
a = 16 + C7R6StackTable.width (Q batch) 4 K, K = card Lane (20),
Q batch = card (Option batch.PC), independent of p, n, σ. Use the exported
a, g, rows, entry, step, run_spec below. The high bank starts at 16.
Start with only 0,1 set and signed, delimited MSB-first fields in 3..7
(p, padded n, V, σ, N). Repeatedly call Groups.run rows until slot 2.
On that very step 1 and the entire high bank are zero, 0 and 3..7
are intact, and 8..15 hold binary (3+clog₂ n), anchor, t, ta, k,
node and weight bits, and the grid power. Slot 4 is never scanned.
The zero-input bypass and embedding into the global layout belong to
the enclosing program.

Use entry_ports and done_ports for slot values, orbit_succ for each step,
ticks_prefix before the choice of σ and ticks_extra afterwards. All three
operations on the output bank (test, collect and reset) are inside rows. -/

namespace Coconut.G3SetupTape

open F4ReciprocalBitStream (valueLE)

def inc : List Bool → List Bool
  | [] => [true]
  | false :: w => true :: w
  | true :: w => false :: inc w

def dec : List Bool → List Bool
  | [] => []
  | true :: w => false :: w
  | false :: w => true :: dec w

theorem inc_val (w : List Bool) : valueLE (inc w) = valueLE w + 1 := by
  induction w with
  | nil => rfl
  | cons b w ih => cases b <;> simp [inc, valueLE, ih] <;> omega

theorem dec_val (w : List Bool) (h : 0 < valueLE w) : valueLE (dec w) = valueLE w - 1 := by
  induction w with
  | nil => simp [valueLE] at h
  | cons b w ih =>
    cases b with
    | true => simp [dec, valueLE]
    | false =>
      have hp : 0 < valueLE w := by rw [valueLE] at h; simp at h; omega
      simp [dec, valueLE, ih hp]; omega

theorem inc_len (w : List Bool) : (inc w).length ≤ w.length + 1 := by
  induction w with
  | nil => exact le_rfl
  | cons b w ih => cases b <;> simp [inc]; omega

theorem dec_len (w : List Bool) : (dec w).length = w.length := by
  induction w with
  | nil => rfl
  | cons b w ih => cases b <;> simp [dec, ih]

theorem value_bits (n : ℕ) : valueLE n.bits = n := by
  induction n using Nat.binaryRec' with
  | zero => simp [valueLE]
  | bit b m h ih =>
    rw [Nat.bits_append_bit m b h, valueLE, ih]
    cases b <;> simp [Nat.bit, Nat.add_comm]

private theorem trim_snoc (x : List Bool) (b : Bool) :
    (x ++ [b]).dropWhile (!·) =
      if x.dropWhile (!·) = [] then [b].dropWhile (!·) else x.dropWhile (!·) ++ [b] := by
  induction x with
  | nil => rfl
  | cons a x ih =>
    cases a with
    | false => exact ih
    | true => rfl

theorem trim_eq (w : List Bool) : w.reverse.dropWhile (!·) = (valueLE w).bits.reverse := by
  induction w with
  | nil => simp [valueLE]
  | cons b w ih =>
    rw [List.reverse_cons, trim_snoc, ih]
    by_cases h : valueLE w = 0
    · cases b <;> simp [valueLE, h]
    · have ne : (valueLE w).bits.reverse ≠ [] := by
        intro he
        have he' : (valueLE w).bits = [] := by simpa using congrArg List.reverse he
        apply h
        exact (value_bits _).symm.trans (congrArg valueLE he')
      have step : valueLE (b :: w) = Nat.bit b (valueLE w) := by
        cases b <;> simp [valueLE, Nat.bit, Nat.add_comm]
      rw [if_neg ne, step, Nat.bits_append_bit _ _ (fun e => (h e).elim), List.reverse_cons]

theorem bits_le (n k : ℕ) (h : n < 2^k) : n.bits.length ≤ k := by
  induction n using Nat.binaryRec' generalizing k with
  | zero => simp
  | bit b m hb ih =>
    rw [Nat.bits_append_bit m b hb, List.length_cons]
    cases k with
    | zero =>
      have hm : m = 0 := by cases b <;> simp [Nat.bit] at h; omega
      rw [hb hm, hm] at h
      exact False.elim ((by decide : ¬ Nat.bit true 0 < 2 ^ 0) h)
    | succ k =>
      apply Nat.succ_le_succ
      apply ih
      rw [Nat.pow_succ] at h
      cases b <;> simp [Nat.bit] at h <;> omega

theorem bits_clog (n : ℕ) (h : 0 < n) : (n-1).bits.length = Nat.clog 2 n := by
  apply Nat.le_antisymm
  · apply bits_le
    have hn := Nat.le_pow_clog (by decide : 1 < 2) n
    omega
  · apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
    have ht := F4ReciprocalBitStream.valueLE_lt_pow (n-1).bits
    rw [value_bits] at ht
    omega

end Coconut.G3SetupTape

namespace Coconut.G3SetupTape
open F4ReciprocalBitStream (Glyph recordBit valueLE frame)
open C7R6StackTable (Act)
set_option maxRecDepth 8000
set_option maxHeartbeats 1000000

inductive Lane
  | x | y | z | s | r | e | b | t | u | src (i : Fin 3) | dst (i : Fin 8)
  deriving Fintype, DecidableEq

structure Mem (α : Type) where
  x : α
  y : α
  z : α
  s : α
  r : α
  e : α
  b : α
  t : α
  u : α
  src : Fin 3 → α
  dst : Fin 8 → α

def Mem.get {α} (m : Mem α) : Lane → α
  | .x => m.x | .y => m.y | .z => m.z | .s => m.s | .r => m.r
  | .e => m.e | .b => m.b | .t => m.t | .u => m.u
  | .src i => m.src i | .dst i => m.dst i

def tab {α} (f : Lane → α) : Mem α :=
  ⟨f .x, f .y, f .z, f .s, f .r, f .e, f .b, f .t, f .u,
   fun i => f (.src i), fun i => f (.dst i)⟩

theorem tab_get {α} (f : Lane → α) (i : Lane) : (tab f).get i = f i := by cases i <;> rfl

abbrev Tape := List Glyph
abbrev S := Mem Tape
abbrev H := Mem (Option Glyph)
abbrev M := Mem (Act 4)
def hold : M := tab fun _ => .keep
def see (m : S) := tab fun i => (m.get i).head?
def put (d : M) (m : S) := tab fun i => (d.get i).apply (m.get i)
theorem put_hold (m : S) : put hold m = m := rfl

/-- A finite table with one return edge, represented by none. -/
structure Code where
  PC : Type
  fin : Fintype PC
  start : PC
  tick : PC → H → Option PC × M

instance (A : Code) : Fintype A.PC := A.fin
inductive Path (A : Code) : Option A.PC → S → S → ℕ → Prop where
  | fin (s : S) : Path A none s s 0
  | more {i : A.PC} {s t : S} {j : Option A.PC} {d : M} {k : ℕ}
      (e : A.tick i (see s) = (j,d)) (r : Path A j (put d s) t k) :
      Path A (some i) s t (k+1)

def Ex (A : Code) (s t : S) (n : ℕ) := ∃ k ≤ n, Path A (some A.start) s t k
theorem Ex.le {A s t n m} (p : Ex A s t n) (h : n ≤ m) : Ex A s t m :=
  let ⟨k,hk,r⟩ := p; ⟨k,hk.trans h,r⟩

def jump {α β : Type} (f : α → β) (e : Option β) (a : Option α) : Option β :=
  a.elim e (fun x => some (f x))

theorem Path.map {A B : Code} (f : A.PC → B.PC) (e : Option B.PC)
    (ok : ∀ i h, B.tick (f i) h = ((A.tick i h).map (jump f e) id))
    {i s t n} (p : Path A i s t n) {z m} (tail : Path B e t z m) :
    Path B (jump f e i) s z (m+n) := by
  induction p with
  | fin => exact tail
  | @more i s t j d k h r ih =>
    rw [← Nat.add_assoc]
    exact .more ((ok i (see s)).trans (by rw [h]; rfl)) (ih tail)

def op (f : H → M) : Code :=
  ⟨Unit, inferInstance, (), fun _ h => (none, f h)⟩

theorem act (f : H → M) (s : S) : Ex (op f) s (put (f (see s)) s) 1 :=
  ⟨1,le_rfl,.more rfl (.fin _)⟩

def seqC (A B : Code) : Code :=
  ⟨A.PC ⊕ B.PC, inferInstance, .inl A.start, fun i h =>
    match i with
    | .inl j => (A.tick j h).map (jump Sum.inl (some (.inr B.start))) id
    | .inr j => (B.tick j h).map (jump Sum.inr none) id⟩

local infixr:60 " >>>ₜ " => seqC
theorem Ex.thenC {A B s t u n m} (p : Ex A s t n) (q : Ex B t u m) :
    Ex (A >>>ₜ B) s u (n+m) := by
  obtain ⟨a,ha,pa⟩ := p
  obtain ⟨b,hb,pb⟩ := q
  refine ⟨0+b+a, by omega, ?_⟩
  have r := Path.map (B:=A >>>ₜ B) Sum.inr none (fun _ _ => rfl) pb (.fin _)
  exact Path.map (B:=A >>>ₜ B) Sum.inl (some (.inr B.start)) (fun _ _ => rfl) pa r

def condC (f : H → Bool) (A B : Code) : Code :=
  ⟨Option (A.PC ⊕ B.PC), inferInstance, none, fun i h =>
    match i with
    | none => (some (some (if f h then .inl A.start else .inr B.start)), hold)
    | some (.inl j) => (A.tick j h).map (jump (some ∘ Sum.inl) none) id
    | some (.inr j) => (B.tick j h).map (jump (some ∘ Sum.inr) none) id⟩

theorem leftC {f : H → Bool} {A B s t n} (h : f (see s) = true) (p : Ex A s t n) :
    Ex (condC f A B) s t (n+1) := by
  obtain ⟨a,ha,r⟩ := p
  refine ⟨0+a+1,by omega,.more (j:=some (some (.inl A.start))) (d:=hold) ?_ ?_⟩
  · simp [condC,h]
  · exact Path.map (B:=condC f A B) (some ∘ Sum.inl) none (fun _ _ => rfl) r (.fin _)

theorem rightC {f : H → Bool} {A B s t n} (h : f (see s) = false) (p : Ex B s t n) :
    Ex (condC f A B) s t (n+1) := by
  obtain ⟨a,ha,r⟩ := p
  refine ⟨0+a+1,by omega,.more (j:=some (some (.inr B.start))) (d:=hold) ?_ ?_⟩
  · simp [condC,h]
  · exact Path.map (B:=condC f A B) (some ∘ Sum.inr) none (fun _ _ => rfl) r (.fin _)

def loop (f : H → Bool) (A : Code) : Code :=
  ⟨Option A.PC, inferInstance, none, fun i h =>
    match i with
    | none => (if f h then some (some A.start) else none, hold)
    | some j => (A.tick j h).map (jump some (some none)) id⟩

theorem stop {f : H → Bool} {A s} (h : f (see s) = false) :
    Ex (loop f A) s s 1 := by
  refine ⟨1,le_rfl,.more (j:=none) (d:=hold) ?_ (.fin _)⟩
  simp [loop,h]

theorem go {f : H → Bool} {A s t u n m} (h : f (see s) = true) (p : Ex A s t n)
    (q : Ex (loop f A) t u m) : Ex (loop f A) s u (n+m+1) := by
  obtain ⟨a,ha,pa⟩ := p
  obtain ⟨b,hb,pb⟩ := q
  refine ⟨b+a+1,by omega,.more (j:=some (some A.start)) (d:=hold) ?_ ?_⟩
  · simp [loop,h]
  · exact Path.map (B:=loop f A) some (some none) (fun _ _ => rfl) pa pb

end Coconut.G3SetupTape

namespace Coconut.G3SetupTape

open LoaderPrefixBudget CaptureAnchorPrecision DecodePrecisionSchedule ParameterEvaluationPrecision

/-- Only the canonical p, V and N tapes are used by the expressions.
The possibly padded length tape does not participate in the computation. -/
inductive E where
  | inp (i : Fin 3)
  | lit (m : ℕ)
  | succ (u : E)
  | pred (u : E)
  | clog (u : E)
  | mul (u v : E)
  | pow (u v : E)
  | ite0 (u v w : E)

namespace E

def val (ρ : Fin 3 → ℕ) : E → ℕ
  | .inp i => ρ i
  | .lit m => m
  | .succ u => val ρ u + 1
  | .pred u => val ρ u - 1
  | .clog u => Nat.clog 2 (val ρ u)
  | .mul u v => val ρ u * val ρ v
  | .pow u v => val ρ u ^ val ρ v
  | .ite0 u v w => if val ρ u = 0 then val ρ v else val ρ w

def wid (ρ : Fin 3 → ℕ) : E → ℕ
  | .inp i => (ρ i).bits.length
  | .lit m => m.bits.length
  | .succ u => wid ρ u + 1
  | .pred u => wid ρ u
  | .clog u => wid ρ u
  | .mul u v => wid ρ u + wid ρ v
  | .pow u v => (wid ρ u + 1) * (val ρ v + 1) + wid ρ v
  | .ite0 u v w => wid ρ u + wid ρ v + wid ρ w

/-- Eight fixed programs in the order of slots 8 through 15. -/
def expr (i : Fin 8) : E :=
  let p := inp 0
  let V := inp 1
  let N := inp 2
  let n := pred (pred N)
  let grid := clog n
  let anchor := mul (mul (lit 48) (pow p (lit 3))) (pow V (lit 2))
  let fifth := pow N (lit 5)
  let vand := pow (mul (mul (lit 1280) p) fifth) (pred n)
  let coeff := mul (mul (lit 3) n) vand
  let tol := mul (lit 64) (pow (lit 4) n)
  let query := mul (mul (lit 8) (succ coeff)) tol
  let ta := clog (mul (mul (lit 4) n) tol)
  let scale := mul (mul (lit 4) n) (succ coeff)
  let gap := mul (lit 4) (mul (mul (lit 640) p) fifth)
  let theta := pow (lit 2) ta
  let err := mul (mul (mul (lit 640) (pow n (lit 2))) (pow gap (succ n))) theta
  let weight := mul (mul (mul (lit 192) n) (succ vand)) theta
  match i.val with
  | 0 => succ (succ (succ grid))
  | 1 => clog anchor
  | 2 => clog query
  | 3 => ta
  | 4 => clog scale
  | 5 => clog (ite0 (pred n) gap err)
  | 6 => clog weight
  | _ => pow (lit 2) grid

end E

def env (p n σ : ℕ) (i : Fin 3) : ℕ :=
  match i.val with
  | 0 => p
  | 1 => positionBudget (n+2) σ
  | _ => n+2

def output (p n σ : ℕ) (i : Fin 8) : ℕ :=
  match i.val with
  | 0 => 3 + Nat.clog 2 n
  | 1 => anchorBits p (positionBudget (n+2) σ)
  | 2 => queryBits p n
  | 3 => coefficientBits n
  | 4 => accumulatorBits p n
  | 5 => nodeBits p n
  | 6 => weightBits p n
  | _ => 2^(Nat.clog 2 n)

def limit (p n σ : ℕ) : ℕ := 1024 * ((1+p) * (n+2)^2 + σ)

private theorem node_choice (p n : ℕ) (hp : 0 < p) (hn : 0 < n) :
    (if n-1 = 0 then gapThreshold p n else nodeErrorThreshold p n) = nodeThreshold p n := by
  have hg : 0 < gapThreshold p n := by
    unfold gapThreshold spacingDenominator
    positivity
  have hg' : gapThreshold p n ≤ (gapThreshold p n)^(n+1) := by
    simpa only [pow_one] using Nat.pow_le_pow_right hg (show 1 ≤ n+1 by omega)
  have h : gapThreshold p n ≤ nodeErrorThreshold p n := by
    unfold nodeErrorThreshold
    exact (hg'.trans (Nat.le_mul_of_pos_left _ (by positivity : 0 < 640*n^2))).trans
      (Nat.le_mul_of_pos_right _ (by positivity))
  unfold nodeThreshold
  by_cases e : n = 1
  · rw [if_pos (by omega), if_pos e]
  · rw [if_neg (by omega), if_neg e, max_eq_right h]

set_option maxRecDepth 6000 in
set_option maxHeartbeats 800000 in
theorem expr_val (p n σ : ℕ) (hp : 0 < p) (hn : 0 < n) (i : Fin 8) :
    (E.expr i).val (env p n σ) = output p n σ i := by
  fin_cases i
  · exact Nat.add_comm (Nat.clog 2 n) 3
  · rfl
  · rfl
  · rfl
  · rfl
  · exact congrArg (Nat.clog 2) (node_choice p n hp hn)
  · rfl
  · rfl

namespace ExprBound

private theorem bitsW {x b : ℕ} (hx : x ≤ 2^b) : x.bits.length ≤ b+1 := by
  by_cases hz : x = 0
  · simp [hz]
  have h := ConstantParserPrefixCost.binary_length x
  simp only [ConstantParserPrefixCost.binary, if_neg hz, List.length_reverse] at h
  rw [h, Nat.log2_eq_log_two]
  exact Nat.add_le_add_right ((Nat.log_le_clog _ _).trans
    ((Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr hx)) 1

private theorem ta_le (n : ℕ) : coefficientBits n ≤ 8 + 3*n := by
  apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
  calc
    coefficientThreshold n = 2^8 * n * (2^2)^n := by
      change 4*n*(64*4^n) = 256*n*4^n
      ring
    _ ≤ 2^8 * 2^n * (2^2)^n := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le)
    _ = 2^(8 + 3*n) := by
      rw [← Nat.pow_mul, ← Nat.pow_add, ← Nat.pow_add, show 8+n+2*n = 8+3*n by omega]

variable {ρ : Fin 3 → ℕ} {u v w : E} {a b c k : ℕ}

private theorem litW (ρ : Fin 3 → ℕ) (m : ℕ) (h : m ≤ 2^11) :
    (E.lit m).wid ρ ≤ 12 := bitsW h

private theorem incW (h : u.wid ρ ≤ a) : (E.succ u).wid ρ ≤ a+1 :=
  Nat.add_le_add_right h 1

private theorem decW (h : u.wid ρ ≤ a) : (E.pred u).wid ρ ≤ a := h

private theorem logW (h : u.wid ρ ≤ a) : (E.clog u).wid ρ ≤ a := h

private theorem prodW (h : u.wid ρ ≤ a) (j : v.wid ρ ≤ b) :
    (E.mul u v).wid ρ ≤ a+b := Nat.add_le_add h j

private theorem powerW (h : u.wid ρ ≤ a) (j : v.wid ρ ≤ b) (l : v.val ρ ≤ k) :
    (E.pow u v).wid ρ ≤ (a+1)*(k+1)+b :=
  Nat.add_le_add (Nat.mul_le_mul (Nat.add_le_add_right h 1) (Nat.add_le_add_right l 1)) j

private theorem condW (h : u.wid ρ ≤ a) (j : v.wid ρ ≤ b) (l : w.wid ρ ≤ c) :
    (E.ite0 u v w).wid ρ ≤ a+b+c := Nat.add_le_add (Nat.add_le_add h j) l

end ExprBound

open ExprBound in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2400000 in
theorem expr_wid (p n σ : ℕ) (hp : 0 < p) (hn : 0 < n) (i : Fin 8) :
    (E.expr i).wid (env p n σ) ≤ limit p n σ := by
  let ρ := env p n σ
  have hP : (E.inp 0).wid ρ ≤ 2*p :=
    (bitsW (x := p) Nat.lt_two_pow_self.le).trans (by omega)
  have hV : (E.inp 1).wid ρ ≤ σ+(n+2)*9+1 := by
    apply bitsW (x := positionBudget (n+2) σ) (b := σ+(n+2)*9)
    rw [positionBudget, Nat.pow_add, Nat.pow_mul]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left Nat.lt_two_pow_self.le 9)
  have hN : (E.inp 2).wid ρ ≤ 4*n :=
    (bitsW (x := n+2) Nat.lt_two_pow_self.le).trans (by omega)
  have h := decW (decW hN)
  have grid := logW h
  have two := litW ρ 2 (by decide)
  have three := litW ρ 3 (by decide)
  have four := litW ρ 4 (by decide)
  have anchor := logW (prodW (prodW (litW ρ 48 (by decide))
    (powerW hP three (le_refl 3))) (powerW hV two (le_refl 2)))
  have fifth := powerW hN (litW ρ 5 (by decide)) (le_refl 5)
  have vand := powerW (prodW (prodW (litW ρ 1280 (by decide)) hP) fifth)
    (decW h) (Nat.sub_le n 1)
  have coeff := incW (prodW (prodW three h) vand)
  have tol := prodW (litW ρ 64 (by decide)) (powerW four h (le_refl n))
  have query := logW (prodW (prodW (litW ρ 8 (by decide)) coeff) tol)
  have ta := logW (prodW (prodW four h) tol)
  have scale := logW (prodW (prodW four h) coeff)
  have c := litW ρ 640 (by decide)
  have gap := prodW four (prodW (prodW c hP) fifth)
  have theta := powerW two ta (ta_le n)
  have err := prodW (prodW (prodW c (powerW h two (le_refl 2)))
    (powerW gap (incW h) (le_refl (n+1)))) theta
  have node := logW (condW (decW h) gap err)
  have weight := logW (prodW (prodW (prodW (litW ρ 192 (by decide)) h) (incW vand)) theta)
  have gridPow := powerW two grid
    ((Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr (Nat.lt_two_pow_self.le : n ≤ 2^n))
  fin_cases i
  · apply (incW (incW (incW grid))).trans
    unfold limit
    ring_nf
    omega
  · apply anchor.trans
    unfold limit
    ring_nf
    omega
  · apply query.trans
    unfold limit
    ring_nf
    omega
  · apply ta.trans
    unfold limit
    ring_nf
    omega
  · apply scale.trans
    unfold limit
    ring_nf
    omega
  · apply node.trans
    unfold limit
    ring_nf
    omega
  · apply weight.trans
    unfold limit
    ring_nf
    omega
  · apply gridPow.trans
    unfold limit
    ring_nf
    omega

end Coconut.G3SetupTape

namespace Coconut.G3SetupTape

open F4ReciprocalBitStream (Glyph recordBit valueLE)
open C7R6StackTable (Act)
open C7R6Multiplier (Bank Ctrl Op Local cfg next rules five)

def digs (x : List Bool) := x.map recordBit

private def mulRead (v : Option Glyph) : Option Bool :=
  v.map fun a => decide (a = 1)

private def mulHeads (h : H) : Bank → Option Bool :=
  five (mulRead h.x) (mulRead h.y) (mulRead h.z) (mulRead h.s) (mulRead h.r)

private def mulAct : Op → Act 4
  | .keep => .keep
  | .pop => .pop
  | .push b => .push (recordBit b)

private def mulMoves (f : Bank → Op) : M :=
  {hold with x := mulAct (f .x), y := mulAct (f .y), z := mulAct (f .z),
             s := mulAct (f .saved), r := mulAct (f .rev)}

private def mulOut : Option (Ctrl × (Bank → Op)) → Option Ctrl × M
  | none => (none, hold)
  | some (p,f) => (some p, mulMoves f)

/-- The multiplier sees only the five stack tops. Its halt costs one return edge. -/
def mulC : Code :=
  ⟨Ctrl, inferInstance, .select, fun i h => mulOut (rules i (mulHeads h))⟩

private def mulState (m : S) (a : Local) : S :=
  {m with x := digs (a.cell .x), y := digs (a.cell .y), z := digs (a.cell .z),
          s := digs (a.cell .saved), r := digs (a.cell .rev)}

private theorem mul_read (w : List Bool) : mulRead (digs w).head? = w.head? := by
  cases w with
  | nil => rfl
  | cons b w => cases b <;> rfl

private theorem mul_heads (m : S) (a : Local) :
    mulHeads (see (mulState m a)) = fun j => (a.cell j).head? := by
  funext j
  cases j <;> exact mul_read _

private theorem mul_apply (o : Op) (w : List Bool) :
    (mulAct o).apply (digs w) = digs (C7R6Multiplier.applyOp o w) := by
  cases o <;> cases w <;> rfl

private theorem mul_put (m : S) (a : Local) (pc : Ctrl) (f : Bank → Op) :
    put (mulMoves f) (mulState m a) =
      mulState m ⟨pc, fun j => C7R6Multiplier.applyOp (f j) (a.cell j)⟩ := by
  simp only [put, mulMoves, mulState, tab, Mem.get, mul_apply]; rfl

private theorem mul_done (m : S) (a : Local) (h : a.ctl = .done) :
    Path mulC (some a.ctl) (mulState m a) (mulState m a) 1 := by
  rw [h]
  exact .more (j := none) (d := hold) rfl (.fin _)

/-- Transport the local iteration to a path. Even if the iteration stutters
at a halt, the path returns immediately and takes at most one extra tick. -/
private theorem mul_path (m : S) (t : ℕ) (a z : Local) (last : z.ctl = .done)
    (he : next^[t] a = z) :
    ∃ k ≤ t+1, Path mulC (some a.ctl) (mulState m a) (mulState m z) k := by
  induction t generalizing a with
  | zero =>
    change a = z at he
    subst a
    exact ⟨1, le_rfl, mul_done m z last⟩
  | succ t ih =>
    cases hr : rules a.ctl (fun j => (a.cell j).head?) with
    | none =>
      have frozen : next a = a := by rw [next, hr]
      rw [Function.iterate_fixed frozen] at he
      subst a
      exact ⟨1, by omega, mul_done m z last⟩
    | some r =>
      obtain ⟨pc,f⟩ := r
      rw [Function.iterate_succ_apply] at he
      obtain ⟨k,hk,p⟩ := ih (next a) he
      refine ⟨k+1, by omega, .more (j := some pc) (d := mulMoves f) ?_ ?_⟩
      · change mulOut (rules a.ctl (mulHeads (see (mulState m a)))) = _
        rw [mul_heads, hr]; rfl
      · rw [next, hr] at p
        rw [mul_put m a pc f]
        exact p

private theorem mul_inj {q k : ℕ} (l : Ctrl ↪ Fin q) (t : Bool ↪ Fin 4)
    (d : Bank ↪ Fin k) (a b : Local)
    (he : C7R6Multiplier.embed l t d (fun _ => []) a =
      C7R6Multiplier.embed l t d (fun _ => []) b) : a = b := by
  have hp : a.ctl = b.ctl := l.injective (congrArg (·.pc) he)
  have hc : a.cell = b.cell := by
    funext j
    have e := congrArg (fun y => y.stacks (d j)) he
    simp only [C7R6Multiplier.embed, C7R6Multiplier.overlay_at] at e
    exact List.map_injective_iff.mpr t.injective e
  cases a; cases b; simp_all

theorem mulC_ex (m : S) (x y : List Bool) :
    ∃ w : List Bool, w.length ≤ x.length+y.length ∧
      valueLE w = valueLE x * valueLE y ∧
      Ex mulC {m with x := digs x, y := digs y, z := [], s := [], r := []}
        {m with x := [], y := [], z := digs w, s := [], r := []}
        (6*(x.length+y.length+2)^2) := by
  let l := (Fintype.equivFin Ctrl).toEmbedding
  let d := (Fintype.equivFin Bank).toEmbedding
  let τ : Bool ↪ Fin 4 := ⟨recordBit, by intro b c; cases b <;> cases c <;> decide⟩
  let prior := fun _ : Fin (Fintype.card Bank) => ([] : Tape)
  obtain ⟨t,w,ht,hw,hv,_,out,_⟩ := C7R6Multiplier.multiply l τ d prior x y
  rw [C7R6Multiplier.run_eq] at out
  have he : next^[t] (cfg .select x y [] [] []) = cfg .done [] [] w [] [] :=
    mul_inj l τ d _ _ out
  obtain ⟨k,hk,path⟩ := mul_path m t (cfg .select x y [] [] []) (cfg .done [] [] w [] []) rfl he
  refine ⟨w, hw, hv, k, hk.trans ?_, path⟩
  unfold C7R6Multiplier.bound at ht
  nlinarith

end Coconut.G3SetupTape

namespace Coconut.G3SetupTape
open F4ReciprocalBitStream (Glyph recordBit valueLE frame)
set_option maxRecDepth 8000
set_option maxHeartbeats 1200000
local infixr:60 " >>>ₜ " => seqC
/-- Reusable transfer loops. A delimiter stops a read before the next saved
operand. Two targets implement a copy in the same head traversal. -/
inductive Port | x | y | z | r | b | e | t | u | src (i : Fin 3) | dst (i : Fin 8)
  deriving DecidableEq

def Port.atM {α} (p : Port) (m : Mem α) : α :=
  match p with
  | .x => m.x | .y => m.y | .z => m.z | .r => m.r | .b => m.b | .e => m.e
  | .t => m.t | .u => m.u | .src i => m.src i | .dst i => m.dst i

def Port.write {α} (p : Port) (v : α) (m : Mem α) : Mem α :=
  match p with
  | .x => {m with x:=v} | .y => {m with y:=v} | .z => {m with z:=v}
  | .r => {m with r:=v} | .b => {m with b:=v} | .e => {m with e:=v}
  | .t => {m with t:=v} | .u => {m with u:=v}
  | .src i => {m with src:=Function.update m.src i v}
  | .dst i => {m with dst:=Function.update m.dst i v}

def isDigit (b : Option Glyph) := b.isSome && b != some 3
def move (p q : Port) : Code :=
  loop (fun h => isDigit (p.atM h)) (op fun h =>
    q.write (.push ((p.atM h).getD 0)) (p.write .pop hold))

def erase (p : Port) : Code :=
  loop (fun h => (p.atM h).isSome) (op fun _ => p.write .pop hold)

def shave (p : Port) : Code :=
  loop (fun h => p.atM h == some 0) (op fun _ => p.write .pop hold)

theorem digs_rev (a b : List Bool) : digs (a.reverse ++ b) = (digs a).reverse ++ digs b := by
  simp [digs]

theorem digs_cons (a : Bool) (b : List Bool) : digs (a::b) = recordBit a :: digs b := rfl

theorem dig_step (a : Bool) (w : Tape) : isDigit (recordBit a :: w).head? = true := by
  cases a <;> rfl

theorem Ex.link {A B C : Code} {s t u v : S} {p q r : ℕ}
    (h : Ex A s t p) (g : Ex B t u q) (e : Ex C u v r) :
    Ex (A >>>ₜ B >>>ₜ C) s v (p+(q+r)) := h.thenC (g.thenC e)

theorem erase_ex (m : S) (w : Tape) :
    Ex (erase .x) {m with x:=w} {m with x:=[]} (2*w.length+1) := by
  induction w with
  | nil => exact stop rfl
  | cons a w ih =>
    simp only [List.length_cons]
    exact (go (f:=fun h => h.x.isSome) (s:={m with x:=a::w}) rfl
      (act (fun _ => {hold with x:=.pop}) _) ih).le (by omega)

theorem move_ex (p q : Port) (m : Tape → Tape → S)
    (read : ∀ a b, p.atM (see (m a b)) = a.head?)
    (write : ∀ a b d, put (q.write (.push d) (p.write .pop hold)) (m (d::a) b) =
        m a (d::b)) (a : List Bool) (b c : Tape) (hc : isDigit c.head? = false) :
    Ex (move p q) (m (digs a ++ c) b) (m c (digs a.reverse ++ b)) (2*a.length+1) := by
  induction a generalizing b with
  | nil => apply stop; simp only [read]; exact hc
  | cons d a ih =>
    rw [List.reverse_cons,show digs (a.reverse ++ [d]) = digs a.reverse ++ [recordBit d] from List.map_append, List.append_assoc]
    have one := act (fun h => q.write (.push ((p.atM h).getD 0)) (p.write .pop hold))
      (m (digs (d::a) ++ c) b)
    simp only [read] at one
    change Ex _ _ (put (q.write (.push (recordBit d)) (p.write .pop hold))
       (m (recordBit d :: (digs a ++ c)) b)) _ at one
    rw [write] at one
    exact (go (f:=fun h => isDigit (p.atM h)) (by simp only [read]; cases d <;> rfl)
      one (ih (recordBit d::b))).le (by simp; omega)

theorem flip_ex (p q : Port) (m : Tape → Tape → S)
    (read : ∀ a b, p.atM (see (m a b)) = a.head?)
    (write : ∀ a b d, put (q.write (.push d) (p.write .pop hold)) (m (d::a) b) =
        m a (d::b)) (a : List Bool) (b : Tape := []) :
    Ex (move p q) (m (digs a) b) (m [] (digs a.reverse ++ b)) (2*a.length+1) := by
  simpa using move_ex p q m read write a b [] rfl

theorem drop_ex (p : Port) (m : Tape → S)
    (read : ∀ a, p.atM (see (m a)) = a.head?)
    (write : ∀ a, put (p.write .pop hold) (m (0::a)) = m a) (a : List Bool) :
    Ex (shave p) (m (digs a)) (m (digs (a.dropWhile (!·)))) (2*a.length+1) := by
  induction a with
  | nil => apply stop; rw [read]; rfl
  | cons d a ih =>
    cases d with
    | true => exact (stop (A:=op fun _ => p.write .pop hold)
        (s:=m (digs (true::a))) (f:=fun h => p.atM h == some 0)
        (by simp only [read]; rfl)).le (by omega)
    | false =>
      have one := act (fun _ => p.write .pop hold) (m (0::digs a))
      rw [write] at one
      exact (go (f:=fun h => p.atM h == some 0) (by simp only [read]; rfl) one ih).le
        (by simp; omega)
end Coconut.G3SetupTape

namespace Coconut.G3SetupTape
open F4ReciprocalBitStream (Glyph recordBit valueLE frame)
set_option maxRecDepth 8000
set_option maxHeartbeats 1200000
local infixr:60 " >>>ₜ " => seqC

/-- Both the expression register and the exponent counter have an
independent borrow loop. r holds the digits traversed by the carry. -/
inductive Which | val | exp

def loc : Which → Port | .val => .x | .exp => .e
def pairAt (a : Which) (m : S) (w r : Tape) : S :=
  (loc a).write w {m with r:=r}

def cut (a : Which) : Code :=
  move (loc a) .r >>>ₜ shave .r >>>ₜ move .r (loc a)

theorem cut_ex (a : Which) (m : S) (w : List Bool) :
    Ex (cut a) (pairAt a m (digs w) []) (pairAt a m (digs (valueLE w).bits) [])
      (6*w.length+3) := by
  have u := flip_ex (loc a) .r (pairAt a m) (by cases a <;> intros <;> rfl)
     (by cases a <;> intros <;> rfl) w []
  have v := drop_ex .r (pairAt a m []) (by cases a <;> intros <;> rfl)
    (by cases a <;> intros <;> rfl) w.reverse
  rw [trim_eq] at v
  have z := flip_ex .r (loc a) (fun r b => pairAt a m b r)
    (by cases a <;> intros <;> rfl) (by cases a <;> intros <;> rfl) (valueLE w).bits.reverse []
  simp only [List.append_nil,List.length_reverse,List.reverse_reverse] at u v z
  exact (u.link v z).le (by have := bits_le _ _ (F4ReciprocalBitStream.valueLE_lt_pow w); omega)

def sameBit (p : Port) (b : Bool) (h : H) := p.atM h == some (recordBit b)
def slideBit (p : Port) (b : Bool) (_ : H) :=
  p.write .pop {hold with r:=.push (recordBit (!b))}
def edgeBit (p : Port) (b : Bool) (h : H) :=
  p.write (if (p.atM h).isSome || b then .replace (recordBit b) else .keep) hold

def carry (a : Which) (b : Bool) := loop (sameBit (loc a) b) (op (slideBit (loc a) b))
def adjust (a : Which) (b : Bool) :=
  (carry a b >>>ₜ op (edgeBit (loc a) b)) >>>ₜ move .r (loc a)

def edited (b : Bool) (w : List Bool) := if b then inc w else dec w

theorem carry_split (a : Which) (b : Bool) (m : S) (w v : List Bool) :
    ∃ (q y : List Bool), q.length ≤ w.length+v.length ∧
      Ex (carry a b >>>ₜ op (edgeBit (loc a) b)) (pairAt a m (digs w) (digs v))
        (pairAt a m (digs y) (digs q)) (2*w.length+2) ∧
      q.reverse ++ y = v.reverse ++ edited b w := by
  induction w generalizing v with
  | nil =>
    refine ⟨v,edited b [],by simp,?_,rfl⟩
    have h : sameBit (loc a) b (see (pairAt a m (digs []) (digs v))) = false := by
      cases a <;> rfl
    apply Ex.thenC (n:=1) (m:=1) (stop h)
    cases a <;> cases b <;> exact act _ _
  | cons d w ih =>
    by_cases he : d=b
    · subst d
      obtain ⟨q,y,hq,⟨k,hk,p⟩,eq⟩ := ih ((!b)::v)
      refine ⟨q,y,by simp at hq ⊢; omega,⟨k+2,by simp; omega,?_⟩,?_⟩
      · let A := carry a b >>>ₜ op (edgeBit (loc a) b)
        let z := pairAt a m (digs (b::w)) (digs v)
        have h : sameBit (loc a) b (see z) = true := by cases a <;> cases b <;> rfl
        have st : put (slideBit (loc a) b (see z)) z = pairAt a m (digs w) (digs ((!b)::v)) := by
          cases a <;> rfl
        have more : Path A (some A.start) z (pairAt a m (digs y) (digs q)) (k+2) := by
          refine .more (j:=some (Sum.inl (some ()) : Option Unit ⊕ Unit)) (d:=hold) ?_ ?_
          · simp [A, seqC, carry, loop, h, jump, op]
          · refine .more (j:=some A.start) (d:=slideBit (loc a) b (see z)) rfl ?_
            rw [put_hold,st]
            exact p
        exact more
      · rw [eq, List.reverse_cons,List.append_assoc]
        cases b <;> rfl
    · refine ⟨v,b::w,by simp,?_,by cases b <;> cases d <;> first | rfl | contradiction⟩
      have h : sameBit (loc a) b (see (pairAt a m (digs (d::w)) (digs v))) = false := by
        cases a <;> cases b <;> cases d <;> first | rfl | contradiction
      refine (Ex.thenC (m:=1) (A:=carry a b) (B:=op (edgeBit (loc a) b)) (stop h) ?_).le ?_
      · cases a <;> exact act _ _
      · omega

theorem adjust_ex (a : Which) (b : Bool) (m : S) (w : List Bool) :
    Ex ((carry a b >>>ₜ op (edgeBit (loc a) b)) >>>ₜ move .r (loc a))
      (pairAt a m (digs w) []) (pairAt a m (digs (edited b w)) []) (4*w.length+3) := by
  obtain ⟨q,y,hq,r,eq⟩ := carry_split a b m w []
  have t := flip_ex .r (loc a) (fun r z => pairAt a m z r)
    (by cases a <;> intros <;> rfl) (by cases a <;> intros <;> rfl) q (digs y)
  rw [← show digs (q.reverse ++ y) = digs q.reverse ++ digs y from List.map_append,eq] at t
  exact (r.thenC t).le (by simp at hq; omega)
end Coconut.G3SetupTape

namespace Coconut.G3SetupTape
open F4ReciprocalBitStream (Glyph recordBit valueLE frame)
set_option maxRecDepth 8000
set_option maxHeartbeats 1200000
local infixr:60 " >>>ₜ " => seqC

theorem bits_bound (w : List Bool) : (valueLE w).bits.length ≤ w.length :=
  bits_le _ _ (F4ReciprocalBitStream.valueLE_lt_pow w)

theorem sub_val (n : ℕ) : valueLE (dec n.bits) = n-1 := by
  cases n with
  | zero => simp [dec, valueLE]
  | succ n =>
    rw [dec_val _ (by rw [value_bits]; omega),value_bits]

def minus (a : Which) := adjust a false >>>ₜ cut a

theorem minus_ex (a : Which) (m : S) (n : ℕ) :
    Ex (minus a) (pairAt a m (digs n.bits) []) (pairAt a m (digs (n-1).bits) [])
      (10*n.bits.length+6) := by
  have t := cut_ex a m (dec n.bits)
  rw [sub_val,dec_len] at t
  exact ((adjust_ex a false m n.bits).thenC t).le (by omega)

def plus := adjust .val true >>>ₜ cut .val

theorem plus_ex (m : S) (n : ℕ) :
    Ex plus {m with x:=digs n.bits,r:=[]} {m with x:=digs (n+1).bits,r:=[]}
      (10*n.bits.length+12) := by
  have t := cut_ex .val m (inc n.bits)
  rw [inc_val,value_bits] at t
  exact ((adjust_ex .val true m n.bits).thenC t).le (by have := inc_len n.bits; omega)

def counter := loop (fun h => h.y.isSome) (op (fun _ => {hold with y:=.pop}) >>>ₜ plus)

theorem count_ex (m : S) (w : Tape) (n : ℕ) :
    Ex counter {m with y:=w,x:=digs n.bits,r:=[]}
      {m with y:=[],x:=digs (n+w.length).bits,r:=[]}
      (w.length * (10*(n+w.length)+14)+1) := by
  induction w generalizing n with
  | nil => simpa only [counter,List.length_nil,Nat.add_zero,zero_mul,zero_add] using (stop (f:=fun h => h.y.isSome)
      (A:=op (fun _ => {hold with y:=.pop}) >>>ₜ plus)
      (s:={m with y:=[],x:=digs n.bits,r:=[]}) rfl)
  | cons d w ih =>
    have h := go (f:=fun h => h.y.isSome)
      (s:={m with y:=d::w,x:=digs n.bits,r:=[]}) rfl
      ((act (fun _ => {hold with y:=.pop}) _).thenC (plus_ex {m with y:=w} n)) (ih (n+1))
    rw [List.length_cons,show n+(w.length+1) = n+1+w.length by omega]
    exact h.le (by rw [Nat.add_mul,one_mul]; have := bits_le n n Nat.lt_two_pow_self; omega)

def logC := minus .val >>>ₜ move .x .y >>>ₜ counter

theorem log_ex (m : S) (n : ℕ) :
    Ex logC {m with x:=digs n.bits,r:=[],y:=[]}
      {m with x:=digs (Nat.clog 2 n).bits,r:=[],y:=[]} (32*(n.bits.length+1)^2) := by
  have a := minus_ex .val {m with y:=[]} n
  have b := flip_ex .x .y (fun x y => {m with x:=x,y:=y,r:=[]})
    (by intros; rfl) (by intros; rfl) (n-1).bits []
  rw [List.append_nil] at b
  have c := count_ex m (digs (n-1).bits.reverse) 0
  have eq : (n-1).bits.length = Nat.clog 2 n := by
    by_cases h : n=0
    · subst n; simp
    · exact bits_clog n (by omega)
  have le := bits_bound (dec n.bits)
  rw [sub_val,dec_len] at le
  simp only [show digs (Nat.bits 0) = [] by simp [digs],Nat.zero_add,show (digs (n-1).bits.reverse).length = (n-1).bits.length by simp [digs]] at c
  rw [← eq]
  exact (a.link b c).le (by nlinarith [Nat.pow_le_pow_left le 2])

end Coconut.G3SetupTape

namespace Coconut.G3SetupTape
open F4ReciprocalBitStream (Glyph recordBit valueLE frame)
set_option maxRecDepth 8000
set_option maxHeartbeats 1200000
local infixr:60 " >>>ₜ " => seqC

def product := mulC >>>ₜ move .z .r >>>ₜ shave .r >>>ₜ move .r .x

def work (m : S) (a b : List Bool) : S :=
  {m with x:=digs a,y:=digs b,z:=[],s:=[],r:=[],u:=[]}

theorem product_ex (m : S) (x y : List Bool) :
    (valueLE x * valueLE y).bits.length ≤ x.length + y.length ∧
    Ex product (work m x y) (work m (valueLE x * valueLE y).bits [])
      (12*(x.length+y.length+2)^2) := by
  obtain ⟨w,hw,eq,r⟩ := mulC_ex {m with u:=[]} x y
  have h := bits_bound w
  rw [← eq]
  refine ⟨h.trans hw,?_⟩
  let s := work m [] []
  have b := flip_ex .z .r (fun z r => {s with z:=z,r:=r}) (by intros; rfl)
    (by intros; rfl) w []
  have c := drop_ex .r (fun r => {s with r:=r}) (by intros; rfl) (by intros; rfl) w.reverse
  rw [trim_eq] at c
  have d := flip_ex .r .x (fun r x => {s with x:=x,r:=r}) (by intros; rfl)
    (by intros; rfl) (valueLE w).bits.reverse []
  simp only [List.append_nil,List.length_reverse,List.reverse_reverse] at b c d
  exact (r.thenC (b.link c d)).le (by nlinarith)

def mirror := loop (fun h => h.b.isSome) (op fun h =>
  let v := C7R6StackTable.Act.push (h.b.getD 0)
  {hold with b:=.pop,y:=v,u:=v})

theorem mirror_ex (m : S) (a b c : Tape) :
    Ex mirror {m with b:=a,y:=b,u:=c}
      {m with b:=[],y:=a.reverse++b,u:=a.reverse++c} (2*a.length+1) := by
  induction a generalizing b c with
  | nil => exact stop rfl
  | cons d a ih =>
    rw [List.reverse_cons, List.append_assoc, List.append_assoc]
    let f := fun h : H =>
      let v := C7R6StackTable.Act.push (h.b.getD 0)
      {hold with b:=.pop,y:=v,u:=v}
    exact (go (f:=fun h => h.b.isSome) (s:={m with b:=d::a,y:=b,u:=c}) rfl
      (act f _) (ih (d::b) (d::c))).le (by simp; omega)

def cycleC := minus .exp >>>ₜ mirror >>>ₜ move .u .b >>>ₜ product
def raiseC := loop (fun h => h.e.isSome) cycleC

def pw (m : S) (x v k : ℕ) := work {m with b:=digs v.bits.reverse,e:=digs k.bits} x.bits []

theorem dig_length (w : List Bool) : (digs w).length = w.length := by simp [digs]
theorem smaller {i j : ℕ} (h : i ≤ j) : i.bits.length ≤ j.bits.length := by
  apply bits_le
  have r := F4ReciprocalBitStream.valueLE_lt_pow j.bits
  rw [value_bits] at r
  omega

theorem cycle_ex (m : S) (x v k : ℕ) :
    (x*v).bits.length ≤ x.bits.length+v.bits.length ∧
    Ex cycleC (pw m x v (k+1)) (pw m (x*v) v k)
      (40*(x.bits.length+v.bits.length+(k+1).bits.length+2)^2) := by
  let s := pw m x v k
  have a := minus_ex .exp s (k+1)
  have b := mirror_ex s (digs v.bits.reverse) [] []
  rw [List.append_nil,show (digs v.bits.reverse).reverse = digs v.bits by simp [digs],
      dig_length,List.length_reverse] at b
  have c := flip_ex .u .b (fun u b => {s with u:=u,b:=b,y:=digs v.bits}) (by intros; rfl)
    (by intros; rfl) v.bits []
  rw [List.append_nil] at c
  have d := product_ex s x.bits v.bits
  rw [value_bits,value_bits] at d
  exact ⟨d.1,(a.thenC (b.link c d.2)).le (by nlinarith)⟩

theorem nonempty_bits (n : ℕ) : (digs (n+1).bits).head?.isSome = true := by
  have h := value_bits (n+1)
  cases hw : (n+1).bits with
  | nil => rw [hw, valueLE] at h; omega
  | cons => rfl

theorem raise_ex (m : S) (x v k B : ℕ)
    (bound : x.bits.length + v.bits.length*k + k.bits.length ≤ B) :
    (x*v^k).bits.length ≤ x.bits.length + v.bits.length*k ∧
    Ex raiseC (pw m x v k) (pw m (x*v^k) v 0) (k*(40*(B+2)^2+1)+1) := by
  induction k generalizing x with
  | zero =>
    simp only [pow_zero,mul_one,Nat.mul_zero,Nat.zero_mul,Nat.add_zero]
    exact ⟨le_rfl, stop (by change (digs (Nat.bits 0)).head?.isSome = false; simp [digs])⟩
  | succ k ih =>
    rw [Nat.mul_succ] at bound
    obtain ⟨h,r⟩ := cycle_ex m x v k
    have s : k.bits.length ≤ (k+1).bits.length := smaller (Nat.le_succ k)
    obtain ⟨h',r'⟩ := ih (x*v) (by omega)
    have t := go (s:=pw m x v (k+1)) (f:=fun h => h.e.isSome) (nonempty_bits k) r r'
    rw [pow_succ',← mul_assoc,Nat.mul_succ,Nat.succ_mul]
    exact ⟨by omega,t.le (by have := Nat.pow_le_pow_left (show
      x.bits.length+v.bits.length+(k+1).bits.length+2 ≤ B+2 by omega) 2; omega)⟩

end Coconut.G3SetupTape

namespace Coconut.G3SetupTape
open F4ReciprocalBitStream (Glyph recordBit valueLE frame)
set_option maxRecDepth 8000
set_option maxHeartbeats 1200000
local infixr:60 " >>>ₜ " => seqC

open ConstantParserPrefixCost (binary)

theorem readSrc {m : S} {i : Fin 3} {a : C7R6StackTable.Act 4} :
    (put ((Port.src i).write a hold) m).src =
      Function.update m.src i (a.apply (m.src i)) := by
  funext j
  by_cases e : j=i
  · subst j; simp [put,tab,Mem.get,Port.write]
  · simp [put,tab,Mem.get,Port.write,Function.update_of_ne e,hold,C7R6StackTable.Act.apply]

theorem writeDst {m : S} {i : Fin 8} {a : C7R6StackTable.Act 4} :
    (put ((Port.dst i).write a hold) m).dst =
      Function.update m.dst i (a.apply (m.dst i)) := by
  funext j
  by_cases e : j=i
  · subst j; simp [put,tab,Mem.get,Port.write]
  · simp [put,tab,Mem.get,Port.write,Function.update_of_ne e,hold,C7R6StackTable.Act.apply]

def source (m : S) (i : Fin 3) (l x u : Tape) :=
  {m with x:=x,u:=u,src:=Function.update m.src i l}

def fetchAct (i : Fin 3) (h : H) :=
  let v := C7R6StackTable.Act.push ((h.src i).getD 0)
  (Port.src i).write .pop {hold with x:=v,u:=v}

def fetchC (i : Fin 3) :=
  loop (fun h => isDigit (h.src i)) (op (fetchAct i))

theorem fetch_ex (m : S) (i : Fin 3) (a : List Bool) (x u : Tape) :
    Ex (fetchC i) (source m i (digs a ++ [3]) x u)
      (source m i [3] (digs a.reverse ++ x) (digs a.reverse ++ u)) (2*a.length+1) := by
  have rd (t b c : Tape) : (see (source m i t b c)).src i = t.head? :=
    by simp [see,tab,Mem.get,source]
  induction a generalizing x u with
  | nil => apply stop; rw [rd]; rfl
  | cons d a ih =>
    let z := source m i (digs (d::a) ++ [3]) x u
    have up : put (fetchAct i (see z)) z =
        source m i (digs a ++ [3]) (recordBit d :: x) (recordBit d :: u) := by
      have eq := readSrc (m:=z) (i:=i) (a:=.pop)
      change _ = Function.update (Function.update m.src i (digs (d::a) ++ [3])) i
        (C7R6StackTable.Act.pop.apply (Function.update m.src i (digs (d::a) ++ [3]) i)) at eq
      rw [Function.update_self,Function.update_idem] at eq
      unfold fetchAct z
      rw [rd]
      exact congrArg (fun f => {m with x:=recordBit d::x, u:=recordBit d::u, src:=f}) eq
    have r := act (fetchAct i) z
    rw [up] at r
    rw [List.reverse_cons,show digs (a.reverse++[d]) = digs a.reverse++[recordBit d] from
      List.map_append,List.append_assoc,List.append_assoc]
    exact (go (f:=fun h => isDigit (h.src i)) (by simp only [z,rd]; cases d <;> rfl)
      r (ih (recordBit d::x) (recordBit d::u))).le (by simp; omega)

def readC (i : Fin 3) :=
  op (fun _ => (Port.src i).write .pop hold) >>>ₜ fetchC i >>>ₜ move .u (.src i) >>>ₜ
    op (fun _ => (Port.src i).write (.push 2) hold)

theorem read_ex (m : S) (i : Fin 3) (w : List Bool) (h : m.src i = frame w) :
    Ex (readC i) {m with x:=[],u:=[]} {m with x:=digs w.reverse,u:=[]} (4*w.length+4) := by
  let z := source m i (frame w) [] []
  have zero : z = {m with x:=[],u:=[]} := by simp [z,source,← h]
  have a := act (fun _ => (Port.src i).write .pop hold) z
  have a' : put ((Port.src i).write .pop hold) z = source m i (digs w++[3]) [] [] := by
    have e := readSrc (m:=z) (i:=i) (a:=.pop)
    rw [zero] at e ⊢
    change _ = Function.update m.src i (C7R6StackTable.Act.pop.apply (m.src i)) at e
    rw [h] at e
    exact congrArg (fun f => {m with x:=[],u:=[],src:=f}) e
  rw [a',zero] at a
  have b := fetch_ex m i w [] []
  rw [List.append_nil] at b
  have c := flip_ex .u (.src i) (fun u l => source m i l (digs w.reverse) u)
    (by intros; rfl) (by
      intro u l d
      have e := readSrc (m:=source m i l (digs w.reverse) (d::u)) (i:=i) (a:=.push d)
      change _ = Function.update (Function.update m.src i l) i
        (C7R6StackTable.Act.apply (.push d) (Function.update m.src i l i)) at e
      rw [Function.update_self,Function.update_idem] at e
      exact congrArg (fun f => {m with x:=digs w.reverse,u:=u,src:=f}) e) w.reverse [3]
  rw [List.reverse_reverse,List.length_reverse] at c
  let y := source m i (digs w++[3]) (digs w.reverse) []
  have d := act (fun _ => (Port.src i).write (.push 2) hold) y
  have e := readSrc (m:=y) (i:=i) (a:=.push 2)
  change _ = Function.update (Function.update m.src i (digs w++[3])) i
    (C7R6StackTable.Act.apply (.push 2) (Function.update m.src i (digs w++[3]) i)) at e
  rw [Function.update_self,Function.update_idem] at e
  change _ = Function.update m.src i (frame w) at e
  rw [← h,Function.update_eq_self] at e
  have ee : put ((Port.src i).write (.push 2) hold) y = {m with x:=digs w.reverse,u:=[]} :=
    congrArg (fun f => {m with x:=digs w.reverse,u:=[],src:=f}) e
  rw [ee] at d
  exact (a.thenC (b.link c d)).le (by omega)
end Coconut.G3SetupTape

namespace Coconut.G3SetupTape
open F4ReciprocalBitStream (Glyph recordBit valueLE frame)
set_option maxRecDepth 8000
set_option maxHeartbeats 1200000
local infixr:60 " >>>ₜ " => seqC

def reg (m : S) (t : Tape) (w : List Bool) := work {m with e:=[],b:=[],t:=t} w []
def spill (w : List Bool) (t : Tape) := digs w.reverse ++ 3::t

def saveC := op (fun _ => {hold with t:=.push 3}) >>>ₜ move .x .t
def mulSaved := move .t .y >>>ₜ op (fun _ => {hold with t:=.pop}) >>>ₜ product
def powSaved := move .x .b >>>ₜ move .t .e >>>ₜ
  op (fun _ => {hold with t:=.pop,x:=.push 1}) >>>ₜ raiseC >>>ₜ erase .b

theorem save_ex (m : S) (t : Tape) (w : List Bool) :
    Ex saveC (reg m t w) (reg m (spill w t) []) (2*w.length+2) := by
  have b := flip_ex .x .t (fun x z => {reg m t [] with x:=x,t:=z})
    (by intros; rfl) (by intros; rfl) w (3::t)
  exact ((act (fun _ => {hold with t:=.push 3}) (reg m t w)).thenC b).le (by omega)

theorem mulSaved_ex (m : S) (t : Tape) (x y : ℕ) :
    (x*y).bits.length ≤ x.bits.length + y.bits.length ∧
    Ex mulSaved (reg m (spill y.bits t) x.bits) (reg m t (x*y).bits)
      (14*(x.bits.length + y.bits.length+2)^2) := by
  let z := reg m t x.bits
  have a := move_ex .t .y (fun t y => {z with t:=t,y:=y})
    (by intros; rfl) (by intros; rfl) y.bits.reverse [] (3::t) rfl
  rw [List.reverse_reverse,List.append_nil,List.length_reverse] at a
  have b := act (fun _ => {hold with t:=.pop}) {z with t:=3::t,y:=digs y.bits}
  have c := product_ex z x.bits y.bits
  rw [value_bits,value_bits] at c
  exact ⟨c.1,(a.link b c.2).le (by nlinarith)⟩

theorem erase_base (m : S) (w : Tape) :
    Ex (erase .b) {m with b:=w} {m with b:=[]} (2*w.length+1) := by
  induction w with
  | nil => exact stop rfl
  | cons a w ih =>
    simp only [List.length_cons]
    exact (go (f:=fun h => h.b.isSome) (s:={m with b:=a::w}) rfl
      (act (fun _ => {hold with b:=.pop}) _) ih).le (by omega)

theorem bits_one : Nat.bits 1 = [true] := by
  simp

def chunk (B : ℕ) := 100*(B+2)^3

theorem powSaved_ex (m : S) (t : Tape) (x k B : ℕ)
    (bd : (x.bits.length+1)*(k+1)+k.bits.length ≤ B) :
    (x^k).bits.length ≤ (x.bits.length+1)*(k+1) ∧
    Ex powSaved (reg m (spill k.bits t) x.bits) (reg m t (x^k).bits) (chunk B) := by
  let z := reg m t []
  have a := flip_ex .x .b (fun x b => {z with x:=x,b:=b,t:=spill k.bits t})
    (by intros; rfl) (by intros; rfl) x.bits []
  rw [List.append_nil] at a
  have b := move_ex .t .e (fun t e => {z with t:=t,e:=e,b:=digs x.bits.reverse})
    (by intros; rfl) (by intros; rfl) k.bits.reverse [] (3::t) rfl
  rw [List.reverse_reverse,List.append_nil,List.length_reverse] at b
  have c := act (fun _ => {hold with t:=.pop,x:=.push 1})
    {z with t:=3::t,b:=digs x.bits.reverse,e:=digs k.bits}
  have lb : k + x.bits.length + k.bits.length ≤ B := by nlinarith
  obtain ⟨len,d⟩ := raise_ex z 1 x k B (by rw [bits_one,List.length_singleton]; nlinarith)
  rw [one_mul,bits_one,List.length_singleton] at len
  rw [one_mul] at d
  have e := erase_base (reg m t (x^k).bits) (digs x.bits.reverse)
  rw [dig_length,List.length_reverse] at e
  have e0 : pw z 1 x k = {z with b:=digs x.bits.reverse,e:=digs k.bits,x:=[1]} := by
    unfold pw; rw [bits_one]; rfl
  have e1 : pw z (x^k) x 0 = {reg m t (x^k).bits with b:=digs x.bits.reverse} := by
    unfold pw; rw [show Nat.bits 0 = [] by simp]; rfl
  rw [e0,e1] at d
  refine ⟨by nlinarith,(a.thenC (b.thenC (c.link d e))).le ?_⟩
  unfold chunk
  have he := Nat.mul_le_mul_right (40*(B+2)^2+1) (show k≤B by omega)
  nlinarith [Nat.zero_le (B^3)]

def literal : List Bool → Code
  | [] => op (fun _ => hold)
  | b::w => literal w >>>ₜ op (fun _ => {hold with x:=.push (recordBit b)})

theorem literal_ex (m : S) (t : Tape) (w : List Bool) :
    Ex (literal w) (reg m t []) (reg m t w) (w.length+1) := by
  induction w with
  | nil => exact act _ _
  | cons b w ih => exact ih.thenC (act (fun _ => {hold with x:=.push (recordBit b)}) _)
end Coconut.G3SetupTape

namespace Coconut.G3SetupTape
open F4ReciprocalBitStream (Glyph recordBit valueLE frame)
set_option maxRecDepth 8000
set_option maxHeartbeats 1200000
local infixr:60 " >>>ₜ " => seqC

def E.compile : E → Code
  | .inp i => readC i
  | .lit n => literal n.bits
  | .succ u => u.compile >>>ₜ plus
  | .pred u => u.compile >>>ₜ minus .val
  | .clog u => u.compile >>>ₜ logC
  | .mul u v => v.compile >>>ₜ saveC >>>ₜ u.compile >>>ₜ mulSaved
  | .pow u v => v.compile >>>ₜ saveC >>>ₜ u.compile >>>ₜ powSaved
  | .ite0 u v w => u.compile >>>ₜ condC (fun h => h.x.isSome)
      (erase .x >>>ₜ w.compile) v.compile

def E.charge : E → ℕ
  | .inp _ | .lit _ => 1
  | .succ u | .pred u | .clog u => u.charge+1
  | .mul u v | .pow u v => u.charge+v.charge+2
  | .ite0 u v w => u.charge+v.charge+w.charge+1

theorem chunk_ge (B : ℕ) : 32*(B+2)^2 ≤ chunk B := by
  unfold chunk
  nlinarith [Nat.zero_le (B^3)]

theorem chunk_lin {i B : ℕ} (hi : i≤B) : 12*i+12 ≤ chunk B :=
  le_trans (by nlinarith : 12*i+12 ≤ 32*(B+2)^2) (chunk_ge _)

theorem chunk_quad {i B : ℕ} (hi : i≤B) : 32*(i+2)^2 ≤ chunk B :=
  le_trans (Nat.mul_le_mul_left 32 (Nat.pow_le_pow_left (Nat.add_le_add_right hi 2) 2)) (chunk_ge _)

def Input (m : S) (ρ : Fin 3 → ℕ) :=
  ∀ i, m.src i = frame (ρ i).bits.reverse

theorem compile_ex (A : E) (m : S) (ρ : Fin 3 → ℕ) (input : Input m ρ)
    (t : Tape) (B : ℕ) (h : A.wid ρ ≤ B) :
    (A.val ρ).bits.length ≤ A.wid ρ ∧
      Ex A.compile (reg m t []) (reg m t (A.val ρ).bits) (A.charge * chunk B) := by
  induction A generalizing t with
  | inp i =>
    simp only [E.wid,E.val,E.compile,E.charge,one_mul] at *
    have r := read_ex (reg m t []) i (ρ i).bits.reverse (input i)
    rw [List.reverse_reverse,List.length_reverse] at r
    exact ⟨le_rfl,r.le (by have := chunk_lin h; omega)⟩
  | lit n =>
    simp only [E.wid,E.val,E.compile,E.charge,one_mul] at *
    exact ⟨le_rfl,(literal_ex m t n.bits).le (by have := chunk_lin h; omega)⟩
  | succ u ih =>
    rw [E.wid] at h
    obtain ⟨l,r⟩ := ih t (by omega)
    simp only [E.wid,E.val,E.compile,E.charge,show ∀ i j : ℕ, (i+j)*chunk B=i*chunk B+j*chunk B from fun _ _ => Nat.add_mul _ _ _,one_mul]
    have e := bits_bound (inc (u.val ρ).bits)
    rw [inc_val,value_bits] at e
    exact ⟨e.trans ((inc_len _).trans (Nat.add_le_add_right l 1)),
      (r.thenC (plus_ex (reg m t []) (u.val ρ))).le (by have := chunk_lin (show (u.val ρ).bits.length ≤ B by omega); omega)⟩
  | pred u ih =>
    rw [E.wid] at h
    obtain ⟨l,r⟩ := ih t h
    simp only [E.wid,E.val,E.compile,E.charge,show ∀ i j : ℕ, (i+j)*chunk B=i*chunk B+j*chunk B from fun _ _ => Nat.add_mul _ _ _,one_mul]
    exact ⟨(smaller (Nat.sub_le _ 1)).trans l,
      (r.thenC (minus_ex .val (reg m t []) (u.val ρ))).le (by have := chunk_lin (l.trans h); omega)⟩
  | clog u ih =>
    rw [E.wid] at h
    obtain ⟨l,r⟩ := ih t h
    simp only [E.wid,E.val,E.compile,E.charge,show ∀ i j : ℕ, (i+j)*chunk B=i*chunk B+j*chunk B from fun _ _ => Nat.add_mul _ _ _,one_mul]
    have small : Nat.clog 2 (u.val ρ) ≤ u.val ρ :=
      (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr Nat.lt_two_pow_self.le
    exact ⟨(smaller small).trans l,(r.thenC (log_ex (reg m t []) (u.val ρ))).le
      (Nat.add_le_add_left (le_trans (by nlinarith) (chunk_quad (l.trans h))) _)⟩
  | mul u v ihu ihv =>
    rw [E.wid] at h
    obtain ⟨b,p⟩ := ihv t (by omega)
    obtain ⟨a,q⟩ := ihu (spill (v.val ρ).bits t) (by omega)
    obtain ⟨z,r⟩ := mulSaved_ex m t (u.val ρ) (v.val ρ)
    simp only [E.wid,E.val,E.compile,E.charge,show ∀ i j : ℕ, (i+j)*chunk B=i*chunk B+j*chunk B from fun _ _ => Nat.add_mul _ _ _]
    refine ⟨z.trans (by omega),(p.thenC ((save_ex m t (v.val ρ).bits).link q r)).le ?_⟩
    have := chunk_lin (show (v.val ρ).bits.length ≤ B by omega)
    have := chunk_quad (show (u.val ρ).bits.length+(v.val ρ).bits.length ≤ B by omega)
    omega
  | pow u v ihu ihv =>
    rw [E.wid] at h
    obtain ⟨b,p⟩ := ihv t (by omega)
    obtain ⟨a,q⟩ := ihu (spill (v.val ρ).bits t) (by nlinarith)
    have hl := Nat.mul_le_mul_right (v.val ρ+1) (Nat.add_le_add_right a 1)
    obtain ⟨z,r⟩ := powSaved_ex m t (u.val ρ) (v.val ρ) B (by omega)
    simp only [E.wid,E.val,E.compile,E.charge,show ∀ i j : ℕ, (i+j)*chunk B=i*chunk B+j*chunk B from fun _ _ => Nat.add_mul _ _ _]
    refine ⟨z.trans (by omega),(p.thenC ((save_ex m t (v.val ρ).bits).link q r)).le ?_⟩
    have := chunk_lin (show (v.val ρ).bits.length ≤ B by omega)
    omega
  | ite0 u v w ihu ihv ihw =>
    rw [E.wid] at h
    obtain ⟨l,r⟩ := ihu t (by omega)
    have c := chunk_lin (show (u.val ρ).bits.length ≤ B by omega)
    simp only [E.wid,E.val,E.compile,E.charge,show ∀ i j : ℕ, (i+j)*chunk B=i*chunk B+j*chunk B from fun _ _ => Nat.add_mul _ _ _,one_mul]
    split
    next he =>
      obtain ⟨a,p⟩ := ihv t (by omega)
      rw [he,show Nat.bits 0 = [] by simp] at r
      refine ⟨by omega,(r.thenC (rightC (f:=fun h => h.x.isSome)
        (A:=erase .x >>>ₜ w.compile) rfl p)).le (by omega)⟩
    next he =>
      obtain ⟨a,p⟩ := ihw t (by omega)
      have ce := (erase_ex (reg m t []) (digs (u.val ρ).bits)).thenC p
      rw [dig_length] at ce
      have k : (digs (u.val ρ).bits).head?.isSome = true := by
        obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero he
        rw [hj]
        exact nonempty_bits j
      exact ⟨by omega,(r.thenC (leftC (f:=fun h => h.x.isSome)
        (B:=v.compile) (s:=reg m t (u.val ρ).bits) k ce)).le (by omega)⟩
end Coconut.G3SetupTape

namespace Coconut.G3SetupTape.Wrap
noncomputable section

open C7FixedTrialToRecords C7R6StackTable
open FiniteCircuit (basis dot dot_basis dot_zero dot_add dot_sub)
open Groups (Group)

set_option maxRecDepth 6000
set_option maxHeartbeats 700000

abbrev a (q k : ℕ) := 16 + width q 4 k
abbrev g (q k : ℕ) := a q k + hidden q 4 k
abbrev Record := List (Fin 4)

variable {q k : ℕ}

def init (f : Fin k → Option (Fin 5)) (start : Fin q) (xs : Fin 5 → Record) :
    Config q 4 k :=
  ⟨start, fun i => ((f i).map xs).getD []⟩

section Layout

variable {w : ℕ}

def hdr (i : Fin 16) : Fin (16+w) := Fin.castAdd w i
def ctrl (i : Fin 3) : Fin (16+w) := hdr (Fin.castAdd 8 (Fin.castAdd 5 i))
def input (i : Fin 5) : Fin (16+w) := hdr (Fin.castAdd 8 (Fin.natAdd 3 i))
def result (i : Fin 8) : Fin (16+w) := hdr (Fin.natAdd 8 i)
def mem (i : Fin w) : Fin (16+w) := Fin.natAdd 16 i

private def mesh {α : Type} (c : Fin 3 → α) (l : Fin 5 → α)
    (r : Fin 8 → α) (b : Fin w → α) : Fin (16+w) → α :=
  Fin.append (Fin.append (Fin.append c l) r) b

private theorem byPort {x y : Vec (16+w)}
    (hc : ∀ i, x (ctrl i) = y (ctrl i)) (hl : ∀ i, x (input i) = y (input i))
    (hr : ∀ i, x (result i) = y (result i)) (hb : ∀ i, x (mem i) = y (mem i)) :
    x = y := by
  funext j
  refine Fin.addCases (fun i => ?_) (fun i => hb i) j
  refine Fin.addCases (motive:=fun j : Fin (8+8) => x (hdr j) = y (hdr j)) (fun u => ?_) (fun u => hr u) (show Fin (8+8) from i)
  exact Fin.addCases (motive:=fun j : Fin (3+5) => x (hdr (Fin.castAdd 8 j)) = y (hdr (Fin.castAdd 8 j))) (fun j => hc j) (fun j => hl j) (show Fin (3+5) from u)

def packet (xs : Fin 5 → Record) (s d : ℝ) (ys : Vec 8) (b : Vec w) : Vec (16+w) :=
  mesh (fun i => if i = 0 then 1 else if i = 1 then s else d)
    (fun i => Stack.encode (xs i)) ys b

theorem packet_ctrl (xs : Fin 5 → Record) (s d : ℝ) (ys : Vec 8) (b : Vec w) (i : Fin 3) :
    packet xs s d ys b (ctrl i) = if i = 0 then 1 else if i = 1 then s else d := by
  simp only [packet, mesh, ctrl, hdr, Fin.append_left]

theorem packet_input (xs : Fin 5 → Record) (s d : ℝ) (ys : Vec 8) (b : Vec w) (i : Fin 5) :
    packet xs s d ys b (input i) = Stack.encode (xs i) := by
  simp only [packet, mesh, input, hdr, Fin.append_left, Fin.append_right]

theorem packet_result (xs : Fin 5 → Record) (s d : ℝ) (ys : Vec 8) (b : Vec w) (i : Fin 8) :
    packet xs s d ys b (result i) = ys i := by
  simp only [packet, mesh, result, hdr, Fin.append_left, Fin.append_right]

theorem packet_mem (xs : Fin 5 → Record) (s d : ℝ) (ys : Vec 8) (b : Vec w) (i : Fin w) :
    packet xs s d ys b (mem i) = b i := by
  simp only [packet, mesh, mem, Fin.append_right]

theorem packet_bound (xs : Fin 5 → Record) {s d : ℝ} {ys : Vec 8} {b : Vec w}
    (hs : |s| ≤ 1) (hd : |d| ≤ 1) (hy : ∀ i, |ys i| ≤ 1) (hb : ∀ i, |b i| ≤ 1)
    (j : Fin (16+w)) : |packet xs s d ys b j| ≤ 1 := by
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · refine Fin.addCases (motive:=fun j => |packet xs s d ys b (hdr j)| ≤ 1) (fun u => ?_) (fun u => ?_) (show Fin (8+8) from i)
    · refine Fin.addCases (motive:=fun j => |packet xs s d ys b (hdr (Fin.castAdd 8 j))| ≤ 1) (fun v => ?_) (fun v => ?_) (show Fin (3+5) from u)
      · change |packet xs s d ys b (ctrl v)| ≤ 1
        rw [packet_ctrl]
        split_ifs <;> first | exact hs | exact hd | simp
      · change |packet xs s d ys b (input v)| ≤ 1
        rw [packet_input]
        exact Machine.abs_encode_le_one _
    · change |packet xs s d ys b (result u)| ≤ 1
      rw [packet_result]
      exact hy u
  · change |packet xs s d ys b (mem i)| ≤ 1
    rw [packet_mem]
    exact hb i

end Layout

def entry {q k : ℕ} (xs : Fin 5 → Record) : Vec (a q k) :=
  packet xs 1 0 0 0

def finish {q k : ℕ} (xs : Fin 5 → Record) (ys : Fin 8 → Record) : Vec (a q k) :=
  packet xs 0 1 (fun i => Stack.encode (ys i)) 0

def live (xs : Fin 5 → Record) (c : Config q 4 k) : Vec (a q k) :=
  packet xs 0 0 0 (pack c 0)

private theorem pack_lo (c : Config q 4 k) (j : Fin (width q 4 k)) : 0 ≤ pack c 0 j := by
  unfold pack FiniteCircuit.encode frame
  cases (regIndex q 4 k).symm j with
  | inl u => exact zero_le_one
  | inr v =>
    rcases v with (i | (i | i)) | (i | i)
    · change 0 ≤ Machine.oneHot c.pc i
      unfold Machine.oneHot
      split_ifs <;> norm_num
    · exact (Stack.encode_bounds (c.stacks i)).1
    · exact le_rfl
    · exact le_rfl
    · exact le_rfl

private theorem pack_hi (c : Config q 4 k) (j : Fin (width q 4 k)) : |pack c 0 j| ≤ 1 :=
  frame_bound (values_bound c 0 (by simp)) (by simp) (by simp) _

def tap (done : Fin q) : Fin (width q 4 k) :=
  regIndex q 4 k (data (.inl done))

def src (i : Fin k) : Fin (width q 4 k) :=
  regIndex q 4 k (data (stack i))

theorem tap_read (c : Config q 4 k) (done : Fin q) :
    pack c 0 (tap done) = if c.pc = done then 1 else 0 := by
  simp [tap, pack, FiniteCircuit.encode, frame, data, values, Machine.oneHot, eq_comm]

theorem src_read (c : Config q 4 k) (i : Fin k) :
    pack c 0 (src i) = Stack.encode (c.stacks i) :=
  pack_stack c 0 i

/-- The fixed selector reads only the carrier and the five input ports. -/
def feed (f : Fin k → Option (Fin 5)) (start : Fin q) (i : Fin (width q 4 k)) :
    Fin (a q k) → ℚ :=
  match (regIndex q 4 k).symm i with
  | .inl _ => basis (ctrl 0)
  | .inr (.inl (.inl j)) => if j = start then basis (ctrl 0) else 0
  | .inr (.inl (.inr (.inl j))) =>
    match f j with
    | none => 0
    | some t => basis (input t)
  | _ => 0

theorem feed_read (f : Fin k → Option (Fin 5)) (start : Fin q)
    (xs : Fin 5 → Record) (s d : ℝ) (ys : Vec 8) (b : Vec (width q 4 k)) (i : Fin (width q 4 k)) :
    dot (feed f start i) (packet xs s d ys b) = pack (init f start xs) 0 i := by
  unfold feed pack FiniteCircuit.encode frame
  cases (regIndex q 4 k).symm i with
  | inl => simp [packet_ctrl]
  | inr v =>
    rcases v with (j | (j | j)) | (j | j)
    · by_cases hj : j = start
      · simp [hj, values, init, Machine.oneHot, packet_ctrl]
      · simp [hj, values, init, Machine.oneHot]
    · cases hj : f j <;> simp [values, init, hj, packet_input, Stack.encode]
    · simp [values]
    · simp
    · simp

section Gates

variable {w : ℕ}

private theorem mesh_ctrl {α : Type} (c : Fin 3 → α) (l : Fin 5 → α) (r : Fin 8 → α)
    (b : Fin w → α) (i : Fin 3) : mesh c l r b (ctrl i) = c i := by
  simp only [mesh, ctrl, hdr, Fin.append_left]

private theorem mesh_input {α : Type} (c : Fin 3 → α) (l : Fin 5 → α) (r : Fin 8 → α)
    (b : Fin w → α) (i : Fin 5) : mesh c l r b (input i) = l i := by
  simp only [mesh, input, hdr, Fin.append_left, Fin.append_right]

private theorem mesh_result {α : Type} (c : Fin 3 → α) (l : Fin 5 → α) (r : Fin 8 → α)
    (b : Fin w → α) (i : Fin 8) : mesh c l r b (result i) = r i := by
  simp only [mesh, result, hdr, Fin.append_left, Fin.append_right]

private theorem mesh_mem {α : Type} (c : Fin 3 → α) (l : Fin 5 → α) (r : Fin 8 → α)
    (b : Fin w → α) (i : Fin w) : mesh c l r b (mem i) = b i := by
  simp only [mesh, mem, Fin.append_right]

private def gate {n : ℕ} (A C : Fin n → Fin n → ℚ) : Group n n where
  A := A
  C := C
  D i := basis i

private theorem gate_eval {n : ℕ} (A C : Fin n → Fin n → ℚ) (x : Vec n) (i : Fin n) :
    Groups.eval (gate A C) x i = dot (A i) x + relu (dot (C i) x) := by
  change dot (A i) x + dot (basis i) (fun j => relu (dot (C j) x)) = _
  rw [dot_basis]

@[local simp] private theorem relu_null : relu 0 = 0 := relu_of_nonpos le_rfl

/-- Simultaneously read the designated result lanes and erase the entire
bank on the first step whose new PC is done. -/
def collect (out : Fin 8 → Fin k) (done : Fin q) : Group (a q k) (a q k) :=
  gate
    (mesh (fun i => if i = 2 then basis (ctrl i) + basis (mem (tap done)) else basis (ctrl i))
      (fun i => basis (input i)) (fun i => basis (result i)) (fun _ => 0))
    (mesh (fun _ => 0) (fun _ => 0)
      (fun i => basis (mem (src (out i))) + basis (mem (tap done)) - basis (ctrl 0))
      (fun i => basis (mem i) - basis (mem (tap done))))

theorem collect_eval (out : Fin 8 → Fin k) (done : Fin q)
    (xs : Fin 5 → Record) (s d : ℝ) (ys : Vec 8) (b : Vec (width q 4 k)) :
    Groups.eval (collect out done) (packet xs s d ys b) =
      packet xs s (d + b (tap done))
        (fun i => ys i + relu (b (src (out i)) + b (tap done) - 1))
        (fun j => relu (b j - b (tap done))) := by
  apply byPort
  · intro i
    obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    all_goals simp [collect, gate_eval, mesh_ctrl, packet_ctrl, packet_mem]
  · intro i
    simp [collect, gate_eval, mesh_input, packet_input]
  · intro i
    simp [collect, gate_eval, mesh_result, packet_result, packet_mem, packet_ctrl]
  · intro j
    simp [collect, gate_eval, mesh_mem, packet_mem]

/-- Add the inlet once under the start bit, then clear the start bit.
The input fields survive unchanged. -/
def seed (f : Fin k → Option (Fin 5)) (start : Fin q) : Group (a q k) (a q k) :=
  gate
    (mesh (fun i => if i = 1 then 0 else basis (ctrl i))
      (fun i => basis (input i)) (fun i => basis (result i)) (fun j => basis (mem j)))
    (mesh (fun _ => 0) (fun _ => 0) (fun _ => 0)
      (fun j => feed f start j + basis (ctrl 1) - basis (ctrl 0)))

theorem seed_eval (f : Fin k → Option (Fin 5)) (start : Fin q)
    (xs : Fin 5 → Record) (s d : ℝ) (ys : Vec 8) (b : Vec (width q 4 k)) :
    Groups.eval (seed f start) (packet xs s d ys b) =
      packet xs 0 d ys (fun j => b j + relu (pack (init f start xs) 0 j + s - 1)) := by
  apply byPort
  · intro i
    obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    all_goals simp [seed, gate_eval, mesh_ctrl, packet_ctrl]
  · intro i
    simp [seed, gate_eval, mesh_input, packet_input]
  · intro i
    simp [seed, gate_eval, mesh_result, packet_result]
  · intro j
    simp [seed, gate_eval, mesh_mem, packet_mem, packet_ctrl, feed_read]

theorem collect_idle (out : Fin 8 → Fin k) (done : Fin q)
    (xs : Fin 5 → Record) (s d : ℝ) (ys : Vec 8) :
    Groups.eval (collect out done) (packet xs s d ys 0) =
      packet xs s d ys 0 := by
  rw [collect_eval]
  have off : relu ((0:ℝ) - 1) = 0 := relu_of_nonpos (by norm_num)
  have ho : (fun i => ys i + relu ((0 : Vec (width q 4 k)) (src (out i)) +
      (0 : Vec (width q 4 k)) (tap done) - 1)) = ys := by
    funext i
    simp only [Pi.zero_apply, add_zero, off]
  have hb : (fun j => relu ((0 : Vec (width q 4 k)) j -
      (0 : Vec (width q 4 k)) (tap done))) = (0 : Vec (width q 4 k)) := by
    funext j
    simp only [Pi.zero_apply, sub_self, relu_null]
  rw [ho, hb, Pi.zero_apply, add_zero]

theorem seed_off (f : Fin k → Option (Fin 5)) (start : Fin q)
    (xs : Fin 5 → Record) (d : ℝ) (ys : Vec 8) (b : Vec (width q 4 k)) :
    Groups.eval (seed f start) (packet xs 0 d ys b) = packet xs 0 d ys b := by
  rw [seed_eval]
  have off (j : Fin (width q 4 k)) :
      relu (pack (init f start xs) 0 j + 0 - 1) = 0 := by
    rw [add_zero]
    exact relu_of_nonpos (sub_nonpos.mpr (le_trans (le_abs_self _) (pack_hi _ j)))
  apply congrArg (packet xs 0 d ys)
  funext j
  rw [off, add_zero]

theorem collect_wait (out : Fin 8 → Fin k) (done : Fin q)
    (xs : Fin 5 → Record) (c : Config q 4 k) (h : c.pc ≠ done) :
    Groups.eval (collect out done) (live xs c) = live xs c := by
  have off (i : Fin 8) : relu (pack c 0 (src (out i)) + 0 - 1) = 0 := by
    rw [add_zero]
    exact relu_of_nonpos (sub_nonpos.mpr (le_trans (le_abs_self _) (pack_hi _ _)))
  unfold live
  rw [collect_eval, tap_read, if_neg h]
  have ho : (fun i => (0 : Vec 8) i + relu (pack c 0 (src (out i)) + 0 - 1)) = (0 : Vec 8) := by
    funext i
    rw [off, add_zero]
  have hb : (fun j => relu (pack c 0 j - 0)) = pack c 0 := by
    funext j
    rw [sub_zero, relu_of_nonneg (pack_lo _ _)]
  rw [ho, hb, add_zero]

theorem collect_done (out : Fin 8 → Fin k) (done : Fin q)
    (xs : Fin 5 → Record) (c : Config q 4 k) (h : c.pc = done) :
    Groups.eval (collect out done) (live xs c) =
      finish xs (fun i => c.stacks (out i)) := by
  have off (j : Fin (width q 4 k)) : relu (pack c 0 j - 1) = 0 :=
    relu_of_nonpos (sub_nonpos.mpr (le_trans (le_abs_self _) (pack_hi _ j)))
  have onLane (i : Fin 8) : relu (pack c 0 (src (out i)) + 1 - 1) =
      Stack.encode (c.stacks (out i)) := by
    rw [add_sub_cancel_right, relu_of_nonneg (pack_lo c _), src_read]
  unfold live finish
  rw [collect_eval, tap_read, if_pos h]
  have ho : (fun i => (0 : Vec 8) i + relu (pack c 0 (src (out i)) + 1 - 1)) =
      (fun i => Stack.encode (c.stacks (out i))) := by
    funext i
    rw [onLane, Pi.zero_apply, zero_add]
  have hb : (fun j => relu (pack c 0 j - 1)) = (0 : Vec (width q 4 k)) := funext off
  rw [ho, hb, zero_add]

end Gates

/-- Exactly three table groups, one output-and-clear group and one inlet
group. The first tick starts with a zero bank, so the table does nothing. -/
def rows (P : Program q 4 k) (f : Fin k → Option (Fin 5)) (out : Fin 8 → Fin k)
    (start done : Fin q) : List (Group (a q k) (g q k)) :=
  ((groups P).map (Coupled.rightGroup 16 (a q k))) ++
    [Round2Clock.pad (hidden q 4 k) (collect out done),
     Round2Clock.pad (hidden q 4 k) (seed f start)]

theorem rows_length (P : Program q 4 k) (f : Fin k → Option (Fin 5)) (out : Fin 8 → Fin k)
    (start done : Fin q) : (rows P f out start done).length = 5 := by
  simp [rows]

theorem rows_eval (P : Program q 4 k) (f : Fin k → Option (Fin 5)) (out : Fin 8 → Fin k)
    (start done : Fin q) (xs : Fin 5 → Record) (s d : ℝ) (ys : Vec 8)
    (b : Vec (width q 4 k)) :
    Groups.run (rows P f out start done) (packet xs s d ys b) =
      Groups.eval (seed f start) (Groups.eval (collect out done)
        (packet xs s d ys (Groups.run (groups P) b))) := by
  rw [rows, Groups.run_append]
  unfold packet mesh
  rw [Coupled.run_right]
  simp only [Groups.run, Round2Clock.pad_eval]

theorem rows_entry (P : Program q 4 k) (f : Fin k → Option (Fin 5)) (out : Fin 8 → Fin k)
    (start done : Fin q) (xs : Fin 5 → Record) :
    Groups.run (rows P f out start done) (entry xs) = live xs (init f start xs) := by
  unfold entry live
  rw [rows_eval, Coupled.run_zero, collect_idle, seed_eval]
  apply congrArg (packet xs 0 0 0)
  funext j
  rw [add_sub_cancel_right, relu_of_nonneg (pack_lo _ _), Pi.zero_apply, zero_add]

theorem rows_finish (P : Program q 4 k) (f : Fin k → Option (Fin 5)) (out : Fin 8 → Fin k)
    (start done : Fin q) (xs : Fin 5 → Record) (ys : Fin 8 → Record) :
    Groups.run (rows P f out start done) (finish xs ys) = finish xs ys := by
  unfold finish
  rw [rows_eval, Coupled.run_zero, collect_idle, seed_off]

theorem rows_step (P : Program q 4 k) (f : Fin k → Option (Fin 5)) (out : Fin 8 → Fin k)
    (start done : Fin q) (total : ∀ i t, P.table i t ≠ none)
    (xs : Fin 5 → Record) (c : Config q 4 k) :
    Groups.run (rows P f out start done) (live xs c) =
      if (step P c).pc = done then finish xs (fun i => (step P c).stacks (out i))
      else live xs (step P c) := by
  have ht : haltValue P c = 0 := (haltValue_zero P c).mpr (total _ _)
  change Groups.run _ (packet xs 0 0 0 (pack c 0)) = _
  rw [rows_eval, groups_run, ht]
  change Groups.eval _ (Groups.eval _ (live xs (step P c))) = _
  by_cases h : (step P c).pc = done
  · rw [if_pos h, collect_done out done xs _ h, finish, seed_off]
  · rw [if_neg h, collect_wait out done xs _ h, live, seed_off]

theorem run_spec (P : Program q 4 k) (f : Fin k → Option (Fin 5)) (out : Fin 8 → Fin k)
    (start done : Fin q) (total : ∀ i t, P.table i t ≠ none)
    (xs : Fin 5 → Record) (ys : Fin 8 → Record) (T : ℕ) (hpos : 0 < T)
    (hdone : (run P (init f start xs) T).pc = done)
    (hbefore : ∀ t, t < T → (run P (init f start xs) t).pc ≠ done)
    (hstacks : ∀ i, (run P (init f start xs) T).stacks (out i) = ys i) :
    let trace := Coupled.logical (rows P f out start done) (entry xs)
    trace (T+1) = finish xs ys ∧ (∀ t i, |trace t i| ≤ 1) ∧
      (∀ t, t < T+1 → trace t (hdr 2) = 0) := by
  intro trace
  have tick (t : ℕ) : trace (t+1) = Groups.run (rows P f out start done) (trace t) := rfl
  have first : trace 0 = entry xs := rfl
  have active (t : ℕ) (ht : t < T) : trace (t+1) = live xs (run P (init f start xs) t) := by
    induction t with
    | zero => exact rows_entry P f out start done xs
    | succ t ih =>
      rw [tick, ih (by omega), rows_step P f out start done total, ← run_succ,
        if_neg (hbefore (t+1) ht)]
  have last : trace (T+1) = finish xs ys := by
    have eq : T - 1 + 1 = T := by omega
    rw [tick, ← eq, active (T-1) (by omega), rows_step P f out start done total,
      ← run_succ, eq, if_pos hdone]
    exact congrArg (finish xs) (funext hstacks)
  have fixed (n : ℕ) : trace (T+1+n) = finish xs ys := by
    induction n with
    | zero => exact last
    | succ n ih => rw [Nat.add_succ, tick, ih, rows_finish]
  refine ⟨last, ?_, ?_⟩
  · intro t i
    by_cases ht : t < T+1
    · cases t with
      | zero =>
        rw [first, entry]
        exact packet_bound xs (by simp) (by simp) (by simp) (by simp) i
      | succ t =>
        rw [active t (by omega), live]
        exact packet_bound xs (by simp) (by simp) (by simp) (pack_hi _) i
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt ht)
      rw [fixed, finish]
      exact packet_bound xs (by simp) (by simp) (fun _ => Machine.abs_encode_le_one _) (by simp) i
  · intro t ht
    change trace t (ctrl 2) = 0
    cases t with
    | zero => rw [first, entry, packet_ctrl]; rw [if_neg (by decide : (2:Fin 3) ≠ 0), if_neg (by decide : (2:Fin 3) ≠ 1)]
    | succ t => rw [active t (by omega), live, packet_ctrl]; rw [if_neg (by decide : (2:Fin 3) ≠ 0), if_neg (by decide : (2:Fin 3) ≠ 1)]

end
end Coconut.G3SetupTape.Wrap

namespace Coconut.G3SetupTape
noncomputable section

open C7FixedTrialToRecords
open C7R6StackTable (Config)

set_option maxRecDepth 8000
set_option maxHeartbeats 900000

/-- The three copies are p, V and N. No scan of the padded length or
the exponent is needed. All five physical input slots are retained. -/
def srcIndex (i : Fin 3) : Fin 5 := ⟨2*i.val, by omega⟩

def clean (I : Fin 3 → Tape) (O : Fin 8 → Tape) (t x : Tape) : S :=
  ⟨x,[],[],[],[],[],[],t,[],I,O⟩

/-- Avoid expansion of numerals such as 5^20 by kernel conversion when
the machine dimensions occur under Fin. Both dimensions are fixed by
the construction, with their exact equalities below. -/
opaque dimension (n : ℕ) : {k : ℕ // k = n} := ⟨n,rfl⟩
def Q (A : Code) := (dimension (Fintype.card (Option A.PC))).val
def K := (dimension (Fintype.card Lane)).val
theorem Q_exact (A : Code) : Q A = Fintype.card (Option A.PC) := (dimension _).property
theorem K_exact : K = Fintype.card Lane := (dimension _).property
def index (A : Code) : Option A.PC ≃ Fin (Q A) :=
  (Fintype.equivFin _).trans (finCongr (Q_exact A).symm)
def addr : Lane ≃ Fin K := (Fintype.equivFin _).trans (finCongr K_exact.symm)

def encodeState (A : Code) (i : Option A.PC) (s : S) : Config (Q A) 4 K :=
  ⟨index A i, fun j => s.get (addr.symm j)⟩

/-- The return edge becomes an ordinary holding control state. The
outer done port is driven by this PC, not by a missing table entry. -/
def commandAt (A : Code) : Option A.PC → H → Option A.PC × M
  | none, _ => (none, hold)
  | some i, h => A.tick i h

def program (A : Code) : C7R6StackTable.Program (Q A) 4 K where
  table pc top :=
    let u := commandAt A ((index A).symm pc) (tab fun i => top (addr i))
    some ⟨index A u.1, fun j => u.2.get (addr.symm j)⟩

theorem program_total (A : Code) : ∀ i t, (program A).table i t ≠ none := by
  intro i t
  simp [program]

theorem program_step (A : Code) (i : A.PC) (s : S) (j : Option A.PC) (d : M)
    (e : A.tick i (see s) = (j,d)) :
    C7R6StackTable.step (program A) (encodeState A (some i) s) =
      encodeState A j (put d s) := by
  unfold see at e
  simp only [C7R6StackTable.step, C7R6StackTable.instruction, program, encodeState,
    Equiv.symm_apply_apply, commandAt, e, put, tab_get]

theorem program_head (A : Code) (c : Config (Q A) 4 K) (n : ℕ) :
    C7R6StackTable.run (program A) c (n+1) =
      C7R6StackTable.run (program A) (C7R6StackTable.step (program A) c) n :=
  Function.iterate_succ_apply _ _ _

/-- A derivation accounts for every transition and reaches the return
PC for the first time at its own length. -/
theorem Path.run_first {A : Code} {i : Option A.PC} {s t : S} {n : ℕ}
    (p : Path A i s t n) :
    C7R6StackTable.run (program A) (encodeState A i s) n = encodeState A none t ∧
      ∀ u, u < n → (C7R6StackTable.run (program A) (encodeState A i s) u).pc ≠ index A none := by
  induction p with
  | fin => exact ⟨rfl, fun u hu => False.elim (Nat.not_lt_zero u hu)⟩
  | @more i s t j d n e _ ih =>
    have first (u : ℕ) :
        C7R6StackTable.run (program A) (encodeState A (some i) s) (u+1) =
          C7R6StackTable.run (program A) (encodeState A j (put d s)) u := by
      rw [program_head, program_step A i s j d e]
    refine ⟨(first n).trans ih.1, ?_⟩
    intro u hu
    cases u with
    | zero =>
      change index A (some i) ≠ index A none
      intro bad
      cases (index A).injective bad
    | succ u =>
      rw [first]
      exact ih.2 u (Nat.lt_of_succ_lt_succ hu)

def inputMap (j : Fin K) : Option (Fin 5) :=
  match addr.symm j with
  | .src i => some (srcIndex i)
  | _ => none

def outputMap (i : Fin 8) : Fin K := addr (.dst i)

theorem inlet_eq (A : Code) (xs : Fin 5 → Tape) :
    Wrap.init inputMap (index A (some A.start)) xs =
      encodeState A (some A.start) (clean (fun i => xs (srcIndex i)) (fun _ => []) [] []) := by
  unfold Wrap.init encodeState
  congr 1
  funext j
  unfold inputMap
  cases addr.symm j <;> rfl

theorem outlet_eq (A : Code) (xs : Fin 5 → Tape) (ys : Fin 8 → Tape) (i : Fin 8) :
    (encodeState A none (clean (fun j => xs (srcIndex j)) ys [] [])).stacks (outputMap i) = ys i := by
  simp only [encodeState, outputMap, Equiv.symm_apply_apply, clean, Mem.get]

abbrev aOf (A : Code) := Wrap.a (Q A) K
abbrev gOf (A : Code) := Wrap.g (Q A) K

def rowsOf (A : Code) : List (Groups.Group (aOf A) (gOf A)) :=
  Wrap.rows (program A) inputMap outputMap (index A (some A.start)) (index A none)

def entryOf (A : Code) (xs : Fin 5 → Tape) : Vec (aOf A) :=
  Wrap.entry (q := Q A) (k := K) xs

def finishOf (A : Code) (xs : Fin 5 → Tape) (ys : Fin 8 → Tape) : Vec (aOf A) :=
  Wrap.finish (q := Q A) (k := K) xs ys

theorem assemble (A : Code) (xs : Fin 5 → Tape) (ys : Fin 8 → Tape) (B : ℕ)
    (h : Ex A (clean (fun i => xs (srcIndex i)) (fun _ => []) [] [])
      (clean (fun i => xs (srcIndex i)) ys [] []) B) :
    ∃ T ≤ B+1,
      let tr := Coupled.logical (rowsOf A) (entryOf A xs)
      tr T = finishOf A xs ys ∧ (∀ t i, |tr t i| ≤ 1) ∧
        ∀ t, t < T → tr t (Wrap.hdr 2) = 0 := by
  obtain ⟨n, hn, p⟩ := h
  have hp : 0 < n := by
    cases n with
    | zero => cases p
    | succ n => exact Nat.succ_pos _
  obtain ⟨final, earlier⟩ := p.run_first
  rw [← inlet_eq A xs] at final earlier
  refine ⟨n+1, Nat.succ_le_succ hn, ?_⟩
  refine Wrap.run_spec (program A) inputMap outputMap (index A (some A.start)) (index A none)
    (program_total A) xs ys n hp ?_ earlier ?_
  · exact congrArg C7R6StackTable.Config.pc final
  · intro i
    rw [final, outlet_eq]

end
end Coconut.G3SetupTape

namespace Coconut.G3SetupTape
open F4ReciprocalBitStream (Glyph recordBit valueLE frame)
set_option maxRecDepth 8000
set_option maxHeartbeats 1200000
local infixr:60 " >>>ₜ " => seqC

open ConstantParserPrefixCost (binary)
open C7RecoveredLengthRecords (payload)
open LoaderPrefixBudget (positionBudget)

def ensure := op fun h => if h.x.isSome then hold else {hold with x:=.push 0}

theorem ensure_ex (m : S) (n : ℕ) :
    Ex ensure {m with x:=digs n.bits} {m with x:=digs (binary n).reverse} 1 := by
  have a := act (fun h => if h.x.isSome then hold else {hold with x:=.push 0})
    {m with x:=digs n.bits}
  cases n with
  | zero =>
    simp only [binary,show Nat.bits 0 = [] by simp]
    rw [show Nat.bits 0 = [] by simp] at a
    exact a
  | succ k =>
    rw [binary,if_neg (by omega),List.reverse_reverse]
    change Ex _ _ (put (if (digs (k+1).bits).head?.isSome then hold else
      {hold with x:=.push 0}) _) _ at a
    rw [nonempty_bits,if_pos rfl,put_hold] at a
    exact a

def pushDst (i : Fin 8) (d : Glyph) := op (fun _ => (Port.dst i).write (.push d) hold)
def emitC (i : Fin 8) :=
  ensure >>>ₜ pushDst i 3 >>>ₜ move .x (.dst i) >>>ₜ pushDst i 2

theorem push_ex (m : S) (i : Fin 8) (d : Glyph) :
    Ex (pushDst i d) m {m with dst:=Function.update m.dst i (d::m.dst i)} 1 := by
  have a := act (fun _ => (Port.dst i).write (.push d) hold) m
  have h : put ((Port.dst i).write (.push d) hold) m =
      {m with dst:=Function.update m.dst i (d::m.dst i)} :=
    congrArg (fun f => {m with dst:=f}) (writeDst (m:=m) (i:=i) (a:=.push d))
  rw [h] at a
  exact a

theorem emit_ex (m : S) (i : Fin 8) (n : ℕ) (fresh : m.dst i = []) :
    Ex (emitC i) {m with x:=digs n.bits}
      {m with x:=[],dst:=Function.update m.dst i (frame (binary n))} (2*n.bits.length+6) := by
  have a := ensure_ex m n
  have b := push_ex {m with x:=digs (binary n).reverse} i 3
  let f := fun x t => {m with x:=x,dst:=Function.update m.dst i t}
  have c := flip_ex .x (.dst i) f (by intros; rfl) (by
    intro x t d
    have e := writeDst (m:=f (d::x) t) (i:=i) (a:=.push d)
    change _ = Function.update (Function.update m.dst i t) i
      (C7R6StackTable.Act.apply (.push d) (Function.update m.dst i t i)) at e
    rw [Function.update_self,Function.update_idem] at e
    exact congrArg (fun g => {m with x:=x,dst:=g}) e) (binary n).reverse [3]
  rw [List.reverse_reverse,List.length_reverse] at c
  have d := push_ex (f [] (digs (binary n) ++ [3])) i 2
  simp only [fresh] at b
  simp only [f,Function.update_self,Function.update_idem] at d
  refine (a.thenC (b.link c d)).le ?_
  unfold binary
  split <;> simp; omega

def oneField (i : Fin 8) := (E.expr i).compile >>>ₜ emitC i

def issue : List (Fin 8) → Code
  | [] => op (fun _ => hold)
  | i::l => oneField i >>>ₜ issue l

def units : List (Fin 8) → ℕ
  | [] => 1
  | i::l => (E.expr i).charge+1+units l

def batch := issue (List.finRange 8)
def fields (p n σ : ℕ) (i : Fin 8) := frame (binary (output p n σ i))

def overlay (p n σ : ℕ) (l : List (Fin 8)) (O : Fin 8 → Tape) (j : Fin 8) :=
  if j ∈ l then fields p n σ j else O j

theorem issue_ex (p n σ : ℕ) (hp : 0 < p) (hn : 0 < n) (I : Fin 3 → Tape)
    (hin : ∀ i, I i = frame ((env p n σ i).bits.reverse))
    (l : List (Fin 8)) (O : Fin 8 → Tape) (nd : l.Nodup) (fresh : ∀ i ∈ l, O i = []) :
    Ex (issue l) (clean I O [] []) (clean I (overlay p n σ l O) [] [])
      (units l * chunk (limit p n σ)) := by
  induction l generalizing O with
  | nil =>
    have h : overlay p n σ [] O = O := by funext j; simp [overlay]
    rw [h,units,one_mul]
    exact (act (fun _ => hold) (clean I O [] [])).le
      (by have := chunk_lin (Nat.zero_le (limit p n σ)); omega)
  | cons i l ih =>
    obtain ⟨hi,d⟩ := List.nodup_cons.mp nd
    have hw := expr_wid p n σ hp hn i
    let m := clean I O [] []
    obtain ⟨len,a⟩ := compile_ex (E.expr i) m (env p n σ) hin [] _ hw
    rw [expr_val p n σ hp hn i] at len a
    have b := emit_ex m i (output p n σ i) (fresh i (by simp))
    let R := Function.update O i (fields p n σ i)
    have c := ih R d (by
      intro j hj
      have e : j ≠ i := by rintro rfl; contradiction
      simp [R,e,fresh j (by simp [hj])])
    have r : overlay p n σ l R = overlay p n σ (i::l) O := by
      funext j
      by_cases e : j=i
      · subst j; simp [overlay,R,hi]
      · simp [overlay,R,e]
    rw [r] at c
    refine ((a.thenC b).thenC c).le ?_
    rw [units,Nat.add_mul,Nat.add_mul,one_mul]
    have := chunk_lin (len.trans hw)
    omega

theorem batch_ex (p n σ : ℕ) (hp : 0 < p) (hn : 0 < n) (I : Fin 3 → Tape)
    (hin : ∀ i, I i = frame ((env p n σ i).bits.reverse)) :
    Ex batch (clean I (fun _ => []) [] []) (clean I (fields p n σ) [] [])
      (units (List.finRange 8) * chunk (limit p n σ)) := by
  have h := issue_ex p n σ hp hn I hin (List.finRange 8) (fun _ => [])
    (List.nodup_finRange _) (by simp)
  rw [show overlay p n σ (List.finRange 8) (fun _ => []) = fields p n σ from
    by funext j; simp [overlay]] at h
  exact h

end Coconut.G3SetupTape

namespace Coconut.G3SetupTape
open F4ReciprocalBitStream (Glyph recordBit valueLE frame)
set_option maxRecDepth 8000
set_option maxHeartbeats 1200000
local infixr:60 " >>>ₜ " => seqC

open ConstantParserPrefixCost (binary)
open C7RecoveredLengthRecords (payload)
open LoaderPrefixBudget (positionBudget)
open G5SharpLoadTime (logN)

def raw (p σ : ℕ) (w v N : List Bool) (i : Fin 5) : Tape :=
  frame (match i.val with
    | 0 => binary p
    | 1 => w
    | 2 => v
    | 3 => binary σ
    | _ => N)

theorem firstBit (v : List Bool) (t : ℕ) (h : valueLE (true::v).reverse = t) :
    true::v = t.bits.reverse := by
  have e := trim_eq (true::v).reverse
  rw [List.reverse_reverse,h] at e
  exact e

theorem canonicalN (n : ℕ) : payload (n+2) = (n+2).bits.reverse := by
  obtain ⟨v,e⟩ := C7FixedTrialToRecords.NextTrial.canonical (n+2) (by omega)
  rw [e]
  exact firstBit v _ (by rw [← e,C7RecoveredLengthRecords.payload_value])

theorem raw_input (p n σ : ℕ) (w y : List Bool) (hp : 0 < p)
    (hv : valueLE (true::y).reverse = positionBudget (n+2) σ) :
    ∀ i, raw p σ w (true::y) (payload (n+2)) (srcIndex i) =
      frame ((env p n σ i).bits.reverse) := by
  intro i
  fin_cases i
  · exact congrArg frame (show binary p = p.bits.reverse from if_neg hp.ne')
  · exact congrArg frame (firstBit y _ hv)
  · exact congrArg frame (canonicalN n)

/-- One external step loads, or runs and simultaneously collects on return.
The final control edge is part of the time bound. -/
def ticks (p n σ : ℕ) := units (List.finRange 8) * chunk (limit p n σ) + 1

def factor (p : ℕ) := units (List.finRange 8) * 100 * (1026*(1+p))^3 + 1

theorem ticks_majorant (p n σ X : ℕ) (hx : 0<X)
    (h : (1+p)*(n+2)^2+σ ≤ (1+p)*X) :
    ticks p n σ ≤ factor p * X^3 := by
  have b : limit p n σ + 2 ≤ (1026*(1+p))*X := by
    unfold limit
    nlinarith
  have e := Nat.mul_le_mul_left (units (List.finRange 8) * 100) (Nat.pow_le_pow_left b 3)
  unfold ticks chunk factor
  rw [mul_pow] at e
  rw [← Nat.mul_assoc, Nat.add_mul, one_mul, Nat.mul_assoc _ (_^3)]
  exact Nat.add_le_add e (show 1 ≤ X^3 from Nat.succ_le_of_lt (by positivity))

theorem ticks_uniform (p n σ : ℕ) :
    ticks p n σ ≤ factor p * (n+2+σ)^6 := by
  rw [show 6=2*3 by rfl,pow_mul]
  exact ticks_majorant p n σ _ (by positivity) (by
    have h : σ ≤ (1+p)*(2*(n+2)*σ+σ^2) := by
      exact le_trans (by nlinarith : σ ≤ 2*(n+2)*σ+σ^2)
        (Nat.le_mul_of_pos_left _ (by omega))
    nlinarith)

def fixedFactor (p σ : ℕ) := factor p * (1+σ)^3
theorem ticks_fixed (p n σ : ℕ) :
    ticks p n σ ≤ fixedFactor p σ * (n+2)^6 * logN n := by
  have l : 0 < logN n := Nat.clog_pos (by decide : 1 < 2) (by omega : 2 ≤ n+2)
  apply le_trans _ (Nat.le_mul_of_pos_right _ l)
  unfold fixedFactor
  rw [show 6=2*3 by rfl,pow_mul,Nat.mul_assoc,← mul_pow]
  apply ticks_majorant _ _ _ _ (by positivity)
  have e := Nat.le_mul_of_pos_right σ (show 0 < (1+p)*(n+2)^2 by positivity)
  nlinarith

/-- G.4 allowance, before choosing σ. Even a single stage suffices if
its fixed rate dominates factor p. -/
theorem ticks_prefix (p n σ : ℕ) :
    ticks p n σ ≤ factor p * LoaderPrefixBudget.prefixWidth (n+2) σ ^ 8 := by
  have h : σ ≤ Nat.clog 2 (positionBudget (n+2) σ) := by
    have e := Nat.clog_mono_right 2 (show 2^σ ≤ positionBudget (n+2) σ from
      Nat.le_mul_of_pos_right _ (by positivity))
    rwa [Nat.clog_pow 2 _ (by decide)] at e
  apply (ticks_uniform p n σ).trans
  apply Nat.mul_le_mul_left
  unfold LoaderPrefixBudget.prefixWidth
  exact (Nat.pow_le_pow_left (Nat.add_le_add_left h (n+2)) 6).trans
    (Nat.pow_le_pow_right (by omega) (by decide))

theorem ticks_extra (P : G5SharpLoadTime.Program) (p n : ℕ) (h : fixedFactor p P.sigma ≤ P.rate) :
    ticks p n P.sigma ≤ G5SharpLoadTime.extra P n := by
  apply (ticks_fixed p n P.sigma).trans
  rw [show G5SharpLoadTime.extra P n = P.rate * (n+2)^6 * logN n by
    unfold G5SharpLoadTime.extra G5SharpLoadTime.scan; ring]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h)

noncomputable section
abbrev a := aOf batch
abbrev g := gOf batch
def rows : List (Groups.Group a g) := rowsOf batch
def step : Vec a → Vec a := Groups.run rows
def entry (p σ : ℕ) (w v N : List Bool) : Vec a := entryOf batch (raw p σ w v N)
def done (p n σ : ℕ) (w v : List Bool) : Vec a :=
  finishOf batch (raw p σ w v (payload (n+2))) (fields p n σ)

def orbit (x : Vec a) := C7FixedTrialToRecords.Coupled.logical rows x

theorem orbit_succ (x : Vec a) (i : ℕ) : orbit x (i+1) = step (orbit x i) := rfl

theorem width_min : 16 ≤ a := Nat.le_add_right _ _

theorem rows_length : rows.length = 5 :=
  Wrap.rows_length (program batch) inputMap outputMap (index batch (some batch.start))
    (index batch none)

theorem entry_ports (p σ : ℕ) (w v N : List Bool) :
    let x := entry p σ w v N
    x (Wrap.ctrl 0) = 1 ∧ x (Wrap.ctrl 1) = 1 ∧ x (Wrap.ctrl 2) = 0 ∧
      (∀ i, x (Wrap.input i) = Stack.encode (raw p σ w v N i)) ∧
      (∀ i, x (Wrap.result i) = 0) ∧ (∀ i, x (Wrap.mem i) = 0) := by
  simp only [entry,entryOf,Wrap.entry,Wrap.packet_ctrl,Wrap.packet_input,
    Wrap.packet_result,Wrap.packet_mem,Pi.zero_apply]
  simp [show (1 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 0 by decide,
    show (2 : Fin 3) ≠ 1 by decide]

theorem done_ports (p n σ : ℕ) (w v : List Bool) :
    let x := done p n σ w v
    x (Wrap.ctrl 0) = 1 ∧ x (Wrap.ctrl 1) = 0 ∧ x (Wrap.ctrl 2) = 1 ∧
      (∀ i, x (Wrap.input i) = Stack.encode (raw p σ w v (payload (n+2)) i)) ∧
      (∀ i, x (Wrap.result i) = Stack.encode (fields p n σ i)) ∧ (∀ i, x (Wrap.mem i) = 0) := by
  simp only [done,finishOf,Wrap.finish,Wrap.packet_ctrl,Wrap.packet_input,
    Wrap.packet_result,Wrap.packet_mem,Pi.zero_apply]
  simp [show (1 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 0 by decide,
    show (2 : Fin 3) ≠ 1 by decide]

theorem done_fixed (p n σ : ℕ) (w v : List Bool) :
    step (done p n σ w v) = done p n σ w v :=
  Wrap.rows_finish (program batch) inputMap outputMap (index batch (some batch.start))
    (index batch none) _ _

theorem run_spec (p n σ : ℕ) (c : Bool) (z y : List Bool) (hp : 0 < p) (hn : 0 < n)
    (_len : valueLE (c::z).reverse = n)
    (hv : valueLE (true::y).reverse = positionBudget (n+2) σ) :
    ∃ T ≤ ticks p n σ,
      let tr := orbit (entry p σ (c::z) (true::y) (payload (n+2)))
      tr T = done p n σ (c::z) (true::y) ∧
      (∀ t, ScaleBounds.Bounded 1 (tr t)) ∧ ∀ t < T, tr t (Wrap.hdr 2) = 0 :=
  assemble batch (raw p σ (c::z) (true::y) (payload (n+2))) (fields p n σ) _
    (batch_ex p n σ hp hn _ (raw_input p n σ (c::z) y hp hv))

/-- Closed form of the incoming vector used by the enclosing loader.
Using the raw five words here keeps the dependency directed outwards. -/
def incomingVal (p σ : ℕ) (w v N : List Bool) (j : ℕ) : ℝ :=
  match j with
  | 0 | 1 => 1
  | 3 => Stack.encode (frame (binary p))
  | 4 => Stack.encode (frame w)
  | 5 => Stack.encode (frame v)
  | 6 => Stack.encode (frame (binary σ))
  | 7 => Stack.encode (frame N)
  | _ => 0

def incoming (p σ : ℕ) (w v N : List Bool) : Vec a := fun j => incomingVal p σ w v N j.val

theorem incoming_eq (p σ : ℕ) (w v N : List Bool) :
    incoming p σ w v N = entry p σ w v N := by
  obtain ⟨u,s,d,x,r,b⟩ := entry_ports p σ w v N
  funext j
  let y := entry p σ w v N
  let f := incoming p σ w v N
  refine Fin.addCases (motive:=fun i => f i = y i) (fun i => ?_) (fun i => ?_) j
  · refine Fin.addCases (motive:=fun i : Fin (8+8) => f (Wrap.hdr i) = y (Wrap.hdr i))
      (fun k => ?_) (fun k => ?_) (show Fin (8+8) from i)
    · refine Fin.addCases (motive:=fun i : Fin (3+5) =>
          f (Wrap.hdr (Fin.castAdd 8 i)) = y (Wrap.hdr (Fin.castAdd 8 i)))
          (fun l => ?_) (fun l => ?_) (show Fin (3+5) from k)
      · fin_cases l
        · exact u.symm
        · exact s.symm
        · exact d.symm
      · change _ = entry p σ w v N (Wrap.input l)
        rw [x]
        fin_cases l <;> rfl
    · refine Eq.trans ?_ (r k).symm
      fin_cases k <;> rfl
  · refine Eq.trans ?_ (b i).symm
    exact (congrArg (incomingVal p σ w v N) (Nat.add_comm 16 i.val)).trans rfl

def stopPort : Fin a := Wrap.hdr 2
def resultPort (i : Fin 8) : Fin a := Wrap.result i

/-- Direct arguments for through_local, plus the eight physical readouts.
The caller also gets the full vector equality and both clocks. -/
theorem local_ready (p n σ : ℕ) (c : Bool) (z y : List Bool) (hp : 0 < p) (hn : 0 < n)
    (len : valueLE (c::z).reverse = n)
    (hv : valueLE (true::y).reverse = positionBudget (n+2) σ) :
    let u := C7FixedTrialToRecords.Coupled.logical rows
      (incoming p σ (c::z) (true::y) (payload (n+2)))
    ∃ T, 0<T ∧ (∀ i<T, u i stopPort=0) ∧ u T stopPort=1 ∧
      (∀ i≤T, ScaleBounds.Bounded 1 (u i)) ∧
      u T = done p n σ (c::z) (true::y) ∧
      (∀ i, u T (resultPort i) = Stack.encode (frame (binary (output p n σ i)))) ∧
      T ≤ ticks p n σ ∧ T ≤ factor p * LoaderPrefixBudget.prefixWidth (n+2) σ ^ 8 ∧
      T ≤ fixedFactor p σ * (n+2)^6 * logN n := by
  rw [incoming_eq]
  obtain ⟨T,ht,out,box,pre⟩ := run_spec p n σ c z y hp hn len hv
  obtain ⟨_,_,flag,_,values,_⟩ := done_ports p n σ (c::z) (true::y)
  have atT := (congrFun out (Wrap.ctrl 2)).trans flag
  have pos : 0 < T := by
    by_contra h
    have eq : T=0 := by omega
    rw [eq] at atT
    have off := (entry_ports p σ (c::z) (true::y) (payload (n+2))).2.2.1
    exact zero_ne_one (off.symm.trans atT)
  exact ⟨T,pos,pre,atT,fun i _ => box i,out,
    fun i => (congrFun out (resultPort i)).trans (values i),
    ht,ht.trans (ticks_prefix ..),ht.trans (ticks_fixed ..)⟩

end
end Coconut.G3SetupTape

namespace Coconut.G3SetupTape.Ratio
open F4ReciprocalBitStream (Glyph recordBit valueLE frame)
open C7FixedTrialToRecords
open ConstantParserPrefixCost (binary)
set_option maxRecDepth 8000
set_option maxHeartbeats 1200000
local infixr:60 " >>>ₜ " => seqC

/-! F.4 precision tapes. x and e are least-significant digit first.
The only carry storage is one mark on b. r receives the sum in reverse
order, including any zeroes which need to be stripped. -/

def digit (x : Option Glyph) : Bool := x == some 1
def col (x y c : Bool) := x.toNat + y.toNat + c.toNat
def low (x y c : Bool) := decide (col x y c % 2 = 1)
def high (x y c : Bool) := decide (2 ≤ col x y c)

theorem column (x y c : Bool) :
    (low x y c).toNat + 2 * (high x y c).toNat =
    x.toNat + y.toNat + c.toNat := by
  cases x <;> cases y <;> cases c <;> decide

def mark (b : Bool) : Tape := if b then [1] else []

def addAct (h : H) : M :=
  let x := digit h.x
  let y := digit h.e
  let c := h.b.isSome
  { hold with x := .pop, e := .pop, r := .push (recordBit (low x y c)),
              b := if high x y c then (if c then .keep else .push 1) else .pop }

def more (h : H) := h.x.isSome || h.e.isSome || h.b.isSome
def ripple := loop more (op addAct)

def atCol (m : S) (x y : List Bool) (c : Bool) (r : Tape) : S :=
  {m with x := digs x, e := digs y, b := mark c, r := r}

def hd (x : List Bool) := x.head?.getD false

theorem hd_val (x : List Bool) :
    valueLE x = (hd x).toNat + 2*valueLE x.tail := by
  cases x with
  | nil => rfl
  | cons a x => cases a <;> rfl

theorem push_col (m : S) (x y : List Bool) (c : Bool) (r : Tape) :
    put (addAct (see (atCol m x y c r))) (atCol m x y c r) =
      atCol m x.tail y.tail (high (hd x) (hd y) c) (recordBit (low (hd x) (hd y) c)::r) := by
  cases x with
  | nil => cases y with
    | nil => cases c <;> rfl
    | cons d y => cases d <;> cases c <;> rfl
  | cons a x => cases y with
    | nil => cases a <;> cases c <;> rfl
    | cons d y => cases a <;> cases d <;> cases c <;> rfl

theorem ripple_ex (m : S) (x y : List Bool) (c : Bool) (r : Tape) :
    ∃ w : List Bool, valueLE w = valueLE x + valueLE y + c.toNat ∧
      w.length ≤ x.length + y.length + 1 ∧
      Ex ripple (atCol m x y c r) (atCol m [] [] false (digs w.reverse ++ r))
        (2*(x.length+y.length)+3) := by
  by_cases h : x=[] ∧ y=[]
  · obtain ⟨rfl,rfl⟩ := h
    cases c with
    | false =>
      exact ⟨[],rfl,by decide,(stop (f:=more) (A:=op addAct)
        (s:=atCol m [] [] false r) rfl).le (by simp)⟩
    | true =>
      have a := act addAct (atCol m [] [] true r)
      rw [push_col] at a
      have u := go (f:=more) (s:=atCol m [] [] true r) rfl a
        (stop (f:=more) (A:=op addAct) (s:=atCol m [] [] false (1::r)) rfl)
      exact ⟨[true],rfl,by decide,u⟩
  have step : x.tail.length + y.tail.length < x.length + y.length := by
    cases x <;> cases y <;> simp_all
    omega
  have goOn : more (see (atCol m x y c r)) = true := by
    cases x <;> cases y
    · exact (h ⟨rfl,rfl⟩).elim
    all_goals rfl
  let b := low (hd x) (hd y) c
  let d := high (hd x) (hd y) c
  obtain ⟨w,v,l,t⟩ := ripple_ex m x.tail y.tail d (recordBit b :: r)
  refine ⟨b::w,?_,by rw [List.length_cons]; omega,?_⟩
  · have e : b.toNat + 2*d.toNat = (hd x).toNat + (hd y).toNat + c.toNat :=
      column (hd x) (hd y) c
    rw [hd_val (b::w), hd_val x, hd_val y, show hd (b::w) = b from rfl, List.tail_cons]
    omega
  · have a := act addAct (atCol m x y c r)
    rw [push_col] at a
    rw [List.reverse_cons,show digs (w.reverse++[b]) = digs w.reverse++[recordBit b] from
      List.map_append,List.append_assoc,List.singleton_append]
    exact (go goOn a t).le (by omega)
termination_by x.length + y.length

def addSaved := move .t .e >>>ₜ op (fun _ => {hold with t:=.pop}) >>>ₜ
  ripple >>>ₜ shave .r >>>ₜ move .r .x

theorem addSaved_ex (m : S) (t : Tape) (x y : ℕ) :
    (x+y).bits.length ≤ x.bits.length + y.bits.length + 1 ∧
    Ex addSaved (reg m (spill y.bits t) x.bits) (reg m t (x+y).bits)
      (10*(x.bits.length+y.bits.length)+12) := by
  let z := reg m t []
  have a := move_ex .t .e (fun t e => {reg m t x.bits with t:=t,e:=e})
    (by intros; rfl) (by intros; rfl) y.bits.reverse [] (3::t) rfl
  rw [List.reverse_reverse,List.append_nil,List.length_reverse] at a
  have b := act (fun _ => {hold with t:=.pop}) {reg m t x.bits with t:=3::t,e:=digs y.bits}
  obtain ⟨w,h,l,r⟩ := ripple_ex z x.bits y.bits false []
  rw [value_bits,value_bits,show false.toNat = 0 by rfl,Nat.add_zero] at h
  rw [List.append_nil] at r
  have len := bits_bound w
  rw [h] at len
  have s := drop_ex .r (fun r => {z with r:=r}) (by intros; rfl) (by intros; rfl) w.reverse
  rw [trim_eq,h,List.length_reverse] at s
  have u := flip_ex .r .x (fun r x => {z with r:=r,x:=x}) (by intros; rfl)
    (by intros; rfl) (x+y).bits.reverse []
  rw [List.reverse_reverse,List.append_nil,List.length_reverse] at u
  exact ⟨len.trans l,(a.link b (r.link s u)).le (by omega)⟩

end Coconut.G3SetupTape.Ratio

namespace Coconut.G3SetupTape.Ratio
open F4ReciprocalBitStream (Glyph recordBit valueLE frame)
open C7FixedTrialToRecords
open ConstantParserPrefixCost (binary)
set_option maxRecDepth 8000
set_option maxHeartbeats 1200000
local infixr:60 " >>>ₜ " => seqC

/-- A sum of existing programs. Each call evaluates the right operand on
the same three source copies, saves it on t and invokes the serial adder. -/
inductive SumCode where
  | atom (e : E)
  | add (u v : SumCode)

namespace SumCode

def val (ρ : Fin 3 → ℕ) : SumCode → ℕ
  | .atom e => e.val ρ
  | .add u v => val ρ u + val ρ v

def wid (ρ : Fin 3 → ℕ) : SumCode → ℕ
  | .atom e => e.wid ρ
  | .add u v => wid ρ u + wid ρ v + 1

def compile : SumCode → Code
  | .atom e => e.compile
  | .add u v => compile v >>>ₜ saveC >>>ₜ compile u >>>ₜ addSaved

def charge : SumCode → ℕ
  | .atom e => e.charge
  | .add u v => charge u + charge v + 2

theorem execute (e : SumCode) (m : S) (ρ : Fin 3 → ℕ) (I : Input m ρ)
    (t : Tape) (B : ℕ) (h : e.wid ρ ≤ B) :
    (e.val ρ).bits.length ≤ e.wid ρ ∧
      Ex e.compile (reg m t []) (reg m t (e.val ρ).bits) (e.charge * chunk B) := by
  induction e generalizing t with
  | atom e => exact compile_ex e m ρ I t _ h
  | add u v hu hv =>
    rw [wid] at h
    obtain ⟨l,a⟩ := hv t (by omega)
    obtain ⟨k,b⟩ := hu (spill (v.val ρ).bits t) (by omega)
    obtain ⟨j,c⟩ := addSaved_ex m t (u.val ρ) (v.val ρ)
    rw [val,wid,compile,charge,Nat.add_mul,Nat.add_mul]
    refine ⟨j.trans (by omega),(a.thenC ((save_ex m t (v.val ρ).bits).link b c)).le ?_⟩
    have := chunk_lin (show (u.val ρ).bits.length + (v.val ρ).bits.length ≤ B by omega)
    omega

end SumCode

/-- Local 3, 5, 7 take the *signed* MSB-first words in setup 8, 9, 10. -/
def seed (s b t : ℕ) (i : Fin 5) : Tape :=
  match i.val with
  | 0 => frame (binary s)
  | 2 => frame (binary b)
  | 4 => frame (binary t)
  | _ => []

def three (s b t : ℕ) (i : Fin 3) : ℕ :=
  match i.val with
  | 0 => s
  | 1 => b
  | _ => t

theorem seed_eq (s b t : ℕ) (hs : 0<s) (hb : 0<b) (ht : 0<t) (i : Fin 3) :
    seed s b t (srcIndex i) = frame (three s b t i).bits.reverse := by
  fin_cases i
  · exact congrArg frame (show binary s = s.bits.reverse from if_neg hs.ne')
  · exact congrArg frame (show binary b = b.bits.reverse from if_neg hb.ne')
  · exact congrArg frame (show binary t = t.bits.reverse from if_neg ht.ne')

def L (b t : ℕ) := b + Nat.clog 2 (t+2)
def u (s b t : ℕ) := t + 2*L b t + s + 3

def countCode : SumCode :=
  .add (.atom (.inp 1)) (.atom (.clog (.succ (.succ (.inp 2)))))

def budgetCode : SumCode :=
  .add (.add (.atom (.inp 2)) (.add countCode countCode))
       (.atom (.succ (.succ (.succ (.inp 0)))))

theorem count_eq (s b t : ℕ) : countCode.val (three s b t) = L b t := rfl

theorem budget_eq (s b t : ℕ) : budgetCode.val (three s b t) = u s b t := by
  change t + (L b t + L b t) + (s+1+1+1) = _
  unfold u
  omega

theorem precision_eq (n : ℕ) : F4ReciprocalBitStream.ceilLog2 n = Nat.clog 2 n := by
  apply Nat.le_antisymm
  · exact (F4ReciprocalBitStream.ceilLog2_le_iff _ _).mpr (Nat.le_pow_clog (by decide) n)
  · exact (Nat.clog_le_iff_le_pow (by decide : 1<2)).mpr
      ((F4ReciprocalBitStream.ceilLog2_le_iff _ _).mp le_rfl)

theorem paper_eq (n b t : ℕ) :
    L b t = F4ReciprocalBitStream.precision b t ∧
    u (3 + Nat.clog 2 n) b t = F4ReciprocalBitStream.digitBudget n b t := by
  unfold F4ReciprocalBitStream.digitBudget F4ReciprocalBitStream.precision u L
  rw [precision_eq,precision_eq]
  omega

/-- The output is an unsigned stack. There is no frame head or terminator. -/
def bare (i : Fin 8) := ensure >>>ₜ move .x (.dst i)

theorem bare_ex (m : S) (i : Fin 8) (n : ℕ) (fresh : m.dst i = []) :
    Ex (bare i) {m with x:=digs n.bits}
      {m with x:=[],dst:=Function.update m.dst i (digs (binary n))} (2*n.bits.length+4) := by
  let f := fun x t => {m with x:=x,dst:=Function.update m.dst i t}
  have c := flip_ex .x (.dst i) f (by intros; rfl) (by
    intro x t d
    have e := writeDst (m:=f (d::x) t) (i:=i) (a:=.push d)
    change _ = Function.update (Function.update m.dst i t) i
      (C7R6StackTable.Act.apply (.push d) (Function.update m.dst i t i)) at e
    rw [Function.update_self,Function.update_idem] at e
    exact congrArg (fun g => {m with x:=x,dst:=g}) e) (binary n).reverse []
  have eq (x : Tape) : f x [] = {m with x:=x} := by simp [f,← fresh]
  rw [List.reverse_reverse,List.length_reverse,List.append_nil,eq] at c
  refine ((ensure_ex m n).thenC c).le ?_
  unfold binary
  split <;> simp
  omega

theorem bare_encoding (n : ℕ) :
    Stack.encode (digs (binary n)) = EncodedConstantParser.bitStack (binary n) := rfl

def writeBare (i : Fin 8) (e : SumCode) := e.compile >>>ₜ bare i

theorem writeBare_ex (i : Fin 8) (e : SumCode) (I : Fin 3 → Tape) (O : Fin 8 → Tape)
    (ρ : Fin 3 → ℕ) (input : ∀ j, I j = frame (ρ j).bits.reverse)
    (fresh : O i = []) (B : ℕ) (h : e.wid ρ ≤ B) :
    Ex (writeBare i e) (clean I O [] [])
      (clean I (Function.update O i (digs (binary (e.val ρ)))) [] [])
      ((e.charge+1)*chunk B) := by
  let m := clean I O [] []
  obtain ⟨len,a⟩ := e.execute m ρ input [] _ h
  refine (a.thenC (bare_ex m i (e.val ρ) fresh)).le ?_
  rw [Nat.add_mul,one_mul]
  have := chunk_lin (len.trans h)
  omega

end Coconut.G3SetupTape.Ratio

namespace Coconut.G3SetupTape.Ratio
open F4ReciprocalBitStream (Glyph recordBit valueLE frame)
open C7FixedTrialToRecords
open ConstantParserPrefixCost (binary)
set_option maxRecDepth 8000
set_option maxHeartbeats 1200000
local infixr:60 " >>>ₜ " => seqC

open LoaderPrefixBudget (positionBudget)
open DecodePrecisionSchedule (coefficientBound toleranceDenominator)

def machine := writeBare 0 budgetCode >>>ₜ writeBare 1 countCode

def outs (s b t : ℕ) : Fin 8 → Tape :=
  Function.update (Function.update (fun _ => []) 0 (digs (binary (u s b t)))) 1
    (digs (binary (L b t)))

def cap (B : ℕ) := 8*B+14
def steps (B : ℕ) := 34 * chunk (cap B) + 1

theorem machine_ex (s b t B : ℕ) (hs : 0<s) (hb : 0<b) (ht : 0<t)
    (slen : s.bits.length ≤ B) (blen : b.bits.length ≤ B) (tlen : t.bits.length ≤ B) :
    Ex machine (clean (fun i => seed s b t (srcIndex i)) (fun _ => []) [] [])
      (clean (fun i => seed s b t (srcIndex i)) (outs s b t) [] [])
      (34 * chunk (cap B)) := by
  let ρ := three s b t
  have hL : countCode.wid ρ ≤ cap B := by
    change b.bits.length + (t.bits.length+1+1) + 1 ≤ 8*B+14
    omega
  have hu : budgetCode.wid ρ ≤ cap B := by
    have hw : countCode.wid ρ ≤ 2*B+3 := by
      change b.bits.length + (t.bits.length+1+1) + 1 ≤ _
      omega
    change t.bits.length + (countCode.wid ρ + countCode.wid ρ + 1) + 1 +
      (s.bits.length+1+1+1) + 1 ≤ 8*B+14
    omega
  let I := fun i => seed s b t (srcIndex i)
  have src := seed_eq s b t hs hb ht
  have a := writeBare_ex 0 budgetCode I (fun _ => []) (three s b t) src rfl _ hu
  rw [budget_eq] at a
  let mid := Function.update (fun _ : Fin 8 => ([] : Tape)) 0 (digs (binary (u s b t)))
  have c := writeBare_ex 1 countCode I mid (three s b t) src (by simp [mid]) _ hL
  rw [count_eq] at c
  have eq : (budgetCode.charge+1) + (countCode.charge+1) = 34 := rfl
  have h := a.thenC c
  rw [← Nat.add_mul,eq] at h
  exact h

/-- The width bound comes from the executed setup compiler. It concerns
only the first three output words, not the potentially padded input n. -/
theorem setup_lengths (p n σ : ℕ) (hp : 0<p) (hn : 0<n) (i : Fin 8) :
    (output p n σ i).bits.length ≤ limit p n σ := by
  let ρ := env p n σ
  let m := clean (fun j => frame (ρ j).bits.reverse) (fun _ => []) [] []
  have w := expr_wid p n σ hp hn i
  have h := (compile_ex (E.expr i) m ρ (fun _ => rfl) [] _ w).1
  rw [← expr_val p n σ hp hn i]
  exact h.trans w

theorem setup_pos (p n σ : ℕ) (hp : 0 < p) :
    0 < output p n σ 0 ∧ 0 < output p n σ 1 ∧ 0 < output p n σ 2 := by
  have pos {a b c : ℕ} (ha : 1 < a) (hb : 0 < b) (hc : 0 < c) :
      0 < Nat.clog 2 (a*b*c) := by
    apply Nat.clog_pos (by decide : 1 < 2)
    exact ha.trans_le ((Nat.le_mul_of_pos_right _ hb).trans (Nat.le_mul_of_pos_right _ hc))
  refine ⟨by change 0 < 3 + Nat.clog 2 n; omega,?_,?_⟩
  · exact pos (a:=48) (b:=p^3) (c:=(positionBudget (n+2) σ)^2)
      (by decide) (by positivity) (by unfold positionBudget; positivity)
  · exact pos (a:=8) (b:=coefficientBound p n+1) (c:=toleranceDenominator n)
      (by decide) (Nat.succ_pos _) (by unfold toleranceDenominator; positivity)

def ticks (p n σ : ℕ) := steps (limit p n σ)

theorem ticks_le_setup (p n σ : ℕ) :
    ticks p n σ ≤ 70 * G3SetupTape.ticks p n σ := by
  have eq (B : ℕ) : chunk (cap B) = 512 * chunk B := by
    unfold chunk cap
    ring
  unfold ticks steps G3SetupTape.ticks
  rw [eq,show units (List.finRange 8) = 250 by decide]
  omega

def factor (p : ℕ) := 70 * G3SetupTape.factor p
def fixedFactor (p σ : ℕ) := 70 * G3SetupTape.fixedFactor p σ

theorem ticks_uniform (p n σ : ℕ) :
    ticks p n σ ≤ factor p * (n+2+σ)^6 := by
  rw [factor,Nat.mul_assoc]
  exact (ticks_le_setup p n σ).trans (Nat.mul_le_mul_left _ (G3SetupTape.ticks_uniform ..))

theorem ticks_prefix (p n σ : ℕ) :
    ticks p n σ ≤ factor p * LoaderPrefixBudget.prefixWidth (n+2) σ ^ 8 := by
  rw [factor,Nat.mul_assoc]
  exact (ticks_le_setup p n σ).trans (Nat.mul_le_mul_left _ (G3SetupTape.ticks_prefix ..))

theorem ticks_fixed (p n σ : ℕ) :
    ticks p n σ ≤ fixedFactor p σ * (n+2)^6 * G5SharpLoadTime.logN n := by
  rw [fixedFactor,Nat.mul_assoc 70,Nat.mul_assoc 70]
  exact (ticks_le_setup p n σ).trans (Nat.mul_le_mul_left _ (G3SetupTape.ticks_fixed ..))

/-- Both local runs together. The factor 71 pays for both load edges and
both simultaneous readout/clear operations. This is independent of σ. -/
theorem together (p n σ T R : ℕ) (ht : T ≤ G3SetupTape.ticks p n σ)
    (hr : R ≤ ticks p n σ) :
    T+R ≤ 71 * G3SetupTape.factor p * LoaderPrefixBudget.prefixWidth (n+2) σ ^ 8 ∧
    T+R ≤ 71 * G3SetupTape.fixedFactor p σ * (n+2)^6 * G5SharpLoadTime.logN n := by
  have h : T+R ≤ 71 * G3SetupTape.ticks p n σ := by
    have := ticks_le_setup p n σ
    omega
  constructor
  · rw [Nat.mul_assoc 71]
    exact h.trans (Nat.mul_le_mul_left _ (G3SetupTape.ticks_prefix ..))
  · rw [Nat.mul_assoc 71,Nat.mul_assoc 71]
    exact h.trans (Nat.mul_le_mul_left _ (G3SetupTape.ticks_fixed ..))

theorem together_extra (P : G5SharpLoadTime.Program) (p n T R : ℕ)
    (ht : T ≤ G3SetupTape.ticks p n P.sigma) (hr : R ≤ ticks p n P.sigma)
    (rate : 71 * G3SetupTape.fixedFactor p P.sigma ≤ P.rate) :
    T+R ≤ G5SharpLoadTime.extra P n := by
  refine (together _ _ _ _ _ ht hr).2.trans ?_
  rw [show G5SharpLoadTime.extra P n = P.rate * (n+2)^6 * G5SharpLoadTime.logN n by
    unfold G5SharpLoadTime.extra G5SharpLoadTime.scan; ring]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ rate)

end Coconut.G3SetupTape.Ratio

namespace Coconut.G3SetupTape.Ratio
open F4ReciprocalBitStream (Glyph recordBit valueLE frame)
open C7FixedTrialToRecords
open ConstantParserPrefixCost (binary)
set_option maxRecDepth 8000
set_option maxHeartbeats 1200000
local infixr:60 " >>>ₜ " => seqC

noncomputable section

abbrev a := aOf machine
abbrev g := gOf machine
def rows := rowsOf machine
def step (v : Vec a) := Groups.run rows v
def stopPort : Fin a := Wrap.ctrl 2
def unitPort : Fin a := Wrap.ctrl 0
def startPort : Fin a := Wrap.ctrl 1
def inputPort (i : Fin 3) : Fin a := Wrap.input (srcIndex i)
def uPort : Fin a := Wrap.result 0
def lPort : Fin a := Wrap.result 1

theorem rows_length : rows.length = 5 :=
  Wrap.rows_length (program machine) inputMap outputMap
    (index machine (some machine.start)) (index machine none)

theorem addresses :
    unitPort.val = 0 ∧ startPort.val = 1 ∧ stopPort.val = 2 ∧
    (∀ i, (inputPort i).val = 3+2*i.val) ∧ uPort.val = 8 ∧ lPort.val = 9 :=
  ⟨rfl,rfl,rfl,fun _ => rfl,rfl,rfl⟩

def spread (v : Vec 3) (j : Fin 5) : ℝ :=
  match j.val with
  | 0 => v 0
  | 2 => v 1
  | 4 => v 2
  | _ => 0

/-- The inlet wires carry the actual scalar slots, with no decoding,
re-encoding, or sign/terminator removal by the caller. -/
def entry (v : Vec 3) : Vec a :=
  Fin.append (Fin.append (Fin.append
    (fun i : Fin 3 => if i=0 then 1 else if i=1 then 1 else (0 : ℝ))
    (spread v)) (0 : Vec 8)) (0 : Vec (C7R6StackTable.width (Q machine) 4 K))

def done (s b t : ℕ) := finishOf machine (seed s b t) (outs s b t)
def trace (v : Vec 3) := Coupled.logical rows (entry v)

theorem trace_succ (v : Vec 3) (i : ℕ) : trace v (i+1) = step (trace v i) := rfl

theorem entry_ports (v : Vec 3) :
    entry v unitPort = 1 ∧ entry v startPort = 1 ∧ entry v stopPort = 0 ∧
      (∀ i, entry v (inputPort i) = v i) ∧ entry v (Wrap.input 1) = 0 ∧
      entry v (Wrap.input 3) = 0 ∧ (∀ i, entry v (Wrap.result i) = 0) ∧
      (∀ i, entry v (Wrap.mem i) = 0) := by
  have e (i : Fin 5) : entry v (Wrap.input i) = spread v i := by
    simp only [entry,Wrap.input,Wrap.hdr,Fin.append_left,Fin.append_right]
  refine ⟨?_,?_,?_,?_,(e 1).trans rfl,(e 3).trans rfl,?_,?_⟩
  · simp only [entry,unitPort,Wrap.ctrl,Wrap.hdr,Fin.append_left]
    rfl
  · simp only [entry,startPort,Wrap.ctrl,Wrap.hdr,Fin.append_left]
    rfl
  · simp only [entry,stopPort,Wrap.ctrl,Wrap.hdr,Fin.append_left]
    rfl
  · intro i
    rw [inputPort,e]
    fin_cases i <;> rfl
  · intro i
    simp only [entry,Wrap.result,Wrap.hdr,Fin.append_left,Fin.append_right,Pi.zero_apply]
  · intro i
    simp only [entry,Wrap.mem,Fin.append_right,Pi.zero_apply]

theorem entry_eq (v : Vec 3) (s b t : ℕ)
    (h : ∀ i, v i = Stack.encode (frame (binary (three s b t i)))) :
    entry v = entryOf machine (seed s b t) := by
  have e : spread v = fun i => Stack.encode (seed s b t i) := by
    funext i
    fin_cases i
    · exact h 0
    · rfl
    · exact h 1
    · rfl
    · exact h 2
  unfold entry
  rw [e]
  rfl

theorem done_ports (s b t : ℕ) :
    let z := done s b t
    z unitPort = 1 ∧ z startPort = 0 ∧ z stopPort = 1 ∧
      (∀ i, z (Wrap.input i) = Stack.encode (seed s b t i)) ∧
      z uPort = EncodedConstantParser.bitStack (binary (u s b t)) ∧
      z lPort = EncodedConstantParser.bitStack (binary (L b t)) ∧
      (∀ i : Fin 8, 2 ≤ i.val → z (Wrap.result i) = 0) ∧
      (∀ i, z (Wrap.mem i) = 0) := by
  simp only [done,unitPort,startPort,stopPort,uPort,lPort,finishOf,Wrap.finish,
    Wrap.packet_ctrl,Wrap.packet_input,Wrap.packet_result,Wrap.packet_mem,Pi.zero_apply]
  have rest : ∀ i : Fin 8, 2 ≤ i.val → Stack.encode (outs s b t i) = 0 := by
    intro i hi
    have a : i≠0 := by omega
    have b' : i≠1 := by omega
    rw [outs,Function.update_of_ne b',Function.update_of_ne a]
    rfl
  simp [show (1 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 0 by decide,
    show (2 : Fin 3) ≠ 1 by decide,show outs s b t 0 = digs (binary (u s b t)) by
      simp [outs],show outs s b t 1 = digs (binary (L b t)) by simp [outs],bare_encoding]
  exact rest

theorem done_fixed (s b t : ℕ) : step (done s b t) = done s b t :=
  Wrap.rows_finish (program machine) inputMap outputMap (index machine (some machine.start))
    (index machine none) _ _

/-- No result is visible on any strictly earlier tick. This uses the
actual wrapped program, whose control table is total even on return. -/
theorem trace_ports (A : Code) (xs : Fin 5 → Tape) (j : ℕ) :
    let z := Coupled.logical (rowsOf A) (entryOf A xs) j
    z (Wrap.ctrl 0) = 1 ∧ (∀ i, z (Wrap.input i) = Stack.encode (xs i)) ∧
      (z (Wrap.ctrl 2) = 0 → ∀ i, z (Wrap.result i) = 0) := by
  let tr := Coupled.logical (rowsOf A) (entryOf A xs)
  have form (k : ℕ) : tr k = entryOf A xs ∨
      (∃ c : C7R6StackTable.Config (Q A) 4 K, tr k = Wrap.live xs c) ∨
      (∃ ys, tr k = finishOf A xs ys) := by
    induction k with
    | zero => exact Or.inl rfl
    | succ k ih =>
      right
      rw [show tr (k+1) = Groups.run (rowsOf A) (tr k) from rfl]
      rcases ih with h|⟨c,h⟩|⟨ys,h⟩
      · rw [h,entryOf,rowsOf,Wrap.rows_entry]
        exact Or.inl ⟨_,rfl⟩
      · rw [h,rowsOf,Wrap.rows_step _ _ _ _ _ (program_total A)]
        split
        · exact Or.inr ⟨_,rfl⟩
        · exact Or.inl ⟨_,rfl⟩
      · rw [h,finishOf,rowsOf,Wrap.rows_finish]
        exact Or.inr ⟨_,rfl⟩
  intro z
  change tr j (Wrap.ctrl 0) = 1 ∧ (∀ i, tr j (Wrap.input i) = Stack.encode (xs i)) ∧
    (tr j (Wrap.ctrl 2) = 0 → ∀ i, tr j (Wrap.result i) = 0)
  rcases form j with h|⟨c,h⟩|⟨ys,h⟩ <;>
    simp [h,entryOf,finishOf,Wrap.entry,Wrap.live,Wrap.finish,Wrap.packet_ctrl,
      Wrap.packet_input,Wrap.packet_result,show (2 : Fin 3) ≠ 0 by decide,
      show (2 : Fin 3) ≠ 1 by decide]

theorem run_spec (v : Vec 3) (s b t B : ℕ) (hs : 0<s) (hb : 0<b) (ht : 0<t)
    (slen : s.bits.length ≤ B) (blen : b.bits.length ≤ B) (tlen : t.bits.length ≤ B)
    (read : ∀ i, v i = Stack.encode (frame (binary (three s b t i)))) :
    ∃ T, 0<T ∧ (∀ i<T, trace v i stopPort=0) ∧ trace v T stopPort=1 ∧
      (∀ i, ScaleBounds.Bounded 1 (trace v i)) ∧ trace v T = done s b t ∧
      (∀ i, trace v i unitPort = 1 ∧ ∀ l, trace v i (inputPort l) = v l) ∧
      (∀ i<T, ∀ l, trace v i (Wrap.result l) = 0) ∧ T ≤ steps B := by
  have eq := entry_eq v s b t read
  have path := machine_ex s b t B hs hb ht slen blen tlen
  obtain ⟨T,cost,last,box,pre⟩ := assemble machine (seed s b t) (outs s b t) _ path
  rw [← eq] at last box pre
  have flag : trace v T stopPort = 1 :=
    (congrFun last stopPort).trans (done_ports s b t).2.2.1
  have pos : 0<T := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h] at flag
    exact zero_ne_one ((entry_ports v).2.2.1.symm.trans flag)
  have atTick (i : ℕ) := trace_ports machine (seed s b t) i
  refine ⟨T,pos,pre,flag,box,last,?_,?_,cost⟩
  · intro i
    have f := atTick i
    rw [← eq] at f
    refine ⟨f.1,fun l => ?_⟩
    have init := (entry_ports v).2.2.2.1 l
    rw [eq,inputPort,entryOf,Wrap.entry,Wrap.packet_input] at init
    exact (f.2.1 (srcIndex l)).trans init
  · intro i hi
    have f := atTick i
    rw [← eq] at f
    exact f.2.2 (pre i hi)

end

end Coconut.G3SetupTape.Ratio

namespace Coconut.G3SetupTape.Ratio
open F4ReciprocalBitStream (Glyph recordBit valueLE frame)
open C7FixedTrialToRecords
open ConstantParserPrefixCost (binary)
set_option maxRecDepth 8000
set_option maxHeartbeats 1200000
local infixr:60 " >>>ₜ " => seqC

noncomputable section
open LoaderPrefixBudget (positionBudget)
open C7RecoveredLengthRecords (payload)
open EncodedConstantParser (bitStack)

/-- Project just the three actual setup slots, with the common unit
preserved by trace_ports. The count and budget below are specifications,
never parameters of the finite control table. -/
def read3 (z : Vec G3SetupTape.a) : Vec 3 :=
  fun i => z (G3SetupTape.resultPort (Fin.castAdd 5 i))

def rounds (p n σ : ℕ) :=
  F4ReciprocalBitStream.precision (output p n σ 1) (output p n σ 2)
def budget (p n σ : ℕ) :=
  F4ReciprocalBitStream.digitBudget n (output p n σ 1) (output p n σ 2)

theorem local_ready (p n σ : ℕ) (hp : 0<p) (hn : 0<n) (v : Vec 3)
    (read : ∀ i, v i = Stack.encode (fields p n σ (Fin.castAdd 5 i))) :
    let z := Coupled.logical rows (entry v)
    ∃ T, 0<T ∧ (∀ i<T, z i stopPort=0) ∧ z T stopPort=1 ∧
      (∀ i≤T, ScaleBounds.Bounded 1 (z i)) ∧
      z T = done (output p n σ 0) (output p n σ 1) (output p n σ 2) ∧
      z T uPort = bitStack (binary (budget p n σ)) ∧
      z T lPort = bitStack (binary (rounds p n σ)) ∧
      (∀ i, z i unitPort = 1 ∧ ∀ l, z i (inputPort l) = v l) ∧
      (∀ i<T, ∀ l, z i (Wrap.result l) = 0) ∧
      T ≤ ticks p n σ ∧ T ≤ factor p * LoaderPrefixBudget.prefixWidth (n+2) σ ^ 8 ∧
      T ≤ fixedFactor p σ * (n+2)^6 * G5SharpLoadTime.logN n := by
  let s := output p n σ 0
  let b := output p n σ 1
  let t := output p n σ 2
  have wire : ∀ i, v i = Stack.encode (frame (binary (three s b t i))) := by
    intro i
    rw [read]
    fin_cases i <;> rfl
  obtain ⟨hs,hb,ht⟩ := setup_pos p n σ hp
  have len := setup_lengths p n σ hp hn
  obtain ⟨T,pos,pre,flag,box,out,kept,cold,le⟩ :=
    run_spec v s b t _ hs hb ht (len 0) (len 1) (len 2) wire
  obtain ⟨_,_,_,_,uu,ll,_,_⟩ := done_ports s b t
  have ul : u s b t = budget p n σ := (paper_eq n b t).2
  have cl : L b t = rounds p n σ := (paper_eq n b t).1
  rw [ul] at uu
  rw [cl] at ll
  exact ⟨T,pos,pre,flag,fun i _ => box i,out,(congrFun out uPort).trans uu,
    (congrFun out lPort).trans ll,kept,cold,le,
    le.trans (ticks_prefix ..),le.trans (ticks_fixed ..)⟩

theorem consumer_eq (p n σ : ℕ) :
    budget p n σ = F4ClippedRatio.workBits n (output p n σ 1) (output p n σ 2) ∧
    rounds p n σ = F4ClippedRatio.rounds (output p n σ 1) (output p n σ 2) := by
  unfold budget rounds F4ReciprocalBitStream.digitBudget F4ReciprocalBitStream.precision
    F4ClippedRatio.workBits F4ClippedRatio.rounds
  simp [precision_eq]

/-- The caller may supply the projected row directly at its own addresses.
No constructor below receives a host value for either output stack. -/
theorem at_row {ι : Type} (p n σ : ℕ) (hp : 0<p) (hn : 0<n)
    (w : ι → ℝ) (addr : Fin 8 → ι)
    (read : ∀ i, w (addr i) = Stack.encode (fields p n σ i)) :
    let v : Vec 3 := fun i => w (addr (Fin.castAdd 5 i))
    let z := Coupled.logical rows (entry v)
    ∃ T, 0<T ∧ (∀ i<T, z i stopPort=0) ∧ z T stopPort=1 ∧
      (∀ i≤T, ScaleBounds.Bounded 1 (z i)) ∧
      z T uPort = bitStack (binary (F4ClippedRatio.workBits n (output p n σ 1) (output p n σ 2))) ∧
      z T lPort = bitStack (binary (F4ClippedRatio.rounds (output p n σ 1) (output p n σ 2))) ∧
      (∀ i, z i unitPort = 1 ∧ ∀ l, z i (inputPort l) = v l) ∧
      (∀ i<T, ∀ l, z i (Wrap.result l) = 0) ∧
      z T = done (output p n σ 0) (output p n σ 1) (output p n σ 2) ∧
      T ≤ ticks p n σ ∧ T ≤ factor p * LoaderPrefixBudget.prefixWidth (n+2) σ ^ 8 ∧
      T ≤ fixedFactor p σ * (n+2)^6 * G5SharpLoadTime.logN n := by
  intro v z
  obtain ⟨T,pos,pre,flag,box,last,uu,ll,kept,cold,ht,hq,hf⟩ :=
    local_ready p n σ hp hn v (fun i => read (Fin.castAdd 5 i))
  rw [(consumer_eq p n σ).1] at uu
  rw [(consumer_eq p n σ).2] at ll
  exact ⟨T,pos,pre,flag,box,uu,ll,kept,cold,last,ht,hq,hf⟩

/-- Local composition. The second inlet uses the first return vector
itself. The caller embeds these wires in the deployed layout and pays
any intervening dispatch or copying separately. -/
theorem from_setup (p n σ : ℕ) (c : Bool) (z y : List Bool) (hp : 0<p) (hn : 0<n)
    (len : valueLE (c::z).reverse = n)
    (hv : valueLE (true::y).reverse = positionBudget (n+2) σ) :
    let first := Coupled.logical G3SetupTape.rows
      (incoming p σ (c::z) (true::y) (payload (n+2)))
    ∃ T, 0<T ∧ (∀ i<T, first i G3SetupTape.stopPort=0) ∧
      first T G3SetupTape.stopPort=1 ∧ (∀ i≤T, ScaleBounds.Bounded 1 (first i)) ∧
      first T = G3SetupTape.done p n σ (c::z) (true::y) ∧
      let v := read3 (first T)
      let r := Coupled.logical rows (entry v)
      ∃ R, 0<R ∧ (∀ i<R, r i stopPort=0) ∧ r R stopPort=1 ∧
        (∀ i≤R, ScaleBounds.Bounded 1 (r i)) ∧
        r R = done (output p n σ 0) (output p n σ 1) (output p n σ 2) ∧
        r R uPort = bitStack (binary (budget p n σ)) ∧
        r R lPort = bitStack (binary (rounds p n σ)) ∧
        (∀ i, r i unitPort = 1 ∧ ∀ l, r i (inputPort l) = v l) ∧
        (∀ i<R, ∀ l, r i (Wrap.result l) = 0) ∧
        T ≤ G3SetupTape.ticks p n σ ∧ R ≤ ticks p n σ ∧
        T+R ≤ 71 * G3SetupTape.factor p * LoaderPrefixBudget.prefixWidth (n+2) σ ^ 8 ∧
        T+R ≤ 71 * G3SetupTape.fixedFactor p σ * (n+2)^6 * G5SharpLoadTime.logN n := by
  intro first
  obtain ⟨T,pos,pre,flag,box,out,values,ht,_,_⟩ :=
    G3SetupTape.local_ready p n σ c z y hp hn len hv
  obtain ⟨R,rp,rpre,rf,rb,ro,uu,ll,kept,cold,hr,_,_⟩ :=
    local_ready p n σ hp hn (read3 (first T)) (fun i => values (Fin.castAdd 5 i))
  exact ⟨T,pos,pre,flag,box,out,R,rp,rpre,rf,rb,ro,uu,ll,kept,cold,ht,hr,
    together p n σ T R ht hr⟩

end

end Coconut.G3SetupTape.Ratio
