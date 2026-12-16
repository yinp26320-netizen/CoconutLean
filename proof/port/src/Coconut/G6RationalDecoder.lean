import Coconut.G5FixedPrice
import Coconut.G6DecoderSize

/-!
# Rational weights of the NoPE decoder (G.6)

The two bounds have separate purposes. The exponent on coefficient
magnitudes is needed *before* fixing the number of normalization blocks.
The common denominator is only priced after that number is fixed. In
particular the denominator of a long row sum divides the same integer
as that of the summands. Its exponent does not count the columns.
-/

namespace Coconut.G6RationalDecoder
open Groups (Group)
open FiniteCircuit (basis)
open G2CaptureResidual (bits)
open G2ExitGainBits (Entries logWidth cost)

noncomputable section
set_option maxHeartbeats 1250000
set_option maxRecDepth 13500
set_option synthInstance.maxSize 1024
structure Scale where
  D : ℕ
  b : ℕ
  pos : 0 < D
  fine : 1 ≤ b

structure Coeff (s : Scale) (k : ℕ) (x : ℚ) : Prop where
  den : x.den ∣ s.D ^ k
  mag : |x| ≤ 2 ^ (s.b * k)

variable {s t : Scale} {a b c d k l m n p q r u : ℕ} {x y : ℚ}

namespace Coeff

theorem mono (h : Coeff s k x) (le : k ≤ l) : Coeff s l x :=
  ⟨h.den.trans (pow_dvd_pow _ le),
    h.mag.trans (pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) (Nat.mul_le_mul_left _ le))⟩

theorem changeScale (h : Coeff s k x) (hd : s.D ∣ t.D) (hb : s.b ≤ t.b) :
    Coeff t k x :=
  ⟨h.den.trans (pow_dvd_pow_of_dvd hd _),
    h.mag.trans (pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) (Nat.mul_le_mul_right _ hb))⟩

theorem zero (s : Scale) (k : ℕ) : Coeff s k 0 :=
  ⟨by simp, by rw [abs_zero]; positivity⟩

theorem one (s : Scale) (k : ℕ) : Coeff s k 1 :=
  ⟨by simp, by rw [abs_one]; exact one_le_pow₀ (by norm_num)⟩

theorem ofNat (h : n ≤ 2^(s.b*k)) : Coeff s k (n:ℚ) :=
  ⟨by simp, by rw [abs_of_nonneg (Nat.cast_nonneg _)]; exact_mod_cast h⟩

theorem small (h : n ≤ 2^s.b) : Coeff s 1 (n:ℚ) := ofNat (by simpa using h)

theorem neg (h : Coeff s k x) : Coeff s k (-x) :=
  ⟨by rw [Rat.den_neg_eq_den]; exact h.den, by rw [abs_neg]; exact h.mag⟩

theorem abs (h : Coeff s k x) : Coeff s k |x| := by
  rcases le_total 0 x with e|e
  · rw [abs_of_nonneg e]; exact h
  · rw [abs_of_nonpos e]; exact h.neg

theorem mul (h : Coeff s k x) (g : Coeff s l y) : Coeff s (k+l) (x*y) := by
  refine ⟨?_,?_⟩
  · rw [pow_add]
    exact (Rat.mul_den_dvd x y).trans (Nat.mul_dvd_mul h.den g.den)
  · rw [abs_mul,Nat.mul_add,pow_add]
    exact mul_le_mul h.mag g.mag (abs_nonneg _) (by positivity)

theorem add (h : Coeff s k x) (g : Coeff s k y) : Coeff s (k+1) (x+y) := by
  refine ⟨((Rat.add_den_dvd_lcm x y).trans (Nat.lcm_dvd h.den g.den)).trans
    (pow_dvd_pow _ (Nat.le_succ _)),?_⟩
  calc
    |x+y| ≤ |x| + |y| := abs_add_le _ _
    _ ≤ (2:ℚ)^(s.b*k)+(2:ℚ)^(s.b*k) := add_le_add h.mag g.mag
    _ = (2:ℚ)^(s.b*k+1) := by rw [pow_succ,mul_two]
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by rw [Nat.mul_succ]; exact Nat.add_le_add_left s.fine _)

theorem sub (h : Coeff s k x) (g : Coeff s k y) : Coeff s (k+1) (x-y) := by
  rw [sub_eq_add_neg]
  exact h.add g.neg

theorem cases (P : Prop) [Decidable P] (h : Coeff s k x) (g : Coeff s k y) :
    Coeff s k (if P then x else y) := by split <;> assumption

theorem sum_den {ι : Type*} (f : ι → ℚ) (hf : ∀ i, (f i).den ∣ n)
    (u : Finset ι) : (∑ i ∈ u, f i).den ∣ n := by
  classical
  induction u using Finset.induction_on with
  | empty => simp
  | @insert i u hi ih =>
    rw [Finset.sum_insert hi]
    exact (Rat.add_den_dvd_lcm _ _).trans (Nat.lcm_dvd (hf i) ih)

/-- Charge a single level for the entire row, including an empty row. -/
theorem sum {ι : Type*} [Fintype ι] (width : Fintype.card ι ≤ 2^s.b)
    {f : ι → ℚ} (hf : ∀ i, Coeff s k (f i)) : Coeff s (k+1) (∑ i, f i) := by
  refine ⟨(sum_den f (fun i => (hf i).den) Finset.univ).trans
    (pow_dvd_pow _ (Nat.le_succ _)),?_⟩
  have w : (Fintype.card ι:ℚ) ≤ 2^s.b := by exact_mod_cast width
  calc
    |∑ i, f i| ≤ ∑ i, |f i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : ι, (2:ℚ)^(s.b*k) := Finset.sum_le_sum (fun i _ => (hf i).mag)
    _ = (Fintype.card ι:ℚ)*2^(s.b*k) := by simp
    _ ≤ 2^s.b * 2^(s.b*k) := mul_le_mul_of_nonneg_right w (by positivity)
    _ = (2:ℚ)^(s.b*(k+1)) := by rw [Nat.mul_succ,pow_add,mul_comm]

theorem sumFin (width : n ≤ 2^s.b) {f : Fin n → ℚ}
    (hf : ∀ i, Coeff s k (f i)) : Coeff s (k+1) (∑ i, f i) :=
  sum (by simpa using width) hf

theorem of_int {D : ℕ} (pos : 0 < D) (e : ∃ z : ℤ, (D:ℚ)*x = z) : x.den ∣ D := by
  obtain ⟨z,eq⟩ := e
  have hf : (D:ℚ) ≠ 0 := by positivity
  have hx : x = (z:ℚ) / (D:ℚ) := (eq_div_iff hf).mpr ((mul_comm _ _).trans eq)
  have hz := Rat.den_dvd z (D:ℤ)
  rw [Rat.divInt_eq_div,Int.cast_natCast,← hx] at hz
  exact Int.ofNat_dvd.mp hz

theorem integral (h : Coeff s k x) : ∃ z : ℤ, (s.D^k:ℕ) * x = z := by
  obtain ⟨v,hv⟩ := h.den
  refine ⟨v*x.num,?_⟩
  rw [hv,Nat.cast_mul,Int.cast_mul,Int.cast_natCast,mul_comm (x.den:ℚ),mul_assoc]
  have eq := (div_eq_iff (show (x.den:ℚ) ≠ 0 by exact_mod_cast x.den_ne_zero)).mp
    (Rat.num_div_den x)
  rw [mul_comm (x.den:ℚ),← eq]

theorem den_nat (h : n ∣ s.D) {v : ℕ} (pos : 0<n)
    (mag : (v:ℚ) / n ≤ 2^s.b) : Coeff s 1 ((v:ℚ)/n) := by
  refine ⟨?_,?_⟩
  · rw [pow_one]
    apply Nat.dvd_trans _ h
    exact of_int pos ⟨(v:ℤ),by
      rw [Int.cast_natCast,mul_div_cancel₀ _ (by positivity : (n:ℚ) ≠ 0)]⟩
  · rw [abs_of_nonneg (by positivity),mul_one]
    exact mag

theorem reciprocal (h : n ∣ s.D) (pos : 0<n) : Coeff s 1 (1/(n:ℚ)) := by
  have hn : (1:ℚ) ≤ n := by exact_mod_cast pos
  have e := div_le_self (by norm_num : (0:ℚ) ≤ 1) hn
  simpa using den_nat h (v:=1) pos
    (by rw [Nat.cast_one]; exact e.trans (one_le_pow₀ (by norm_num)))


theorem log_le {v w : ℕ} (h : v ≤ 2^w) : v.log2 ≤ w := by
  have z := G2CaptureResidual.log2_bound h
  rwa [Nat.log2_eq_log_two (n:=2^w), Nat.log_pow (by decide : 1 < 2)] at z

/-- Numerator, denominator and signed bit cost of the canonical fraction. -/
theorem encoded (h : Coeff s k x) (limit : s.D ≤ 2^a) :
    x.num.natAbs ≤ 2^((s.b+a)*k) ∧ x.den ≤ 2^(a*k) ∧
    cost x ≤ (s.b+2*a)*k+3 := by
  have hd : x.den ≤ 2^(a*k) := by
    rw [pow_mul]
    exact (Nat.le_of_dvd (Nat.pow_pos s.pos) h.den).trans (Nat.pow_le_pow_left limit _)
  have hn : x.num.natAbs ≤ 2^((s.b+a)*k) := by
    have eq : (x.num:ℚ) = x*(x.den:ℚ) :=
      (div_eq_iff (by exact_mod_cast x.den_ne_zero : (x.den:ℚ) ≠ 0)).mp x.num_div_den
    have mag : (x.num.natAbs:ℚ) ≤ 2^((s.b+a)*k) := by
      rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs,eq,abs_mul,
        abs_of_nonneg (Nat.cast_nonneg x.den : (0:ℚ) ≤ x.den),Nat.add_mul,pow_add]
      exact mul_le_mul h.mag (by exact_mod_cast hd) (Nat.cast_nonneg _) (by positivity)
    exact_mod_cast mag
  refine ⟨hn,hd,?_⟩
  unfold cost
  exact (Nat.add_le_add_right (Nat.add_le_add (log_le hn) (log_le hd)) 3).trans
    (le_of_eq (by ring))

end Coeff

section Forms
variable {I J H : Type*}

def Form (s : Scale) (k : ℕ) (f : I → ℚ) := ∀ i, Coeff s k (f i)
def ArrayOK (s : Scale) (k : ℕ) (A : Matrix I J ℚ) := ∀ i, Form s k (A i)

namespace Form
variable {f g : I → ℚ}

theorem mono (h : Form s k f) (le : k ≤ l) : Form s l f := fun i => (h i).mono le
theorem changeScale (h : Form s k f) (hd : s.D ∣ t.D) (hb : s.b ≤ t.b) :
    Form t k f := fun i => (h i).changeScale hd hb
theorem zero : Form s k (0 : I → ℚ) := fun _ => Coeff.zero _ _
theorem basis [DecidableEq I] (i : I) : Form s k (FiniteCircuit.basis i) :=
  fun j => by unfold FiniteCircuit.basis; split <;> first | exact Coeff.one .. | exact Coeff.zero ..
theorem neg (h : Form s k f) : Form s k (-f) := fun i => (h i).neg
theorem add (h : Form s k f) (g' : Form s k g) : Form s (k+1) (f+g) :=
  fun i => (h i).add (g' i)
theorem sub (h : Form s k f) (g' : Form s k g) : Form s (k+1) (f-g) :=
  fun i => (h i).sub (g' i)
theorem smul (hx : Coeff s l x) (h : Form s k f) : Form s (l+k) (x • f) :=
  fun i => hx.mul (h i)
theorem cases (P : Prop) [Decidable P] (h : Form s k f) (g' : Form s k g) :
    Form s k (if P then f else g) := by split <;> assumption
theorem sum [Fintype J] (width : Fintype.card J ≤ 2^s.b)
    {u : J → I → ℚ} (hu : ∀ j, Form s k (u j)) : Form s (k+1) (∑ j, u j) := by
  intro i
  rw [Finset.sum_apply]
  exact Coeff.sum width (fun j => hu j i)
theorem sumFin (width : n ≤ 2^s.b) {u : Fin n → I → ℚ}
    (hu : ∀ j, Form s k (u j)) : Form s (k+1) (∑ j, u j) :=
  sum (by simpa using width) hu
theorem append {f : Fin m → ℚ} {g : Fin n → ℚ} (h : Form s k f) (h' : Form s k g) :
    Form s k (Fin.append f g) := by
  intro j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · rw [Fin.append_left]; exact h i
  · rw [Fin.append_right]; exact h' i
theorem elim {u : J → ℚ} (h : Form s k f) (h' : Form s k u) :
    Form s k (Sum.elim f u) := by rintro (i|j); exact h i; exact h' j
theorem comp (h : Form s k f) (g : J → I) : Form s k (f ∘ g) := fun i => h (g i)
end Form

namespace ArrayOK
variable {A : Matrix I J ℚ}
theorem mono (h : ArrayOK s k A) (le : k ≤ l) : ArrayOK s l A :=
  fun i => (h i).mono le
theorem changeScale (h : ArrayOK s k A) (hd : s.D ∣ t.D) (hb : s.b ≤ t.b) :
    ArrayOK t k A := fun i => (h i).changeScale hd hb
theorem zero : ArrayOK s k (0 : Matrix I J ℚ) := fun _ => Form.zero
theorem one [DecidableEq I] : ArrayOK s k (1 : Matrix I I ℚ) := by
  intro i j
  rw [Matrix.one_apply]
  exact Coeff.cases _ (Coeff.one ..) (Coeff.zero ..)
theorem mul [Fintype J] (width : Fintype.card J ≤ 2^s.b)
    {B : Matrix J H ℚ} (ha : ArrayOK s k A) (hb : ArrayOK s l B) :
    ArrayOK s (k+l+1) (A*B) := by
  intro i j
  rw [Matrix.mul_apply]
  exact Coeff.sum width (fun z => (ha i z).mul (hb z j))
theorem append {A : Fin m → I → ℚ} {B : Fin n → I → ℚ}
    (ha : ∀ i, Form s k (A i)) (hb : ∀ j, Form s k (B j)) :
    ∀ i, Form s k (Fin.append A B i) := by
  intro t
  refine Fin.addCases (fun i => ?_) (fun i => ?_) t
  · rw [Fin.append_left]; exact ha i
  · rw [Fin.append_right]; exact hb i
end ArrayOK

end Forms

structure GroupOK (s : Scale) (k : ℕ) (g : Group p r) : Prop where
  A : ArrayOK s k g.A
  C : ArrayOK s k g.C
  D : ArrayOK s k g.D

namespace GroupOK
variable {g : Group p r}
theorem mono (h : GroupOK s k g) (le : k ≤ l) : GroupOK s l g :=
  ⟨h.A.mono le,h.C.mono le,h.D.mono le⟩

theorem changeScale (h : GroupOK s k g) (hd : s.D ∣ t.D) (hb : s.b ≤ t.b) :
    GroupOK t k g :=
  ⟨h.A.changeScale hd hb,h.C.changeScale hd hb,h.D.changeScale hd hb⟩

theorem entries (h : GroupOK s k g) (hp : p ≤ 2^b) (hr : r ≤ 2^b)
    (price : s.b*k ≤ b) : Entries b g := by
  have u : (2:ℚ)^(s.b*k) ≤ 2^b := pow_le_pow_right₀ (by norm_num) price
  exact ⟨hp,hr,fun i j => (h.A i j).mag.trans u,fun i j => (h.C i j).mag.trans u,
    fun i j => (h.D i j).mag.trans u⟩
end GroupOK

/-! ## The wait selector, reindexing and zero extension -/
section Wait

open C7DeployedLayout G2DeployedParameters G2WaitCommit
open C7FixedTrialToRecords.Round2Clock (pad)
open private C7DeployedLayout.reindex from Coconut.C7DeployedLayout
open private G2WaitCommit.delta G2WaitCommit.masked
  G2WaitCommit.keepRow G2WaitCommit.clockRow from Coconut.G2WaitCommit
open private C7R9Merge.padFront from Coconut.C7FixedTrialToRecords

variable {g : Group p r} {f : Fin p → ℚ} {L : NoPELayout.Layout p}

theorem Form.budget (h : Form s k f) (hp : p ≤ 2^s.b) :
    Coeff s (k+1) (UnifiedMask.budget f) :=
  Coeff.sumFin hp (fun j => (h j).abs)

theorem Form.mask (h : Form s k f) (hp : p ≤ 2^s.b) (i : Fin p) :
    Form s (k+2) (G2WaitCommit.masked i f) :=
  (h.mono (Nat.le_succ _)).sub (Form.smul (h.budget hp) (Form.basis (k:=0) i))

theorem Form.move (h : Form s k f) (hp : p ≤ 2^s.b) (e : Fin p ↪ Fin n) :
    Form s (k+1) (C7DeployedLayout.reindex e f) :=
  Form.sumFin hp (fun i => Form.smul (h i) (Form.basis (k:=0) (e i)))

theorem GroupOK.gate (h : GroupOK s k g) (hp : p ≤ 2^s.b) (i : Fin p) :
    GroupOK s (k+3) (G2WaitCommit.gate i g) := by
  have del (j : Fin p) : Form s (k+1) (G2WaitCommit.delta g j) := (h.A j).sub (Form.basis _)
  refine ⟨fun j => Form.basis j,?_,?_⟩
  · exact ArrayOK.append
      (ArrayOK.append (fun j => (del j).mask hp i) (fun j => (del j).neg.mask hp i))
      (fun j => ((h.C j).mono (Nat.le_succ _)).mask hp i)
  · intro j
    exact Form.append (Form.append (Form.basis j) (Form.basis j).neg)
      ((h.D j).mono (by omega))

theorem GroupOK.move (h : GroupOK s k g) (hp : p ≤ 2^s.b) (e : Fin p ↪ Fin n) :
    GroupOK s (k+1) (compileGroup e g) := by
  refine ⟨?_,fun j => (h.C j).move hp e,?_⟩
  · intro j
    simp only [compileGroup]
    split
    · exact (h.A _).move hp e
    · exact Form.basis _
  · intro j
    simp only [compileGroup]
    split
    · exact (h.D _).mono (Nat.le_succ _)
    · exact Form.zero

theorem GroupOK.padded (h : GroupOK s k g) (u : ℕ) : GroupOK s k (pad u g) :=
  ⟨h.A,ArrayOK.append h.C (fun _ => Form.zero),fun i => (h.D i).append Form.zero⟩

theorem GroupOK.front (h : GroupOK s k g) (u : ℕ) : GroupOK s k (C7R9Merge.padFront u g) :=
  ⟨h.A,ArrayOK.append (fun _ => Form.zero) h.C,fun i => Form.zero.append (h.D i)⟩

theorem GroupOK.wide (h : GroupOK s k g) : GroupOK s k (widen g) := h.front 2

theorem GroupOK.wrapped (h : GroupOK s k g) (hp : p ≤ 2^s.b) (room : Room d n L) :
    GroupOK s (k+4) (wrap room g) :=
  (h.move hp (G2WaitCommit.perm room).toEmbedding).gate hp (Initialization.slot L.base 10)

theorem Form.keep (s : Scale) (i : Fin p) : Form s 0 (G2WaitCommit.keepRow i) := by
  unfold G2WaitCommit.keepRow
  exact Form.cases _ Form.zero (Form.basis _)

theorem Form.clock (s : Scale) (L : NoPELayout.Layout p) (i : Fin p) :
    Form s 2 (G2WaitCommit.clockRow L i) := by
  unfold G2WaitCommit.clockRow
  apply Form.cases
  · exact (Form.basis _).sub (Form.basis _)
  apply Form.cases
  · exact ((Form.basis _).sub (Form.basis _)).add (Form.basis _)
  exact Form.cases _ (Form.basis _) Form.zero

/-- A legal reindexing contributes one matrix level. The independent
clock term is added to the very same clear-and-swap transition. -/
theorem wait_matrix (fit : Fits d L) (pr : C7R9Network.Program d r u)
    (room : Room d n L) (hp : p ≤ 2^s.b)
    (h : GroupOK s (k+1) (G2TerminalTransport.commit fit pr)) :
    ArrayOK s (k+3) (J fit pr room) := by
  intro i
  have rows (j : Fin p) : Form s (k+1)
      ((G2TerminalTransport.commit fit pr).A i j • G2WaitCommit.keepRow (G2WaitCommit.perm room j)) :=
    Form.smul (k:=0) (l:=k+1) (h.A i j) (Form.keep _ _)
  exact (Form.sumFin hp rows).add ((Form.clock s L i).mono (by omega))

theorem wait_commit (w : ℕ) (fit : Fits d L) (pr : C7R9Network.Program d r u)
    (room : Room d n L) (hp : p ≤ 2^s.b)
    (h : GroupOK s (k+1) (G2TerminalTransport.commit fit pr)) :
    GroupOK s (k+3) (G2WaitCommit.commit w fit pr room) := by
  have a : GroupOK s (k+3) (G2WaitCommit.linear w fit pr room) :=
    ⟨wait_matrix fit pr room hp h, ArrayOK.zero,ArrayOK.zero⟩
  exact a.wide

end Wait

/-! ## The fixed C.7 bank and the variable caller -/

def Rows (s : Scale) (k : ℕ) (ls : List (Group p r)) : Prop :=
  ∀ g ∈ ls, GroupOK s k g

namespace Rows

variable {gs xs : List (Group p r)} {g : Group p r}

theorem mono (h : Rows s k gs) (le : k ≤ l) : Rows s l gs :=
  fun a ha => (h a ha).mono le

theorem changeScale (h : Rows s k gs) (hd : s.D ∣ t.D) (hb : s.b ≤ t.b) :
    Rows t k gs := fun a ha => (h a ha).changeScale hd hb

theorem nil : Rows s k ([] : List (Group p r)) := by
  intro a ha
  exact False.elim (List.not_mem_nil ha)

theorem cons (head : GroupOK s k g) (tail : Rows s k gs) : Rows s k (g::gs) := by
  intro a ha
  rcases List.mem_cons.mp ha with rfl|e
  · exact head
  · exact tail a e

theorem single (h : GroupOK s k g) : Rows s k [g] := cons h nil

theorem append (h : Rows s k gs) (h' : Rows s k xs) : Rows s k (gs++xs) := by
  intro a ha
  exact (List.mem_append.mp ha).elim (h a) (h' a)

theorem map (h : Rows s k gs) {f : Group p r → Group m n}
    (e : ∀ a, GroupOK s k a → GroupOK s l (f a)) : Rows s l (gs.map f) := by
  intro a ha
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
  exact e _ (h _ hb)

theorem initial (h : Rows s k (gs++[g])) : Rows s k gs ∧ GroupOK s k g :=
  ⟨fun a ha => h a (List.mem_append_left _ ha),h _ (List.mem_append_right _ (by simp))⟩

end Rows

namespace Bank
open C7R9Network (Program original)
open C7R9Tap (base enabled)

def weights {I J : Type*} [Fintype I] [Fintype J] (A : Matrix I J ℚ) : Finset ℚ :=
  Finset.univ.image (fun z : I×J => A z.1 z.2)

def coeffs (g : Group p r) := weights g.A ∪ weights g.C ∪ weights g.D

def pool : List (Group p r) → Finset ℚ
  | [] => ∅
  | g::gs => coeffs g ∪ pool gs

def headGroup (pr : Program d r u) :=
  C7R9Guard.group (C7R9Outer.i (base d)) (enabled d) pr.pulse 1

/-- Only the base reader, the guard and the matrix erasing the two banks
enter this finite set. The caller may vary in length and hidden width. -/
def fixed (pr : Program d r u) := coeffs (headGroup pr) ∪ pool (original pr) ∪ weights pr.release

theorem independent (pr : Program d r u) (ls : List (Group (base d) m)) :
    fixed (⟨pr.unit,pr.body,pr.pulse,pr.release,ls⟩ : Program d r m) = fixed pr := rfl

def denom (E : Finset ℚ) := ∏ x ∈ E, x.den
def high (E : Finset ℚ) := 1 + ∑ x ∈ E, x.num.natAbs
def width (E : Finset ℚ) := Nat.clog 2 (high E) + 1

theorem positive (E : Finset ℚ) : 0 < denom E :=
  Finset.prod_pos (fun x _ => x.den_pos)

theorem from_fixed {E : Finset ℚ} (hd : denom E ∣ s.D) (hb : width E ≤ s.b)
    (hx : x ∈ E) : Coeff s 1 x := by
  refine ⟨by rw [pow_one]; exact (Finset.dvd_prod_of_mem Rat.den hx).trans hd,?_⟩
  have hn : x.num.natAbs ≤ high E :=
    (Finset.single_le_sum (f:=fun y : ℚ => y.num.natAbs) (fun _ _ => Nat.zero_le _) hx).trans
      (Nat.le_add_left _ _)
  have hw : x.num.natAbs ≤ 2^s.b :=
    hn.trans ((Nat.le_pow_clog (by decide : 1<2) _).trans
      (Nat.pow_le_pow_right (by decide : 0<2) ((Nat.le_succ _).trans hb)))
  have h1 : (1:ℚ) ≤ x.den := by exact_mod_cast x.den_pos
  have mag : |(x.num:ℚ)| ≤ 2^s.b := by
    rw [← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]
    exact_mod_cast hw
  rw [mul_one,← Rat.num_div_den x,abs_div,abs_of_nonneg (Nat.cast_nonneg x.den : (0:ℚ) ≤ x.den)]
  exact (div_le_self (abs_nonneg _) h1).trans mag

theorem matrix {I J : Type*} [Fintype I] [Fintype J] {A : Matrix I J ℚ}
    (h : ∀ x ∈ weights A, Coeff s k x) : ArrayOK s k A :=
  fun i j => h _ (Finset.mem_image.mpr ⟨(i,j),Finset.mem_univ _,rfl⟩)

theorem group {g : Group p r} (h : ∀ x ∈ coeffs g, Coeff s k x) : GroupOK s k g :=
  ⟨matrix (fun _ hx => h _ (Finset.mem_union_left _ (Finset.mem_union_left _ hx))),
   matrix (fun _ hx => h _ (Finset.mem_union_left _ (Finset.mem_union_right _ hx))),
   matrix (fun _ hx => h _ (Finset.mem_union_right _ hx))⟩

theorem rows {ls : List (Group p r)} (h : ∀ x ∈ pool ls, Coeff s k x) : Rows s k ls := by
  induction ls with
  | nil => exact Rows.nil
  | cons g gs ih =>
    rw [pool] at h
    exact Rows.cons (group (fun _ hx => h _ (Finset.mem_union_left _ hx)))
      (ih (fun _ hx => h _ (Finset.mem_union_right _ hx)))

theorem static_rows {pr : Program d r u}
    (hd : denom (fixed pr) ∣ s.D) (hb : width (fixed pr) ≤ s.b) :
    GroupOK s 1 (headGroup pr) ∧ Rows s 1 (original pr) ∧ ArrayOK s 1 pr.release := by
  have all : ∀ x ∈ fixed pr, Coeff s 1 x := fun _ => from_fixed hd hb
  unfold fixed at all
  exact ⟨group (fun _ hx => all _ (Finset.mem_union_left _ (Finset.mem_union_left _ hx))),
    rows (fun _ hx => all _ (Finset.mem_union_left _ (Finset.mem_union_right _ hx))),
    matrix (fun _ hx => all _ (Finset.mem_union_right _ hx))⟩
end Bank

section Merge
open C7FixedTrialToRecords
open private C7R9Merge.combine from Coconut.C7FixedTrialToRecords
open C7R9Network (Program)
open C7DeployedLayout
open G2TerminalTransport
variable {g : Group p r}

theorem GroupOK.extend (h : GroupOK s k g) (m : ℕ) :
    GroupOK s k (Entry.extendGroup m g) :=
  ⟨ArrayOK.append (fun i => (h.A i).append Form.zero) (fun j => Form.basis (Fin.natAdd p j)),
    fun i => (h.C i).append Form.zero, ArrayOK.append h.D (fun _ => Form.zero)⟩

theorem GroupOK.left (h : GroupOK s k g) (q u : ℕ) :
    GroupOK s k (Coupled.leftGroup q u g) :=
  ⟨(h.extend q).A, ArrayOK.append (fun i => (h.C i).append Form.zero) (fun _ => Form.zero),
    ArrayOK.append (fun i => (h.D i).append Form.zero) (fun _ => Form.zero)⟩

theorem GroupOK.right (h : GroupOK s k g) (q u : ℕ) :
    GroupOK s k (Coupled.rightGroup q u g) :=
  ⟨ArrayOK.append (fun i => Form.basis (Fin.castAdd p i)) (fun j => Form.zero.append (h.A j)),
    ArrayOK.append (fun _ => Form.zero) (fun i => Form.zero.append (h.C i)),
    ArrayOK.append (fun _ => Form.zero) (fun i => Form.zero.append (h.D i))⟩

theorem combine {mat : Matrix (Fin p) (Fin p) ℚ} (h : ArrayOK s k mat) (a b : ℕ) :
    GroupOK s k (C7R9Merge.combine a b mat) := by
  refine ⟨?_,ArrayOK.zero,ArrayOK.zero⟩
  exact ArrayOK.append
    (fun i => (Form.basis i).append ((Form.basis i).append ((h i).append Form.zero)))
    (ArrayOK.append (fun _ => Form.zero) (ArrayOK.append (fun _ => Form.zero)
      (fun i => Form.basis (Fin.natAdd p (Fin.natAdd p (Fin.natAdd p i))))))

theorem bank_rows {pr : Program d r u} (gate : GroupOK s k (Bank.headGroup pr))
    (old : Rows s k (C7R9Network.original pr)) (rel : ArrayOK s k pr.release)
    (next : Rows s k pr.next) : Rows s k (C7R9Network.rows pr) := by
  unfold C7R9Network.rows C7R9Join.rows C7R9Merge.rowsPadded C7R9Merge.rows
  apply Rows.cons (gate.padded _)
  apply Rows.map _ (fun _ h => h.front _)
  apply Rows.append _ (Rows.single (combine rel _ _))
  exact Rows.append (old.map (fun _ h => h.left _ _))
    ((next.map (fun _ h => h.extend _)).map (fun _ h => h.right _ _))

theorem fit_le {L : NoPELayout.Layout p} (fit : Fits d L) : C7R9Network.width d ≤ p := by
  simpa using Fintype.card_le_of_injective _ (move fit).injective

theorem deployed {L : NoPELayout.Layout p} (fit : Fits d L) (pr : Program d r u)
    (hp : p ≤ 2^s.b) (hd : Bank.denom (Bank.fixed pr) ∣ s.D)
    (hb : Bank.width (Bank.fixed pr) ≤ s.b) (hk : 1 ≤ k) (next : Rows s k pr.next) :
    Rows s (k+1) (rawOrdinary fit pr) ∧ GroupOK s (k+1) (commit fit pr) := by
  obtain ⟨gate,old,rel⟩ := Bank.static_rows hd hb
  have good := bank_rows (gate.mono hk) (old.mono hk) (rel.mono hk) next
  rw [base_rows_eq] at good
  have width := (fit_le fit).trans hp
  exact ⟨good.initial.1.map (fun _ h => h.move width (move fit)),
    (good.initial.2.move width (move fit)).wide⟩

end Merge

/-! ## The two physical clock rows and the whole table -/
section Clocks
open G2DeployedParameters G2WaitCommit C7DeployedLayout
open C7R9Network (Program)
open BootTransition (clock12Group clockVGroup)

variable {L : NoPELayout.Layout p} {w : ℕ}

theorem Coeff.two (s : Scale) : Coeff s 1 2 := by
  simpa using Coeff.small (s:=s) (n:=2)
    (show 2^1 ≤ (2:ℕ)^s.b from Nat.pow_le_pow_right (by decide) s.fine)

theorem Coeff.eight (hb : 3 ≤ s.b) : Coeff s 1 8 := by
  simpa using Coeff.small (s:=s) (n:=8)
    (show 2^3 ≤ (2:ℕ)^s.b from Nat.pow_le_pow_right (by decide) hb)

theorem clock_one (L : NoPELayout.Layout p) (hb : 3 ≤ s.b) :
    GroupOK s 2 (clock12Group L) := by
  have e := Coeff.eight hb
  refine ⟨?_,?_,?_⟩
  · intro i
    exact Form.cases _ Form.zero (Form.basis i)
  · intro i
    exact Form.cases _ ((Form.smul e (Form.basis (k:=0) _)).sub (Form.basis _))
      ((Form.smul e (Form.basis (k:=0) _)).sub (Form.smul (Coeff.two s) (Form.basis (k:=0) _)))
  · intro i
    exact Form.cases _ (Form.basis _) (Form.cases _ (Form.basis _) Form.zero)

theorem clock_two (L : NoPELayout.Layout p) : GroupOK s 3 (clockVGroup L) := by
  refine ⟨?_,?_,?_⟩
  · intro i
    exact Form.cases _ Form.zero (Form.basis i)
  · intro i
    exact Form.cases _
      (((Form.smul (Coeff.two s) (Form.basis (k:=0) _)).sub (Form.basis _)).add (Form.basis _))
      Form.zero
  · intro i
    exact Form.cases _ (Form.basis _) Form.zero

theorem clock_rows (L : NoPELayout.Layout p) (r : ℕ) (hb : 3 ≤ s.b) :
    Rows s 3 (clocks L r) :=
  Rows.cons (((clock_one L hb).mono (by decide)).padded r) (Rows.single ((clock_two L).padded r))

/-- The two additional matrix levels for the final J come from reindexing
and adding the clock term. They do not depend on the layer count. -/
theorem installed {ts : List (Group p w)} (fit : Fits d L) (pr : Program d r u)
    (room : Room d n L) (hp : p ≤ 2^s.b)
    (hd : Bank.denom (Bank.fixed pr) ∣ s.D) (hb : Bank.width (Bank.fixed pr) ≤ s.b)
    (eight : 3 ≤ s.b) (hk : 1 ≤ k) (next : Rows s k pr.next) (init : Rows s (k+1) ts) :
    Rows s (k+5) (G2WaitCommit.«prefix» d r u room ts ++ gs w fit pr room) ∧
    ArrayOK s (k+3) (J fit pr room) ∧
    Rows s (k+5) (fullRows ts fit pr room) := by
  obtain ⟨ordinary,commit⟩ := deployed fit pr hp hd hb hk next
  have body : Rows s (k+5) (G2WaitCommit.«prefix» d r u room ts ++ gs w fit pr room) :=
    Rows.append ((init.map (fun _ h => h.padded _)).map (fun _ h => h.wrapped hp room))
      ((ordinary.map (fun _ h => h.front _)).map (fun _ h => h.wrapped hp room))
  refine ⟨body,wait_matrix fit pr room hp commit,?_⟩
  exact (((clock_rows L _ eight).mono (by omega)).append
    (body.map (fun _ h => h.wide))).append
      (Rows.single ((wait_commit w fit pr room hp commit).mono (by omega)))

theorem reserve (p r h : ℕ) : Rows s k (G2TargetPrefix.reserve p r h) := by
  intro g hg
  have e : g = G2TargetPrefix.blank p r := (List.mem_replicate.mp hg).2
  rw [e]
  exact ⟨ArrayOK.one, ArrayOK.zero, ArrayOK.zero⟩

end Clocks

section Radius
open G2ExitGainBits (radiusCoeff)
variable {G w : ℕ} {ls : List (Group p r)}

theorem Rows.entries (h : Rows s k ls) (hp : p ≤ 2^s.b) (hr : r ≤ 2^s.b)
    (hk : 1 ≤ k) (le : s.b*k ≤ b) : ∀ g∈ls, Entries b g := by
  have e := Nat.pow_le_pow_right (by decide : 0<2)
    ((Nat.le_mul_of_pos_right s.b hk).trans le)
  exact fun g hg => (h g hg).entries (hp.trans e) (hr.trans e) le

/-- An exponent that need not mention the final padding depth. -/
theorem Rows.short (h : Rows s k ls) (hp : p ≤ 2^s.b) (hr : r ≤ 2^s.b)
    (hk : 1 ≤ k) (le : s.b ≤ w*bits p G) :
    ∀ g∈ls, Entries (w*k * bits p G) g :=
  h.entries hp hr hk ((Nat.mul_le_mul_right k le).trans (le_of_eq (by ring)))

def charge (G w : ℕ) := w * (1 + (G+2).log2)

theorem charge_le (p G w : ℕ) : w*bits p G ≤ logWidth p * charge G w := by
  have one : 1 ≤ logWidth p := by unfold logWidth; omega
  have add : (G+2).log2 ≤ logWidth p * (G+2).log2 :=
    Nat.le_mul_of_pos_left _ one
  change w * (logWidth p + (G+2).log2) ≤ _
  unfold charge
  calc
    _ ≤ w * (logWidth p + logWidth p*(G+2).log2) := Nat.mul_le_mul_left _ (Nat.add_le_add_left add _)
    _ = _ := by ring

/-- Only after fixing G do we price the entire group list for the
terminal readout. The exponent uses that very same G. -/
theorem Rows.radius (h : Rows s k ls) (hp : p ≤ 2^s.b) (hr : r ≤ 2^s.b)
    (hk : 1 ≤ k) (le : s.b ≤ w*bits p G) (len : ls.length ≤ n) :
    max 2 (GroupBudget.radius ls : ℝ) ≤
      (2:ℝ)^(logWidth p * radiusCoeff (charge G (w*k)) n) := by
  apply G2ExitGainBits.target_bound ls _ _ len
  apply h.entries hp hr hk
  exact (Nat.mul_le_mul_right k le).trans
    ((le_of_eq (by ring : w * bits p G * k = w*k * bits p G)).trans (charge_le p G (w*k)))

end Radius

/-! ## The literal BOOT constant and its six serialized fields -/
namespace Packed
open ConstantParserPrefixCost
open C7SameNetworkBoot (constant)
open G2CaptureResidual (parserRate parser_ceiling)
open G5FixedPrice (Family plan allowance bound uniform_cost)
open G2DeployedParameters (config)
open BootstrapConstant (encode)

theorem encode_den (xs : List (Fin 4)) : (encode xs).den ∣ 10^xs.length := by
  induction xs with
  | nil => simp [encode]
  | cons v xs ih =>
    have step : encode (v :: xs) = ((v.val:ℚ)+1+encode xs) * (1/10) := by
      rw [encode]; norm_num; ring
    have e : ((v.val:ℚ)+1).den = 1 := by rw [← Nat.cast_succ,Rat.den_natCast]
    have f : (1/10:ℚ).den = 10 := by norm_num
    rw [step, List.length_cons,pow_succ]
    apply (Rat.mul_den_dvd _ _).trans
    rw [f]
    apply Nat.mul_dvd_mul _ (dvd_refl _)
    apply (Rat.add_den_dvd_lcm _ _).trans
    rw [e]
    exact Nat.lcm_dvd (one_dvd _) ih

theorem packed_length (fs : List (List Bool)) : (packed fs).length ≤ parserTicks fs := by
  induction fs with
  | nil => simp [packed]
  | cons f fs ih =>
    simp only [packed,parserTicks,List.flatMap_cons,List.length_append,List.map_cons,
      List.sum_cons,fieldTicks,framed,List.length_cons,List.length_replicate] at *
    omega

theorem parser_den (fs : List (List Bool)) : (constant fs).den ∣ 10^parserTicks fs := by
  apply (encode_den ((packed fs).map EncodedConstantParser.bitGlyph)).trans
  apply pow_dvd_pow
  rw [List.length_map]
  exact packed_length fs

theorem interval (fs : List (List Bool)) : |constant fs| ≤ 1/2 := by
  have e : 0 ≤ constant fs ∧ constant fs < 1/2 := BootstrapConstant.encode_interval _
  rw [abs_of_nonneg e.1]
  exact e.2.le

theorem radius (fs : List (List Bool)) : 4 + |(constant fs:ℝ)| ≤ 5 := by
  have e : |(constant fs:ℝ)| ≤ 1/2 := by
    have ee : ((|constant fs|:ℚ):ℝ) ≤ ((1/2:ℚ):ℝ) := Rat.cast_le.mpr (interval fs)
    simpa using ee
  linarith

theorem scalar (fs : List (List Bool)) (le : parserTicks fs ≤ n)
    (hd : 10^n ∣ s.D) : Coeff s 1 (constant fs) := by
  refine ⟨by rw [pow_one]; exact (parser_den fs).trans ((pow_dvd_pow _ le).trans hd),?_⟩
  exact (interval fs).trans ((show (1:ℚ)/2 ≤ 1 by norm_num).trans
    (one_le_pow₀ (by norm_num)))

/-- The very same search as in the time proof. In particular no new
value of sigma is encoded to meet a denominator bound. -/
theorem ticks (eps : ℚ) (h : Family) (p G : ℕ) :
    let P := config (plan eps h p G) p G eps
    parserTicks P.payloads ≤ parserRate eps (bound eps h) * bits p G := by
  intro P
  apply parser_ceiling
  exact (uniform_cost eps h.J h.b p G (allowance h p G) le_rfl).trans
      (Nat.mul_le_mul_right _ (le_max_left ..))

theorem power (n : ℕ) : 10^n ≤ 2^(4*n) := by
  rw [pow_mul]
  exact Nat.pow_le_pow_left (by decide) _

end Packed

/-! ## All four layers of the buffered machine circuit and the commit -/
section Buffered
open NoPEPostloadRoundedRun
open MachineCircuit
open private NoPEPostloadRoundedRun.TargetRow.qBuffer
  NoPEPostloadRoundedRun.TargetRow.bufferedRow
  NoPEPostloadRoundedRun.TargetRow.bufferedThresholdLayer
  NoPEPostloadRoundedRun.TargetRow.popRow
  NoPEPostloadRoundedRun.TargetRow.valueRows
  NoPEPostloadRoundedRun.TargetRow.bufferedGateRow
  NoPEPostloadRoundedRun.TargetRow.bufferedGateLayer
  NoPEPostloadRoundedRun.TargetRow.bufferedLayers from Coconut.NoPEPostloadRoundedRun

structure Alphabet (s : Scale) (q m : ℕ) : Prop where
  size : 5*m + 4 ≤ 2^s.b
  cells : branches q m ≤ 2^s.b
  quarter : 4 ∣ s.D
  digit : (2*m+2) ∣ s.D
  cap : (2*m+1) ∣ s.D

namespace Alphabet
variable (h : Alphabet s q m)
include h

theorem cap_coeff : Coeff s 1 (qcap m) := by
  have small := h.size
  have e : qcap m = (m:ℚ)/((2*m+1:ℕ):ℚ) := by
    unfold qcap qbase
    push_cast
    ring
  rw [e]
  apply Coeff.den_nat h.cap (by omega)
  have le : (1:ℚ) ≤ ((2*m+1:ℕ):ℚ) := by exact_mod_cast (show 1 ≤ 2*m+1 by omega)
  exact (div_le_self (by positivity) le).trans (by exact_mod_cast (show m ≤ 2^s.b by omega))

theorem base_coeff : Coeff s 1 (qbase m) := by
  have small := h.size
  have e : qbase m = ((2*m+2:ℕ):ℚ) := by simp [qbase]
  rw [e]
  exact Coeff.small (by omega)

theorem base_inverse : Coeff s 1 (1/qbase m) := by
  have e : qbase m = ((2*m+2:ℕ):ℚ) := by simp [qbase]
  rw [e]
  exact Coeff.reciprocal h.digit (by omega)

theorem buffer : Coeff s 3 (NoPEPostloadRoundedRun.TargetRow.qBuffer m) := by
  have d : Coeff s 1 (1/4) := by simpa using Coeff.reciprocal h.quarter (by decide)
  have e := ((Coeff.one _ _).sub h.cap_coeff).mul d
  unfold NoPEPostloadRoundedRun.TargetRow.qBuffer
  rw [div_eq_mul_inv]
  simpa only [one_div] using e

/-- The reciprocal of the gap has a denominator dividing m+1.
No denominator from an execution state enters the threshold. -/
theorem gap :
    Coeff s 1 (1/(1-qcap m-2*NoPEPostloadRoundedRun.TargetRow.qBuffer m)) := by
  have hd : (m+1) ∣ s.D := (show (m+1) ∣ 2*m+2 by
    rw [show 2*m+2 = 2*(m+1) by omega]; exact dvd_mul_left ..).trans h.digit
  have e : 1/(1-qcap m-2*NoPEPostloadRoundedRun.TargetRow.qBuffer m) =
      ((4*m+2:ℕ):ℚ)/((m+1:ℕ):ℚ) := by
    unfold NoPEPostloadRoundedRun.TargetRow.qBuffer qcap qbase
    push_cast
    rw [show 2*(m:ℚ)+2-1 = 2*m+1 by ring]
    have h1 : (0:ℚ) < 2*m+1 := by positivity
    have h2 : (0:ℚ) < m+1 := by positivity
    have h3 : (0:ℚ) < 1-m/(2*m+1) := by
      rw [sub_pos,div_lt_iff₀ h1]
      linarith
    have h4 := show (0:ℚ) < 1-m/(2*m+1)-2*((1-m/(2*m+1))/4) by linarith
    rw [div_eq_div_iff h4.ne' h2.ne']
    field_simp
    ring
  rw [e]
  have small := h.size
  apply Coeff.den_nat hd (by omega)
  have le : (1:ℚ) ≤ ((m+1:ℕ):ℚ) := by exact_mod_cast (show 1 ≤ m+1 by omega)
  exact (div_le_self (by positivity) le).trans
    (by exact_mod_cast (show 4*m+2 ≤ 2^s.b by omega))

theorem threshold (t : Threshold m) :
    Form s 6 (NoPEPostloadRoundedRun.TargetRow.bufferedRow (q:=q) t) := by
  have small := h.size
  have num : Coeff s 1 (t.2.val:ℚ) := Coeff.small (by have := t.2.isLt; omega)
  have e := ((num.sub (Coeff.one _ _)).add (h.cap_coeff.mono (by decide : 1 ≤ 2))).add h.buffer
  unfold NoPEPostloadRoundedRun.TargetRow.bufferedRow
  exact Form.smul (k:=5) (l:=1) h.gap
    (((Form.smul h.base_coeff (Form.basis (k:=0) _)).mono (by decide : 1 ≤ 4)).sub
      (Form.smul e (Form.basis (k:=0) _)))

theorem push {f : Reg q m → ℚ} (j : Fin m) (h₁ : 1 ≤ k) (hf : Form s k f) :
    Form s (k+2) (pushRow j f) := by
  have small := h.size
  have code : Coeff s 1 (qdigit j) := by
    rw [qdigit,← Nat.cast_succ]
    exact Coeff.small (by have := j.isLt; omega)
  have h₂ := (Form.smul (code.mono h₁) (Form.basis (k:=0) carrier)).add hf
  rw [show k+2 = 1+(k+1) by omega]
  exact Form.smul (l:=1) (k:=k+1) h.base_inverse h₂

theorem pop (j : Fin 2) (v : Fin (m+1)) :
    Form s 2 (NoPEPostloadRoundedRun.TargetRow.popRow (q:=q) j v) := by
  have small := h.size
  have d : Coeff s 1 (v.val:ℚ) := Coeff.small (by have := v.isLt; omega)
  unfold NoPEPostloadRoundedRun.TargetRow.popRow
  exact Form.cases _ Form.zero ((Form.smul h.base_coeff (Form.basis (k:=0) _)).sub
    (Form.smul d (Form.basis (k:=0) _)))

theorem values (M : Machine.Program q m) (b : Machine.Branch q m) :
    Form s 6 (NoPEPostloadRoundedRun.TargetRow.valueRows M b).1 ∧
    Form s 6 (NoPEPostloadRoundedRun.TargetRow.valueRows M b).2 := by
  have pl := h.pop 0 b.2.1
  have pr := h.pop 1 b.2.2
  unfold NoPEPostloadRoundedRun.TargetRow.valueRows
  cases M.table b.1 (Machine.readTag M.blank b.2.2) with
  | none => exact ⟨Form.basis _,Form.basis _⟩
  | some instr =>
    have push₁ := h.push instr.write (by decide : 1≤2) pr
    have push₂ := h.push (Machine.readTag M.blank b.2.1) (by decide : 1≤4) push₁
    cases hd : instr.direction
    · simp only [hd]; exact ⟨pl.mono (by decide),push₂⟩
    · simp only [hd]; exact ⟨h.push instr.write (by decide : 1≤4) (Form.basis _),pr.mono (by decide)⟩
    · simp only [hd]; exact ⟨Form.basis _,push₁.mono (by decide)⟩

theorem gated (M : Machine.Program q m) (w : GateWire q m) :
    Form s 7 (NoPEPostloadRoundedRun.TargetRow.bufferedGateRow M w) := by
  have rad : Coeff s 1 (Machine.radius m) := by
    have small := h.size
    unfold Machine.radius
    simpa using Coeff.small (s:=s) (n:=5*m+3) (by omega)
  have sign : Coeff s 0 (if w.2.2=0 then 1 else -1) :=
    Coeff.cases _ (Coeff.one ..) (Coeff.one ..).neg
  have vv := h.values M w.2.1
  exact (Form.smul sign (Form.cases (w.1=0) vv.1 vv.2)).add
    ((Form.smul rad ((Form.basis (k:=0) _).sub (Form.basis _))).mono (by decide))

theorem output (M : Machine.Program q m) (i : Data q) : Form s 1 (outputRow M i) := by
  have count : Fintype.card (Machine.Branch q m) ≤ 2^s.b := by
    rw [Fintype.card_congr (branchIndex q m), Fintype.card_fin]
    exact h.cells
  cases i with
  | inl i =>
    have cc (b : Machine.Branch q m) : Coeff s 0 (controlCoeff M b i) :=
      Coeff.cases _ (Coeff.one ..) (Coeff.zero ..)
    rw [outputRow]
    exact Form.sum (k:=0) count (fun b => Form.smul (cc b) (Form.basis (k:=0) _))
  | inr i =>
    rw [outputRow]
    exact Form.sum (k:=0) count (fun _ => Form.basis _)
end Alphabet

end Buffered

section Site
open NoPEPostloadRoundedRun MachineCircuit
open NoPEPostloadRoundedRun.A7 (Layout)
open NoPEPostload145.TargetInsert
open private NoPEPostloadRoundedRun.TargetRow.bufferedThresholdLayer
  NoPEPostloadRoundedRun.TargetRow.bufferedGateLayer
  NoPEPostloadRoundedRun.TargetRow.bufferedLayers from Coconut.NoPEPostloadRoundedRun
open private F4FixedFeedbackSchedule.injectRows F4FixedFeedbackSchedule.injectRows_at
  F4FixedFeedbackSchedule.injectRows_outside from Coconut.F4FixedFeedbackSchedule

structure LayerOK {I J : Type*} [Fintype I] [Fintype J] (s : Scale) (k : ℕ)
    (L : FiniteCircuit.Layer I J) : Prop where
  linear : ∀ i, Form s k (L.linear i)
  input : ∀ j, Form s k (L.reluInput j)
  output : ∀ i, Form s k (L.reluOutput i)

theorem LayerOK.group {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I]
    {L : FiniteCircuit.Layer I J} (h : LayerOK s k L) (e : I ≃ Fin p) (f : J ≃ Fin r) :
    GroupOK s k (Circuit.compileLayer (FiniteCircuit.lower e f L)) := by
  refine ⟨?_,fun i j => h.input (f.symm i) (e.symm j),?_⟩
  · intro i j
    simp only [Circuit.compileLayer,FiniteCircuit.lower]
    exact Coeff.cases _ (h.linear _ _) (Coeff.cases _ (Coeff.one ..) (Coeff.zero ..))
  · intro i j
    simp only [Circuit.compileLayer,FiniteCircuit.lower]
    exact Coeff.cases _ (h.output _ _) (Coeff.zero ..)

theorem generic_commit (f : Circuit.Commit p) : GroupOK s k (Circuit.compileCommit (r:=r) f) := by
  refine ⟨?_,ArrayOK.zero,ArrayOK.zero⟩
  intro i j
  simp only [Circuit.compileCommit,Circuit.commitMatrix]
  cases f i with
  | none => exact Coeff.zero ..
  | some _ => exact Coeff.cases _ (Coeff.one ..) (Coeff.zero ..)

theorem detectors (a : Fin 2) (v : Fin (m+1)) :
    Form s 1 (detectorRow (q:=q) a v) := by
  unfold detectorRow
  exact Form.cases _ ((Form.basis (k:=0) _).sub (Form.basis _))
    ((Form.basis (k:=0) _).sub (Form.basis _))

theorem flag (b : Machine.Branch q m) : Form s 4 (flagRow b) := by
  unfold flagRow
  have t : Form s 1 (detectorRow (q:=q) 0 b.2.1) := detectors 0 b.2.1
  have a : Form s 1 (detectorRow (q:=q) 1 b.2.2) := detectors 1 b.2.2
  exact (((Form.basis _).add t).add (a.mono (by decide))).sub
    ((Form.smul (Coeff.two s) (Form.basis (k:=0) _)).mono (by decide))

theorem flag_layer (q m : ℕ) : LayerOK s 7 (flagLayer q m) := by
  refine ⟨fun _ => Form.zero,?_,?_⟩
  · rintro (w|b|v)
    · exact Form.zero
    · exact (flag b).mono (by decide)
    · exact Form.zero
  · rintro (a|b|c|d|e)
    all_goals first | exact Form.zero | exact Form.basis _

theorem Alphabet.threshold_layer (h : Alphabet s q m) :
    LayerOK s 7 (NoPEPostloadRoundedRun.TargetRow.bufferedThresholdLayer q m) := by
  refine ⟨fun _ => Form.zero,?_,?_⟩
  · rintro (⟨t,a⟩|b)
    · have ha : Coeff s 1 (a.val:ℚ) := Coeff.small
        (a.isLt.le.trans (show 2 ≤ 2^s.b by have := h.size; omega))
      exact (h.threshold t).sub ((Form.smul ha (Form.basis (k:=0) _)).mono (by decide))
    · exact Form.zero
  · rintro (a|b|c|d|e)
    all_goals first | exact Form.zero | exact (Form.basis (k:=6) _).sub (Form.basis _)

theorem Alphabet.gate_layer (h : Alphabet s q m) (M : Machine.Program q m) :
    LayerOK s 7 (NoPEPostloadRoundedRun.TargetRow.bufferedGateLayer M) := by
  refine ⟨fun _ => Form.zero,?_,?_⟩
  · rintro (w|b|v)
    · exact Form.zero
    · exact Form.zero
    · exact h.gated M v
  · rintro (a|b|c|d|e)
    all_goals first | exact Form.zero | exact (Form.basis (k:=6) _).sub (Form.basis _)

theorem Alphabet.output_layer (h : Alphabet s q m) (M : Machine.Program q m) :
    LayerOK s 7 (outputLayer M) := by
  refine ⟨?_,fun _ => Form.zero,fun _ => Form.zero⟩
  rintro (a|b|c|d|e)
  all_goals first | exact Form.zero | exact (h.output M _).mono (by decide)

theorem Alphabet.program (h : Alphabet s q m) (M : Machine.Program q m) :
    Rows s 7 (Circuit.compile (TargetRow.program M)) := by
  apply Rows.append _ (Rows.single (generic_commit _))
  simp only [TargetRow.program,NoPEPostloadRoundedRun.TargetRow.bufferedLayers,List.map_cons,List.map_nil]
  exact Rows.cons (h.threshold_layer.group _ _) (Rows.cons ((flag_layer q m).group _ _)
    (Rows.cons ((h.gate_layer M).group _ _) (Rows.single ((h.output_layer M).group _ _))))

/-- The embeddings are injective. Each extended entry is either a
single source entry or zero, independently of the ambient width. -/
theorem Form.inject {f : Fin n → ℚ} (h : Form s k f) (e : Fin n ↪ Fin p) :
    Form s k (F4FixedFeedbackSchedule.injectRows e f) := by
  intro j
  by_cases hit : ∃ i, e i = j
  · obtain ⟨i,rfl⟩ := hit
    rw [F4FixedFeedbackSchedule.injectRows_at]
    exact h i
  · rw [F4FixedFeedbackSchedule.injectRows_outside _ _ (not_exists.mp hit)]
    exact Coeff.zero ..

theorem inject_forms {f : Fin n → Fin r → ℚ}
    (h : ∀ i, Form s k (f i)) (e : Fin n ↪ Fin p) (j : Fin p) :
    Form s k (F4FixedFeedbackSchedule.injectRows e f j) := by
  by_cases hit : ∃ i, e i = j
  · obtain ⟨i,rfl⟩ := hit
    rw [F4FixedFeedbackSchedule.injectRows_at]
    exact h i
  · rw [F4FixedFeedbackSchedule.injectRows_outside _ _ (not_exists.mp hit)]
    exact Form.zero

theorem GroupOK.enlarge {g : Group p r} (h : GroupOK s k g)
    (e : Fin p ↪ Fin n) (v : Fin r ↪ Fin u) :
    GroupOK s (k+2) (F4FixedFeedbackSchedule.extendGroup e v g) := by
  refine ⟨?_,?_,?_⟩
  · intro i
    exact (Form.basis _).add (inject_forms (fun j => ((h.A j).sub (Form.basis _)).inject e) e i)
  · intro i
    exact (inject_forms (fun j => (h.C j).inject e) v i).mono (by omega)
  · intro i
    exact (inject_forms (fun j => (h.D j).inject v) e i).mono (by omega)

theorem routed_form (e : Fin n ↪ Fin p) {f : Fin n → Fin r → ℚ}
    (h : ∀ i, Form s k (f i)) (j : Fin p) : Form s k (routed e f j) := by
  unfold routed
  split
  · exact h _
  · exact Form.zero

theorem restore_matrix (src dst : Fin n ↪ Fin p) :
    ArrayOK s 2 (restore src dst) := by
  intro i
  have work (e : Fin n ↪ Fin p) :
      Form s 0 (routed e (fun j => basis (dst j)) i) :=
    routed_form _ (fun _ => Form.basis _) _
  exact ((Form.basis _).sub (work dst)).add ((work src).mono (by decide))

theorem control (L : Layout p q u) (hp : p ≤ 2^s.b) :
    Form s 1 (total L) :=
  Form.sumFin ((Nat.le_add_right q u).trans ((G6DecoderSize.slots_le L).trans hp))
    (fun _ => Form.basis (k:=0) _)

theorem switch_group (L : Layout p q u) (src dst : Fin n ↪ Fin p) (hp : p ≤ 2^s.b) :
    GroupOK s 3 (switch L src dst) := by
  have t := control L hp
  have work (e : Fin n ↪ Fin p) (i : Fin p) :
      Form s 1 (routed e (fun _ => total L) i) :=
    routed_form _ (fun _ => t) _
  have bt (e : Fin n ↪ Fin p) (i : Fin p) : Form s 2 (routed e basis i) :=
    routed_form _ (fun _ => Form.basis _) _
  refine ⟨?_,?_,?_⟩
  · exact fun i => ((Form.basis _).sub (work dst i)).add ((work src i).mono (by decide))
  · exact ArrayOK.append (fun j => ((Form.basis (src j)).add t).mono (by decide))
      (fun j => ((Form.basis (src j)).sub t).mono (by decide))
  · exact fun i => ((bt dst i).sub (bt src i)).append ((bt src i).sub (bt dst i))

theorem Alphabet.table (h : Alphabet s q m) (L : Layout p q u)
    (src dst : Fin (NoPEPostload145.TargetInsert.size q m) ↪ Fin p) (M : Machine.Program q m) (hp : p ≤ 2^s.b) :
    Rows s 10 (NoPEPostload145.TargetInsert.rows L src dst M) := by
  have base : Rows s 9 (NativeTarget.groups (pick q m) M) :=
    (h.program M).map (fun _ t => t.enlarge _ _)
  have width : NoPEPostload145.TargetInsert.size q m ≤ 2^s.b := by
    have le : NoPEPostload145.TargetInsert.size q m ≤ p := by simpa using Fintype.card_le_of_injective _ dst.injective
    exact le.trans hp
  apply Rows.cons (((switch_group L src dst hp).mono (by decide : 3 ≤ 10)).padded _)
  exact (base.map (fun _ b => b.move width dst)).map (fun _ b => b.front _)

end Site

/-! ## Literal attention heads, affine maps, embeddings, and padding -/

section Model
open NoPEPostload145 T7FirstLower
variable {I : Type} {P Q : ℚ → Prop}

structure HeadAll (P : ℚ → Prop) (h : AffineHead I d) : Prop where
  WQ : ∀ i j, P (h.WQ i j)
  WK : ∀ i j, P (h.WK i j)
  WV : ∀ i j, P (h.WV i j)
  bQ : ∀ i, P (h.bQ i)
  bK : ∀ i, P (h.bK i)
  bV : ∀ i, P (h.bV i)

structure LayerAll (P : ℚ → Prop) (B : Layer I) : Prop where
  eps : P B.eps
  heads : ∀ j, HeadAll P (B.heads j)
  WO : ∀ i j, P (B.WO i j)
  bO : ∀ i, P (B.bO i)
  W1 : ∀ i j, P (B.W1 i j)
  b1 : ∀ i, P (B.b1 i)
  W2 : ∀ i j, P (B.W2 i j)
  b2 : ∀ i, P (B.b2 i)

structure DecoderAll (P : ℚ → Prop) (T : Reached.Alphabet I) (bs : List (Layer I)) : Prop where
  bos : ∀ i, P (T.bos i)
  bit : ∀ u i, P (T.bit u i)
  eos : ∀ i, P (T.eos i)
  layers : ∀ B∈bs, LayerAll P B

theorem HeadAll.imp {h : AffineHead I d} (a : HeadAll P h)
    (f : ∀ x, P x → Q x) : HeadAll Q h :=
  ⟨fun i j => f _ (a.WQ i j),fun i j => f _ (a.WK i j),fun i j => f _ (a.WV i j),
   fun i => f _ (a.bQ i),fun i => f _ (a.bK i),fun i => f _ (a.bV i)⟩

theorem LayerAll.imp {B : Layer I} (a : LayerAll P B)
    (f : ∀ x, P x → Q x) : LayerAll Q B :=
  ⟨f _ a.eps,fun j => (a.heads j).imp f,fun i j => f _ (a.WO i j),fun i => f _ (a.bO i),
   fun i j => f _ (a.W1 i j),fun i => f _ (a.b1 i),
   fun i j => f _ (a.W2 i j),fun i => f _ (a.b2 i)⟩

theorem DecoderAll.imp {T : Reached.Alphabet I} {bs : List (Layer I)}
    (a : DecoderAll P T bs) (f : ∀ x, P x → Q x) : DecoderAll Q T bs :=
  ⟨fun i => f _ (a.bos i),fun u i => f _ (a.bit u i),fun i => f _ (a.eos i),
   fun _ hb => (a.layers _ hb).imp f⟩

theorem LayerAll.pad [Fintype I] {B : Layer I} (a : LayerAll (Coeff s k) B) (w : ℕ) :
    LayerAll (Coeff s k) (CommonWidth.pad w B) :=
  ⟨a.eps,a.heads,a.WO,a.bO,ArrayOK.append a.W1 (fun _ => Form.zero),
    Form.append a.b1 Form.zero,fun i => Form.append (a.W2 i) Form.zero,a.b2⟩

theorem embed (L : NoPELayout.Layout p) (tk : BosProtocol.Token) :
    Form s 1 (rawEmbed L tk) := by
  have ind (i : Fin p) : Form s 0 (fun j => if j=i then (1:ℚ) else 0) :=
    fun _ => Coeff.cases _ (Coeff.one ..) (Coeff.zero ..)
  have v := (ind (BosRead.slot L.base.reader.base 0)).add
    (ind (BosRead.slot L.base.reader.base (BosProtocol.tag tk)))
  exact v.elim v.neg

theorem padded (L : NoPELayout.Layout p) (bs : List (Layer (Fin p ⊕ Fin p))) (hk : 1 ≤ k)
    (all : ∀ B∈bs, LayerAll (Coeff s k) B) :
    DecoderAll (Coeff s k) (rawAlphabet L) (CommonWidth.model bs) := by
  refine ⟨(embed L _).mono hk,fun _ => (embed L _).mono hk,(embed L _).mono hk,?_⟩
  intro B hB
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hB
  exact (all b hb).pad _

variable {eps K c : ℚ} {H w : ℕ}

/-- A direct constructor on the pre-enumeration matrix type. The
enumeration of the hidden and head indices adds no entries. -/
theorem on_lower {B : AttentionBlock.Parameters p H d w}
    (ee : Coeff s k B.eps)
    (heads : ∀ j, HeadAll (Coeff s k) (lowerHead (B.heads j)))
    (O : ArrayOK s k B.WO) (o : Form s k B.bO)
    (U : ArrayOK s k B.W1) (v : Form s k B.b1)
    (Z : ArrayOK s k B.W2) (z : Form s k B.b2) :
    LayerAll (Coeff s k) (lower B) :=
  ⟨ee, heads,fun i j => O i (j.1,j.2),o,
   fun _ => U _, fun _ => v _,fun i _ => Z i _,z⟩

theorem first {C : Matrix (Fin r) (Fin p) ℚ} (h : ArrayOK s k C) :
    ArrayOK s k (firstWeights C) := by
  rintro (i|i|i) (j|j)
  · exact Coeff.cases _ (Coeff.one ..) (Coeff.zero ..)
  · exact Coeff.zero ..
  · exact (Coeff.cases _ (Coeff.one ..) (Coeff.zero ..)).neg
  · exact Coeff.zero ..
  · exact h i j
  · exact Coeff.zero ..

theorem second {A : Matrix (Fin p) (Fin p) ℚ} {D : Matrix (Fin p) (Fin r) ℚ}
    (g : Coeff s 1 K) (h : ArrayOK s k A) (h' : ArrayOK s k D) :
    ArrayOK s (k+2) (secondWeights K A D) := by
  have corr (i j : Fin p) : Coeff s (k+2) (Coconut.correction K A i j) := by
    rw [show k+2=1+k+1 by omega]
    exact (g.mul (h i j)).sub (Coeff.cases _ (Coeff.one ..) (Coeff.zero ..))
  have val (i : Fin p) (j : Fin r) : Coeff s (k+2) (K*D i j) :=
    (g.mul (h' i j)).mono (by omega)
  rintro (i|i) (j|j|j)
  · exact corr i j
  · exact (corr i j).neg
  · exact val i j
  · exact (corr i j).neg
  · exact (corr i j).neg.neg
  · exact (val i j).neg

theorem root (L : BosRead.Layout p) (hp : p ≤ 2^s.b) : Coeff s 1 (L.root:ℚ) :=
  Coeff.small ((Nat.le_mul_of_pos_right _ (BosRead.root_pos L)).trans (L.square.le.trans hp))

theorem bos_head (L : BosRead.Layout p) (b : Bool) (hp : p ≤ 2^s.b) :
    HeadAll (Coeff s 4) (lowerHead (BosRead.head L b)) := by
  have raw : Form s 3 (BosRead.rawRow L) :=
    (((Form.basis (k:=0) _).add (Form.basis _)).add (Form.basis _)).add (Form.basis _)
  refine ⟨?_,?_,?_,Form.zero,Form.zero,Form.zero⟩
  · intro i
    exact Form.cases _ (Form.smul (Coeff.cases _ (root L hp) (Coeff.zero ..)) raw) Form.zero
  · exact fun _ => Form.cases _ (Form.basis _) Form.zero
  · exact fun _ => Form.cases _ (Form.basis _) Form.zero

theorem eos_head (L : EosRead.Layout p) (b : Bool) (hp : p ≤ 2^s.b)
    (hd : 2*p ∣ s.D) : HeadAll (Coeff s 1) (lowerHead (EosRead.head L b)) := by
  have pos : 0<p := by have := L.room; omega
  have c := Coeff.reciprocal ((dvd_mul_left p 2).trans hd) pos
  have d : Coeff s 1 (1/(2*(p:ℚ))) := by
    simpa using Coeff.reciprocal hd (by omega)
  have r := root L.base hp
  refine ⟨?_,?_,?_,Form.zero,Form.zero,Form.zero⟩
  · intro i
    exact Form.cases _ (Form.smul r (Form.basis (k:=0) _))
      (Form.cases _ (Form.smul (Coeff.cases _ r (Coeff.zero ..)) (Form.basis (k:=0) _)) Form.zero)
  · exact fun _ => Form.cases _ (Form.smul c (Form.basis (k:=0) _))
      (Form.cases _ (Form.smul c (Form.basis (k:=0) _)) Form.zero)
  · exact fun _ => Form.cases _ (Form.smul d (Form.basis (k:=0) _))
      (Form.cases _ (Form.smul c (Form.basis (k:=0) _)) Form.zero)

theorem zero_head (L : BootTransition.Layout p) :
    HeadAll (Coeff s k) (lowerHead (BootNetwork.zeroHead L)) :=
  ⟨ArrayOK.zero,ArrayOK.zero,ArrayOK.zero,Form.zero,Form.zero,Form.zero⟩

theorem init_matrix (L : Initialization.Layout p) (h : Coeff s 1 c) :
    ArrayOK s 3 (Initialization.matrix L c) := by
  intro i
  unfold Initialization.matrix
  apply Form.cases _ Form.zero
  apply Form.cases _ (Form.basis _)
  apply Form.cases _ ((Form.basis (k:=2) _).add (Form.basis _))
  apply Form.cases _ (((Form.basis (k:=1) _).add (Form.basis _)).sub (Form.basis _))
  exact Form.cases _ ((Form.basis _).add
    (Form.smul h ((Form.basis (k:=0) _).sub (Form.basis _)))) (Form.basis _)

theorem signed (a : Fin p) :
    Form s 0 (Sum.elim (fun i => if i = a then (1:ℚ) else 0) (fun i => if i=a then -1 else 0)) :=
  Form.elim (fun _ => Coeff.cases _ (Coeff.one ..) (Coeff.zero ..))
    (fun _ => Coeff.cases _ (Coeff.one ..).neg (Coeff.zero ..))

theorem bos (L : BosRead.Layout p) (hp : p ≤ 2^s.b)
    (he : 0<eps) (ee : Coeff s 1 eps) (g : Coeff s 1 K) :
    LayerAll (Coeff s 4) (lower (BosRead.parameters (r:=w) L eps K he)) := by
  apply on_lower (ee.mono (by decide : 1≤4)) _ _ Form.zero (first ArrayOK.zero) Form.zero
    (second (k:=2) g ArrayOK.one ArrayOK.zero) Form.zero
  · intro j
    change HeadAll _ (lowerHead (if j=0 then BosRead.head L false else BosRead.head L true))
    split <;> exact bos_head _ _ hp
  · intro i j
    have v : Form s 0 (BosRead.target L) := signed _
    exact ((Coeff.cases _ (Coeff.one ..).neg (Coeff.one ..)).mul
      (Coeff.cases _ (v i) (Coeff.zero ..))).mono (by decide : 0+0≤4)

theorem eos (L : Initialization.Layout p) (hp : p ≤ 2^s.b) (hd : 2*p ∣ s.D)
    (he : 0<eps) (ee : Coeff s 1 eps) (g : Coeff s 1 K) (code : Coeff s 1 c) :
    LayerAll (Coeff s 5) (lower (ReaderPadding.initial (r:=w) L eps K c he)) := by
  apply on_lower (ee.mono (by decide : 1≤5)) _ _ Form.zero (first ArrayOK.zero) Form.zero
    (second g (init_matrix L code) ArrayOK.zero) Form.zero
  · intro j
    change HeadAll _ (lowerHead (if j=0 then EosRead.head L.reader false else EosRead.head L.reader true))
    split <;> exact (eos_head _ _ hp hd).imp (fun _ h => h.mono (by decide))
  · intro i j
    have v (a : Fin 17) : Form s 0 (EosRead.target L.reader a) := signed _
    exact ((Coeff.cases _ (Coeff.one s 0) (Coeff.one ..).neg).mul
      ((Coeff.cases _ (v 15 i) (Coeff.zero ..)).add
        (Coeff.cases _ (v 16 i) (Coeff.zero ..)))).mono (by decide : 0+1≤5)

theorem compute (L : BootTransition.Layout p) (he : 0<eps) (ee : Coeff s 1 eps)
    (g : Coeff s 1 K) {a : Group p r} (h : GroupOK s k a) :
    LayerAll (Coeff s (k+2)) (lower (C7R3ReaderPrefix.compute L eps K he a)) :=
  on_lower (ee.mono (by omega)) (fun _ => zero_head L) ArrayOK.zero Form.zero
    ((first h.C).mono (by omega)) Form.zero (second g h.A h.D) Form.zero

theorem reader (L : BootTransition.Layout p) (hp : p ≤ 2^s.b) (hd : 2*p ∣ s.D)
    (he : 0<eps) (ee : Coeff s 1 eps) (g : Coeff s 1 K) (code : Coeff s 1 c)
    {gs : List (Group p r)} (hk : 3≤k) (rows : Rows s k gs) :
    ∀ B∈(C7R3ReaderPrefix.net L eps K c he gs).map lower, LayerAll (Coeff s (k+2)) B := by
  intro B hb
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hb
  rcases List.mem_cons.mp ha with rfl|rest
  · exact (bos _ hp he ee g).imp (fun _ t => t.mono (by omega))
  rcases List.mem_cons.mp rest with rfl|body
  · exact (eos _ hp hd he ee g code).imp (fun _ t => t.mono (by omega))
  obtain ⟨b,hmem,rfl⟩ := List.mem_map.mp body
  exact compute L he ee g (rows b hmem)

end Model

/-! ## Real restoration, pulse, and dual-gain cleanup -/
section Last
open NoPEPostloadRoundedRun NoPEPostload145
open NoPEPostloadRoundedRun.A7 (Slot Layout Key fixedBit)
open private NoPEPostloadRoundedRun.A7.physicalNeurons NoPEPostloadRoundedRun.A7.pairedRows
  NoPEPostloadRoundedRun.A7.w1 NoPEPostloadRoundedRun.A7.w2
  NoPEPostloadRoundedRun.A7.gateIndex NoPEPostloadRoundedRun.A7.totalRow
  NoPEPostloadRoundedRun.A7.linearRow NoPEPostloadRoundedRun.A7.features
  NoPEPostloadRoundedRun.A7.contrast NoPEPostloadRoundedRun.A7.combine
  from Coconut.NoPEPostloadRoundedRun
open private NoPEPostload145.signal NoPEPostload145.samplePort NoPEPostload145.correction
  NoPEPostload145.branchK NoPEPostload145.shiftK from Coconut.NoPEPostload145

variable {eps K Kout : ℚ}

theorem Coeff.half (hd : 2 ∣ s.D) : Coeff s 1 (1/2) := by
  simpa using Coeff.reciprocal hd (by decide)

theorem Coeff.thirdHalf (hd : 2 ∣ s.D) (hb : 3 ≤ s.b) : Coeff s 1 (3/2) := by
  have h : (3:ℚ)/2 ≤ 2^s.b := by
    exact (show (3:ℚ)/2 ≤ 2^3 by norm_num).trans
      (pow_le_pow_right₀ (by norm_num) hb)
  simpa using Coeff.den_nat hd (v:=3) (by decide) (by simpa using h)

theorem Form.half {f : Fin p → ℚ} (h : Form s k f) (hd : 2∣s.D) :
    Form s (k+1) (A7.pullHalf f) := by
  have a : Form s (k+1) (fun i => f i/2) := by
    intro i
    change Coeff _ _ (f i/2)
    rw [div_eq_mul_inv]
    exact (h i).mul (by simpa [one_div] using Coeff.half hd)
  exact a.elim a.neg

theorem paired {A : Matrix (Fin p) (Fin r) ℚ} (h : ArrayOK s k A) :
    ArrayOK s k (NoPEPostloadRoundedRun.A7.pairedRows 1 A) := by
  rintro (i|i)
  · simpa only [one_smul,NoPEPostloadRoundedRun.A7.pairedRows,Sum.elim_inl] using h i
  · simpa only [neg_one_smul,NoPEPostloadRoundedRun.A7.pairedRows,Sum.elim_inr] using (h i).neg

theorem terminal (D : SampleSlots.Layout p) (he : 0<eps) (K : ℚ)
    (ee : Coeff s 1 eps) (hd : 2 ∣ s.D) {g : Group p r} (h : GroupOK s k g) :
    LayerAll (Coeff s (k+2)) (lower (A7.terminal (baseBlock D eps K he) 1 g)) := by
  apply on_lower (ee.mono (by omega : 1 ≤ k+2)) (fun _ => zero_head D.base) ArrayOK.zero
    Form.zero _ Form.zero _ Form.zero
  · intro i
    change Form s (k+2) (NoPEPostloadRoundedRun.A7.w1 g i)
    unfold NoPEPostloadRoundedRun.A7.w1
    cases NoPEPostloadRoundedRun.A7.physicalNeurons p r i with
    | inl j => exact Form.basis _
    | inr x =>
      cases x with
      | inl j => exact (Form.basis _).neg
      | inr j => exact ((h.C j).half hd).mono (by omega)
  · intro i j
    change Coeff s (k+2) (NoPEPostloadRoundedRun.A7.w2 1 g i j)
    have a := ((paired h.A i).half hd).sub (Form.basis i)
    unfold NoPEPostloadRoundedRun.A7.w2
    cases NoPEPostloadRoundedRun.A7.physicalNeurons p r j with
    | inl y => exact a y
    | inr x =>
      cases x with
      | inl y => exact (a y).neg
      | inr y => exact (paired h.D i y).mono (by omega)

theorem fix_coeff (L : Layout p q u) (j : Fin u) : Coeff s 0 (fixedBit L j) :=
  Coeff.cases _ (Coeff.one ..) (Coeff.zero ..)

theorem clean_linear (L : Layout p q u) (i : Slot q u) :
    Form s 0 (NoPEPostloadRoundedRun.A7.linearRow L i) := by
  cases i with
  | carrier | left | right => exact Form.basis _
  | control | accept => exact Form.zero
  | other j => exact Form.smul (fix_coeff L j) (Form.basis (k:=0) _)

theorem features (L : Layout p q u) (hp : p ≤ 2^s.b) (hd : 2 ∣ s.D) (hb : 3 ≤ s.b)
    (j : Key q u) : Form s 3 (NoPEPostloadRoundedRun.A7.features L j) := by
  have a : Form s 1 (NoPEPostloadRoundedRun.A7.totalRow L) := control L hp
  rcases j with ⟨i|v,b⟩ <;> cases b
  · exact ((Form.smul (Coeff.two s) (Form.basis (k:=0) _)).sub
      (Form.smul (Coeff.half hd) (Form.basis (k:=0) _))).mono (by decide)
  · exact ((Form.smul (Coeff.two s) (Form.basis (k:=0) _)).sub
      (Form.smul (Coeff.thirdHalf hd hb) (Form.basis (k:=0) _))).mono (by decide)
  · exact (((Form.basis (k:=0) _).sub
      (Form.smul (fix_coeff L v) (Form.basis (k:=0) _))).mono (by decide : 1 ≤ 2)).sub
      (Form.smul (Coeff.eight hb) a)
  · exact (((Form.basis (k:=0) _).sub
      (Form.smul (fix_coeff L v) (Form.basis (k:=0) _))).neg.mono (by decide : 1 ≤ 2)).sub
      (Form.smul (Coeff.eight hb) a)

theorem clean_output (A : Finset (Fin q)) (i : Slot q u) (hq : q ≤ 2^s.b) :
    Form s 2 (NoPEPostloadRoundedRun.A7.combine A i) := by
  have z (j : Fin q ⊕ Fin u) : Form s 1 (NoPEPostloadRoundedRun.A7.contrast j) :=
    (Form.basis (k:=0) _).sub (Form.basis _)
  cases i with
  | carrier | left | right => exact Form.zero
  | control j => exact (z _).mono (by decide)
  | other j => exact (z _).mono (by decide)
  | accept =>
    exact Form.sumFin hq (fun j => Form.cases (j∈A) (z (.inl j)) Form.zero)

theorem cleanup (L : Layout p q u) (A : Finset (Fin q))
    (hp : p ≤ 2^s.b) (hd : 2 ∣ s.D) (hb : 3 ≤ s.b) :
    GroupOK s 3 (A7.cleanup L A) := by
  have hq := (Nat.le_add_right q u).trans ((G6DecoderSize.slots_le L).trans hp)
  exact ⟨fun i => (clean_linear (s:=s) L (L.slot.symm i)).mono (by decide),
    fun _ => features L hp hd hb _, fun i _ => (clean_output A (L.slot.symm i) hq _).mono (by decide)⟩

theorem dual_correction (L : Layout p q u) (i : Slot q u) :
    Form s 0 (NoPEPostload145.correction L i) := by
  cases i with
  | carrier | left | right => exact Form.basis _
  | control | accept => exact Form.zero
  | other j => exact Form.smul (fix_coeff L j) (Form.basis (k:=0) _)

theorem dual (L : Layout p q u) (A : Finset (Fin q))
    (hp : p ≤ 2^s.b) (hd : 2 ∣ s.D) (hb : 3 ≤ s.b)
    (g : Coeff s 1 K) (out : Coeff s 1 Kout) :
    GroupOK s 5 (dualCleanup L A K Kout) := by
  have b (i : Slot q u) : Coeff s 1 (NoPEPostload145.branchK K Kout i) := by
    cases i <;> first | exact g | exact out
  have shift (i : Slot q u) : Form s 2 (NoPEPostload145.shiftK L K Kout i) := by
    cases i with
    | other j => exact Form.smul ((out.sub g).mul (fix_coeff L j)) (Form.basis (k:=0) _)
    | _ => exact Form.zero
  have signal : Form s 1 (NoPEPostload145.signal L) := control L hp
  have f := Form.smul (Coeff.eight hb) signal
  have base := cleanup L A hp hd hb
  refine ⟨?_,?_,?_⟩
  · intro i
    exact (Form.smul (b _) (base.A i)).add ((shift _).mono (by decide))
  · exact ArrayOK.append (base.C.mono (by decide))
      (ArrayOK.append (fun j : Fin 3 => ((Form.basis (NoPEPostload145.samplePort L j)).sub f).mono (by decide : 3 ≤ 5))
        (fun j : Fin 3 => ((Form.basis (NoPEPostload145.samplePort L j)).neg.sub f).mono (by decide : 3 ≤ 5)))
  · intro i
    have row := Form.smul (g.sub out) (dual_correction L (L.slot.symm i))
    exact ((Form.smul (b _) (base.D i)).mono (by decide)).append
      ((row.mono (by decide)).append (row.neg.mono (by decide)))

theorem pulse (L : Layout p q u) (pc : Fin u) (v : Fin q) :
    ArrayOK s 1 (install L pc v) := by
  intro i j
  exact (Coeff.cases _ (Coeff.zero s 0) (Coeff.cases _ (Coeff.one ..) (Coeff.zero ..))).add
    (Coeff.cases _ (Coeff.cases _ (Coeff.one ..) (Coeff.zero ..)) (Coeff.zero ..))

theorem GroupOK.compose {g : Group p r} {J : Matrix (Fin p) (Fin p) ℚ}
    (h : GroupOK s k g) (e : ArrayOK s l J) (hp : p ≤ 2^s.b) :
    GroupOK s (k+l+1) (A7.withCommit g J) :=
  ⟨h.A.mul (by simpa using hp) e,h.C.mul (by simpa using hp) e,
    h.D.mono (by omega)⟩

theorem dual_layer (D : SampleSlots.Layout p) (L : Layout p q u) (pc : Fin u) (v : Fin q)
    (A : Finset (Fin q)) (he : 0<eps) (ee : Coeff s 1 eps)
    (hp : p ≤ 2^s.b) (hd : 2 ∣ s.D) (hb : 3 ≤ s.b) (g : Coeff s 1 K) (out : Coeff s 1 Kout)
    {J : Matrix (Fin p) (Fin p) ℚ} (hj : ArrayOK s k J) :
    LayerAll (Coeff s (k+10)) (dualLayer L pc v J A (baseBlock D eps K he) K Kout) := by
  have m := (pulse (s:=s) L pc v).mul (by simpa using hp) hj
  have a := (dual L A hp hd hb g out).compose m hp
  rw [show k+10 = 5+(1+k+1)+1+2 by omega]
  exact terminal D he K ee hd a

end Last

/-! ## Fixed exponents and the common denominator

The base exponent b₀ prices only the short table. Neither G nor the
output gain is an argument of b₀. The late exponent and the denominator
price may subsequently use G, which is fixed throughout a machine family.
-/
namespace Bill
open MachineCircuit (branches)
open G2DeployedParameters (gain)
open G2CaptureResidual (parserRate)
open G2ExitGainBits (exponent selected level output radiusCoeff)

variable {G a₀ a₁ F B c : ℕ} {E : Finset ℚ} {eps : ℚ}

def sizeBits (q m : ℕ) := Nat.clog 2 (2+branches q m)
def growth (F G : ℕ) := Nat.clog 2 F + 5 + (G+2).log2

theorem size_pos (q m : ℕ) : 1 ≤ sizeBits q m := by
  by_contra! z
  have q0 := Nat.le_pow_clog (by decide : 1<2) (2+branches q m)
  change 2+branches q m ≤ 2^sizeBits q m at q0
  rw [show sizeBits q m=0 by omega,pow_zero] at q0
  omega

theorem logarithmic (hw : p ≤ F*branches q m) (G : ℕ) :
    bits p G ≤ growth F G * sizeBits q m := by
  have e := Nat.mul_le_mul (Nat.le_pow_clog (by decide : 1<2) F)
    ((Nat.le_add_left (branches q m) 2).trans (Nat.le_pow_clog (by decide : 1<2) _))
  rw [← pow_add] at e
  have u := (Nat.clog_le_iff_le_pow (by decide : 1<2)).mpr (hw.trans e)
  have h := Nat.le_mul_of_pos_right (Nat.clog 2 F+4+(G+2).log2) (size_pos q m)
  unfold growth bits
  change Nat.clog 2 p ≤ Nat.clog 2 F + sizeBits q m at u
  rw [show Nat.clog 2 F+5+(G+2).log2=Nat.clog 2 F+4+(G+2).log2+1 by omega,
    Nat.succ_mul]
  omega

theorem oneW (p G : ℕ) : 1 ≤ bits p G := by unfold bits; omega

theorem leW (p G : ℕ) : logWidth p ≤ bits p G := by unfold logWidth bits; omega

theorem twice (p G : ℕ) : 2*p ≤ 2^bits p G := by
  have le : Nat.clog 2 p+1 ≤ bits p G := by unfold bits; omega
  refine (Nat.mul_le_mul_left 2 (Nat.le_pow_clog (by decide : 1<2) p)).trans ?_
  rw [mul_comm 2,← pow_succ]
  exact Nat.pow_le_pow_right (by decide) le

def basic (E : Finset ℚ) (eps : ℚ) (a₀ F : ℕ) :=
  3 + Bank.width E + Bank.width {eps} + a₀ + Nat.clog 2 (gain eps) + Nat.clog 2 F

def floorPrice (G w k : ℕ) := radiusCoeff (charge G (w*(k+5))) (G+2)

def late (eps : ℚ) (G w k : ℕ) :=
  w + (4 + 2*⌈eps⌉₊ + 2*(G+2+floorPrice G w k))

def denBase (E : Finset ℚ) (eps : ℚ) := Bank.denom E * Bank.denom {eps} * 4

def denominator (E : Finset ℚ) (eps : ℚ) (p m G c B : ℕ) :=
  denBase E eps * B * (2*m+2) * (2*m+1) * (2*p) * 10^(parserRate eps c * bits p G)

def denPrice (E : Finset ℚ) (eps : ℚ) (c a₁ : ℕ) :=
  Nat.clog 2 (denBase E eps) + a₁ + 3 + 4*parserRate eps c

theorem den_pos (E : Finset ℚ) (eps : ℚ) (hp : 0<p) (m G c : ℕ) (hb : 0<B) :
    0 < denominator E eps p m G c B := by
  have he := Bank.positive E
  have hs := Bank.positive {eps}
  unfold denominator denBase
  positivity

theorem den_bound (E : Finset ℚ) (eps : ℚ) (hm : m+1 ≤ p) (c : ℕ)
    (hB : B ≤ 2^(a₁*bits p G)) :
    denominator E eps p m G c B ≤ 2^(denPrice E eps c a₁ * bits p G) := by
  have e := Nat.le_pow_clog (by decide : 1<2) (denBase E eps)
  have f := twice p G
  have f₁ := (show 2*m+2≤2*p by omega).trans f
  have f₂ := (show 2*m+1≤2*p by omega).trans f
  have d := Packed.power (parserRate eps c * bits p G)
  have bound := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
    (Nat.mul_le_mul e hB) f₁) f₂) f) d
  simp only [← pow_add] at bound
  apply bound.trans
  apply Nat.pow_le_pow_right (by decide : 0<2)
  have h := Nat.le_mul_of_pos_right (Nat.clog 2 (denBase E eps)) (oneW p G)
  unfold denPrice
  nlinarith only [h]

theorem early_width (E : Finset ℚ) (eps : ℚ) (p G a₀ F : ℕ) :
    basic E eps a₀ F ≤ basic E eps a₀ F * bits p G :=
  Nat.le_mul_of_pos_right _ (oneW ..)

theorem factor_width (E : Finset ℚ) (eps : ℚ) (p G a₀ F : ℕ) :
    F*p ≤ 2^(basic E eps a₀ F * bits p G) := by
  have width : p ≤ 2^bits p G := (show p ≤ 2*p by omega).trans (twice p G)
  have e := Nat.mul_le_mul (Nat.le_pow_clog (by decide : 1<2) F) width
  rw [← pow_add] at e
  apply e.trans
  apply Nat.pow_le_pow_right (by decide : 0<2)
  have le := Nat.le_mul_of_pos_right (Nat.clog 2 F) (oneW p G)
  have add := Nat.mul_le_mul_right (bits p G)
    (show Nat.clog 2 F + 1 ≤ basic E eps a₀ F by unfold basic; omega)
  rw [Nat.succ_mul] at add
  omega

theorem output_bound (he : 0<eps) (p G w k : ℕ) :
    selected eps (exponent p G (floorPrice G w k)) + 1 ≤ 2^(late eps G w k * bits p G) := by
  let v := floorPrice G w k
  let e := exponent p G v
  have le := G2ExitGainBits.selected_le he e
  have u := Nat.add_le_add le (show 1 ≤ 2^(⌈eps⌉₊+level eps e) from one_le_pow₀ (by decide : (1:ℕ)≤2))
  rw [← mul_two,← pow_succ] at u
  apply u.trans
  apply Nat.pow_le_pow_right (by decide : 0<2)
  change ⌈eps⌉₊+(3+⌈eps⌉₊+2*(logWidth p*(G+2+v)))+1 ≤
    (w+(4+2*⌈eps⌉₊+2*(G+2+v)))*bits p G
  have c := Nat.le_mul_of_pos_right (4+2*⌈eps⌉₊) (oneW p G)
  have e' := Nat.mul_le_mul_right (G+2+v) (leW p G)
  nlinarith only [c,e',Nat.zero_le (w*bits p G)]

/-- The base denominator may have a caller-dependent factor B. It is
the same in both scales. The change of scale changes only magnitudes. -/
def early (E : Finset ℚ) (eps : ℚ) (p m G c a₀ F B : ℕ) (hp : 0<p) (hB : 0<B) :
    Scale :=
  ⟨denominator E eps p m G c B,basic E eps a₀ F * bits p G,den_pos _ _ hp m G c hB,
    (show 1 ≤ basic E eps a₀ F by unfold basic; omega).trans (early_width ..)⟩

def finalScale (E : Finset ℚ) (eps : ℚ) (p m G c a₀ F B k : ℕ) (hp : 0<p) (hB : 0<B) :
    Scale :=
  ⟨denominator E eps p m G c B,late eps G (basic E eps a₀ F) k * bits p G,den_pos _ _ hp m G c hB,
    (oneW p G).trans (Nat.le_mul_of_pos_left _ (by unfold late; omega))⟩

end Bill

namespace Bill
open G2DeployedParameters (gain)
open G2CaptureResidual (parserRate)
open G2ExitGainBits (exponent output)
open C7R9Network (Program)

variable {G a₀ a₁ F B c : ℕ} {E : Finset ℚ} {eps : ℚ}

/-- The sole variable table in C.7. It suffices to bound the integer
clearing factor B for this part once, independently of the row index.
The magnitude allowance a₀ is chosen before G. -/
structure Caller (p G B a₀ a₁ k : ℕ) (ls : List (Group n r)) : Prop where
  pos : 0<B
  degree : 9 ≤ k
  price : B ≤ 2^(a₁*bits p G)
  localRows : ∀ t : Scale, B ∣ t.D → a₀*bits p G ≤ t.b → Rows t k ls

def Literal (p G B a₀ k : ℕ) (x : ℚ) : Prop :=
  (∃ z : ℤ, ((B^k:ℕ):ℚ)*x=z) ∧ |x| ≤ 2^(a₀*bits p G*k)

theorem Literal.coeff (h : Literal p G B a₀ k x) (pos : 0<B) (t : Scale)
    (den : B ∣ t.D) (mag : a₀*bits p G ≤ t.b) : Coeff t k x :=
  ⟨(Coeff.of_int (Nat.pow_pos pos) h.1).trans (pow_dvd_pow_of_dvd den _),
    h.2.trans (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right k mag))⟩

theorem from_literals {ls : List (Group n r)} (pos : 0<B) (hk : 9 ≤ k)
    (price : B ≤ 2^(a₁*bits p G))
    (laws : ∀ g∈ls, (∀ i j, Literal p G B a₀ k (g.A i j)) ∧
      (∀ i j, Literal p G B a₀ k (g.C i j)) ∧ (∀ i j, Literal p G B a₀ k (g.D i j))) :
    Caller p G B a₀ a₁ k ls := by
  refine ⟨pos,hk,price,?_⟩
  intro t den mag g hg
  obtain ⟨a,c,d⟩ := laws _ hg
  exact ⟨fun i j => (a i j).coeff pos _ den mag,fun i j => (c i j).coeff pos _ den mag,
    fun i j => (d i j).coeff pos _ den mag⟩

theorem from_table {ls : List (Group n r)} {t : Scale} (hk : 9 ≤ k)
    (hd : t.D ≤ 2^(a₁*bits p G)) (hb : t.b ≤ a₀*bits p G) (rows : Rows t k ls) :
    Caller p G t.D a₀ a₁ k ls :=
  ⟨t.pos,hk,hd,fun _ den mag => rows.changeScale den (hb.trans mag)⟩

structure Price (s : Scale) (E : Finset ℚ) (eps : ℚ) (p q m G c k : ℕ)
    (ls : List (Group n r)) : Prop where
  alphabet : Alphabet s q m
  room : p ≤ 2^s.b
  eight : 3 ≤ s.b
  common : Bank.denom E ∣ s.D
  fixed : Bank.width E ≤ s.b
  half : 2*p ∣ s.D
  epsilon : Coeff s 1 eps
  readerGain : Coeff s 1 (gain eps : ℚ)
  serialized : 10^(parserRate eps c * bits p G) ∣ s.D
  caller : Rows s k ls

theorem price (E : Finset ℚ) (eps : ℚ) (F c : ℕ) (hp : 0<p) (hm : m+1≤p)
    (hc : MachineCircuit.branches q m ≤ p) {ls : List (Group n r)}
    (h : Caller p G B a₀ a₁ k ls) :
    Price (early E eps p m G c a₀ F B hp h.pos) E eps p q m G c k ls := by
  let t := early E eps p m G c a₀ F B hp h.pos
  have den : denBase E eps * B * (2*m+2) * (2*m+1) * (2*p) ∣ t.D := dvd_mul_right ..
  have main := dvd_trans (dvd_mul_right _ _) den
  have two : 2*p ∣ t.D := dvd_trans (dvd_mul_left ..) den
  have cap : 2*m+1 ∣ t.D := dvd_trans (dvd_mul_left ..) main
  have rest := dvd_trans (dvd_mul_right _ _) main
  have digit : 2*m+2 ∣ t.D := dvd_trans (dvd_mul_left ..) rest
  have base := dvd_trans (dvd_mul_right _ _) rest
  have bc : B ∣ t.D := dvd_trans (dvd_mul_left ..) base
  have den₀ : denBase E eps ∣ t.D := dvd_trans (dvd_mul_right ..) base
  have four : 4 ∣ t.D := dvd_trans (dvd_mul_left ..) den₀
  have f := dvd_trans (dvd_mul_right _ _) den₀
  have common : Bank.denom E ∣ t.D := dvd_trans (dvd_mul_right ..) f
  have e : Bank.denom {eps} ∣ t.D := dvd_trans (dvd_mul_left ..) f
  have le : basic E eps a₀ F ≤ t.b := early_width ..
  unfold basic at le
  have eight : 3 ≤ t.b := by omega
  have e' : a₀*bits p G ≤ t.b := Nat.mul_le_mul_right _ (by unfold basic; omega)
  have w : 3*bits p G ≤ t.b := Nat.mul_le_mul_right _ (by unfold basic; omega)
  have w' : bits p G+2 ≤ t.b := by have := oneW p G; omega
  have width := (Nat.pow_le_pow_right (by decide : 0<2) w')
  rw [pow_add] at width
  have size := Nat.mul_le_mul_right (2^2) (twice p G)
  have large : 8*p ≤ 2^t.b := by omega
  have room : p ≤ 2^t.b := by omega
  refine ⟨⟨by change 5*m+4 ≤ 2^t.b; omega,hc.trans room,four,digit,cap⟩,
    room,eight,common,by change Bank.width E ≤ t.b; omega,two,?_,?_,dvd_mul_left ..,h.localRows t bc e'⟩
  · exact Bank.from_fixed (s:=t) (E:={eps}) (x:=eps) e (by omega) (Finset.mem_singleton_self eps)
  · exact Coeff.small ((Nat.le_pow_clog (by decide : 1<2) (gain eps)).trans
      (Nat.pow_le_pow_right (by decide) (show Nat.clog 2 (gain eps) ≤ t.b by omega)))

theorem expand (E : Finset ℚ) (eps : ℚ) (p m G c a₀ F B k : ℕ) (hp : 0<p) (hB : 0<B) :
    (early E eps p m G c a₀ F B hp hB).b ≤ (finalScale E eps p m G c a₀ F B k hp hB).b :=
  Nat.mul_le_mul_right _ (Nat.le_add_right ..)

theorem output_coeff (E : Finset ℚ) (he : 0<eps) (p m G c a₀ F B k : ℕ) (hp : 0<p) (hB : 0<B) :
    Coeff (finalScale E eps p m G c a₀ F B k hp hB) 1
      (output eps (exponent p G (floorPrice G (basic E eps a₀ F) k))) := by
  rw [output,← Nat.cast_succ]
  exact Coeff.small (output_bound he _ _ _ _)

end Bill

/-! ## Composition on the actual list fed to the standardized evaluator -/
section Join
open G2WaitCommit (Room J frontRows fullRows)
open G2DeployedParameters (gain groups)
open C7DeployedLayout (Fits network)
open C7SameNetworkBoot (constant)
open NoPEPostloadRoundedRun.A7 (Layout)
open NoPEPostload145
open NoPEPostload145.TargetInsert (restore)
open G2ExitGainBits (Budget)
open G2CaptureResidual (Covers)
open ConstantParserPrefixCost (parserTicks)
open G5FixedPrice (Family pad plan prepared short_radius)
variable {G w c : ℕ} {eps : ℚ} {D : SampleSlots.Layout p} {L : Layout p q u}

/-- This uses precisely the three lists needed for the proof. Logical
identity groups can be skipped only for the growth estimate. The clock
and the bit bound use every physical layer. -/
theorem table_budget (G w cap : ℕ) (c₀ : Family) (eps : ℚ)
    (eq : c₀.a = G2ExitGainBits.radiusCoeff w cap) (large : pad eps c₀ ≤ G)
    (short full : List (Group p r)) (cover : Covers short full)
    (len : short.length ≤ cap) (ent : ∀ a∈short, Entries (w*bits p G) a) :
    let P := G2DeployedParameters.config (plan eps c₀ p G) p G eps
    Budget full 5 G c₀.d (parserTicks P.payloads) c₀.C := by
  intro P
  have hr := short_radius G w cap short len ent
  rw [←eq] at hr
  obtain ⟨_,_,_,e,z,le₁,le₂,le₃⟩ := prepared eps c₀ p G short large hr
  exact ⟨short,e,z,cover,le₁,le₂,le₃⟩

theorem restored {src dst : Fin n ↪ Fin p} {Y : Matrix (Fin p) (Fin p) ℚ}
    (hp : p ≤ 2^s.b) (e : ArrayOK s (k+3) Y) :
    ArrayOK s (k+6) (restore src dst * Y) := by
  rw [show k+6 = 2+(k+3)+1 by omega]
  exact (restore_matrix src dst).mul (by simpa using hp) e

theorem actual (D : SampleSlots.Layout p) (L : Layout p q u)
    (pc : Fin u) (v : Fin q) (A : Finset (Fin q)) (he : 0<eps)
    (fs : List (List Bool)) (Kout : ℚ)
    (ts : List (Group p n)) (fit : Fits d D.base) (pr : C7R9Network.Program d r w)
    (room : Room d m D.base) (src dst : Fin m ↪ Fin p)
    (head : Rows s (k+5) (frontRows ts fit pr room)) (mapJ : ArrayOK s (k+3) (J fit pr room))
    (price : Bill.Price s (Bank.fixed pr) eps p q a G c k pr.next)
    (len : parserTicks fs ≤ G2CaptureResidual.parserRate eps c * bits p G)
    (hd : s.D ∣ t.D) (hb : s.b ≤ t.b) (out : Coeff t 1 Kout) :
    let K : ℚ := gain eps
    let bs := network D.base (frontRows ts fit pr room) eps K he fs
    let last := dualLayer L pc v (restore src dst * J fit pr room) A (baseBlock D eps K he) K Kout
    DecoderAll (Coeff t (k+16)) (rawAlphabet D.base) (CommonWidth.model (bs.map lower ++ [last])) := by
  intro K bs last
  have hp := price.room
  have later := hp.trans (Nat.pow_le_pow_right (by decide : 0<2) hb)
  have dd : 2 ∣ t.D := (dvd_mul_right 2 p).trans (price.half.trans hd)
  have a := (restored (src:=src) (dst:=dst) hp mapJ).changeScale hd hb
  have he' := price.epsilon.changeScale hd hb
  have g := price.readerGain.changeScale hd hb
  have code := (Packed.scalar fs len price.serialized).changeScale hd hb
  apply padded _ _ (by omega)
  intro B hB
  rcases List.mem_append.mp hB with pre | post
  · have e := reader D.base later (price.half.trans hd) he he' g code
      (by omega : 3≤k+5) (head.changeScale hd hb)
    exact (e B pre).imp (fun _ h => h.mono (by omega))
  · obtain rfl := List.mem_singleton.mp post
    exact dual_layer D L pc v A he he' later dd (price.eight.trans hb) g out a

end Join

/-! ## One clearing integer for the complete model -/

section Encoding
open MachineCircuit (branches)
open Bill (sizeBits growth)
open T7FirstLower (Layer)
variable {I : Type} {T : T7FirstLower.Reached.Alphabet I} {bs : List (Layer I)}
    {G F D A B : ℕ}

/-- The numerators and denominators are the canonical reduced ones;
the separately exhibited integer clears every entry. -/
theorem Coeff.cleared (h : Coeff s k x) (le : s.D ≤ 2^a) :
    ∃ z : ℤ, ((s.D^k:ℕ):ℚ)*x = z ∧ z.natAbs ≤ 2^((s.b+a)*k) := by
  obtain ⟨z,e⟩ := h.integral
  refine ⟨z,e,?_⟩
  have w : s.D^k ≤ 2^(a*k) := by rw [pow_mul]; exact Nat.pow_le_pow_left le _
  have m : (z.natAbs:ℚ) ≤ 2^((s.b+a)*k) := by
    rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs,← e,abs_mul,
      abs_of_nonneg (Nat.cast_nonneg (s.D^k) : (0:ℚ) ≤ ((s.D^k:ℕ):ℚ)),Nat.add_mul,pow_add,mul_comm]
    exact mul_le_mul h.mag (by exact_mod_cast w) (Nat.cast_nonneg _) (by positivity)
  exact_mod_cast m

structure Representation (D limit : ℕ) (x : ℚ) : Prop where
  clears : ∃ z : ℤ, (D:ℚ)*x=z ∧ z.natAbs ≤ 2^limit
  num : x.num.natAbs ≤ 2^limit
  den : x.den ≤ 2^limit
  signed : cost x ≤ limit

structure Encoding (D limit : ℕ) (T : T7FirstLower.Reached.Alphabet I)
    (bs : List (Layer I)) : Prop where
  positive : 0 < D
  common : D ≤ 2^limit
  entries : DecoderAll (Representation D limit) T bs

def priceBound (A B k F G : ℕ) := (A+2*B)*k*growth F G + 3

theorem DecoderAll.encoded (h : DecoderAll (Coeff s k) T bs)
    (hw : p ≤ F*branches q m)
    (ha : s.b ≤ A*bits p G) (hb : s.D ≤ 2^(B*bits p G)) :
    Encoding (s.D^k) (priceBound A B k F G * sizeBits q m) T bs := by
  let u := sizeBits q m
  let lim := priceBound A B k F G * u
  have room : (s.b+2*(B*bits p G))*k+3 ≤ lim := by
    have le : s.b+2*(B*bits p G) ≤ (A+2*B)*bits p G := by
      rw [Nat.add_mul, Nat.mul_assoc 2]
      omega
    have z := Bill.logarithmic hw G
    have pos : 1≤u := Bill.size_pos q m
    calc
      _ ≤ ((A+2*B)*bits p G)*k+3 := Nat.add_le_add_right (Nat.mul_le_mul_right k le) 3
      _ = (A+2*B)*k*bits p G+3 := by ring
      _ ≤ (A+2*B)*k*(growth F G*u)+3*u :=
        Nat.add_le_add (Nat.mul_le_mul_left _ z) (Nat.le_mul_of_pos_right 3 pos)
      _ = lim := by unfold lim priceBound;ring
  have h₁ : (s.b+B*bits p G)*k ≤ lim :=
    (Nat.mul_le_mul_right k (show s.b+B*bits p G ≤ s.b+2*(B*bits p G) by omega)).trans
      (le_trans (Nat.le_add_right _ _) room)
  have h₂ := (Nat.mul_le_mul_right k (Nat.le_add_left (B*bits p G) s.b)).trans h₁
  refine ⟨Nat.pow_pos s.pos,?_,h.imp ?_⟩
  · apply (Nat.pow_le_pow_left hb k).trans
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) h₂
  · intro x hx
    obtain ⟨num,den,cost⟩ := hx.encoded hb
    obtain ⟨z,hz,mag⟩ := hx.cleared hb
    exact ⟨⟨z,hz,mag.trans (Nat.pow_le_pow_right (by decide) h₁)⟩,num.trans (Nat.pow_le_pow_right (by decide) h₁),
      den.trans (Nat.pow_le_pow_right (by decide) h₂),cost.trans room⟩

end Encoding

/-! ## Bind the cost search and the actual model before any input -/

/-- A finite list of scalar bounds, with no word or horizon. The caller
hidden width is at most `hidden * branches q m`. The denominator exponent
is supplied separately, after the (fixed) final depth is known. -/
structure Parameters where
  hidden : ℕ
  mag : ℕ
  degree : ℕ
  rate : ℕ
  search : ℕ
  after : ℕ

namespace Parameters
open G6DecoderSize (widthFactor feedFactor)
open G2ExitGainBits (radiusCoeff)
variable (z : Parameters)

def count := 9 + (185 + max 10 z.after)
def basic (d r : ℕ) (E : Finset ℚ) (eps : ℚ) :=
  Bill.basic E eps z.mag (feedFactor d r 206 z.hidden)
def shortWidth (d r : ℕ) (E : Finset ℚ) (eps : ℚ) :=
  z.basic d r E eps * (z.degree+5)
def costs (d r : ℕ) (E : Finset ℚ) (eps : ℚ) :=
  G5FixedPrice.Binding.family z.rate (radiusCoeff (z.shortWidth d r E eps) z.count) z.search
def reserve (d r : ℕ) (E : Finset ℚ) (eps : ℚ) :=
  G5FixedPrice.pad eps (z.costs d r E eps)
def depth (d r : ℕ) (E : Finset ℚ) (eps : ℚ) :=
  z.reserve d r E eps + 6 + (185 + max 10 z.after)
def growth (d r : ℕ) (E : Finset ℚ) (eps : ℚ) :=
  G5FixedPrice.bound eps (z.costs d r E eps)
def floorIndex (d r : ℕ) (E : Finset ℚ) (eps : ℚ) :=
  Bill.floorPrice (z.depth d r E eps) (z.basic d r E eps) z.degree
def exponent (d r : ℕ) (E : Finset ℚ) (eps : ℚ) (a₁ : ℕ) :=
  priceBound (Bill.late eps (z.depth d r E eps) (z.basic d r E eps) z.degree)
    (Bill.denPrice E eps (z.growth d r E eps) a₁) (z.degree+16)
    (widthFactor d 206) (z.depth d r E eps)

def profile (d r : ℕ) (E : Finset ℚ) (eps : ℚ) (extra q m : ℕ) :=
  G5FixedPrice.Binding.profile eps z.rate (z.shortWidth d r E eps) z.count
    z.search extra z.after q m

/-- Stage, depth, `sigma`, the serialized constants, and both clocks
come from one unmodified instance of Effective.plan. -/
theorem chosen (d r : ℕ) (E : Finset ℚ) (eps : ℚ) (extra q m : ℕ) :
    let f := z.profile d r E eps extra q m
    let P := G5DeployedSetup.Effective.plan f eps q m
    let p := G5DeployedSetup.Effective.physicalWidth f q m
    let G := z.depth d r E eps
    let h := z.costs d r E eps
    f.reserved = z.reserve d r E eps + 6 ∧
    f.successor = z.after ∧ G5DeployedSetup.Effective.ordinaryCount f = G ∧
    P = G2DeployedParameters.config (G5FixedPrice.plan eps h p G) p G eps ∧
    G5FixedPrice.Paid P p (G3SetupTape.factor p) (G5FixedPrice.allowance h p G) ∧
    P.D p = G5DeployedSetup.Effective.boundFor f eps q m ∧
    P.D p ≤ 2^P.sigma ∧ P.sigma ≤ 64*(z.growth d r E eps+2)*bits p G ∧
    ∀ n, n+2 + P.D p*(n+2)^7*G5SharpLoadTime.logN n^2 ≤
      LoaderPrefixBudget.positionBudget (n+2) P.sigma := by
  intro f P p G h
  obtain ⟨eq,ok,rate,le,σ,all,_⟩ := G5FixedPrice.Binding.price eps z.rate
    (z.shortWidth d r E eps) z.count z.search extra z.after q m
  exact ⟨rfl,rfl,rfl,eq,ok,rate,le,σ,all⟩

end Parameters

section Installation
open Bill (Caller Price)
open G2WaitCommit (Room J frontRows fullRows span)
open G2DeployedParameters (gain groups config)
open C7DeployedLayout (Fits network)
open C7SameNetworkBoot (constant)
open NoPEPostloadRoundedRun.A7 (Layout)
open NoPEPostload145
open NoPEPostload145.TargetInsert (size bank area live start)
open G6DecoderSize (effective_square feedFactor widthFactor lower_bounds)
open G2ExitGainBits (Budget)
open ConstantParserPrefixCost (parserTicks)
open MachineCircuit (branches)
variable {w G h B a₁ : ℕ} {eps : ℚ} {L : Layout p q u}
  {D : SampleSlots.Layout p} {pc : Fin u}

theorem tables (z : Parameters) (M : Machine.Program q m)
    (fit : Fits d D.base) (pr : C7R9Network.Program d r w) (room : Room d (size q m) D.base)
    (src dst : Fin (size q m) ↪ Fin p) (L : Layout p q u)
    (len : groups pr = 185 + max 10 z.after) (hk : 9 ≤ z.degree)
    (h₀ : h = z.reserve d r (Bank.fixed pr) eps)
    (hG : G = z.depth d r (Bank.fixed pr) eps)
    (price : Price s (Bank.fixed pr) eps p q m G (z.growth d r (Bank.fixed pr) eps) z.degree pr.next)
    (le : s.b ≤ z.basic d r (Bank.fixed pr) eps * bits p G)
    (wf : 2 + span p (bank q m) d r w ≤ 2^s.b) :
    let f := z.costs d r (Bank.fixed pr) eps
    let P := config (G5FixedPrice.plan eps f p G) p G eps
    let ts := start h (TargetInsert.rows L src dst M)
    let fg := frontRows ts fit pr room
    let cm := G2WaitCommit.commit (bank q m) fit pr room
    let v := z.floorIndex d r (Bank.fixed pr) eps
    ts.length + groups pr = G ∧
    Rows s (z.degree+5) fg ∧ ArrayOK s (z.degree+3) (J fit pr room) ∧
    Budget (fg++[cm]) 5 G z.search (parserTicks P.payloads) C7R7Loader.publicationCoefficient ∧
    max 2 (GroupBudget.radius fg:ℝ) ≤ (2:ℝ)^(logWidth p*v) := by
  intro f P ts fg cm v
  let xs := TargetInsert.rows L src dst M
  have cap : 9 + groups pr = z.count := by rw [len]; rfl
  have n : xs.length=6 := by
    have t := G6DecoderSize.target_depth L src dst M 0
    rw [TargetInsert.start_length,zero_add,zero_add] at t
    exact t
  have dep : h+6+groups pr = G := by rw [hG,h₀,len]; rfl
  have eq : ts.length + groups pr = G := by rw [G6DecoderSize.target_depth]; exact dep
  have hx : Rows s (z.degree+1) xs :=
    (price.alphabet.table L src dst M price.room).mono (by omega)
  have hx' : Rows s (z.degree+1) ts := (reserve p (bank q m) h).append hx
  have ok : 1 ≤ z.degree := by omega
  have short := (installed fit pr room price.room price.common price.fixed price.eight ok
    price.caller hx).2.2
  obtain ⟨_,matrix,full⟩ := installed fit pr room price.room price.common price.fixed price.eight ok
    price.caller hx'
  have front : Rows s (z.degree+5) fg := full.initial.1
  refine ⟨eq,front,matrix,?_,?_⟩
  · have count : (fullRows xs fit pr room).length ≤ z.count := by
      rw [G2WaitCommit.fullRows,List.length_append,G2WaitCommit.front_length,
        List.length_singleton,n]
      omega
    have large : G5FixedPrice.pad eps f ≤ G := by
      change z.reserve d r (Bank.fixed pr) eps ≤ G
      omega
    exact table_budget G (z.shortWidth d r (Bank.fixed pr) eps) z.count f eps rfl large
      _ _ (G2CaptureResidual.cover_reserve xs fit pr room h) count
      (short.short price.room wf (by omega) le)
  · have count : fg.length ≤ G+2 := by
      rw [G2WaitCommit.front_length,eq,Nat.add_comm]
    unfold v Parameters.floorIndex
    rw [←hG]
    exact front.radius price.room wf (by omega) le count

end Installation

section Decoder
open Bill (Caller)
open G2WaitCommit (Room frontRows span)
open G2DeployedParameters (gain groups config)
open C7DeployedLayout (Fits network Shape entrySlot)
open C7SameNetworkBoot (constant)
open NoPEPostloadRoundedRun.A7 (Layout)
open NoPEPostload145
open NoPEPostload145.TargetInsert (size bank area live start)
open G6DecoderSize (feedFactor widthFactor lower_bounds Inventory entries entryFactor)
open G2ExitGainBits (Budget)
open ConstantParserPrefixCost (parserTicks)
open MachineCircuit (branches)
set_option maxHeartbeats 3000000
set_option maxRecDepth 18000
set_option quotPrecheck false

variable {w B a₁ : ℕ} {eps : ℚ} {L : Layout p q u}
  {D : SampleSlots.Layout p} {pc : Fin u}
  (z : Parameters) (he : 0<eps) (fit : Fits d D.base) (pr : C7R9Network.Program d r w)
  (room : Room d (size q m) D.base) (slots : DeployedSlots D.base L pc)
  (ll : L.slot .left = entrySlot D.base 22)
  (rr : L.slot .right = entrySlot D.base 23)
  (M : Machine.Program q m) (v : Fin q) (A : Finset (Fin q))
local notation "sourceMap" => live (D:=D) (m:=m) room slots ll rr
local notation "targetRows" => TargetInsert.rows L sourceMap (area room) M
local notation "weights" => Bank.fixed pr
local notation "pause" => z.reserve d r weights eps
local notation "levels" => z.depth d r weights eps

/-- The installed last layer uses the restored commit, not the raw
WAIT matrix.  Keep the identification separate from the price proof. -/
theorem deployed_matrix (h : ℕ) :
    (Gated.body (D:=D) h fit pr room slots ll rr M).commit =
      TargetInsert.restore sourceMap (area room) * G2WaitCommit.J fit pr room := by
  have eq := (Gated.deployed (D:=D) h fit pr room slots ll rr M).2.1
  rw [G2WaitCommit.commit_A] at eq
  exact eq

/-- Use the exact deployed matrix without expanding the reader program. -/
theorem mounted {G c j h : ℕ} (fs : List (List Bool)) (Kout : ℚ)
    (rows : Rows s (j+5) (frontRows (start h targetRows) fit pr room))
    (mat : ArrayOK s (j+3) (G2WaitCommit.J fit pr room))
    (price : Bill.Price s weights eps p q m G c j pr.next)
    (len : parserTicks fs ≤ G2CaptureResidual.parserRate eps c * bits p G)
    (hd : s.D ∣ t.D) (hb : s.b ≤ t.b) (out : Coeff t 1 Kout) :
    let K : ℚ := gain eps
    let fg := frontRows (start h targetRows) fit pr room
    let blk := Gated.body (D:=D) h fit pr room slots ll rr M
    let bs := network D.base fg eps K he fs
    let last := dualLayer L pc v blk.commit A (baseBlock D eps K he) K Kout
    DecoderAll (Coeff t (j+16)) (rawAlphabet D.base) (CommonWidth.model (bs.map lower ++ [last])) := by
  intro K fg blk bs last
  unfold last blk
  rw [deployed_matrix (D:=D) fit pr room slots ll rr M h]
  exact actual D L pc v A he fs Kout (start h targetRows) fit pr room sourceMap (area room)
    rows mat price len hd hb out

theorem common_dvd (E : Finset ℚ) (eps : ℚ) (p m G c a₀ F B k : ℕ)
    (hp : 0<p) (hB : 0<B) :
    (Bill.early E eps p m G c a₀ F B hp hB).D ∣
    (Bill.finalScale E eps p m G c a₀ F B k hp hB).D :=
  dvd_refl (Bill.denominator E eps p m G c B)

theorem output_estimate (E : Finset ℚ) (he : 0<eps) (p m G c a₀ F B k : ℕ)
    (hp : 0<p) (hB : 0<B) :
    let i := Bill.floorPrice G (Bill.basic E eps a₀ F) k
    let μ := G2ExitGainBits.lower eps (G2ExitGainBits.exponent p G i)
    Coeff (Bill.finalScale E eps p m G c a₀ F B k hp hB) 1 (outputGain eps μ) :=
  Bill.output_coeff E he p m G c a₀ F B k hp hB

/-- Full coefficient bound for the installed network. The only matrix
premise is on the actual caller `pr.next`; no entries of the reader,
target, clocks, gates, terminal, embeddings or padded model are supplied.
The command clock, output gain and rational cost refer to the same table.
There is no word, exit assumption or real run in this statement. -/
theorem rational_decoder
    (square : p = G6DecoderSize.half d (G2WaitCommit.readyShape
      (Shape.forStates (max 1 q) (le_max_left _ _)) (MachineCircuit.width q m)))
    (ht : w ≤ z.hidden * branches q m)
    (native : groups pr = 185 + pr.next.length) (next : pr.next.length = max 10 z.after)
    (caller : Caller p levels B z.mag a₁ z.degree pr.next) :
    let G := levels
    let P := config (G5FixedPrice.plan eps (z.costs d r weights eps) p G) p G eps
    let K : ℚ := gain eps
    let ts := start pause targetRows
    let fg := frontRows ts fit pr room
    let cm := G2WaitCommit.commit (bank q m) fit pr room
    let i := z.floorIndex d r weights eps
    let μ := G2ExitGainBits.lower eps (G2ExitGainBits.exponent p G i)
    let block := Gated.body (D:=D) pause fit pr room slots ll rr M
    let bs := network D.base fg eps K he P.payloads
    let last := dualLayer L pc v block.commit A (baseBlock D eps K he) K (outputGain eps μ)
    let base := bs.map lower ++ [last]
    let model := CommonWidth.model base
    let f := CommonWidth.width base
    let T := rawAlphabet D.base
    let Δ := Bill.denominator weights eps p m G (z.growth d r weights eps) B
    ts.length + groups pr = G ∧
    max (4+|((constant P.payloads):ℝ)|) 5 = 5 ∧
    Budget (fg ++ [cm]) 5 G z.search
      (parserTicks P.payloads) C7R7Loader.publicationCoefficient ∧
    max 2 (GroupBudget.radius fg:ℝ) ≤ (2:ℝ)^(logWidth p*i) ∧
    0 < μ ∧ 0 < outputGain eps μ ∧ (eps:ℝ) ≤ ((outputGain eps μ:ℝ)*μ)^2 ∧
    branches q m ≤ p ∧ p ≤ widthFactor d 206 * branches q m ∧
    Inventory eps (G+5) f T model ∧
    0 < f ∧ f ≤ feedFactor d r 206 z.hidden * branches q m ∧
    entries T model + model.length + 2*p + 1 ≤ entryFactor d r 206 z.hidden G * branches q m ^ 2 ∧
    Encoding (Δ^(z.degree+16)) (z.exponent d r weights eps a₁ * Bill.sizeBits q m) T model := by
  intro G P K ts fg cm i μ block bs last base model f T Δ
  have hq : 1 ≤ q := (Nat.zero_le v.val).trans_lt v.isLt
  have sizes :=
    G6DecoderSize.ready_decoder pause fit pr room slots ll rr M v A eps he P.payloads
      (outputGain eps μ) square ht rfl native next
  have lo := sizes.1
  have hi := sizes.2.1
  have pos : 0<p := (lower_bounds hq m).1.trans lo
  have hm := (lower_bounds hq m).2.2.trans lo
  let F := feedFactor d r 206 z.hidden
  let c := z.growth d r weights eps
  let e := Bill.early weights eps p m G c z.mag F B pos caller.pos
  let t := Bill.finalScale weights eps p m G c z.mag F B z.degree pos caller.pos
  have scale : Bill.Price e weights eps p q m G c z.degree pr.next :=
    Bill.price weights eps F c pos hm lo caller
  have fee := G6DecoderSize.feed_bound L hq r hi ht
  have wf : 2+span p (bank q m) d r w ≤ 2^e.b := by
    have small : 2+span p (bank q m) d r w ≤ F * branches q m :=
      (Nat.le_add_left _ (2*p)).trans ((le_max_left ..).trans fee)
    exact small.trans ((Nat.mul_le_mul_left _ lo).trans (Bill.factor_width weights eps p G z.mag F))
  have len : groups pr = 185 + max 10 z.after := by rw [native,next]
  have parts :=
    tables (G:=G) (eps:=eps) (D:=D) (h:=pause) z M fit pr room sourceMap (area room) L len
      caller.degree rfl rfl scale le_rfl wf
  have cc : Coeff t 1 (outputGain eps μ) :=
    output_estimate weights he p m G c z.mag F B z.degree pos caller.pos
  have lenP : parserTicks P.payloads ≤ G2CaptureResidual.parserRate eps c * bits p G :=
    Packed.ticks eps (z.costs d r weights eps) p G
  have all : DecoderAll (Coeff t (z.degree+16)) T model :=
    mounted (D:=D) (s:=e) (t:=t) (G:=G) (c:=c) (j:=z.degree) (h:=pause)
      he fit pr room slots ll rr M v A P.payloads (outputGain eps μ)
      parts.2.1 parts.2.2.1 scale lenP
      (common_dvd weights eps p m G c z.mag F B z.degree pos caller.pos)
      (Bill.expand weights eps p m G c z.mag F B z.degree pos caller.pos) cc
  have magnitude := G2ExitGainBits.output_ok he (G2ExitGainBits.exponent p G i)
  exact ⟨parts.1,max_eq_right (Packed.radius P.payloads),parts.2.2.2.1,parts.2.2.2.2,
    G2ExitGainBits.lower_pos ..,magnitude.1,magnitude.2,lo,hi,sizes.2.2.1,
    sizes.2.2.2.1,sizes.2.2.2.2.1,sizes.2.2.2.2.2,all.encoded hi (le_refl (Bill.late eps G (z.basic d r weights eps) z.degree *
       bits p G)) (Bill.den_bound weights eps hm c caller.price)⟩

end Decoder

/-! ## Interfaces for the literal banks of the common stack program -/

theorem Bank.handoff (P : C7R6SearchBank.Ports q) (work : List (Group q r)) (m : ℕ)
    (ls : List (Group (C7R9Tap.base (C7R4CommonRead.w m q+4)) k))
    (ys : List (Group (C7R9Tap.base (C7R4CommonRead.w m q+4)) l)) :
    Bank.fixed (C7R9Handoff.program P work m ls) =
      Bank.fixed (C7R9Handoff.program P work m ys) := rfl

theorem Coeff.stored {z : ℕ} {xs : List (Fin m)} (hd : n ∣ s.D)
    (small : z<n) (code : Stack.encode xs = (z:ℝ)/n) (rat : (x:ℝ) = Stack.encode xs) :
    Coeff s 1 x := by
  have hx : x = (z:ℚ)/n := by
    have casted : (x:ℝ) = (((z:ℚ)/n:ℚ):ℝ) := by simpa using rat.trans code
    exact Rat.cast_injective casted
  have hn : 0 < n := (Nat.zero_le z).trans_lt small
  rw [hx]
  apply Coeff.den_nat hd hn
  have le : (z:ℚ)/n ≤ 1 := by
    rw [div_le_iff₀ (by exact_mod_cast hn : 0<(n:ℚ)),one_mul]
    exact_mod_cast small.le
  exact le.trans (one_le_pow₀ (by norm_num))

end
end Coconut.G6RationalDecoder
